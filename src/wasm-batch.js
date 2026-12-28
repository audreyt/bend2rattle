// Packed columns followed by the result column, in little-endian byte order.
// Written by bend2rattle; do not edit.
const arrays = { U32: Uint32Array, F32: Float32Array, Bool: Uint8Array, Nat: Float64Array };
const littleEndian = new Uint8Array(new Uint16Array([1]).buffer)[0] === 1;
// On wasm32 a Rust Vec<u8> cannot exceed isize::MAX bytes.
const maxBytes = 0x7fffffff;

// Use the actual view slots, including for subviews, subclasses, and other realms.
const typed = Object.getPrototypeOf(Uint8Array.prototype);
const slot = (name) => Object.getOwnPropertyDescriptor(typed, name).get;
const tag = slot(Symbol.toStringTag);
const length = slot("length");
const buffer = slot("buffer");
const byteOffset = slot("byteOffset");

function swapBytes(bytes, width) {
  if (width === 1) return;
  for (let at = 0; at < bytes.length; at += width) {
    for (let lo = at, hi = at + width - 1; lo < hi; lo++, hi--) {
      const b = bytes[lo];
      bytes[lo] = bytes[hi];
      bytes[hi] = b;
    }
  }
}

/** Validate the original views before any chunking or copying. */
export function views({ name, params, answer }, columns) {
  if (columns.length !== params.length) throw new TypeError(`batch.${name} expects ${params.length} columns`);
  let rows = 0;
  const sources = columns.map((column, i) => {
    const Type = arrays[params[i]];
    if (tag.call(column) !== Type.name) throw new TypeError(`batch.${name} column ${i + 1} must be a ${Type.name}`);
    typed.values.call(column);
    const count = length.call(column);
    if (i === 0) rows = count;
    if (count !== rows) throw new RangeError(`batch.${name} columns must have the same length`);
    return new Type(buffer.call(column), byteOffset.call(column), count);
  });
  const Output = arrays[answer];
  const bytes = sources.reduce((size, input) => size + input.byteLength, rows * Output.BYTES_PER_ELEMENT);
  if (bytes > maxBytes) throw new RangeError(`batch.${name} columns do not fit in Wasm memory`);
  return { rows, sources, Output, bytes };
}

/** Make the batch API. Its instance and scratch space are independent of scalar calls. */
export function connectBatch(module, functions) {
  let wasm;
  let capacity = 0;
  let at = 0;
  const batch = Object.create(null);
  for (const signature of functions) {
    const { name, call } = signature;
    batch[name] = (...columns) => {
      const { rows, sources, Output, bytes } = views(signature, columns);
      if (rows === 0) return new Output(0);
      const outLength = rows * Output.BYTES_PER_ELEMENT;
      const outAt = bytes - outLength;

      let status;
      try {
        wasm ??= new WebAssembly.Instance(module).exports;
        if (bytes > capacity) {
          at = wasm.b2r_batch_room(bytes) >>> 0;
          capacity = bytes;
        }
        const packed = new Uint8Array(wasm.memory.buffer, at, bytes);
        let offset = 0;
        for (const source of sources) {
          packed.set(new Uint8Array(source.buffer, source.byteOffset, source.byteLength), offset);
          if (!littleEndian) swapBytes(packed.subarray(offset, offset + source.byteLength), source.BYTES_PER_ELEMENT);
          offset += source.byteLength;
        }
        status = wasm.b2r_batch_call(call, rows);
        if (status === 0) {
          const result = new Output(rows);
          const data = new Uint8Array(result.buffer);
          // The kernel itself may have grown memory; get the current buffer.
          data.set(new Uint8Array(wasm.memory.buffer, at + outAt, outLength));
          if (!littleEndian) swapBytes(data, Output.BYTES_PER_ELEMENT);
          return result;
        }
      } catch (cause) {
        // A trap may leave Rust's stack or the scratch borrow active.
        wasm = undefined;
        capacity = 0;
        if (!(cause instanceof WebAssembly.RuntimeError || cause instanceof RangeError)) throw cause;
        throw new Error(`batch.${name} stopped: a number was too large, the recursion too deep, or a precondition not met`, { cause });
      }

      switch (status) {
        case 1: throw new TypeError(`batch.${name} expects Bool column values of 0 or 1`);
        case 2: throw new TypeError(`batch.${name} expects Nat column values from 0 to 2^53 - 1, as whole numbers`);
        case 3: throw new RangeError("the answer has a Nat above 2^53 - 1, which a JavaScript number cannot hold");
        default: throw new Error(`batch.${name}: unknown Wasm batch status ${status}`);
      }
    };
  }
  return Object.freeze(batch);
}
