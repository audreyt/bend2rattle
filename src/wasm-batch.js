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

/** Make the batch API. Its instance and scratch space are independent of scalar calls. */
export function connectBatch(module, functions) {
  let wasm;
  let capacity = 0;
  let at = 0;
  const batch = Object.create(null);
  for (const { name, call, params, answer } of functions) {
    const inputs = params.map((kind) => arrays[kind]);
    const Output = arrays[answer];
    const stride = inputs.reduce((size, Type) => size + Type.BYTES_PER_ELEMENT, Output.BYTES_PER_ELEMENT);
    batch[name] = (...columns) => {
      if (columns.length !== inputs.length) throw new TypeError(`batch.${name} expects ${inputs.length} columns`);
      let rows = 0;
      const sources = columns.map((column, i) => {
        const Type = inputs[i];
        if (tag.call(column) !== Type.name) throw new TypeError(`batch.${name} column ${i + 1} must be a ${Type.name}`);
        // The intrinsic validates that the view is still in bounds and not detached.
        typed.values.call(column);
        const count = length.call(column);
        if (i === 0) rows = count;
        if (count !== rows) throw new RangeError(`batch.${name} columns must have the same length`);
        return new Uint8Array(buffer.call(column), byteOffset.call(column), count * Type.BYTES_PER_ELEMENT);
      });
      if (rows === 0) return new Output(0);
      const bytes = rows * stride;
      if (bytes > maxBytes) throw new RangeError(`batch.${name} columns do not fit in Wasm memory`);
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
        for (const [i, source] of sources.entries()) {
          packed.set(source, offset);
          if (!littleEndian) swapBytes(packed.subarray(offset, offset + source.length), inputs[i].BYTES_PER_ELEMENT);
          offset += source.length;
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
