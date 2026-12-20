import K from "./kernel.bend";

function row(actual, expected) {
  if (actual.join(" ") !== expected.join(" ")) {
    throw new RangeError(`Bend: ${actual}, expected: ${expected}`);
  }
  console.log(actual.join(" "));
}

for (const x of [false, true]) {
  for (const y of [false, true]) {
    row(
      [K.nested(x, y), K.partial(x, y), K.select(x, y), K.shadow(x, y), K.choose(x, y)],
      [!(x && y), x || y, x !== y, x || y, x !== y],
    );
  }
}
for (const k of [0n, 7n, 10000n]) {
  for (const x of [0n, 1n, 42n]) row([K.plus(k, x)], [k + x]);
}
