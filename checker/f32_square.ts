// not Bend: b2r shares a Bend case proof between standalone reader equations and the core proof file.
function split(x: string) {
  return `  match ${x}:\n    case F32{_}: {==}`;
}

export function squareProof(left: string, right: string) {
  const x = /^F32\.square\((\w+)\)$/.exec(left)?.[1];
  if (x && right === `F32.mul(${x}, ${x})`) return { split: split(x), call: `  f32_square_mul(${x})` };
}

export const SQUARE_LEMMA = `law f32_square_mul:
  for x: F32
  {F32.square(x) == F32.mul(x, x) : F32}
def f32_square_mul(x):
${split("x")}
`;
