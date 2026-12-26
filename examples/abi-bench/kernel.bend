import Base

def identity_u32(x: U32) -> U32:
  x

def coordinate_u32(+x: U32, y: U32) -> U32:
  U32.add(U32.mul(x, x), U32.mul(y, 3))

def coordinate_f32(+x: F32, +y: F32) -> F32:
  F32.add(F32.mul(x, x), F32.mul(y, y))

def fold_samples(+n: Nat, +x: U32, +acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      fold_samples(p, U32.add(U32.mul(x, 5), 1), U32.add(acc, U32.mul(x, x)))
