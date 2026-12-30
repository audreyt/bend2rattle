import Base

# A data-dependent mix, so that each branch actually does the work.
def mix(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      y = U32.xor(x, U32.shrn(x, 16n))
      mix(p, U32.mul(y, 2246822507))

def work(n: U32, x: U32) -> U32:
  mix(U32.to_nat(n), x)

# Deliberately not commutative: reversing the branches changes the answer.
def combine(x: U32, y: U32) -> U32:
  U32.sub(U32.mul(x, 3), y)

def both(+n: U32, x: U32, y: U32) -> U32:
  a b = work(n, x) work(n, y)
  combine(a, b)
