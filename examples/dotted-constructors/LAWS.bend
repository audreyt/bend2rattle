import Base
import ./kernel.bend as K

law hit:
  for n: Nat
  {K.probe(True{}, n) == 1n+n : Nat}

def hit(n):
  {==}

law miss:
  for n: Nat
  {K.probe(False{}, n) == 0n : Nat}

def miss(n):
  {==}
