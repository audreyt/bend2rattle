import Base
import ./kernel.bend as K

def last(a: Nat, b: Nat) -> Nat:
  K.first(K.turned([K.Row{a}, K.Row{b}]))
