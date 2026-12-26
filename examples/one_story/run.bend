import Base
import ./kernel.bend as K

def main() -> Nat & (Nat & Nat):
  +t : K.Trace = K.Update{4n, K.Update{3n, K.Update{2n, K.Update{1n, K.Start{}}}}}
  (K.slots(t, False{}), (K.slots(t, True{}), K.latest(t)))
