import Base
import ./kernel.bend as K

# Closed tests of the two universal laws. Search failure on a symbolic
# trace is not evidence that any particular update would break the rule.
law one_slot:
  {K.slots(K.Update{4n, K.Update{3n, K.Update{2n, K.Update{1n, K.Start{}}}}}, False{}) == 1n : Nat}

law update_lands:
  {K.latest(K.Update{4n, K.Update{3n, K.Update{2n, K.Update{1n, K.Start{}}}}}) == 4n : Nat}
