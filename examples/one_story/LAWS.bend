import Base
import ./kernel.bend as K

law one_slot:
  for t: K.Trace
  {K.slots(t, False{}) == 1n : Nat}

law update_lands:
  for r: Nat
  for t: K.Trace
  {K.latest(K.Update{r, t}) == r : Nat}

law unrelated_keeps_revision:
  for t: K.Trace
  {K.latest(K.Other{t}) == K.latest(t) : Nat}
