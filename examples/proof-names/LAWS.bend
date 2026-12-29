import Base
import ./kernel.bend as K

law empty_keeps_run:
  for run: Bool
  {K.longest(SNil{}, run) == run : Bool}

# State the step over every string, without a separate Char domain guard.
def one_step(s: String, run: Bool) -> Bool:
  match s:
    case SNil{}: run
    case SCon{h, t}: K.longest(t, Bool.not(run))

law character_flips_run:
  for s: String
  for run: Bool
  {K.longest(s, run) == one_step(s, run) : Bool}
