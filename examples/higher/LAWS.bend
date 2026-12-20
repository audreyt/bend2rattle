import Base
import ./kernel.bend as K

law nested_result:
  for x: Bool
  for y: Bool
  {K.nested(x, y) == Bool.not(Bool.and(x, y)) : Bool}

law selection:
  for x: Bool
  {K.select(True{}, x) == Bool.not(x) : Bool}

law composition:
  for x: Bool
  {K.apply_once(K.compose(Bool.not, Bool.not), x) == x : Bool}
