import Base
import ./kernel.bend as K

law bump_zero:
  {K.bump(0) == 1 : U32}
