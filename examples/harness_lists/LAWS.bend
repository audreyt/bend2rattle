import Base
import ./kernel.bend as K

law the_last_comes_first:
  {K.first(K.turned([K.Row{1n}, K.Row{2n}])) == 2n : Nat}
