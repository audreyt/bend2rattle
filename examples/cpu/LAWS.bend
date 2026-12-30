import Base
import ./kernel.bend as K

law no_steps:
  for x: U32
  {K.work(0, x) == x : U32}

law left_first:
  {K.both(0, 7, 3) == 18 : U32}

law parallel_result:
  for n: U32
  for x: U32
  for y: U32
  {K.both(n, x, y) == K.combine(K.work(n, x), K.work(n, y)) : U32}
