import Base
import ./kernel.bend as K

# Nobody wrote a proof of these laws, neither in Bend nor in Rattle.

law join_nothing:
  for +xs: List<&2, Nat>
  {K.join(xs, Nil{}) == xs : List<&2, Nat>}

# It does not matter which two of three lists you join first.
law join_three:
  for +xs: List<&2, Nat>
  for +ys: List<&2, Nat>
  for +zs: List<&2, Nat>
  {K.join(K.join(xs, ys), zs) == K.join(xs, K.join(ys, zs)) : List<&2, Nat>}

law count_join:
  for +xs: List<&2, Nat>
  for +ys: List<&2, Nat>
  {K.count(K.join(xs, ys)) == Nat.add(K.count(xs), K.count(ys)) : Nat}

# A step on the way to the next law.
law reverse_onto_twice:
  for +xs: List<&2, Nat>
  for +ys: List<&2, Nat>
  for +zs: List<&2, Nat>
  {K.reverse_onto(K.reverse_onto(xs, ys), zs) == K.reverse_onto(ys, K.join(xs, zs)) : List<&2, Nat>}

# Reversing a list twice gives it back.
law reverse_twice:
  for +xs: List<&2, Nat>
  {K.reverse(K.reverse(xs)) == xs : List<&2, Nat>}

law count_reverse_onto:
  for +xs: List<&2, Nat>
  for +ys: List<&2, Nat>
  {K.count(K.reverse_onto(xs, ys)) == Nat.add(K.count(xs), K.count(ys)) : Nat}

law count_reverse:
  for +xs: List<&2, Nat>
  {K.count(K.reverse(xs)) == K.count(xs) : Nat}

law count_insert:
  for +x: Nat
  for +xs: List<&2, Nat>
  {K.count(K.insert(x, xs)) == 1n+K.count(xs) : Nat}

# insert keeps a sorted list sorted.
law insert_sorted:
  for +x: Nat
  for +xs: List<&2, Nat>
  for before: {K.sorted(xs) == True{} : Bool}
  {K.sorted(K.insert(x, xs)) == True{} : Bool}

# So the list from sort is sorted.
law sort_sorted:
  for +xs: List<&2, Nat>
  {K.sorted(K.sort(xs)) == True{} : Bool}

law times_insert:
  for +n: Nat
  for +x: Nat
  for +xs: List<&2, Nat>
  {K.times(n, K.insert(x, xs)) == K.times(n, x <> xs) : Nat}

# And it has every number as often as before.
law times_sort:
  for +n: Nat
  for +xs: List<&2, Nat>
  {K.times(n, K.sort(xs)) == K.times(n, xs) : Nat}

law mirror_twice:
  for +t: K.Tree
  {K.mirror(K.mirror(t)) == t : K.Tree}
