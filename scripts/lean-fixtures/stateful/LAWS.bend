import Base
import ./kernel.bend as K

law regular:
  for +n: Nat
  {K.bonus(False{}, n) == n : Nat}

law urgent:
  for +n: Nat
  {K.bonus(True{}, n) == 1n+n : Nat}

law never_smaller:
  for b: Bool
  for +n: Nat
  {Nat.is_le(n, K.bonus(b, n)) == True{} : Bool}

law add_zero:
  for +n: Nat
  {Nat.add(n, 0n) == n : Nat}

law subtract_self:
  for +n: Nat
  {Nat.sub(n, n) == 0n : Nat}

law negate_twice:
  for +b: Bool
  {Bool.not(Bool.not(b)) == b : Bool}

law and_self:
  for +b: Bool
  {Bool.and(b, b) == b : Bool}

law split_requests:
  for +xs: List<&2, K.Request>
  for +ys: List<&2, K.Request>
  for +start: K.State
  {K.walk(List.append(&2, K.Request, xs, ys), start) ==
    K.join(K.walk(xs, start), K.walk(ys, K.last(K.walk(xs, start)))) : K.History}

law one_reply_per_request:
  for +xs: List<&2, K.Request>
  for start: K.State
  {List.length(&2, K.Reply, K.rows(K.walk(xs, start))) == List.length(&2, K.Request, xs) : Nat}
