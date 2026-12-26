# Lemmas for the laws. Bend checks them, so nobody has to trust them.

law succ:
  for n: Nat
  {Nat.add(n, 1n) == 1n+n : Nat}
def succ(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %succ(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}

law real_succ:
  for n: Nat
  {bend_succ(real_ops(), False{}, mk_num(real_ops(), n)) == mk_num(real_ops(), 1n+n) : Val<Ty, El(real_ops())>}
def real_succ(n):
  %succ(n) : {bend_succ(real_ops(), False{}, mk_num(real_ops(), n)) == mk_num(real_ops(), _) : Val<Ty, El(real_ops())>}
  {==}

# A rewrite and its proof may both need a linear list. Eliminate it
# once, by induction, instead of assigning a shared quantity to its type.
def as_linear(-A: Data, xs: List<&2, A>) -> List<&1, A>:
  match xs:
    case Nil{}: Nil{}
    case x <> r: x <> as_linear(A, r)

law on_linear:
  for -A: Data
  for xs: List<&1, A>
  for -P: @-xs: List<&1, A> -> Type
  for all: @+ys: List<&2, A> -> P(as_linear(A, ys))
  P(xs)
def on_linear(A, xs, P, all):
  match xs:
    case Nil{}: all([])
    case +x <> r:
      on_linear(A, r, tail => P(x <> tail), more => all(x <> more))

# Transport one occurrence in an arbitrary proposition, not just the RHS
# of an equality. An assumption needs the opposite direction to the goal.
law cast_succ_to_add:
  for n: Nat
  for -P: @-x: Nat -> Type
  for h: P(1n+n)
  P(Nat.add(n, 1n))
def cast_succ_to_add(n, P, h):
  %Equal.sym(Nat, Nat.add(n, 1n), 1n+n, succ(n)) : P(_)
  h

law cast_add_to_succ:
  for n: Nat
  for -P: @-x: Nat -> Type
  for h: P(Nat.add(n, 1n))
  P(1n+n)
def cast_add_to_succ(n, P, h):
  %succ(n) : P(_)
  h

law ge_eq_le:
  for a: Nat
  for b: Nat
  {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}
def ge_eq_le(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: ge_eq_le(p, q)

law cast_ge_to_le:
  for a: Nat
  for b: Nat
  for -P: @-x: Bool -> Type
  for h: P(Nat.is_ge(a, b))
  P(Nat.is_le(b, a))
def cast_ge_to_le(a, b, P, h):
  %ge_eq_le(a, b) : P(_)
  h

law cast_le_to_ge:
  for a: Nat
  for b: Nat
  for -P: @-x: Bool -> Type
  for h: P(Nat.is_le(b, a))
  P(Nat.is_ge(a, b))
def cast_le_to_ge(a, b, P, h):
  %Equal.sym(Bool, Nat.is_ge(a, b), Nat.is_le(b, a), ge_eq_le(a, b)) : P(_)
  h

law box_case:
  for -A: Type
  for -P: @b: Boxed<A> -> Type
  for f: @-a: A -> P(Boxed{a})
  for b: Boxed<A>
  P(b)
def box_case(A, P, f, b):
  match b:
    case Boxed{a}: f(a)
