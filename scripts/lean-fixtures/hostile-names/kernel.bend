import Base

type Theorem is Data:
  Sorry{by: Nat, in: Bool}
  Axiom{end: Nat, namespace: Bool}

type B2R is Data:
  Std{have: Nat, show: Nat}

type Prop is Data:
  Sort{fun: Nat, let: Nat}

def theorem(partial: Theorem, unsafe: B2R) -> Nat:
  match partial:
    case Sorry{+by, in}:
      match unsafe:
        case Std{+have, show}:
          Bool.pick(Nat, in, Nat.add(by, have), Nat.add(by, show))
    case Axiom{+end, namespace}:
      match unsafe:
        case Std{have, show}:
          Bool.pick(Nat, namespace, end, Nat.add(end, have))

def opaque(inductive: Prop, simp: Nat, omega: Nat) -> Nat:
  match inductive:
    case Sort{fun, let}:
      Nat.add(Nat.add(fun, let), Nat.add(simp, omega))

def A.b(x: Nat) -> Nat:
  Nat.add(x, 1n)

def A_b(x: Nat) -> Nat:
  Nat.add(x, 2n)
