import Base

type Boxed is Data:
  rec{casesOn: Nat, noConfusion: Nat}
  sizeOf{ctorIdx: Nat}

def extract(x: Boxed) -> Nat:
  match x:
    case rec{casesOn, noConfusion}:
      Nat.add(casesOn, noConfusion)
    case sizeOf{ctorIdx}:
      ctorIdx
