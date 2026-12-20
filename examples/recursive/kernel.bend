import Base

type Gate is Data:
  Both{}
  EitherBit{}
  Invert{}

type Expr is Data:
  Bit{ value: Bool }
  Apply{ op: Gate, left: Expr, right: Expr }

type Code is Data:
  Push{ bit: Bool }
  Conjoin{ lhs: Code, rhs: Code }
  Disjoin{ lhs: Code, rhs: Code }
  Negate{ arg: Code }

type Program is Data:
  Wrapped{ code: Code }

def source(g: Gate, x: Bool, y: Bool) -> Bool:
  match g:
    case Both{}:
      Bool.and(x, y)
    case EitherBit{}:
      Bool.or(x, y)
    case Invert{}:
      Bool.not(x)

def lower(g: Gate, x: Code, y: Code) -> Code:
  match g:
    case Both{}:
      Conjoin{x, y}
    case EitherBit{}:
      Disjoin{x, y}
    case Invert{}:
      Negate{x}

def eval(e: Expr) -> Bool:
  match e:
    case Bit{x}:
      x
    case Apply{g, l, r}:
      source(g, eval(l), eval(r))

def compile(e: Expr) -> Code:
  match e:
    case Bit{x}:
      Push{x}
    case Apply{g, l, r}:
      lower(g, compile(l), compile(r))

def execute(p: Code) -> Bool:
  match p:
    case Push{x}:
      x
    case Conjoin{l, r}:
      Bool.and(execute(l), execute(r))
    case Disjoin{l, r}:
      Bool.or(execute(l), execute(r))
    case Negate{a}:
      Bool.not(execute(a))

def depth(p: Code) -> Nat:
  match p:
    case Push{x}:
      1n
    case Conjoin{l, r}:
      Nat.add(1n, Nat.max(depth(l), depth(r)))
    case Disjoin{l, r}:
      Nat.add(1n, Nat.max(depth(l), depth(r)))
    case Negate{a}:
      Nat.add(1n, depth(a))

def duplicate(+e: Expr) -> Program:
  Wrapped{Conjoin{compile(e), Negate{compile(e)}}}

def unwrap(p: Program) -> Code:
  match p:
    case Wrapped{x}:
      x

def sample(x: Bool) -> Expr:
  Apply{EitherBit{}, Bit{False{}}, Apply{Invert{}, Bit{x}, Bit{True{}}}}
