import Base
import ./backend.bend as B
import ./LAWS.bend as L

def L.preserves(g, x, y):
  match g x:
    case B.Both{} False{}:
      {==}
    case B.Both{} True{}:
      {==}
    case B.EitherBit{} False{}:
      {==}
    case B.EitherBit{} True{}:
      {==}
    case B.Invert{} False{}:
      {==}
    case B.Invert{} True{}:
      {==}

def L.and_text(x, y):
  {==}

def L.or_text(x, y):
  {==}

def L.not_text(x, y):
  {==}

type Expr is Data:
  Bit{ value: Bool }
  Apply{ op: B.Gate, left: Expr, right: Expr }

type Code is Data:
  Push{ bit: Bool }
  Run{ inst: B.Inst, lhs: Code, rhs: Code }

def eval(e: Expr) -> Bool:
  match e:
    case Bit{x}:
      x
    case Apply{g, l, r}:
      B.source(g, eval(l), eval(r))

def compile(e: Expr) -> Code:
  match e:
    case Bit{x}:
      Push{x}
    case Apply{g, l, r}:
      Run{B.lower(g), compile(l), compile(r)}

def execute(p: Code) -> Bool:
  match p:
    case Push{x}:
      x
    case Run{i, l, r}:
      B.target(i, execute(l), execute(r))

law tree_preservation:
  for +e: Expr
  {execute(compile(e)) == eval(e) : Bool}

def tree_preservation(e):
  match e:
    case Bit{x}:
      {==}
    case Apply{g, l, r}:
      %tree_preservation(l) : {execute(compile(Apply{g, l, r})) == B.source(g, _, eval(r)) : Bool}
      %tree_preservation(r) : {execute(compile(Apply{g, l, r})) == B.source(g, execute(compile(l)), _) : Bool}
      L.preserves(g, execute(compile(l)), execute(compile(r)))
