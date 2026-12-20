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

def L.emit_and(x, y, z, pad):
  {==}

def L.emit_or(x, y, z, pad):
  {==}

def L.emit_not(x, y, z, pad):
  {==}

def L.emit_ensures(name, proposition, z, pad):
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

# Evaluate the left operand, close over its result and continue on the
# right. The induction hypothesis must hold under *any* continuation.
def cps(e: Expr, -R: Type, k: Bool -> R) -> R:
  match e:
    case Bit{x}:
      k(x)
    case Apply{g, l, r}:
      cps(l, R, x => cps(r, R, y => k(B.compiled(g, x, y))))

law cps_preserves:
  for +e: Expr
  for -R: Type
  for -k: Bool -> R
  {cps(e, R, k) == k(eval(e)) : R}

def cps_preserves(e, R, k):
  match e:
    case Bit{x}:
      {==}
    case Apply{g, l, r}:
      %L.preserves(g, eval(l), eval(r)) : {cps(Apply{g, l, r}, R, k) == k(_) : R}
      %cps_preserves(r, R, y => k(B.compiled(g, eval(l), y))) : {cps(Apply{g, l, r}, R, k) == _ : R}
      cps_preserves(l, R, x => cps(r, R, y => k(B.compiled(g, x, y))))
