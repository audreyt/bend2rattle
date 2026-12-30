import Base

# Policy decisions for Base @unsafe definitions (D01) and natural literal match
# table depth (D05) in bend2rattle.
#
# Every function here is total, first-order, and structurally recursive so
# Bend checks all universal laws in LAWS.bend / PROOF.bend with zero holes and
# zero @unsafe, and bend2rattle verifies this module itself with
# `b2r verify --proof antt --require-core`.

type BaseUnsafeKind is Data:
  SafeDef{}
  ArrayGet{}
  ArrayGetUnchecked{}
  ArrayFork{}
  ArrayJoin{}
  OtherBaseUnsafe{}

type CheckContext is Data:
  StructuralNoLaws{}
  NonStructural{}
  VerifiedOrLaws{}
  ReadBack{}

type UnsafeDecision is Data:
  Allow{}
  OutsideCells{}
  RefuseUnchecked{}
  RefuseUnsafe{}

def classify_base_unsafe(is_unsafe: Bool, +name: String) -> BaseUnsafeKind:
  match is_unsafe:
    case False{}:
      Bool.pick(BaseUnsafeKind, String.eq(name, "Array.get"), ArrayGet{}, SafeDef{})
    case True{}:
      Bool.pick(
        BaseUnsafeKind,
        String.eq(name, "Array.get_unchecked"),
        ArrayGetUnchecked{},
        Bool.pick(
          BaseUnsafeKind,
          String.eq(name, "Array.fork"),
          ArrayFork{},
          Bool.pick(
            BaseUnsafeKind,
            String.eq(name, "Array.join"),
            ArrayJoin{},
            OtherBaseUnsafe{},
          ),
        ),
      )

def decide_base_unsafe(kind: BaseUnsafeKind, ctx: CheckContext) -> UnsafeDecision:
  match kind ctx:
    case SafeDef{} _:
      Allow{}
    case ArrayGet{} _:
      Allow{}
    case ArrayGetUnchecked{} _:
      RefuseUnchecked{}
    case ArrayFork{} StructuralNoLaws{}:
      Allow{}
    case ArrayFork{} NonStructural{}:
      RefuseUnsafe{}
    case ArrayFork{} VerifiedOrLaws{}:
      RefuseUnsafe{}
    case ArrayFork{} ReadBack{}:
      OutsideCells{}
    case ArrayJoin{} StructuralNoLaws{}:
      Allow{}
    case ArrayJoin{} NonStructural{}:
      RefuseUnsafe{}
    case ArrayJoin{} VerifiedOrLaws{}:
      RefuseUnsafe{}
    case ArrayJoin{} ReadBack{}:
      OutsideCells{}
    case OtherBaseUnsafe{} _:
      RefuseUnsafe{}

def decide_readback_base_unsafe(kind: BaseUnsafeKind, has_cells: Bool) -> UnsafeDecision:
  match kind has_cells:
    case SafeDef{} _:
      Allow{}
    case ArrayGet{} _:
      Allow{}
    case ArrayGetUnchecked{} _:
      RefuseUnchecked{}
    case ArrayFork{} True{}:
      OutsideCells{}
    case ArrayFork{} False{}:
      RefuseUnsafe{}
    case ArrayJoin{} True{}:
      OutsideCells{}
    case ArrayJoin{} False{}:
      RefuseUnsafe{}
    case OtherBaseUnsafe{} _:
      RefuseUnsafe{}

def decision_allows(d: UnsafeDecision) -> Bool:
  match d:
    case Allow{}:
      True{}
    case OutsideCells{}:
      False{}
    case RefuseUnchecked{}:
      False{}
    case RefuseUnsafe{}:
      False{}

def NAT_TABLE_MAX() -> Nat:
  1024n

def nat_table_allowed(table_size: Nat) -> Bool:
  Nat.is_le(table_size, NAT_TABLE_MAX())
