import Base
import ./base_unsafe.bend as P

# Independent laws for checker/policy/base_unsafe.bend.
#
# Refuses the old behavior that admitted Base @unsafe Array.get_unchecked as
# wrapping Array.get, forbids Array.fork/Array.join outside structural shared
# arrays or in read-back certification, keeps safe Array.get accepted across
# all paths, and bounds natural literal match tables at 1024 entries.

law classify_array_get_unchecked:
  {P.classify_base_unsafe(True{}, "Array.get_unchecked") == P.ArrayGetUnchecked{} : P.BaseUnsafeKind}

law classify_array_get_safe:
  {P.classify_base_unsafe(False{}, "Array.get") == P.ArrayGet{} : P.BaseUnsafeKind}

law classify_array_fork:
  {P.classify_base_unsafe(True{}, "Array.fork") == P.ArrayFork{} : P.BaseUnsafeKind}

law classify_array_join:
  {P.classify_base_unsafe(True{}, "Array.join") == P.ArrayJoin{} : P.BaseUnsafeKind}

law classify_unknown_base_unsafe:
  {P.classify_base_unsafe(True{}, "Array.set_unchecked") == P.OtherBaseUnsafe{} : P.BaseUnsafeKind}

law array_get_unchecked_always_refused:
  for ctx: P.CheckContext
  {P.decide_base_unsafe(P.ArrayGetUnchecked{}, ctx) == P.RefuseUnchecked{} : P.UnsafeDecision}

law array_get_always_allowed:
  for ctx: P.CheckContext
  {P.decide_base_unsafe(P.ArrayGet{}, ctx) == P.Allow{} : P.UnsafeDecision}

law safe_def_always_allowed:
  for ctx: P.CheckContext
  {P.decide_base_unsafe(P.SafeDef{}, ctx) == P.Allow{} : P.UnsafeDecision}

law other_base_unsafe_always_refused:
  for ctx: P.CheckContext
  {P.decide_base_unsafe(P.OtherBaseUnsafe{}, ctx) == P.RefuseUnsafe{} : P.UnsafeDecision}

law fork_refused_with_laws:
  {P.decide_base_unsafe(P.ArrayFork{}, P.VerifiedOrLaws{}) == P.RefuseUnsafe{} : P.UnsafeDecision}

law join_refused_with_laws:
  {P.decide_base_unsafe(P.ArrayJoin{}, P.VerifiedOrLaws{}) == P.RefuseUnsafe{} : P.UnsafeDecision}

law fork_refused_non_structural:
  {P.decide_base_unsafe(P.ArrayFork{}, P.NonStructural{}) == P.RefuseUnsafe{} : P.UnsafeDecision}

law join_refused_non_structural:
  {P.decide_base_unsafe(P.ArrayJoin{}, P.NonStructural{}) == P.RefuseUnsafe{} : P.UnsafeDecision}

law fork_allowed_without_laws:
  {P.decide_base_unsafe(P.ArrayFork{}, P.StructuralNoLaws{}) == P.Allow{} : P.UnsafeDecision}

law join_allowed_without_laws:
  {P.decide_base_unsafe(P.ArrayJoin{}, P.StructuralNoLaws{}) == P.Allow{} : P.UnsafeDecision}

law readback_refuses_get_unchecked:
  for has_cells: Bool
  {P.decide_readback_base_unsafe(P.ArrayGetUnchecked{}, has_cells) == P.RefuseUnchecked{} : P.UnsafeDecision}

law readback_never_allows_fork:
  for has_cells: Bool
  {P.decision_allows(P.decide_readback_base_unsafe(P.ArrayFork{}, has_cells)) == False{} : Bool}

law readback_never_allows_join:
  for has_cells: Bool
  {P.decision_allows(P.decide_readback_base_unsafe(P.ArrayJoin{}, has_cells)) == False{} : Bool}

law readback_never_allows_other_unsafe:
  for has_cells: Bool
  {P.decision_allows(P.decide_readback_base_unsafe(P.OtherBaseUnsafe{}, has_cells)) == False{} : Bool}

law readback_without_cells_refuses_fork:
  {P.decide_readback_base_unsafe(P.ArrayFork{}, False{}) == P.RefuseUnsafe{} : P.UnsafeDecision}

law readback_without_cells_refuses_join:
  {P.decide_readback_base_unsafe(P.ArrayJoin{}, False{}) == P.RefuseUnsafe{} : P.UnsafeDecision}

law readback_allows_array_get:
  for has_cells: Bool
  {P.decide_readback_base_unsafe(P.ArrayGet{}, has_cells) == P.Allow{} : P.UnsafeDecision}

law nat_table_1024_allowed:
  {P.nat_table_allowed(1024n) == True{} : Bool}

law nat_table_1025_refused:
  {P.nat_table_allowed(1025n) == False{} : Bool}

law nat_table_4000_refused:
  {P.nat_table_allowed(4000n) == False{} : Bool}

law nat_table_above_max_refused:
  for n: Nat
  {P.nat_table_allowed(Nat.add(1025n, n)) == False{} : Bool}
