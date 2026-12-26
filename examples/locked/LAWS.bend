import Base
import ./kernel.bend as K

law lock_keeps_copy:
  for ok: Bool
  for old: Nat
  for incoming: Nat
  {K.visible(K.plan(True{}, False{}, ok), old, incoming) == old : Nat}

law lock_keeps_debt:
  for ok: Bool
  for queued: Bool
  {K.pending(K.plan(True{}, False{}, ok), queued) == True{} : Bool}

law failed_review_keeps_debt:
  for queued: Bool
  {K.pending(K.plan(True{}, True{}, False{}), queued) == True{} : Bool}

law unrelated_never_acknowledges:
  for allowed: Bool
  for reviewed: Bool
  for queued: Bool
  {K.pending(K.plan(False{}, allowed, reviewed), queued) == queued : Bool}

law authorized_in_place:
  for old: Nat
  for incoming: Nat
  {K.visible(K.plan(True{}, True{}, True{}), old, incoming) == incoming : Nat}

law authorized_clears_prefix:
  for queued: Bool
  {K.pending(K.plan(True{}, True{}, True{}), queued) == False{} : Bool}

law locked_trace_keeps_debt:
  for xs: List<&2, K.EditStep>
  {K.locked(xs, True{}) == True{} : Bool}
