import Base
import ./kernel.bend as K

# Each ticket count applies to one input in a successful finite run.

law no_loss_or_duplicate:
  for +i: Nat
  for +rest: Nat
  {K.ticket(i, Nat.add(i, 1n+rest)) == 1n : Nat}

law nothing_after_end:
  for +n: Nat
  {K.ticket(n, n) == 0n : Nat}

law distinct_completions_commute:
  for +a: Nat
  for +b: Nat
  for +old: Nat
  {K.finish(True{}, a, K.finish(False{}, b, old)) == K.finish(False{}, b, K.finish(True{}, a, old)) : Nat}

law own_result:
  for +a: Nat
  for old: Nat
  {K.finish(True{}, a, old) == a : Nat}

law mismatch_blocks:
  for prior: Bool
  {K.accept(False{}, prior) == False{} : Bool}

law mismatch_persists:
  for next: Bool
  {K.accept(next, False{}) == False{} : Bool}

law never_reuse_mismatch:
  for release: Bool
  {K.reuse(release, False{}) == False{} : Bool}

law never_reuse_release:
  for same: Bool
  {K.reuse(True{}, same) == False{} : Bool}
