import Base
import ./kernel.bend as K
import ./LAWS.bend as L

# The successor case removes one earlier claim and one earlier input.

def L.no_loss_or_duplicate(i, rest):
  match i:
    case 0n:
      {==}
    case 1n+p:
      L.no_loss_or_duplicate(p, rest)

def L.nothing_after_end(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      L.nothing_after_end(p)

def L.distinct_completions_commute(a, b, old):
  {==}

def L.own_result(a, old):
  {==}

def L.mismatch_blocks(prior):
  {==}

def L.mismatch_persists(next):
  match next:
    case True{}:
      {==}
    case False{}:
      {==}

def L.never_reuse_mismatch(release):
  match release:
    case True{}:
      {==}
    case False{}:
      {==}

def L.never_reuse_release(same):
  {==}
