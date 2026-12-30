import Base

# Both hosts validate capacity in 1..256 and grain >= 1 before calling.
# A nonempty batch gets at least one lane. Parallel chunks must each
# have at least grain rows, even when the last chunk is a row larger.
def lanes(+rows: Nat, capacity: Nat, grain: Nat) -> Nat:
  match rows:
    case 0n:
      0n
    case 1n+p:
      Nat.min(capacity, Nat.max(1n, Nat.div(1n+p, grain)))

# Consecutive half-open slices [cut(i), cut(i+1)). Caller bounds:
# 0 <= i <= count <= 256, count > 0, rows < 2^40, so rows*i fits Nat.
def cut(rows: Nat, count: Nat, i: Nat) -> Nat:
  Nat.div(Nat.mul(rows, i), count)

# Missing quota = 256/1. A fractional share still needs a local lane.
def auto_workers(available: Nat, limit: Nat, quota: Nat, period: Nat) -> Nat:
  share = Nat.div(quota, period)
  visible = Nat.min(available, limit)
  Nat.max(1n, Nat.min(8n, Nat.min(visible, share)))

def default_grain(automatic: Bool) -> Nat:
  match automatic:
    case True{}:
      1024n
    case False{}:
      1n
