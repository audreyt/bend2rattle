import Base
import ./kernel.bend as K

# Keep the public queue API unchanged. Only this test entry is scalar.
def trace_pending(revision: Nat, queued: Bool) -> Bool:
  K.locked([K.Unrelated{}, K.More{revision}], queued)
