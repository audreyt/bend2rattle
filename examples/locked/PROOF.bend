import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def L.lock_keeps_copy(ok, old, incoming):
  {==}

def L.lock_keeps_debt(ok, queued):
  {==}

def L.failed_review_keeps_debt(queued):
  {==}

def L.unrelated_never_acknowledges(allowed, reviewed, queued):
  {==}

def L.authorized_in_place(old, incoming):
  {==}

def L.authorized_clears_prefix(queued):
  {==}

def L.locked_trace_keeps_debt(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{K.Unrelated{}, tail}:
      L.locked_trace_keeps_debt(tail)
    case Con{K.More{_}, tail}:
      L.locked_trace_keeps_debt(tail)
