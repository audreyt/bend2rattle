import Base
import ./base_unsafe.bend as P
import ./LAWS.bend as L

def L.classify_array_get_unchecked():
  {==}

def L.classify_array_get_safe():
  {==}

def L.classify_array_fork():
  {==}

def L.classify_array_join():
  {==}

def L.classify_unknown_base_unsafe():
  {==}

def L.array_get_unchecked_always_refused(ctx):
  match ctx:
    case P.StructuralNoLaws{}:
      {==}
    case P.NonStructural{}:
      {==}
    case P.VerifiedOrLaws{}:
      {==}
    case P.ReadBack{}:
      {==}

def L.array_get_always_allowed(ctx):
  match ctx:
    case P.StructuralNoLaws{}:
      {==}
    case P.NonStructural{}:
      {==}
    case P.VerifiedOrLaws{}:
      {==}
    case P.ReadBack{}:
      {==}

def L.safe_def_always_allowed(ctx):
  match ctx:
    case P.StructuralNoLaws{}:
      {==}
    case P.NonStructural{}:
      {==}
    case P.VerifiedOrLaws{}:
      {==}
    case P.ReadBack{}:
      {==}

def L.other_base_unsafe_always_refused(ctx):
  match ctx:
    case P.StructuralNoLaws{}:
      {==}
    case P.NonStructural{}:
      {==}
    case P.VerifiedOrLaws{}:
      {==}
    case P.ReadBack{}:
      {==}

def L.fork_refused_with_laws():
  {==}

def L.join_refused_with_laws():
  {==}

def L.fork_refused_non_structural():
  {==}

def L.join_refused_non_structural():
  {==}

def L.fork_allowed_without_laws():
  {==}

def L.join_allowed_without_laws():
  {==}

def L.readback_refuses_get_unchecked(has_cells):
  match has_cells:
    case True{}:
      {==}
    case False{}:
      {==}

def L.readback_never_allows_fork(has_cells):
  match has_cells:
    case True{}:
      {==}
    case False{}:
      {==}

def L.readback_never_allows_join(has_cells):
  match has_cells:
    case True{}:
      {==}
    case False{}:
      {==}

def L.readback_never_allows_other_unsafe(has_cells):
  match has_cells:
    case True{}:
      {==}
    case False{}:
      {==}

def L.readback_without_cells_refuses_fork():
  {==}

def L.readback_without_cells_refuses_join():
  {==}

def L.readback_allows_array_get(has_cells):
  match has_cells:
    case True{}:
      {==}
    case False{}:
      {==}

def L.nat_table_1024_allowed():
  {==}

def L.nat_table_1025_refused():
  {==}

def L.nat_table_4000_refused():
  {==}

def L.nat_table_above_max_refused(n):
  {==}
