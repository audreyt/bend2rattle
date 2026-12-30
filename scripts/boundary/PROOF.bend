import Base
import ./boundary.bend as P
import ./LAWS.bend as L

def L.unknown_target_refused(from):
  match from:
    case P.Src{}:
      {==}
    case P.Checker{}:
      {==}
    case P.Gate{}:
      {==}
    case P.Core{}:
      {==}
    case P.Scripts{}:
      {==}
    case P.Counter{}:
      {==}
    case P.Examples{}:
      {==}
    case P.Boot{}:
      {==}
    case P.Test{}:
      {==}
    case P.Shipped{}:
      {==}
    case P.Docs{}:
      {==}
    case P.Runtime{}:
      {==}
    case P.Open{}:
      {==}
    case P.Unknown{}:
      {==}

def L.unknown_importer_refused(to):
  match to:
    case P.Src{}:
      {==}
    case P.Checker{}:
      {==}
    case P.Gate{}:
      {==}
    case P.Core{}:
      {==}
    case P.Scripts{}:
      {==}
    case P.Counter{}:
      {==}
    case P.Examples{}:
      {==}
    case P.Boot{}:
      {==}
    case P.Test{}:
      {==}
    case P.Shipped{}:
      {==}
    case P.Docs{}:
      {==}
    case P.Runtime{}:
      {==}
    case P.Open{}:
      {==}
    case P.Unknown{}:
      {==}

def L.checker_never_src():
  {==}

def L.checker_never_scripts():
  {==}

def L.checker_never_counter():
  {==}

def L.checker_never_examples():
  {==}

def L.checker_never_boot():
  {==}

def L.gate_never_src():
  {==}

def L.gate_never_scripts():
  {==}

def L.gate_never_counter():
  {==}

def L.gate_never_examples():
  {==}

def L.gate_never_boot():
  {==}

def L.core_never_src():
  {==}

def L.core_never_scripts():
  {==}

def L.core_never_counter():
  {==}

def L.core_never_examples():
  {==}

def L.core_never_boot():
  {==}

def L.src_never_scripts():
  {==}

def L.src_never_counter():
  {==}

def L.src_never_examples():
  {==}

def L.src_never_boot():
  {==}

def L.src_never_test():
  {==}

def L.src_never_open():
  {==}

def L.checker_never_test():
  {==}

def L.checker_never_open():
  {==}

def L.gate_never_test():
  {==}

def L.gate_never_open():
  {==}

def L.core_never_test():
  {==}

def L.core_never_open():
  {==}

def L.core_closed_to_src():
  {==}

def L.core_closed_to_checker():
  {==}

def L.core_closed_to_scripts():
  {==}

def L.core_closed_to_examples():
  {==}

def L.core_closed_to_boot():
  {==}

def L.core_open_to_gate():
  {==}

def L.core_open_to_core():
  {==}

def L.core_open_to_counter():
  {==}

def L.core_open_to_test():
  {==}

def L.src_reaches_src():
  {==}

def L.src_reaches_checker():
  {==}

def L.src_reaches_gate():
  {==}

def L.src_reaches_shipped():
  {==}

def L.src_reaches_runtime():
  {==}

def L.checker_reaches_checker():
  {==}

def L.checker_reaches_gate():
  {==}

def L.checker_reaches_shipped():
  {==}

def L.checker_reaches_runtime():
  {==}

def L.gate_reaches_checker():
  {==}

def L.gate_reaches_runtime():
  {==}

def L.core_reaches_checker():
  {==}

def L.core_reaches_runtime():
  {==}

def L.scripts_reaches_src():
  {==}

def L.scripts_reaches_checker():
  {==}

def L.scripts_reaches_gate():
  {==}

def L.scripts_reaches_scripts():
  {==}

def L.scripts_reaches_examples():
  {==}

def L.scripts_reaches_docs():
  {==}

def L.scripts_reaches_open():
  {==}

def L.counter_reaches_checker():
  {==}

def L.counter_reaches_docs():
  {==}

def L.counter_reaches_open():
  {==}

def L.examples_reaches_checker():
  {==}

def L.examples_reaches_examples():
  {==}

def L.boot_reaches_runtime():
  {==}

def L.test_reaches_src():
  {==}

def L.test_reaches_checker():
  {==}

def L.test_reaches_scripts():
  {==}

def L.test_reaches_examples():
  {==}

def L.test_reaches_test():
  {==}

def L.test_reaches_open():
  {==}

def L.core_directory(rest):
  {==}

def L.src_directory(rest):
  {==}

def L.scripts_directory(rest):
  {==}

def L.examples_directory(rest):
  {==}

def L.boot_directory(rest):
  {==}

def L.roundtrip_is_a_gate():
  {==}

def L.law_limits_is_a_gate():
  {==}

def L.neighbour_is_no_gate():
  {==}

def L.trusted_lines_is_the_counter():
  {==}

def L.generated_rule_names_the_core():
  {==}

def L.core_itself_is_core():
  {==}

def L.core_test_is_a_test():
  {==}

def L.name_with_test_is_no_test():
  {==}

def L.lookalike_directory_is_unknown():
  {==}

def L.package_is_unknown():
  {==}

def L.outside_is_unknown():
  {==}

def L.node_is_runtime():
  {==}

def L.pinned_compiler_is_runtime():
  {==}

def L.computed_is_open():
  {==}

def L.root_is_open():
  {==}

def L.mathlib_scratch_is_open():
  {==}

def L.lock_is_shipped():
  {==}

def L.readme_is_docs():
  {==}

def L.old_policy_edge_refused():
  {==}

def L.moved_policy_edge_allowed():
  {==}

def L.roundtrip_enters_the_core():
  {==}

def L.law_limits_enters_the_core():
  {==}

def L.trusted_lines_reads_the_core():
  {==}

def L.neighbour_stays_out_of_the_core():
  {==}

def L.script_stays_out_of_the_core():
  {==}

def L.source_stays_out_of_the_core():
  {==}

def L.test_enters_the_core():
  {==}
