import Base
import ./boundary.bend as P

# What the import boundary refuses, and what has to get through.
# A rule that refuses everything breaks the second half of each part.

# A zone that nobody named is refused on either side, for tests as well.

law unknown_target_refused:
  for from: P.Zone
  {P.allowed(from, P.Unknown{}) == False{} : Bool}

law unknown_importer_refused:
  for to: P.Zone
  {P.allowed(P.Unknown{}, to) == False{} : Bool}

# The checker does not lean on what it checks, nor on tools.

law checker_never_src:
  {P.allowed(P.Checker{}, P.Src{}) == False{} : Bool}

law checker_never_scripts:
  {P.allowed(P.Checker{}, P.Scripts{}) == False{} : Bool}

law checker_never_counter:
  {P.allowed(P.Checker{}, P.Counter{}) == False{} : Bool}

law checker_never_examples:
  {P.allowed(P.Checker{}, P.Examples{}) == False{} : Bool}

law checker_never_boot:
  {P.allowed(P.Checker{}, P.Boot{}) == False{} : Bool}

law gate_never_src:
  {P.allowed(P.Gate{}, P.Src{}) == False{} : Bool}

law gate_never_scripts:
  {P.allowed(P.Gate{}, P.Scripts{}) == False{} : Bool}

law gate_never_counter:
  {P.allowed(P.Gate{}, P.Counter{}) == False{} : Bool}

law gate_never_examples:
  {P.allowed(P.Gate{}, P.Examples{}) == False{} : Bool}

law gate_never_boot:
  {P.allowed(P.Gate{}, P.Boot{}) == False{} : Bool}

law core_never_src:
  {P.allowed(P.Core{}, P.Src{}) == False{} : Bool}

law core_never_scripts:
  {P.allowed(P.Core{}, P.Scripts{}) == False{} : Bool}

law core_never_counter:
  {P.allowed(P.Core{}, P.Counter{}) == False{} : Bool}

law core_never_examples:
  {P.allowed(P.Core{}, P.Examples{}) == False{} : Bool}

law core_never_boot:
  {P.allowed(P.Core{}, P.Boot{}) == False{} : Bool}

# Published source reaches no tool and no example.

law src_never_scripts:
  {P.allowed(P.Src{}, P.Scripts{}) == False{} : Bool}

law src_never_counter:
  {P.allowed(P.Src{}, P.Counter{}) == False{} : Bool}

law src_never_examples:
  {P.allowed(P.Src{}, P.Examples{}) == False{} : Bool}

law src_never_boot:
  {P.allowed(P.Src{}, P.Boot{}) == False{} : Bool}

# The package leaves tests out, and a computed name could be anything.

law src_never_test:
  {P.allowed(P.Src{}, P.Test{}) == False{} : Bool}

law src_never_open:
  {P.allowed(P.Src{}, P.Open{}) == False{} : Bool}

law checker_never_test:
  {P.allowed(P.Checker{}, P.Test{}) == False{} : Bool}

law checker_never_open:
  {P.allowed(P.Checker{}, P.Open{}) == False{} : Bool}

law gate_never_test:
  {P.allowed(P.Gate{}, P.Test{}) == False{} : Bool}

law gate_never_open:
  {P.allowed(P.Gate{}, P.Open{}) == False{} : Bool}

law core_never_test:
  {P.allowed(P.Core{}, P.Test{}) == False{} : Bool}

law core_never_open:
  {P.allowed(P.Core{}, P.Open{}) == False{} : Bool}

# The core opens to its two gates, itself, the line counter and tests.

law core_closed_to_src:
  {P.allowed(P.Src{}, P.Core{}) == False{} : Bool}

law core_closed_to_checker:
  {P.allowed(P.Checker{}, P.Core{}) == False{} : Bool}

law core_closed_to_scripts:
  {P.allowed(P.Scripts{}, P.Core{}) == False{} : Bool}

law core_closed_to_examples:
  {P.allowed(P.Examples{}, P.Core{}) == False{} : Bool}

law core_closed_to_boot:
  {P.allowed(P.Boot{}, P.Core{}) == False{} : Bool}

law core_open_to_gate:
  {P.allowed(P.Gate{}, P.Core{}) == True{} : Bool}

law core_open_to_core:
  {P.allowed(P.Core{}, P.Core{}) == True{} : Bool}

law core_open_to_counter:
  {P.allowed(P.Counter{}, P.Core{}) == True{} : Bool}

law core_open_to_test:
  {P.allowed(P.Test{}, P.Core{}) == True{} : Bool}

# What has to get through.

law src_reaches_src:
  {P.allowed(P.Src{}, P.Src{}) == True{} : Bool}

law src_reaches_checker:
  {P.allowed(P.Src{}, P.Checker{}) == True{} : Bool}

law src_reaches_gate:
  {P.allowed(P.Src{}, P.Gate{}) == True{} : Bool}

law src_reaches_shipped:
  {P.allowed(P.Src{}, P.Shipped{}) == True{} : Bool}

law src_reaches_runtime:
  {P.allowed(P.Src{}, P.Runtime{}) == True{} : Bool}

law checker_reaches_checker:
  {P.allowed(P.Checker{}, P.Checker{}) == True{} : Bool}

law checker_reaches_gate:
  {P.allowed(P.Checker{}, P.Gate{}) == True{} : Bool}

law checker_reaches_shipped:
  {P.allowed(P.Checker{}, P.Shipped{}) == True{} : Bool}

law checker_reaches_runtime:
  {P.allowed(P.Checker{}, P.Runtime{}) == True{} : Bool}

law gate_reaches_checker:
  {P.allowed(P.Gate{}, P.Checker{}) == True{} : Bool}

law gate_reaches_runtime:
  {P.allowed(P.Gate{}, P.Runtime{}) == True{} : Bool}

law core_reaches_checker:
  {P.allowed(P.Core{}, P.Checker{}) == True{} : Bool}

law core_reaches_runtime:
  {P.allowed(P.Core{}, P.Runtime{}) == True{} : Bool}

law scripts_reaches_src:
  {P.allowed(P.Scripts{}, P.Src{}) == True{} : Bool}

law scripts_reaches_checker:
  {P.allowed(P.Scripts{}, P.Checker{}) == True{} : Bool}

law scripts_reaches_gate:
  {P.allowed(P.Scripts{}, P.Gate{}) == True{} : Bool}

law scripts_reaches_scripts:
  {P.allowed(P.Scripts{}, P.Scripts{}) == True{} : Bool}

law scripts_reaches_examples:
  {P.allowed(P.Scripts{}, P.Examples{}) == True{} : Bool}

law scripts_reaches_docs:
  {P.allowed(P.Scripts{}, P.Docs{}) == True{} : Bool}

law scripts_reaches_open:
  {P.allowed(P.Scripts{}, P.Open{}) == True{} : Bool}

law counter_reaches_checker:
  {P.allowed(P.Counter{}, P.Checker{}) == True{} : Bool}

law counter_reaches_docs:
  {P.allowed(P.Counter{}, P.Docs{}) == True{} : Bool}

law counter_reaches_open:
  {P.allowed(P.Counter{}, P.Open{}) == True{} : Bool}

law examples_reaches_checker:
  {P.allowed(P.Examples{}, P.Checker{}) == True{} : Bool}

law examples_reaches_examples:
  {P.allowed(P.Examples{}, P.Examples{}) == True{} : Bool}

law boot_reaches_runtime:
  {P.allowed(P.Boot{}, P.Runtime{}) == True{} : Bool}

law test_reaches_src:
  {P.allowed(P.Test{}, P.Src{}) == True{} : Bool}

law test_reaches_checker:
  {P.allowed(P.Test{}, P.Checker{}) == True{} : Bool}

law test_reaches_scripts:
  {P.allowed(P.Test{}, P.Scripts{}) == True{} : Bool}

law test_reaches_examples:
  {P.allowed(P.Test{}, P.Examples{}) == True{} : Bool}

law test_reaches_test:
  {P.allowed(P.Test{}, P.Test{}) == True{} : Bool}

law test_reaches_open:
  {P.allowed(P.Test{}, P.Open{}) == True{} : Bool}

# A path belongs to its directory, whatever follows.

law core_directory:
  for rest: String
  {P.area(String.append("checker/core/", rest)) == P.Core{} : P.Zone}

law src_directory:
  for rest: String
  {P.area(String.append("src/", rest)) == P.Src{} : P.Zone}

law scripts_directory:
  for rest: String
  {P.area(String.append("scripts/", rest)) == P.Scripts{} : P.Zone}

law examples_directory:
  for rest: String
  {P.area(String.append("examples/", rest)) == P.Examples{} : P.Zone}

law boot_directory:
  for rest: String
  {P.area(String.append("boot/", rest)) == P.Boot{} : P.Zone}

# Names that the directory alone would get wrong.

law roundtrip_is_a_gate:
  {P.zone("checker/roundtrip.ts") == P.Gate{} : P.Zone}

law law_limits_is_a_gate:
  {P.zone("checker/law_limits.ts") == P.Gate{} : P.Zone}

law neighbour_is_no_gate:
  {P.zone("checker/a.ts") == P.Checker{} : P.Zone}

law trusted_lines_is_the_counter:
  {P.zone("scripts/trusted-lines.ts") == P.Counter{} : P.Zone}

law generated_rule_names_the_core:
  {P.zone("scripts/boundary/boundary.mjs") == P.Counter{} : P.Zone}

law core_itself_is_core:
  {P.zone("checker/core") == P.Core{} : P.Zone}

law core_test_is_a_test:
  {P.zone("checker/core/a.test.ts") == P.Test{} : P.Zone}

law name_with_test_is_no_test:
  {P.zone("src/test.ts") == P.Src{} : P.Zone}

law lookalike_directory_is_unknown:
  {P.zone("srcs/a.ts") == P.Unknown{} : P.Zone}

law package_is_unknown:
  {P.zone("left-pad") == P.Unknown{} : P.Zone}

law outside_is_unknown:
  {P.zone("../src/a.ts") == P.Unknown{} : P.Zone}

law node_is_runtime:
  {P.zone("node:fs") == P.Runtime{} : P.Zone}

law pinned_compiler_is_runtime:
  {P.zone("bend:compiler") == P.Runtime{} : P.Zone}

law computed_is_open:
  {P.zone("*") == P.Open{} : P.Zone}

law root_is_open:
  {P.zone(".") == P.Open{} : P.Zone}

law mathlib_scratch_is_open:
  {P.zone(".mathlib-") == P.Open{} : P.Zone}

law lock_is_shipped:
  {P.zone("antt.lock.json") == P.Shipped{} : P.Zone}

law readme_is_docs:
  {P.zone("README.md") == P.Docs{} : P.Zone}

# The edge of commit 9fd0ebf that made these laws, and its repair.

law old_policy_edge_refused:
  {P.edge("checker/roundtrip.ts", "src/policy/base_unsafe_policy.ts") == False{} : Bool}

law moved_policy_edge_allowed:
  {P.edge("checker/roundtrip.ts", "checker/policy/base_unsafe_policy.ts") == True{} : Bool}

# The real ways into the core, and the same step taken by a neighbour.

law roundtrip_enters_the_core:
  {P.edge("checker/roundtrip.ts", "checker/core/a.ts") == True{} : Bool}

law law_limits_enters_the_core:
  {P.edge("checker/law_limits.ts", "checker/core/a.ts") == True{} : Bool}

law trusted_lines_reads_the_core:
  {P.edge("scripts/trusted-lines.ts", "checker/core/a.ts") == True{} : Bool}

law neighbour_stays_out_of_the_core:
  {P.edge("checker/a.ts", "checker/core/a.ts") == False{} : Bool}

law script_stays_out_of_the_core:
  {P.edge("scripts/a.ts", "checker/core/a.ts") == False{} : Bool}

law source_stays_out_of_the_core:
  {P.edge("src/a.ts", "checker/core/a.ts") == False{} : Bool}

law test_enters_the_core:
  {P.edge("checker/core/a.test.ts", "checker/core/a.ts") == True{} : Bool}
