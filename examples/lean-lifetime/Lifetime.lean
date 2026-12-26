import Lifetime.FiniteProb
import Lifetime.Schedule
import Lifetime.Counterexample

/-!
# Axiom Verification for the 16-Check Lifetime Companion Formalization

Every main theorem is checked with `#print axioms` so any reliance on
non-standard or compiler-trusted axioms is immediately visible in the output.
-/

#print axioms Lifetime.eventWeight_singleton
#print axioms Lifetime.eventWeight_union_add_inter
#print axioms Lifetime.eventWeight_unionFin_le
#print axioms Lifetime.eventWeight_unionFin_disjoint
#print axioms Lifetime.probLe_union
#print axioms Lifetime.probLe_unionFin
#print axioms Lifetime.probLt_unionFin
#print axioms Lifetime.probLt_ofIntWeights
#print axioms Lifetime.bell1_strict_lifetime
#print axioms Lifetime.bell2_strict_lifetime
#print axioms Lifetime.bell1_two_stage_strict_lifetime
#print axioms Lifetime.bell2_two_stage_strict_lifetime
#print axioms Lifetime.bell1_cap12_sum_not_lt_oneTenth
#print axioms Lifetime.cap12Exact_union_eq_sum
#print axioms Lifetime.not_bell1_strict_lifetime_cap12
#print axioms Lifetime.not_bell1_strict_lifetime_cap12_strict
