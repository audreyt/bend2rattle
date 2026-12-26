-- Deliberate Lean file used to verify `--proof` rejects user Lean proof injection.
import Std

namespace B2R
theorem injected_proof_must_be_rejected : True := trivial
end B2R
