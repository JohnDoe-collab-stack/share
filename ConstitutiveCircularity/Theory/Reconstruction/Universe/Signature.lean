import ConstitutiveCircularity.Theory.Reconstruction.ReconstructibleTheory
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Level

/-! # Finite signatures of the canonical Tarski fragment -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- A canonical universe extension records only its exact finite tower height.
The closed tower interpreting that height belongs to the later model. -/
structure K1uSignature (base : ReconstructibleTheory) : Type where
  towerHeight : Nat

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSignature
/- AXIOM_AUDIT_END -/
