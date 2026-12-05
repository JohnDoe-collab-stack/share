import ConstitutiveCircularity.Theory.Reconstruction.Universe.Signature

/-! # Sorts of the canonical Tarski fragment -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The three inherited categories and one level-indexed canonical-code
category. -/
inductive K1uSort : Type
  | type
  | term
  | polynomial
  | code (level : TowerLevel)
  deriving DecidableEq

/-- One universe-former input together with its binding depth. -/
structure K1uBoundInput where
  sort : K1uSort
  binders : Nat
  deriving DecidableEq

/-- Ordered binding profile of a universe former. -/
structure K1uBindingProfile where
  inputs : List K1uBoundInput
  output : K1uSort
  deriving DecidableEq

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uBoundInput
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uBindingProfile
/- AXIOM_AUDIT_END -/
