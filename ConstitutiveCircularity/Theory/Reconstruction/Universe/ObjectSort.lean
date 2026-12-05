import ConstitutiveCircularity.Theory.Reconstruction.Universe.Sort

/-! # Exact scoped sorts of the constituted canonical-universe target -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

structure K1uObjectSignature where
  base : ReconstructibleTheory
  extension : K1uSignature base

inductive K1uObjectSort : Type
  | context (scope : Nat)
  | type (scope : Nat)
  | term (scope : Nat)
  | polynomial (scope : Nat)
  | code (scope : Nat) (level : TowerLevel)
  deriving DecidableEq

namespace K1uObjectSort

def atScope (scope : Nat) : K1uSort → K1uObjectSort
  | .type => .type scope
  | .term => .term scope
  | .polynomial => .polynomial scope
  | .code level => .code scope level

end K1uObjectSort
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectSort.atScope
/- AXIOM_AUDIT_END -/
