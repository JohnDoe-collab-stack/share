import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Signature

/-!
# Exact scoped sorts of the constituted `K1q` target

The target signature packages the dependent base/extension pair positively.
Target objects retain only their calculated formation tree; this package is
the indexing authority needed to state that tree without erasing the chosen
closed quotient presentations.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Positive package of a reconstructible base and its closed quotient
extension.  This is an index of the target grammar, not a stored source
object. -/
structure K1qObjectSignature where
  base : ReconstructibleTheory
  extension : K1qSignature base

/-- Exact categories of constituted quotient objects. -/
inductive K1qObjectSort : Type
  | context (scope : Nat)
  | type (scope : Nat)
  | term (scope : Nat)
  | polynomial (scope : Nat)
  deriving DecidableEq

namespace K1qObjectSort

/-- Place one upstream syntactic category at an exact scope. -/
def atScope (scope : Nat) : K1pSort → K1qObjectSort
  | .type => .type scope
  | .term => .term scope
  | .polynomial => .polynomial scope

end K1qObjectSort
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectSort.atScope
/- AXIOM_AUDIT_END -/
