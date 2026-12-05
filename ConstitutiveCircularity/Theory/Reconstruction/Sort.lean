/-!
# Sorts and binding profiles of the reconstructible fragment

The syntactic categories and the number of binders introduced for every
premise are positive data.  A later checker may consume a profile, but it
cannot create an additional category or silently change a binding depth.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The three formation categories required by the first reconstructible
strictly-positive fragment. -/
inductive K1pSort : Type
  | type
  | term
  | polynomial
  deriving DecidableEq

/-- One premise category together with the number of variables bound while
forming that premise. -/
structure BoundInput where
  sort : K1pSort
  binders : Nat
  deriving DecidableEq

/-- The complete ordered binding profile of one positively declared former. -/
structure BindingProfile where
  inputs : List BoundInput
  output : K1pSort
  deriving DecidableEq

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSort
#print axioms ConstitutiveSearch.TheoryReconstruction.BoundInput
#print axioms ConstitutiveSearch.TheoryReconstruction.BindingProfile
/- AXIOM_AUDIT_END -/
