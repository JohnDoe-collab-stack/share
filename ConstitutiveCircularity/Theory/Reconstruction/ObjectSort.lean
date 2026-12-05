import ConstitutiveCircularity.Theory.Reconstruction.Sort

/-!
# Exact scoped sorts of the constituted `K1p` target

The generic positive grammar of P7 is instantiated here with the scope in the
sort itself.  Contexts are formations in their own right.  A later projection
may read these indices, but it does not create them.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Exact categories of constituted objects.  The scope is part of the sort,
not a numerical annotation stored in an object after its formation. -/
inductive K1pObjectSort : Type
  | context (scope : Nat)
  | type (scope : Nat)
  | term (scope : Nat)
  | polynomial (scope : Nat)
  deriving DecidableEq

namespace K1pObjectSort

/-- Place one upstream syntactic category at an exact scope. -/
def atScope (scope : Nat) : K1pSort → K1pObjectSort
  | .type => .type scope
  | .term => .term scope
  | .polynomial => .polynomial scope

end K1pObjectSort
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectSort.atScope
/- AXIOM_AUDIT_END -/
