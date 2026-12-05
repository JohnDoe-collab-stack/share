import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Signature

/-!
# Exact scoped sorts of the constituted coinductive `K1Infinity` target

The generic positive grammar of P7 is instantiated here with the scope in the
sort itself.  Contexts are formations in their own right.  A later projection
may read these indices, but it does not create them.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Exact source package retained only by the grammar, never by one target
object. -/
structure K1InfinityObjectSignature where
  base : ReconstructibleTheory
  extension : K1InfinitySignature base

/-- Exact categories of constituted objects.  The scope is part of the sort,
not a numerical annotation stored in an object after its formation. -/
inductive K1InfinityObjectSort : Type
  | context (scope : Nat)
  | type (scope : Nat)
  | term (scope : Nat)
  | polynomial (scope : Nat)
  deriving DecidableEq

namespace K1InfinityObjectSort

/-- Place one upstream syntactic category at an exact scope. -/
def atScope (scope : Nat) : K1pSort → K1InfinityObjectSort
  | .type => .type scope
  | .term => .term scope
  | .polynomial => .polynomial scope

end K1InfinityObjectSort
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectSort.atScope
/- AXIOM_AUDIT_END -/
