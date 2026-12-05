import ConstitutiveCircularity.Theory.Reconstruction.Quotient.RawFormation

/-!
# Intrinsically scoped contexts of `K1q`

Context extension retains an extended raw type in the exact preceding scope.
Its length is a structural output, never an independently supplied index.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Intrinsically scoped contexts for the quotient extension. -/
inductive K1qContext
    {base : ReconstructibleTheory}
    (signature : K1qSignature base) : Nat → Type
  | empty : K1qContext signature 0
  | extend {scope} :
      K1qContext signature scope →
      K1qRawType signature scope →
      K1qContext signature (scope + 1)

namespace K1qContext

/-- Extend a context by the received type in its exact current scope. -/
def append
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (context : K1qContext signature scope)
    (type : K1qRawType signature scope) :
    K1qContext signature (scope + 1) :=
  .extend context type

end K1qContext
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qContext.append
/- AXIOM_AUDIT_END -/
