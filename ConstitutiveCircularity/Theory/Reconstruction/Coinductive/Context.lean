import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.RawFormation

/-! # Intrinsically scoped contexts of `K₁∞` -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

inductive K1InfinityContext
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) : Nat → Type
  | empty : K1InfinityContext signature 0
  | extend {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope →
      K1InfinityContext signature (scope + 1)

namespace K1InfinityContext

def append
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    (type : K1InfinityRawType signature scope) :
    K1InfinityContext signature (scope + 1) :=
  .extend context type

end K1InfinityContext
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContext.append
/- AXIOM_AUDIT_END -/
