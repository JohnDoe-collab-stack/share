import ConstitutiveCircularity.Theory.Reconstruction.Universe.RawFormation

/-! # Intrinsically scoped contexts of the canonical Tarski fragment -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

inductive K1uContext
    {base : ReconstructibleTheory} (signature : K1uSignature base) : Nat → Type
  | empty : K1uContext signature 0
  | extend {scope} : K1uContext signature scope → K1uRawType signature scope →
      K1uContext signature (scope + 1)

namespace K1uContext

def append
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
    (context : K1uContext signature scope) (type : K1uRawType signature scope) :
    K1uContext signature (scope + 1) := .extend context type

end K1uContext
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uContext.append
/- AXIOM_AUDIT_END -/
