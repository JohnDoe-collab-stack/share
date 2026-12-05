import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ScopedSyntax

/-! # Intrinsically scoped contexts of `K₁∞` -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

inductive ReferenceCoinductiveContext
        (signature : ReferenceCoinductiveSignature) : Nat → Type
  | empty : ReferenceCoinductiveContext signature 0
  | extend {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveContext signature (scope + 1)

namespace ReferenceCoinductiveContext

def append
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (type : ReferenceCoinductiveType signature scope) :
    ReferenceCoinductiveContext signature (scope + 1) :=
  .extend context type

end ReferenceCoinductiveContext
end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveContext.append
/- AXIOM_AUDIT_END -/
