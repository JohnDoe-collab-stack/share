import ConstitutiveCircularity.Reference.ReconstructiveDependent.ScopedSyntax

/-! # Independent intrinsically scoped contexts -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

/-- A context of scope `n + 1` is produced only from a context of scope `n`
and a type already formed in that preceding scope. -/
inductive ReferenceContext (signature : ReferenceSignature) : Nat → Type
  | empty : ReferenceContext signature 0
  | extend {scope} :
      ReferenceContext signature scope →
      ReferenceType signature scope →
      ReferenceContext signature (scope + 1)

namespace ReferenceContext

/-- The extension operation retains the exact context and type it receives. -/
def append
    {signature : ReferenceSignature} {scope : Nat}
    (context : ReferenceContext signature scope)
    (type : ReferenceType signature scope) :
    ReferenceContext signature (scope + 1) :=
  .extend context type

end ReferenceContext

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceContext.append
/- AXIOM_AUDIT_END -/
