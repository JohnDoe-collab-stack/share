import ConstitutiveCircularity.Theory.Reconstruction.RawFormation

/-!
# Intrinsically scoped contexts of `K1p`

Contexts are formed only by the empty context and extension by a type living
in the exact preceding scope.  Their scope is structural output, never a
stored numerical authority.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- A context of scope `n + 1` is produced only from a context of scope `n`
and a type already formed in that preceding scope. -/
inductive K1pContext (signature : K1pBindingSignature) : Nat → Type
  | empty : K1pContext signature 0
  | extend {scope} :
      K1pContext signature scope →
      K1pRawType signature scope →
      K1pContext signature (scope + 1)

namespace K1pContext

/-- The extension operation retains the exact context and type it receives. -/
def append
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (type : K1pRawType signature scope) :
    K1pContext signature (scope + 1) :=
  .extend context type

end K1pContext
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContext.append
/- AXIOM_AUDIT_END -/
