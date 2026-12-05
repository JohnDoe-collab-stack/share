import ConstitutiveCircularity.Theory.Reconstruction.StructuralLaws

/-!
# Reified judgments of `K1p`

All judgment forms are positively enumerated.  Contexts, types, terms and
polynomial codes remain the exact intrinsically scoped objects produced
upstream; the judgment layer neither repairs nor reindexes them.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Judgments of the first reconstructible strictly-positive fragment. -/
inductive K1pJudgment (signature : K1pBindingSignature) : Type
  | wellFormedContext {scope} :
      K1pContext signature scope → K1pJudgment signature
  | wellFormedType {scope} :
      K1pContext signature scope →
      K1pRawType signature scope → K1pJudgment signature
  | wellFormedPolynomial {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope → K1pJudgment signature
  | hasType {scope} :
      K1pContext signature scope →
      K1pRawTerm signature scope →
      K1pRawType signature scope → K1pJudgment signature
  | equalType {scope} :
      K1pContext signature scope →
      K1pRawType signature scope →
      K1pRawType signature scope → K1pJudgment signature
  | equalTerm {scope} :
      K1pContext signature scope →
      K1pRawTerm signature scope →
      K1pRawTerm signature scope →
      K1pRawType signature scope → K1pJudgment signature

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pJudgment
/- AXIOM_AUDIT_END -/
