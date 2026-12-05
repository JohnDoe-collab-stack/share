import ConstitutiveCircularity.Theory.Reconstruction.Quotient.PresentationInstantiation

/-!
# Reified judgments of `K1q`

The judgment forms are exactly those of the base fragment, now ranging over
the extended syntax.  No extra host proposition is admitted as a judgment.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Judgments of the effective quotient extension. -/
inductive K1qJudgment
    {base : ReconstructibleTheory}
    (signature : K1qSignature base) : Type
  | wellFormedContext {scope} :
      K1qContext signature scope → K1qJudgment signature
  | wellFormedType {scope} :
      K1qContext signature scope →
      K1qRawType signature scope → K1qJudgment signature
  | wellFormedPolynomial {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope → K1qJudgment signature
  | hasType {scope} :
      K1qContext signature scope →
      K1qRawTerm signature scope →
      K1qRawType signature scope → K1qJudgment signature
  | equalType {scope} :
      K1qContext signature scope →
      K1qRawType signature scope →
      K1qRawType signature scope → K1qJudgment signature
  | equalTerm {scope} :
      K1qContext signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawType signature scope → K1qJudgment signature

/-- Structural embedding of every base judgment. -/
def embedK1pJudgment
    {base : ReconstructibleTheory}
    (signature : K1qSignature base) :
    K1pJudgment base.signature → K1qJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (embedK1pContext signature context)
  | .wellFormedType context type =>
      .wellFormedType (embedK1pContext signature context)
        (embedK1pType signature type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (embedK1pContext signature context)
        (embedK1pPolynomial signature code)
  | .hasType context term type =>
      .hasType (embedK1pContext signature context)
        (embedK1pTerm signature term) (embedK1pType signature type)
  | .equalType context left right =>
      .equalType (embedK1pContext signature context)
        (embedK1pType signature left) (embedK1pType signature right)
  | .equalTerm context left right type =>
      .equalTerm (embedK1pContext signature context)
        (embedK1pTerm signature left) (embedK1pTerm signature right)
        (embedK1pType signature type)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pJudgment
/- AXIOM_AUDIT_END -/
