import ConstitutiveCircularity.Theory.Reconstruction.Universe.BaseSyntaxEmbedding

/-! # Reified judgments of the canonical Tarski fragment -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Judgments of the canonical Tarski extension.  Code formation is retained
as an independent judgment, so `El` never receives an arbitrary raw term. -/
inductive K1uJudgment
    {base : ReconstructibleTheory}
    (signature : K1uSignature base) : Type
  | wellFormedContext {scope} :
      K1uContext signature scope → K1uJudgment signature
  | wellFormedType {scope} :
      K1uContext signature scope →
      K1uRawType signature scope → K1uJudgment signature
  | wellFormedPolynomial {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope → K1uJudgment signature
  | wellFormedCode {scope level} :
      K1uContext signature scope →
      K1uCanonicalCode signature scope level → K1uJudgment signature
  | hasType {scope} :
      K1uContext signature scope →
      K1uRawTerm signature scope →
      K1uRawType signature scope → K1uJudgment signature
  | equalType {scope} :
      K1uContext signature scope →
      K1uRawType signature scope →
      K1uRawType signature scope → K1uJudgment signature
  | equalTerm {scope} :
      K1uContext signature scope →
      K1uRawTerm signature scope →
      K1uRawTerm signature scope →
      K1uRawType signature scope → K1uJudgment signature

/-- Structural embedding of every base judgment. -/
def embedK1pInK1uJudgment
    {base : ReconstructibleTheory}
    (signature : K1uSignature base) :
    K1pJudgment base.signature → K1uJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (embedK1pInK1uContext signature context)
  | .wellFormedType context type =>
      .wellFormedType (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (embedK1pInK1uContext signature context)
        (embedK1pInK1uPolynomial signature code)
  | .hasType context term type =>
      .hasType (embedK1pInK1uContext signature context)
        (embedK1pInK1uTerm signature term) (embedK1pInK1uType signature type)
  | .equalType context left right =>
      .equalType (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature left) (embedK1pInK1uType signature right)
  | .equalTerm context left right type =>
      .equalTerm (embedK1pInK1uContext signature context)
        (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
        (embedK1pInK1uType signature type)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uJudgment
/- AXIOM_AUDIT_END -/
