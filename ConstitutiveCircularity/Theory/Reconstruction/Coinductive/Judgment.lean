import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.BaseSyntaxProjection

/-! # Six positively enumerated judgments of `K₁∞` -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

inductive K1InfinityJudgment
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) : Type
  | wellFormedContext {scope} :
      K1InfinityContext signature scope → K1InfinityJudgment signature
  | wellFormedType {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope → K1InfinityJudgment signature
  | wellFormedPolynomial {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope → K1InfinityJudgment signature
  | hasType {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawType signature scope → K1InfinityJudgment signature
  | equalType {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityJudgment signature
  | equalTerm {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawType signature scope → K1InfinityJudgment signature

/-- Structural embedding of every one of the six base judgments. -/
def embedK1pInK1InfinityJudgment
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) :
    K1pJudgment base.signature → K1InfinityJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (embedK1pInK1InfinityContext signature context)
  | .wellFormedType context type =>
      .wellFormedType (embedK1pInK1InfinityContext signature context)
        (embedK1pInK1InfinityType signature type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (embedK1pInK1InfinityContext signature context)
        (embedK1pInK1InfinityPolynomial signature code)
  | .hasType context term type =>
      .hasType (embedK1pInK1InfinityContext signature context)
        (embedK1pInK1InfinityTerm signature term)
        (embedK1pInK1InfinityType signature type)
  | .equalType context left right =>
      .equalType (embedK1pInK1InfinityContext signature context)
        (embedK1pInK1InfinityType signature left)
        (embedK1pInK1InfinityType signature right)
  | .equalTerm context left right type =>
      .equalTerm (embedK1pInK1InfinityContext signature context)
        (embedK1pInK1InfinityTerm signature left)
        (embedK1pInK1InfinityTerm signature right)
        (embedK1pInK1InfinityType signature type)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityJudgment
/- AXIOM_AUDIT_END -/
