import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.BaseEmbedding

/-! # Six independently enumerated coinductive judgments -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ReconstructiveDependent

inductive ReferenceCoinductiveJudgment
    (signature : ReferenceCoinductiveSignature) : Type
  | wellFormedContext {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveJudgment signature
  | wellFormedType {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveJudgment signature
  | wellFormedPolynomial {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductiveJudgment signature
  | hasType {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveJudgment signature
  | equalType {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveJudgment signature
  | equalTerm {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveJudgment signature

def embedBaseJudgment (signature : ReferenceCoinductiveSignature) :
    ReferenceJudgment signature.base →
      ReferenceCoinductiveJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (embedBaseContext signature context)
  | .wellFormedType context type =>
      .wellFormedType (embedBaseContext signature context)
        (embedBaseType signature type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (embedBaseContext signature context)
        (embedBasePolynomial signature code)
  | .hasType context term type =>
      .hasType (embedBaseContext signature context)
        (embedBaseTerm signature term) (embedBaseType signature type)
  | .equalType context left right =>
      .equalType (embedBaseContext signature context)
        (embedBaseType signature left) (embedBaseType signature right)
  | .equalTerm context left right type =>
      .equalTerm (embedBaseContext signature context)
        (embedBaseTerm signature left) (embedBaseTerm signature right)
        (embedBaseType signature type)

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveJudgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.embedBaseJudgment
/- AXIOM_AUDIT_END -/
