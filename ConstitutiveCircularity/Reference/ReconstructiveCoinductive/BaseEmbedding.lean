import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.Substitution

/-! # Structural embedding of the independent P15 syntax -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ReconstructiveDependent

mutual
  def embedBaseType
      (signature : ReferenceCoinductiveSignature) {scope : Nat} :
      ReferenceType signature.base scope →
        ReferenceCoinductiveType signature scope
    | .empty => .empty
    | .unit => .unit
    | .pi domain codomain =>
        .pi (embedBaseType signature domain)
          (embedBaseType signature codomain)
    | .sigma domain codomain =>
        .sigma (embedBaseType signature domain)
          (embedBaseType signature codomain)
    | .sum left right =>
        .sum (embedBaseType signature left) (embedBaseType signature right)
    | .identity type left right =>
        .identity (embedBaseType signature type)
          (embedBaseTerm signature left) (embedBaseTerm signature right)
    | .relation symbol arguments =>
        .relation symbol (embedBaseRelationArguments signature arguments)
    | .w code => .w (embedBasePolynomial signature code)

  def embedBaseTerm
      (signature : ReferenceCoinductiveSignature) {scope : Nat} :
      ReferenceTerm signature.base scope →
        ReferenceCoinductiveTerm signature scope
    | .variable index => .variable index
    | .emptyElim motive absurd =>
        .emptyElim (embedBaseType signature motive)
          (embedBaseTerm signature absurd)
    | .unitIntro => .unitIntro
    | .unitElim result case scrutinee =>
        .unitElim (embedBaseType signature result)
          (embedBaseTerm signature case) (embedBaseTerm signature scrutinee)
    | .abstraction domain body =>
        .abstraction (embedBaseType signature domain)
          (embedBaseTerm signature body)
    | .application function argument =>
        .application (embedBaseTerm signature function)
          (embedBaseTerm signature argument)
    | .pair first second =>
        .pair (embedBaseTerm signature first) (embedBaseTerm signature second)
    | .first pair => .first (embedBaseTerm signature pair)
    | .second pair => .second (embedBaseTerm signature pair)
    | .left rightType value =>
        .left (embedBaseType signature rightType)
          (embedBaseTerm signature value)
    | .right leftType value =>
        .right (embedBaseType signature leftType)
          (embedBaseTerm signature value)
    | .sumElim result scrutinee leftCase rightCase =>
        .sumElim (embedBaseType signature result)
          (embedBaseTerm signature scrutinee)
          (embedBaseTerm signature leftCase)
          (embedBaseTerm signature rightCase)
    | .refl value => .refl (embedBaseTerm signature value)
    | .identityElim motive reflexiveCase left right proof =>
        .identityElim (embedBaseType signature motive)
          (embedBaseTerm signature reflexiveCase)
          (embedBaseTerm signature left) (embedBaseTerm signature right)
          (embedBaseTerm signature proof)
    | .wSup code layer =>
        .wSup (embedBasePolynomial signature code)
          (embedBaseTerm signature layer)
    | .polynomialMap code source target function layer =>
        .polynomialMap (embedBasePolynomial signature code)
          (embedBaseType signature source) (embedBaseType signature target)
          (embedBaseTerm signature function) (embedBaseTerm signature layer)
    | .wRec code result step tree =>
        .wRec (embedBasePolynomial signature code)
          (embedBaseType signature result) (embedBaseTerm signature step)
          (embedBaseTerm signature tree)

  def embedBaseRelationArguments
      (signature : ReferenceCoinductiveSignature) {scope arity : Nat} :
      ReferenceRelationArguments signature.base scope arity →
        ReferenceCoinductiveRelationArguments signature scope arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (embedBaseType signature type) (embedBaseTerm signature term)
          (embedBaseRelationArguments signature tail)

  def embedBasePolynomial
      (signature : ReferenceCoinductiveSignature) {scope : Nat} :
      ReferencePolynomial signature.base scope →
        ReferenceCoinductivePolynomial signature scope
    | .constant type => .constant (embedBaseType signature type)
    | .recursive => .recursive
    | .sum left right =>
        .sum (embedBasePolynomial signature left)
          (embedBasePolynomial signature right)
    | .product domain body =>
        .product (embedBaseType signature domain)
          (embedBasePolynomial signature body)
end

def embedBaseContext (signature : ReferenceCoinductiveSignature) :
    {scope : Nat} → ReferenceContext signature.base scope →
      ReferenceCoinductiveContext signature scope
  | _, .empty => .empty
  | _, .extend context type =>
      .extend (embedBaseContext signature context)
        (embedBaseType signature type)

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.embedBaseType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.embedBaseTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.embedBaseRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.embedBasePolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.embedBaseContext
/- AXIOM_AUDIT_END -/
