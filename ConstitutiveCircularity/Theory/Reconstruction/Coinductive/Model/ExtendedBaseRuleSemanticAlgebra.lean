import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.RuleSatisfaction

/-!
# Semantic operations for the 60 extended base-rule shapes

The fields below are deliberately indexed by the concrete `K1Infinity`
constructor.  They interpret every rule shape inherited from `K1p` on the
extended syntax, including arguments which contain `nu`, `out` or `coiter`.
There is no catch-all field and no stored function over arbitrary rule codes.
Each operation consumes the ordered satisfaction witnesses calculated by the
rule constructor itself.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- The 60 semantic operations whose shapes are inherited from `K1p`, now
re-instantiated over the whole `K1Infinity` syntax. -/
structure K1InfinityExtendedBaseRuleSemanticAlgebra
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory) where
  contextEmpty :
    K1InfinityRuleSatisfaction interpretation .contextEmpty
  contextExtend : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.contextExtend context type)
  typeEmpty : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.typeEmpty context)
  typeUnit : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.typeUnit context)
  typePi : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.typePi context domain codomain)
  typeSigma : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.typeSigma context domain codomain)
  typeSum : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.typeSum context left right)
  typeIdentity : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    (left right : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.typeIdentity context type left right)
  typeRelation : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (symbol : Fin theory.base.signature.relationCount) →
    (arguments : K1InfinityRelationArguments theory.signature scope
      (theory.base.signature.relationArity symbol)) →
    K1InfinityRuleSatisfaction interpretation
      (.typeRelation context symbol arguments)
  polynomialConstant : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.polynomialConstant context type)
  polynomialRecursive : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.polynomialRecursive context)
  polynomialSum : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right : K1InfinityPolynomialCode theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.polynomialSum context left right)
  polynomialProduct : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityPolynomialCode theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.polynomialProduct context domain codomain)
  typeW : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (code : K1InfinityPolynomialCode theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.typeW context code)
  variableSatisfaction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (index : Fin scope) →
    K1InfinityRuleSatisfaction interpretation (.variable context index)
  emptyElim : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (motive : K1InfinityRawType theory.signature scope) →
    (emptyTerm : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.emptyElim context motive emptyTerm)
  unitIntro : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.unitIntro context)
  unitElim : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (motive : K1InfinityRawType theory.signature scope) →
    (case scrutinee : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.unitElim context motive case scrutinee)
  abstraction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (body : K1InfinityRawTerm theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.abstraction context domain codomain body)
  application : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (function argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.application context domain codomain function argument)
  sigmaPair : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (first second : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.sigmaPair context domain codomain first second)
  sigmaFirst : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (pair : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.sigmaFirst context domain codomain pair)
  sigmaSecond : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (pair : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.sigmaSecond context domain codomain pair)
  sumLeft : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right : K1InfinityRawType theory.signature scope) →
    (term : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.sumLeft context left right term)
  sumRight : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right : K1InfinityRawType theory.signature scope) →
    (term : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.sumRight context left right term)
  sumElim : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right motive : K1InfinityRawType theory.signature scope) →
    (scrutinee : K1InfinityRawTerm theory.signature scope) →
    (leftBranch rightBranch : K1InfinityRawTerm theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.sumElim context left right motive scrutinee leftBranch rightBranch)
  refl : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    (term : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.refl context type term)
  identityElim : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    (left right equality : K1InfinityRawTerm theory.signature scope) →
    (motive : K1InfinityRawType theory.signature (scope + 2)) →
    (reflexiveCase : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.identityElim context type left right equality motive reflexiveCase)
  wSup : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (code : K1InfinityPolynomialCode theory.signature scope) →
    (layer : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.wSup context code layer)
  polynomialMap : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (code : K1InfinityPolynomialCode theory.signature scope) →
    (source target : K1InfinityRawType theory.signature scope) →
    (function argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.polynomialMap context code source target function argument)
  wRec : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (code : K1InfinityPolynomialCode theory.signature scope) →
    (motive : K1InfinityRawType theory.signature scope) →
    (step tree : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.wRec context code motive step tree)
  typeReflexivity : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.typeReflexivity context type)
  typeSymmetry : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.typeSymmetry context left right)
  typeTransitivity : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (first second third : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.typeTransitivity context first second third)
  termReflexivity : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (term : K1InfinityRawTerm theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.termReflexivity context term type)
  termSymmetry : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right : K1InfinityRawTerm theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.termSymmetry context left right type)
  termTransitivity : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (first second third : K1InfinityRawTerm theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.termTransitivity context first second third type)
  conversion : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (term : K1InfinityRawTerm theory.signature scope) →
    (source target : K1InfinityRawType theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.conversion context term source target)
  typeSigmaCongruence : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (left right : K1InfinityRawType theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.typeSigmaCongruence context domain left right)
  sigmaPairCongruence : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (first left right : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.sigmaPairCongruence context domain codomain first left right)
  typePiCongruence : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (left right : K1InfinityRawType theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.typePiCongruence context domain left right)
  piAbstractionCongruence : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (left right : K1InfinityRawTerm theory.signature (scope + 1)) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.piAbstractionCongruence context domain left right codomain)
  piApplicationCongruence : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (function left right : K1InfinityRawTerm theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    K1InfinityRuleSatisfaction interpretation
      (.piApplicationCongruence context function left right domain codomain)
  sumLeftCongruence : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (leftType rightType : K1InfinityRawType theory.signature scope) →
    (left right : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.sumLeftCongruence context leftType rightType left right)
  sumRightCongruence : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (leftType rightType : K1InfinityRawType theory.signature scope) →
    (left right : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.sumRightCongruence context leftType rightType left right)
  nondependentApplicationArgumentCongruence : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain codomain : K1InfinityRawType theory.signature scope) →
    (function left right : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.nondependentApplicationArgumentCongruence
        context domain codomain function left right)
  betaUnit : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (motive : K1InfinityRawType theory.signature scope) →
    (case : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaUnit context motive case)
  betaPi : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (body : K1InfinityRawTerm theory.signature (scope + 1)) →
    (argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaPi context domain codomain body argument)
  betaPiTypedEndpoints : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (body : K1InfinityRawTerm theory.signature (scope + 1)) →
    (argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaPiTypedEndpoints context domain codomain body argument)
  betaSigmaFirst : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (first second : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaSigmaFirst context domain codomain first second)
  betaSigmaSecond : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (codomain : K1InfinityRawType theory.signature (scope + 1)) →
    (first second : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaSigmaSecond context domain codomain first second)
  betaSumLeft : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right motive : K1InfinityRawType theory.signature scope) →
    (leftBranch rightBranch : K1InfinityRawTerm theory.signature (scope + 1)) →
    (term : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaSumLeft context left right motive leftBranch rightBranch term)
  betaSumRight : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right motive : K1InfinityRawType theory.signature scope) →
    (leftBranch rightBranch : K1InfinityRawTerm theory.signature (scope + 1)) →
    (term : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaSumRight context left right motive leftBranch rightBranch term)
  betaIdentity : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (type : K1InfinityRawType theory.signature scope) →
    (term : K1InfinityRawTerm theory.signature scope) →
    (motive : K1InfinityRawType theory.signature (scope + 2)) →
    (reflexiveCase : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaIdentity context type term motive reflexiveCase)
  betaW : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (code : K1InfinityPolynomialCode theory.signature scope) →
    (motive : K1InfinityRawType theory.signature scope) →
    (step layer : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaW context code motive step layer)
  betaPolynomialMapConstant : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (constant source target : K1InfinityRawType theory.signature scope) →
    (function argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaPolynomialMapConstant
        context constant source target function argument)
  betaPolynomialMapRecursive : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (source target : K1InfinityRawType theory.signature scope) →
    (function argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaPolynomialMapRecursive context source target function argument)
  betaPolynomialMapSumLeft : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right : K1InfinityPolynomialCode theory.signature scope) →
    (source target : K1InfinityRawType theory.signature scope) →
    (function argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaPolynomialMapSumLeft
        context left right source target function argument)
  betaPolynomialMapSumRight : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (left right : K1InfinityPolynomialCode theory.signature scope) →
    (source target : K1InfinityRawType theory.signature scope) →
    (function argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaPolynomialMapSumRight
        context left right source target function argument)
  betaPolynomialMapProduct : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (domain : K1InfinityRawType theory.signature scope) →
    (body : K1InfinityPolynomialCode theory.signature (scope + 1)) →
    (source target : K1InfinityRawType theory.signature scope) →
    (function argument : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaPolynomialMapProduct
        context domain body source target function argument)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityExtendedBaseRuleSemanticAlgebra
/- AXIOM_AUDIT_END -/
