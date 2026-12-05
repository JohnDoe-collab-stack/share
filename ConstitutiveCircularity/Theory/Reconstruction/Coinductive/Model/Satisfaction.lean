import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.NewRuleSemanticAlgebra

/-!
# Exhaustive semantic dispatch for `K1Infinity`

This dispatcher is derived from two explicit algebras: the 60 extended base
shapes and the seven new coinductive shapes.  Its 67 branches are exhaustive;
there is no default branch and neither algebra stores a global rule-correction
function.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- Exhaustive rule correction assembled from the 60+7 local semantic
operations. -/
def k1InfinityRuleSemanticSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (extended : K1InfinityExtendedBaseRuleSemanticAlgebra interpretation)
    (newRules : K1InfinityNewRuleSemanticAlgebra interpretation) :
    (code : K1InfinityRuleCode theory.signature) →
      K1InfinityRuleSatisfaction interpretation code
  | .contextEmpty => extended.contextEmpty
  | .contextExtend context type => extended.contextExtend context type
  | .typeEmpty context => extended.typeEmpty context
  | .typeUnit context => extended.typeUnit context
  | .typePi context domain codomain =>
      extended.typePi context domain codomain
  | .typeSigma context domain codomain =>
      extended.typeSigma context domain codomain
  | .typeSum context left right => extended.typeSum context left right
  | .typeIdentity context type left right =>
      extended.typeIdentity context type left right
  | .typeRelation context symbol arguments =>
      extended.typeRelation context symbol arguments
  | .polynomialConstant context type =>
      extended.polynomialConstant context type
  | .polynomialRecursive context => extended.polynomialRecursive context
  | .polynomialSum context left right =>
      extended.polynomialSum context left right
  | .polynomialProduct context domain codomain =>
      extended.polynomialProduct context domain codomain
  | .typeW context code => extended.typeW context code
  | .variable context index => extended.variableSatisfaction context index
  | .emptyElim context motive emptyTerm =>
      extended.emptyElim context motive emptyTerm
  | .unitIntro context => extended.unitIntro context
  | .unitElim context motive case scrutinee =>
      extended.unitElim context motive case scrutinee
  | .abstraction context domain codomain body =>
      extended.abstraction context domain codomain body
  | .application context domain codomain function argument =>
      extended.application context domain codomain function argument
  | .sigmaPair context domain codomain first second =>
      extended.sigmaPair context domain codomain first second
  | .sigmaFirst context domain codomain pair =>
      extended.sigmaFirst context domain codomain pair
  | .sigmaSecond context domain codomain pair =>
      extended.sigmaSecond context domain codomain pair
  | .sumLeft context left right term =>
      extended.sumLeft context left right term
  | .sumRight context left right term =>
      extended.sumRight context left right term
  | .sumElim context left right motive scrutinee leftBranch rightBranch =>
      extended.sumElim context left right motive scrutinee
        leftBranch rightBranch
  | .refl context type term => extended.refl context type term
  | .identityElim context type left right equality motive reflexiveCase =>
      extended.identityElim context type left right equality motive
        reflexiveCase
  | .wSup context code layer => extended.wSup context code layer
  | .polynomialMap context code source target function argument =>
      extended.polynomialMap context code source target function argument
  | .wRec context code motive step tree =>
      extended.wRec context code motive step tree
  | .typeReflexivity context type => extended.typeReflexivity context type
  | .typeSymmetry context left right =>
      extended.typeSymmetry context left right
  | .typeTransitivity context first second third =>
      extended.typeTransitivity context first second third
  | .termReflexivity context term type =>
      extended.termReflexivity context term type
  | .termSymmetry context left right type =>
      extended.termSymmetry context left right type
  | .termTransitivity context first second third type =>
      extended.termTransitivity context first second third type
  | .conversion context term source target =>
      extended.conversion context term source target
  | .typeSigmaCongruence context domain left right =>
      extended.typeSigmaCongruence context domain left right
  | .sigmaPairCongruence context domain codomain first left right =>
      extended.sigmaPairCongruence context domain codomain first left right
  | .typePiCongruence context domain left right =>
      extended.typePiCongruence context domain left right
  | .piAbstractionCongruence context domain left right codomain =>
      extended.piAbstractionCongruence context domain left right codomain
  | .piApplicationCongruence context function left right domain codomain =>
      extended.piApplicationCongruence context function left right domain
        codomain
  | .sumLeftCongruence context leftType rightType left right =>
      extended.sumLeftCongruence context leftType rightType left right
  | .sumRightCongruence context leftType rightType left right =>
      extended.sumRightCongruence context leftType rightType left right
  | .nondependentApplicationArgumentCongruence
      context domain codomain function left right =>
      extended.nondependentApplicationArgumentCongruence
        context domain codomain function left right
  | .betaUnit context motive case =>
      extended.betaUnit context motive case
  | .betaPi context domain codomain body argument =>
      extended.betaPi context domain codomain body argument
  | .betaPiTypedEndpoints context domain codomain body argument =>
      extended.betaPiTypedEndpoints context domain codomain body argument
  | .betaSigmaFirst context domain codomain first second =>
      extended.betaSigmaFirst context domain codomain first second
  | .betaSigmaSecond context domain codomain first second =>
      extended.betaSigmaSecond context domain codomain first second
  | .betaSumLeft context left right motive leftBranch rightBranch term =>
      extended.betaSumLeft context left right motive leftBranch rightBranch term
  | .betaSumRight context left right motive leftBranch rightBranch term =>
      extended.betaSumRight context left right motive leftBranch rightBranch term
  | .betaIdentity context type term motive reflexiveCase =>
      extended.betaIdentity context type term motive reflexiveCase
  | .betaW context code motive step layer =>
      extended.betaW context code motive step layer
  | .betaPolynomialMapConstant
      context constant source target function argument =>
      extended.betaPolynomialMapConstant
        context constant source target function argument
  | .betaPolynomialMapRecursive context source target function argument =>
      extended.betaPolynomialMapRecursive
        context source target function argument
  | .betaPolynomialMapSumLeft
      context left right source target function argument =>
      extended.betaPolynomialMapSumLeft
        context left right source target function argument
  | .betaPolynomialMapSumRight
      context left right source target function argument =>
      extended.betaPolynomialMapSumRight
        context left right source target function argument
  | .betaPolynomialMapProduct
      context domain body source target function argument =>
      extended.betaPolynomialMapProduct
        context domain body source target function argument
  | .typeNu context symbol =>
      newRules.typeNuSatisfaction context symbol
  | .out context symbol value =>
      newRules.outSatisfaction context symbol value
  | .coiter context symbol carrier step seed =>
      newRules.coiterSatisfaction context symbol carrier step seed
  | .betaOutCoiter context symbol carrier step seed =>
      newRules.betaOutCoiterSatisfaction context symbol carrier step seed
  | .outCongruence context symbol left right =>
      newRules.outCongruenceSatisfaction context symbol left right
  | .coiterStepCongruence context symbol carrier left right seed =>
      newRules.coiterStepCongruenceSatisfaction
        context symbol carrier left right seed
  | .coiterSeedCongruence context symbol carrier step left right =>
      newRules.coiterSeedCongruenceSatisfaction
        context symbol carrier step left right

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityRuleSemanticSatisfaction
/- AXIOM_AUDIT_END -/
