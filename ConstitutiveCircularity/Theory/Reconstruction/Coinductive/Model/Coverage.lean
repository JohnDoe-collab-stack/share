import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.ModelEquivalence

/-!
# Semantic coverage of the constituted `K1Infinity` reconstruction

The certificate records laws of the canonical semantic chain.  It stores no
alternate encoder, reflector, dispatcher or model correction.  The received
P12 model, the 60 extended operations and the seven coinductive operations
remain separate authorities throughout the chain.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

structure K1InfinityReconstructionModelCoverage
    (theory : K1InfinityTheory) : Type (v + 1) where
  coveredCoalgebraCount : Nat
  coveredCoalgebraCountExact :
    coveredCoalgebraCount = theory.signature.coalgebraCount
  contextSourceMeaningExact :
    (semantics : K1InfinitySemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
      k1InfinityTargetContextMeaning semantics
          (constituteK1InfinityContext context) =
        k1InfinitySourceContextMeaning semantics context
  contextTargetMeaningAgrees :
    (semantics : K1InfinitySemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (context : K1InfinityConstitutedContext theory.objectSignature scope) →
      (semantics.Carrier (.context scope)).Agreement
        (k1InfinitySourceContextMeaning semantics
          (projectK1InfinityContext context))
        (k1InfinityTargetContextMeaning semantics context)
  typeSourceMeaningExact :
    (semantics : K1InfinitySemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (type : K1InfinityRawType theory.signature scope) →
      k1InfinityTargetTypeMeaning semantics
          (constituteK1InfinityType type) =
        k1InfinitySourceTypeMeaning semantics type
  typeTargetMeaningAgrees :
    (semantics : K1InfinitySemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (type : K1InfinityConstitutedType theory.objectSignature scope) →
      (semantics.Carrier (.type scope)).Agreement
        (k1InfinitySourceTypeMeaning semantics
          (projectK1InfinityType type))
        (k1InfinityTargetTypeMeaning semantics type)
  termSourceMeaningExact :
    (semantics : K1InfinitySemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (term : K1InfinityRawTerm theory.signature scope) →
      k1InfinityTargetTermMeaning semantics
          (constituteK1InfinityTerm term) =
        k1InfinitySourceTermMeaning semantics term
  termTargetMeaningAgrees :
    (semantics : K1InfinitySemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (term : K1InfinityConstitutedTerm theory.objectSignature scope) →
      (semantics.Carrier (.term scope)).Agreement
        (k1InfinitySourceTermMeaning semantics
          (projectK1InfinityTerm term))
        (k1InfinityTargetTermMeaning semantics term)
  polynomialSourceMeaningExact :
    (semantics : K1InfinitySemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (code : K1InfinityPolynomialCode theory.signature scope) →
      k1InfinityTargetPolynomialMeaning semantics
          (constituteK1InfinityPolynomial code) =
        k1InfinitySourcePolynomialMeaning semantics code
  polynomialTargetMeaningAgrees :
    (semantics : K1InfinitySemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (code : K1InfinityConstitutedPolynomial theory.objectSignature scope) →
      (semantics.Carrier (.polynomial scope)).Agreement
        (k1InfinitySourcePolynomialMeaning semantics
          (projectK1InfinityPolynomial code))
        (k1InfinityTargetPolynomialMeaning semantics code)
  constitutedSatisfactionSourceReturn :
    (interpretation : K1InfinityInterpretation.{v} theory) →
    (judgment : K1InfinityJudgment theory.signature) →
    (witness : K1InfinitySourceJudgmentSatisfaction interpretation judgment) →
      (constituteK1InfinityJudgmentSatisfactionTransport interpretation
        judgment).backward
          ((constituteK1InfinityJudgmentSatisfactionTransport interpretation
            judgment).forward witness) = witness
  constitutedSatisfactionTargetReturn :
    (interpretation : K1InfinityInterpretation.{v} theory) →
    (judgment : K1InfinityJudgment theory.signature) →
    (witness : K1InfinityTargetJudgmentSatisfaction interpretation
      (constituteK1InfinityJudgment judgment)) →
      (constituteK1InfinityJudgmentSatisfactionTransport interpretation
        judgment).forward
          ((constituteK1InfinityJudgmentSatisfactionTransport interpretation
            judgment).backward witness) = witness
  projectedSatisfactionTargetReturn :
    (interpretation : K1InfinityInterpretation.{v} theory) →
    (judgment : K1InfinityConstitutedJudgment theory.objectSignature) →
    (witness : K1InfinityTargetJudgmentSatisfaction interpretation judgment) →
      (projectK1InfinityJudgmentSatisfactionTransport interpretation
        judgment).backward
          ((projectK1InfinityJudgmentSatisfactionTransport interpretation
            judgment).forward witness) = witness
  projectedSatisfactionSourceReturn :
    (interpretation : K1InfinityInterpretation.{v} theory) →
    (judgment : K1InfinityConstitutedJudgment theory.objectSignature) →
    (witness : K1InfinitySourceJudgmentSatisfaction interpretation
      (projectK1InfinityJudgment judgment)) →
      (projectK1InfinityJudgmentSatisfactionTransport interpretation
        judgment).forward
          ((projectK1InfinityJudgmentSatisfactionTransport interpretation
            judgment).backward witness) = witness
  outsideBaseImageCorrectionExact :
    (model : K1InfinitySourceModel.{v} theory) →
    (code : K1InfinityRuleCode theory.signature) →
    projectK1InfinityRuleCodeToK1p theory.signature code = none →
      model.ruleCodeSound code =
        k1InfinityRuleSemanticSatisfaction model.interpretation
          model.extendedBaseRules model.newRules code
  baseImageCorrectionExact :
    (model : K1InfinitySourceModel.{v} theory) →
    (code : K1pRuleCode theory.base.signature) →
      model.ruleCodeSound
          (embedK1pInK1InfinityRuleCode theory.signature code) =
        k1InfinityEmbeddedBaseRuleSatisfaction model.interpretation
          model.baseCompatibility code
  targetCorrectionCalculated :
    (model : K1InfinityTargetModel.{v} theory) →
    (code : K1InfinityConstitutedRuleCode theory.objectSignature) →
      model.ruleCodeSound code =
        extendProjectedK1InfinityRuleSatisfaction model.interpretation code
          (model.sourceRuleCodeSound
            (projectK1InfinityConstitutedRuleCode code))
  sourceInterpretationReturn :
    (model : K1InfinitySourceModel.{v} theory) →
      (reduceK1InfinityModel
        (extendK1InfinityModel model)).interpretation = model.interpretation
  sourceExtendedBaseRulesReturn :
    (model : K1InfinitySourceModel.{v} theory) →
      (reduceK1InfinityModel
        (extendK1InfinityModel model)).extendedBaseRules =
          model.extendedBaseRules
  sourceNewRulesReturn :
    (model : K1InfinitySourceModel.{v} theory) →
      (reduceK1InfinityModel
        (extendK1InfinityModel model)).newRules = model.newRules
  sourceBaseCompatibilityReturn :
    (model : K1InfinitySourceModel.{v} theory) →
      (reduceK1InfinityModel
        (extendK1InfinityModel model)).baseCompatibility =
          model.baseCompatibility
  sourceReceivedBaseModelReturn :
    (model : K1InfinitySourceModel.{v} theory) →
      (reduceK1InfinityModel
        (extendK1InfinityModel model)).interpretation.environment.baseModel =
          model.interpretation.environment.baseModel
  targetInterpretationReturn :
    (model : K1InfinityTargetModel.{v} theory) →
      (extendK1InfinityModel
        (reduceK1InfinityModel model)).interpretation = model.interpretation
  sourceCorrectionCommutes :
    (model : K1InfinitySourceModel.{v} theory) →
    {judgment : K1InfinityJudgment theory.signature} →
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
      (constituteK1InfinityJudgmentSatisfactionTransport
        model.interpretation judgment).forward
          (k1InfinitySourceDerivationSatisfaction model derivation) =
        k1InfinityTargetDerivationSatisfaction
          (extendK1InfinityModel model)
          (constituteK1InfinityDerivation derivation)

def k1InfinityReconstructionModelCoverage
    (theory : K1InfinityTheory) :
    K1InfinityReconstructionModelCoverage.{v} theory where
  coveredCoalgebraCount := theory.signature.coalgebraCount
  coveredCoalgebraCountExact := rfl
  contextSourceMeaningExact := k1InfinityTargetContextMeaning_constitute
  contextTargetMeaningAgrees := k1InfinitySourceContextMeaning_project_agrees
  typeSourceMeaningExact := k1InfinityTargetTypeMeaning_constitute
  typeTargetMeaningAgrees := k1InfinitySourceTypeMeaning_project_agrees
  termSourceMeaningExact := k1InfinityTargetTermMeaning_constitute
  termTargetMeaningAgrees := k1InfinitySourceTermMeaning_project_agrees
  polynomialSourceMeaningExact :=
    k1InfinityTargetPolynomialMeaning_constitute
  polynomialTargetMeaningAgrees :=
    k1InfinitySourcePolynomialMeaning_project_agrees
  constitutedSatisfactionSourceReturn := fun interpretation judgment =>
    (constituteK1InfinityJudgmentSatisfactionTransport interpretation
      judgment).forwardBackward
  constitutedSatisfactionTargetReturn := fun interpretation judgment =>
    (constituteK1InfinityJudgmentSatisfactionTransport interpretation
      judgment).backwardForward
  projectedSatisfactionTargetReturn := fun interpretation judgment =>
    (projectK1InfinityJudgmentSatisfactionTransport interpretation
      judgment).forwardBackward
  projectedSatisfactionSourceReturn := fun interpretation judgment =>
    (projectK1InfinityJudgmentSatisfactionTransport interpretation
      judgment).backwardForward
  outsideBaseImageCorrectionExact :=
    K1InfinitySourceModel.ruleCodeSound_of_project_none
  baseImageCorrectionExact := K1InfinitySourceModel.ruleCodeSound_embed_base
  targetCorrectionCalculated := by
    intro model code
    rfl
  sourceInterpretationReturn := reduce_extendK1InfinityModel_interpretation
  sourceExtendedBaseRulesReturn :=
    reduce_extendK1InfinityModel_extendedBaseRules
  sourceNewRulesReturn := reduce_extendK1InfinityModel_newRules
  sourceBaseCompatibilityReturn :=
    reduce_extendK1InfinityModel_baseCompatibility
  sourceReceivedBaseModelReturn :=
    reduce_extendK1InfinityModel_receivedBaseModel
  targetInterpretationReturn := extend_reduceK1InfinityModel_interpretation
  sourceCorrectionCommutes :=
    extendK1InfinityModel_derivationSatisfaction

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityReconstructionModelCoverage
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityReconstructionModelCoverage
/- AXIOM_AUDIT_END -/
