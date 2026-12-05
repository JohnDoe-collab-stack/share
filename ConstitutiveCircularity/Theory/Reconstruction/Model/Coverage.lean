import ConstitutiveCircularity.Theory.Reconstruction.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Model.ModelEquivalence
import ConstitutiveCircularity.Theory.Reconstruction.Model.ConcreteNontriviality

/-!
# Semantic coverage of the constituted `K1p` reconstruction

This certificate stores laws about the canonical semantic producers. It does
not store a second interpretation, correction, model transport or reflection.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

structure K1pReconstructionModelCoverage
    (theory : ReconstructibleTheory) : Type (v + 1) where
  contextSourceMeaningExact :
    (semantics : K1pSemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (context : K1pContext theory.signature scope) →
      targetContextMeaning semantics (constituteContext context) =
        sourceContextMeaning semantics context
  contextTargetMeaningAgrees :
    (semantics : K1pSemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (context : ConstitutedContext theory.signature scope) →
      (semantics.Carrier (.context scope)).Agreement
        (sourceContextMeaning semantics (projectContext context))
        (targetContextMeaning semantics context)
  typeSourceMeaningExact :
    (semantics : K1pSemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (type : K1pRawType theory.signature scope) →
      targetTypeMeaning semantics (constituteType type) =
        sourceTypeMeaning semantics type
  typeTargetMeaningAgrees :
    (semantics : K1pSemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (type : ConstitutedType theory.signature scope) →
      (semantics.Carrier (.type scope)).Agreement
        (sourceTypeMeaning semantics (projectType type))
        (targetTypeMeaning semantics type)
  termSourceMeaningExact :
    (semantics : K1pSemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (term : K1pRawTerm theory.signature scope) →
      targetTermMeaning semantics (constituteTerm term) =
        sourceTermMeaning semantics term
  termTargetMeaningAgrees :
    (semantics : K1pSemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (term : ConstitutedTerm theory.signature scope) →
      (semantics.Carrier (.term scope)).Agreement
        (sourceTermMeaning semantics (projectTerm term))
        (targetTermMeaning semantics term)
  polynomialSourceMeaningExact :
    (semantics : K1pSemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (code : K1pPolynomialCode theory.signature scope) →
      targetPolynomialMeaning semantics (constitutePolynomial code) =
        sourcePolynomialMeaning semantics code
  polynomialTargetMeaningAgrees :
    (semantics : K1pSemanticAlgebra.{v} theory) →
    {scope : Nat} →
    (code : ConstitutedPolynomial theory.signature scope) →
      (semantics.Carrier (.polynomial scope)).Agreement
        (sourcePolynomialMeaning semantics (projectPolynomial code))
        (targetPolynomialMeaning semantics code)
  constitutedSatisfactionSourceReturn :
    (interpretation : K1pInterpretation.{v} theory) →
    (judgment : K1pJudgment theory.signature) →
    (witness : SourceJudgmentSatisfaction interpretation judgment) →
      (constituteJudgmentSatisfactionTransport interpretation
        judgment).backward
          ((constituteJudgmentSatisfactionTransport interpretation
            judgment).forward witness) = witness
  constitutedSatisfactionTargetReturn :
    (interpretation : K1pInterpretation.{v} theory) →
    (judgment : K1pJudgment theory.signature) →
    (witness : TargetJudgmentSatisfaction interpretation
      (constituteJudgment judgment)) →
      (constituteJudgmentSatisfactionTransport interpretation
        judgment).forward
          ((constituteJudgmentSatisfactionTransport interpretation
            judgment).backward witness) = witness
  projectedSatisfactionTargetReturn :
    (interpretation : K1pInterpretation.{v} theory) →
    (judgment : K1pConstitutedJudgment theory.signature) →
    (witness : TargetJudgmentSatisfaction interpretation judgment) →
      (projectJudgmentSatisfactionTransport interpretation
        judgment).backward
          ((projectJudgmentSatisfactionTransport interpretation
            judgment).forward witness) = witness
  projectedSatisfactionSourceReturn :
    (interpretation : K1pInterpretation.{v} theory) →
    (judgment : K1pConstitutedJudgment theory.signature) →
    (witness : SourceJudgmentSatisfaction interpretation
      (projectJudgment judgment)) →
      (projectJudgmentSatisfactionTransport interpretation
        judgment).forward
          ((projectJudgmentSatisfactionTransport interpretation
            judgment).backward witness) = witness
  sourceCorrectionCalculated :
    (model : K1pSourceModel.{v} theory) →
    {judgment : K1pJudgment theory.signature} →
    (derivation : K1pChecking.Derivation theory.signature judgment) →
      k1pSourceSoundness model derivation =
        checkedDerivationSatisfaction model.toCheckedRuleModel derivation
  targetCorrectionCalculated :
    (model : K1pTargetModel.{v} theory) →
    {judgment : K1pConstitutedJudgment theory.signature} →
    (derivation : K1pConstitutedChecking.Derivation
      theory.signature judgment) →
      k1pTargetSoundness model derivation =
        checkedDerivationSatisfaction model.toCheckedRuleModel derivation
  extensionInterpretationExact :
    (model : K1pSourceModel.{v} theory) →
      (extendK1pModel model).interpretation = model.interpretation
  reductionInterpretationExact :
    (model : K1pTargetModel.{v} theory) →
      (reduceK1pModel model).interpretation = model.interpretation
  sourceModelReturn :
    (model : K1pSourceModel.{v} theory) →
      K1pExactModelAgreement
        (reduceK1pModel (extendK1pModel model)) model
  targetModelReturn :
    (model : K1pTargetModel.{v} theory) →
      K1pExactTargetModelAgreement
        (extendK1pModel (reduceK1pModel model)) model
  sourceCorrectionCommutes :
    (model : K1pSourceModel.{v} theory) →
    {judgment : K1pJudgment theory.signature} →
    (derivation : K1pChecking.Derivation theory.signature judgment) →
      extendK1pSatisfaction model
          (k1pSourceDerivationSatisfaction model derivation) =
        k1pTargetDerivationSatisfaction (extendK1pModel model)
          (constituteDerivation derivation)
  targetCorrectionCommutes :
    (model : K1pTargetModel.{v} theory) →
    {judgment : K1pConstitutedJudgment theory.signature} →
    (derivation : K1pConstitutedChecking.Derivation
      theory.signature judgment) →
      reduceK1pSatisfaction model
          (k1pTargetDerivationSatisfaction model derivation) =
        k1pSourceDerivationSatisfaction (reduceK1pModel model)
          ((k1pReflectionMorphism theory).mapDerivation derivation)
  relativeNontrivialityExact :
    (model : K1pSourceModel.{v} theory) →
    {judgment : K1pJudgment theory.signature} →
    (obstruction : K1pSemanticObstruction model judgment) →
      k1pRelativeNontriviality theory model obstruction =
        (k1pSourceUnderivableOfSemanticObstruction model obstruction,
          k1pConstitutedUnderivableOfSourceObstruction model obstruction)
  concreteRelativeNontriviality :
    ((derivation : K1pChecking.Derivation theory.signature
      (booleanImpossibleJudgment theory)) → Empty) ×
    ((derivation : K1pConstitutedChecking.Derivation theory.signature
      (constituteJudgment (booleanImpossibleJudgment theory))) → Empty)

def reconstructionModelCoverage
    (theory : ReconstructibleTheory) :
    K1pReconstructionModelCoverage.{v} theory where
  contextSourceMeaningExact := targetContextMeaning_constitute
  contextTargetMeaningAgrees := sourceContextMeaning_project_agrees
  typeSourceMeaningExact := targetTypeMeaning_constitute
  typeTargetMeaningAgrees := sourceTypeMeaning_project_agrees
  termSourceMeaningExact := targetTermMeaning_constitute
  termTargetMeaningAgrees := sourceTermMeaning_project_agrees
  polynomialSourceMeaningExact := targetPolynomialMeaning_constitute
  polynomialTargetMeaningAgrees := sourcePolynomialMeaning_project_agrees
  constitutedSatisfactionSourceReturn := fun interpretation judgment =>
    (constituteJudgmentSatisfactionTransport interpretation
      judgment).forwardBackward
  constitutedSatisfactionTargetReturn := fun interpretation judgment =>
    (constituteJudgmentSatisfactionTransport interpretation
      judgment).backwardForward
  projectedSatisfactionTargetReturn := fun interpretation judgment =>
    (projectJudgmentSatisfactionTransport interpretation
      judgment).forwardBackward
  projectedSatisfactionSourceReturn := fun interpretation judgment =>
    (projectJudgmentSatisfactionTransport interpretation
      judgment).backwardForward
  sourceCorrectionCalculated := by
    intro model judgment derivation
    rfl
  targetCorrectionCalculated := by
    intro model judgment derivation
    rfl
  extensionInterpretationExact := extendK1pModel_interpretation
  reductionInterpretationExact := reduceK1pModel_interpretation
  sourceModelReturn := sourceModelRoundTrip
  targetModelReturn := targetModelRoundTrip
  sourceCorrectionCommutes := extendK1pModel_derivationSatisfaction
  targetCorrectionCommutes := reduceK1pModel_derivationSatisfaction
  relativeNontrivialityExact := by
    intro model judgment obstruction
    rfl
  concreteRelativeNontriviality := booleanConcreteRelativeNontriviality theory

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pReconstructionModelCoverage
#print axioms ConstitutiveSearch.TheoryReconstruction.reconstructionModelCoverage
/- AXIOM_AUDIT_END -/
