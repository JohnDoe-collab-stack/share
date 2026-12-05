import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.ModelEquivalence

/-!
# Semantic coverage of the constituted effective-quotient fragment

This certificate records the exact semantic constructions already obtained
from the received base model and the internal quotient presentations.  It
does not postulate an absolute model for an arbitrary quotient theory.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

structure K1qReconstructionModelCoverage
    (theory : K1qTheory) : Type (v + 1) where
  retainedPresentation :
    (interpretation : K1qInterpretation.{v} theory) →
    (symbol : Fin theory.signature.presentationCount) →
      K1qSemanticPresentation interpretation.algebra
        (theory.signature.presentation symbol)
  baseJudgmentExact :
    (interpretation : K1qInterpretation.{v} theory) →
    (judgment : K1pJudgment theory.base.signature) →
      ExactTypeTransport
        (SourceJudgmentSatisfaction
          interpretation.algebra.baseModel.interpretation judgment)
        (K1qJudgmentSatisfaction interpretation
          (embedK1pJudgment theory.signature judgment))
  basePremisesExact :
    (interpretation : K1qInterpretation.{v} theory) →
    (judgments : List (K1pJudgment theory.base.signature)) →
      ExactTypeTransport
        (CheckedSatisfactionList
          (SourceJudgmentSatisfaction
            interpretation.algebra.baseModel.interpretation) judgments)
        (CheckedSatisfactionList (K1qJudgmentSatisfaction interpretation)
          (judgments.map (embedK1pJudgment theory.signature)))
  baseRuleCorrection :
    (interpretation : K1qInterpretation.{v} theory) →
    (code : K1qRuleCode theory.signature) →
    (baseCode : K1pRuleCode theory.base.signature) →
    (exact : eraseK1qBaseRuleCode theory.signature code = some baseCode) →
      K1qRuleSatisfaction interpretation code
  newRuleCorrection :
    (model : K1qSourceModel.{v} theory) →
    (code : K1qRuleCode theory.signature) →
    (noBase : eraseK1qBaseRuleCode theory.signature code = none) →
      K1qRuleSatisfaction model.interpretation code
  sourceSatisfactionReturn :
    (model : K1qSourceModel.{v} theory) →
    (judgment : K1qJudgment theory.signature) →
      ExactTypeTransport
        ((reduceK1qModel (extendK1qModel model)).Satisfaction judgment)
        (model.toCheckedRuleModel.Satisfaction judgment)
  targetSatisfactionReturn :
    (model : K1qTargetModel.{v} theory) →
    (judgment : K1qConstitutedJudgment theory.objectSignature) →
      ExactTypeTransport
        ((CheckedRuleModel.reduct (k1qReflectionMorphism theory)
          (CheckedRuleModel.reduct (k1qEncodingMorphism theory) model)).Satisfaction
            judgment)
        (model.Satisfaction judgment)
  sourceDerivationTransport :
    (model : K1qSourceModel.{v} theory) →
    {judgment : K1qConstitutedJudgment theory.objectSignature} →
    (derivation : K1qConstitutedChecking.Derivation
      theory.objectSignature judgment) →
      checkedDerivationSatisfaction (extendK1qModel model) derivation =
        checkedDerivationSatisfaction model.toCheckedRuleModel
          ((k1qReflectionMorphism theory).mapDerivation derivation)
  targetDerivationTransport :
    (model : K1qTargetModel.{v} theory) →
    {judgment : K1qJudgment theory.signature} →
    (derivation : K1qChecking.Derivation theory.signature judgment) →
      checkedDerivationSatisfaction (reduceK1qModel model) derivation =
        checkedDerivationSatisfaction model
          ((k1qEncodingMorphism theory).mapDerivation derivation)

def k1qReconstructionModelCoverage
    (theory : K1qTheory) :
    K1qReconstructionModelCoverage.{v} theory where
  retainedPresentation := fun interpretation => interpretation.presentation
  baseJudgmentExact := k1qBaseSatisfactionTransport
  basePremisesExact := k1qBaseSatisfactionListTransport
  baseRuleCorrection := k1qTransportBaseRuleSound
  newRuleCorrection := fun model => model.newRules.ruleCodeSound
  sourceSatisfactionReturn := k1qSourceModelSatisfactionReturn
  targetSatisfactionReturn := k1qTargetSatisfactionReturn
  sourceDerivationTransport := extendK1qModel_derivationSatisfaction
  targetDerivationTransport := reduceK1qModel_derivationSatisfaction

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qReconstructionModelCoverage
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qReconstructionModelCoverage
/- AXIOM_AUDIT_END -/
