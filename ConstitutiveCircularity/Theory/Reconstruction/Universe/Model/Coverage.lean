import ConstitutiveCircularity.Theory.Reconstruction.Universe.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.ModelEquivalence

/-! # Semantic coverage of the constituted canonical-universe fragment -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

universe uCode uElement v

set_option linter.checkUnivs false in
structure K1uReconstructionModelCoverage
    (theory : K1uTheory) : Type (max (max uCode uElement) v + 1) where
  retainedTower :
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) →
      IndexedClosedTarskiTower.{uCode, uElement} theory.signature
  retainedCanonicalCodes :
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) →
      K1uCanonicalCodeInterpretation theory interpretation.algebra
        interpretation.indexedTower
  stageClosure :
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
      TarskiBasicClosure
        (interpretation.indexedTower.layer level receipt)
  edgeSuccessor :
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) →
    (lower : TowerLevel) →
    (receipt : TowerLevelWithin (.next lower)
      theory.signature.towerHeight) →
      ExactTarskiSuccessor
        (interpretation.indexedTower.layer lower receipt.lowerInSameTower)
        (interpretation.indexedTower.layer (.next lower) receipt)
  baseCodeDecodedExactly :
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) →
    {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    (environment : interpretation.algebra.Environment scope) →
    (code : K1uCanonicalCode theory.signature scope level) →
    (baseDecoded : K1uBaseDecodedCanonicalCode code) →
      ExactTypeTransport
        ((interpretation.indexedTower.layer level receipt).El
          (interpretation.canonicalCodes.interpret
            level receipt environment code))
        (interpretation.algebra.decodeType
          (eraseK1uCanonicalCode theory.signature code) environment)
  lowerUniverseDecodedExactly :
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) →
    {scope : Nat} →
    (lower : TowerLevel) →
    (receipt : TowerLevelWithin (.next lower)
      theory.signature.towerHeight) →
    (environment : interpretation.algebra.Environment scope) →
      ExactTypeTransport
        ((interpretation.indexedTower.layer (.next lower) receipt).El
          (interpretation.canonicalCodes.interpret (.next lower) receipt
            environment (.lowerUniverse lower)))
        (interpretation.indexedTower.layer lower
          receipt.lowerInSameTower).Code
  baseJudgmentExact :
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) →
    (judgment : K1pJudgment theory.base.signature) →
      ExactTypeTransport
        (SourceJudgmentSatisfaction
          interpretation.algebra.baseModel.interpretation judgment)
        (K1uJudgmentSatisfaction interpretation
          (embedK1pInK1uJudgment theory.signature judgment))
  baseRuleCorrection :
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) →
    (code : K1uRuleCode theory.signature) →
    (baseCode : K1pRuleCode theory.base.signature) →
    (exact : eraseK1uBaseRuleCode theory.signature code = some baseCode) →
      K1uRuleSatisfaction interpretation code
  newRuleCorrection :
    (model : K1uSourceModel.{uCode, uElement, v} theory) →
    (rule : (k1uRuleSystem theory.signature).Rule) →
    (noBase : eraseK1uBaseRuleCode theory.signature rule.1 = none) →
      K1uRuleSatisfaction model.interpretation rule.1
  sourceSatisfactionReturn :
    (model : K1uSourceModel.{uCode, uElement, v} theory) →
    (judgment : K1uJudgment theory.signature) →
      ExactTypeTransport
        ((reduceK1uModel (extendK1uModel model)).Satisfaction judgment)
        (model.toCheckedRuleModel.Satisfaction judgment)
  targetSatisfactionReturn :
    (model : K1uTargetModel.{v} theory) →
    (judgment : K1uConstitutedJudgment theory.objectSignature) →
      ExactTypeTransport
        ((CheckedRuleModel.reduct (k1uReflectionMorphism theory)
          (CheckedRuleModel.reduct (k1uEncodingMorphism theory) model)).Satisfaction
            judgment)
        (model.Satisfaction judgment)
  sourceDerivationTransport :
    (model : K1uSourceModel.{uCode, uElement, v} theory) →
    {judgment : K1uConstitutedJudgment theory.objectSignature} →
    (derivation : K1uConstitutedChecking.Derivation
      theory.objectSignature judgment) →
      checkedDerivationSatisfaction (extendK1uModel model) derivation =
        checkedDerivationSatisfaction model.toCheckedRuleModel
          ((k1uReflectionMorphism theory).mapDerivation derivation)
  targetDerivationTransport :
    (model : K1uTargetModel.{v} theory) →
    {judgment : K1uJudgment theory.signature} →
    (derivation : K1uChecking.Derivation theory.signature judgment) →
      checkedDerivationSatisfaction (reduceK1uModel model) derivation =
        checkedDerivationSatisfaction model
          ((k1uEncodingMorphism theory).mapDerivation derivation)

def k1uReconstructionModelCoverage
    (theory : K1uTheory) :
    K1uReconstructionModelCoverage.{uCode, uElement, v} theory where
  retainedTower := fun interpretation => interpretation.indexedTower
  retainedCanonicalCodes := fun interpretation => interpretation.canonicalCodes
  stageClosure := fun interpretation => interpretation.indexedTower.closure
  edgeSuccessor := fun interpretation => interpretation.indexedTower.successor
  baseCodeDecodedExactly := fun interpretation =>
    interpretation.canonicalCodes.decodedExactly
  lowerUniverseDecodedExactly := fun interpretation =>
    interpretation.canonicalCodes.lowerUniverseDecodedExactly
  baseJudgmentExact := k1uBaseSatisfactionTransport
  baseRuleCorrection := k1uTransportBaseRuleSound
  newRuleCorrection := fun model => model.newRules.ruleCodeSound
  sourceSatisfactionReturn := k1uSourceModelSatisfactionReturn
  targetSatisfactionReturn := k1uTargetSatisfactionReturn
  sourceDerivationTransport := extendK1uModel_derivationSatisfaction
  targetDerivationTransport := reduceK1uModel_derivationSatisfaction

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uReconstructionModelCoverage
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uReconstructionModelCoverage
/- AXIOM_AUDIT_END -/
