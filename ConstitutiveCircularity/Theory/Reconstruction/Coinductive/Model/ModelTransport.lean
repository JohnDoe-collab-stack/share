import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.RoundTrip
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.Soundness

/-!
# Exact source/target transport of `K1Infinity` models

Judgment satisfaction is reindexed along the canonical constituted target.
The split 60+7 semantic authorities remain visible on both sides; target rule
soundness is calculated by transporting the correction of the structurally
projected source rule.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- Exact source-to-target transport for an ordered judgment list. -/
def constituteK1InfinitySatisfactionListTransport
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (judgments : List (K1InfinityJudgment theory.signature)) :
    ExactTypeTransport
      (CheckedSatisfactionList
        (K1InfinitySourceJudgmentSatisfaction interpretation) judgments)
      (CheckedSatisfactionList
        (K1InfinityTargetJudgmentSatisfaction interpretation)
        (judgments.map constituteK1InfinityJudgment)) :=
  CheckedSatisfactionList.exactReindex
    (SourceSatisfaction :=
      K1InfinitySourceJudgmentSatisfaction interpretation)
    (TargetSatisfaction :=
      K1InfinityTargetJudgmentSatisfaction interpretation)
    (fun judgment : K1InfinityJudgment theory.signature =>
      constituteK1InfinityJudgment judgment)
    (fun judgment : K1InfinityJudgment theory.signature =>
      constituteK1InfinityJudgmentSatisfactionTransport
        interpretation judgment)
    judgments

/-- Extend a source correction to an arbitrary received constituted rule by
using its structural projection. -/
def extendProjectedK1InfinityRuleSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (code : K1InfinityConstitutedRuleCode theory.objectSignature)
    (sound : K1InfinityRuleSatisfaction interpretation
      (projectK1InfinityConstitutedRuleCode code)) :
    K1InfinityTargetRuleSatisfaction interpretation code :=
  fun targetPremises =>
    let sourcePremises :=
      (constituteK1InfinitySatisfactionListTransport interpretation
        (projectK1InfinityConstitutedRuleCode code).premises).backward
        targetPremises
    (constituteK1InfinityJudgmentSatisfactionTransport interpretation
      (projectK1InfinityConstitutedRuleCode code).conclusion).forward
      (sound sourcePremises)

/-- Reflect a correction of a constituted source code back to the source. -/
def reflectConstitutedK1InfinityRuleSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (code : K1InfinityRuleCode theory.signature)
    (sound : K1InfinityTargetRuleSatisfaction interpretation
      (constituteK1InfinityRuleCode code)) :
    K1InfinityRuleSatisfaction interpretation code :=
  fun sourcePremises =>
    let targetPremisesAtImage : CheckedSatisfactionList
        (K1InfinityTargetJudgmentSatisfaction interpretation)
        (code.premises.map constituteK1InfinityJudgment) :=
      (constituteK1InfinitySatisfactionListTransport interpretation
        code.premises).forward sourcePremises
    let targetPremises : CheckedSatisfactionList
        (K1InfinityTargetJudgmentSatisfaction interpretation)
        (k1InfinityConstitutedPremises
          (constituteK1InfinityRuleCode code)) :=
      CheckedSatisfactionList.transport
        (premises_constituteK1InfinityRuleCode
          (signature := theory.objectSignature) code).symm
        targetPremisesAtImage
    let targetConclusion : K1InfinityTargetJudgmentSatisfaction interpretation
        (k1InfinityConstitutedConclusion
          (constituteK1InfinityRuleCode code)) :=
      sound targetPremises
    let targetConclusionAtImage :
        K1InfinityTargetJudgmentSatisfaction interpretation
          (constituteK1InfinityJudgment code.conclusion) :=
      transportCheckedSatisfaction
        (conclusion_constituteK1InfinityRuleCode
          (signature := theory.objectSignature) code)
        targetConclusion
    (constituteK1InfinityJudgmentSatisfactionTransport interpretation
      code.conclusion).backward targetConclusionAtImage

private theorem exactReindex_backward_transport_forward
    {SourceJudgment TargetJudgment : Type}
    {SourceSatisfaction : SourceJudgment → Type v}
    {TargetSatisfaction : TargetJudgment → Type v}
    (mapJudgment : SourceJudgment → TargetJudgment)
    (atJudgment : (judgment : SourceJudgment) →
      ExactTypeTransport (SourceSatisfaction judgment)
        (TargetSatisfaction (mapJudgment judgment)))
    {left right : List SourceJudgment}
    (exact : left = right)
    (witnesses : CheckedSatisfactionList SourceSatisfaction left) :
    (CheckedSatisfactionList.exactReindex mapJudgment atJudgment right).backward
        (CheckedSatisfactionList.transport
          (congrArg (List.map mapJudgment) exact)
          ((CheckedSatisfactionList.exactReindex mapJudgment atJudgment
            left).forward witnesses)) =
      CheckedSatisfactionList.transport exact witnesses := by
  cases exact
  exact (CheckedSatisfactionList.exactReindex mapJudgment atJudgment
    left).forwardBackward witnesses

/-- All premise transports used by canonical extension return the exact
ordered source witnesses supplied to the received rule correction. -/
theorem k1InfinitySourceRulePremisesReturn
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (code : K1InfinityRuleCode theory.signature)
    (witnesses : CheckedSatisfactionList
      (K1InfinitySourceJudgmentSatisfaction interpretation) code.premises) :
    let returnedExact := @project_constituteK1InfinityRuleCode
      theory.objectSignature code
    let sourceExact := congrArg K1InfinityRuleCode.premises
      returnedExact.symm
    CheckedSatisfactionList.transport sourceExact.symm
        ((constituteK1InfinitySatisfactionListTransport interpretation
          (@projectK1InfinityConstitutedRuleCode theory.objectSignature
            (@constituteK1InfinityRuleCode theory.objectSignature code)).premises).backward
          (CheckedSatisfactionList.transport
            (premises_constituteK1InfinityRuleCode
              (signature := theory.objectSignature) code).symm
            ((constituteK1InfinitySatisfactionListTransport interpretation
              code.premises).forward witnesses))) = witnesses := by
  dsimp only
  let returnedExact := @project_constituteK1InfinityRuleCode
    theory.objectSignature code
  let sourceExact := congrArg K1InfinityRuleCode.premises
    returnedExact.symm
  have targetPath :
      (premises_constituteK1InfinityRuleCode
        (signature := theory.objectSignature) code).symm =
        congrArg (List.map
          (@constituteK1InfinityJudgment theory.objectSignature))
          sourceExact :=
    Subsingleton.elim _ _
  unfold constituteK1InfinitySatisfactionListTransport
  rw [targetPath]
  rw [exactReindex_backward_transport_forward]
  exact CheckedSatisfactionList.transport_reverse_forward
    sourceExact witnesses

/-- Canonical extension consumes the transported ordered premises and returns
the direct constituted conclusion correction. -/
theorem extendProjected_constitutedK1InfinityRuleSatisfaction_at
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (code : K1InfinityRuleCode theory.signature)
    (sound : K1InfinityRuleSatisfaction interpretation code)
    (premises : CheckedSatisfactionList
      (K1InfinitySourceJudgmentSatisfaction interpretation) code.premises) :
    extendProjectedK1InfinityRuleSatisfaction interpretation
        (@constituteK1InfinityRuleCode theory.objectSignature code)
        (transportK1InfinityRuleSatisfaction interpretation
          (@project_constituteK1InfinityRuleCode
            theory.objectSignature code).symm sound)
        (CheckedSatisfactionList.transport
          (premises_constituteK1InfinityRuleCode
            (signature := theory.objectSignature) code).symm
          ((constituteK1InfinitySatisfactionListTransport interpretation
            code.premises).forward premises)) =
      transportCheckedSatisfaction
        (conclusion_constituteK1InfinityRuleCode
          (signature := theory.objectSignature) code).symm
        ((constituteK1InfinityJudgmentSatisfactionTransport interpretation
          code.conclusion).forward (sound premises)) := by
  unfold extendProjectedK1InfinityRuleSatisfaction
  dsimp only
  rw [transportK1InfinityRuleSatisfaction_apply]
  let returnedExact := @project_constituteK1InfinityRuleCode
    theory.objectSignature code
  let returnedPremises :=
    (constituteK1InfinitySatisfactionListTransport interpretation
      (@projectK1InfinityConstitutedRuleCode theory.objectSignature
        (@constituteK1InfinityRuleCode theory.objectSignature code)).premises).backward
      (CheckedSatisfactionList.transport
        (premises_constituteK1InfinityRuleCode
          (signature := theory.objectSignature) code).symm
        ((constituteK1InfinitySatisfactionListTransport interpretation
          code.premises).forward premises))
  have premiseReturn :
      CheckedSatisfactionList.transport
          (congrArg K1InfinityRuleCode.premises returnedExact.symm).symm
          returnedPremises = premises :=
    k1InfinitySourceRulePremisesReturn interpretation code premises
  change
    (constituteK1InfinityJudgmentSatisfactionTransport interpretation
        (@projectK1InfinityConstitutedRuleCode theory.objectSignature
          (@constituteK1InfinityRuleCode theory.objectSignature code)).conclusion).forward
      (transportCheckedSatisfaction
        (congrArg K1InfinityRuleCode.conclusion returnedExact.symm)
        (sound
          (CheckedSatisfactionList.transport
            (congrArg K1InfinityRuleCode.premises returnedExact.symm).symm
            returnedPremises))) = _
  rw [premiseReturn]
  rw [constituteK1InfinityJudgmentSatisfaction_natural]
  have targetConclusionPath :
      congrArg (@constituteK1InfinityJudgment theory.objectSignature)
          (congrArg K1InfinityRuleCode.conclusion
            returnedExact.symm) =
        (conclusion_constituteK1InfinityRuleCode
          (signature := theory.objectSignature) code).symm :=
    Subsingleton.elim _ _
  exact congrArg
    (fun exact => transportCheckedSatisfaction exact
      ((constituteK1InfinityJudgmentSatisfactionTransport interpretation
        code.conclusion).forward (sound premises)))
    targetConclusionPath

private theorem transportK1InfinityRuleSatisfaction_family
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (family : (code : K1InfinityRuleCode theory.signature) →
      K1InfinityRuleSatisfaction interpretation code)
    {left right : K1InfinityRuleCode theory.signature}
    (exact : left = right) :
    family right =
      transportK1InfinityRuleSatisfaction interpretation exact
        (family left) := by
  cases exact
  rfl

/-- A target model retains the split semantic authorities.  Its target
correction is calculated, never stored as a catch-all field. -/
structure K1InfinityTargetModel (theory : K1InfinityTheory) where
  interpretation : K1InfinityInterpretation.{v} theory
  extendedBaseRules :
    K1InfinityExtendedBaseRuleSemanticAlgebra interpretation
  newRules : K1InfinityNewRuleSemanticAlgebra interpretation
  baseCompatibility :
    K1InfinityBaseSatisfactionCompatibility interpretation
  baseImageExact :
    (code : K1pRuleCode theory.base.signature) →
      k1InfinityRuleSemanticSatisfaction
          interpretation extendedBaseRules newRules
          (embedK1pInK1InfinityRuleCode theory.signature code) =
        k1InfinityEmbeddedBaseRuleSatisfaction
          interpretation baseCompatibility code

namespace K1InfinityTargetModel

/-- Forget only the constituted carrier while retaining the same split
semantic authorities and the same exact-image law. -/
def asSourceModel
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory) :
    K1InfinitySourceModel.{v} theory where
  interpretation := model.interpretation
  extendedBaseRules := model.extendedBaseRules
  newRules := model.newRules
  baseCompatibility := model.baseCompatibility
  baseImageExact := model.baseImageExact

def sourceRuleCodeSound
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory)
    (code : K1InfinityRuleCode theory.signature) :
    K1InfinityRuleSatisfaction model.interpretation code :=
  model.asSourceModel.ruleCodeSound code

def ruleCodeSound
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory)
    (code : K1InfinityConstitutedRuleCode theory.objectSignature) :
    K1InfinityTargetRuleSatisfaction model.interpretation code :=
  extendProjectedK1InfinityRuleSatisfaction model.interpretation code
    (model.sourceRuleCodeSound
      (projectK1InfinityConstitutedRuleCode code))

def ruleSound
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory)
    (rule : (k1InfinityConstitutedRuleSystem theory.objectSignature).Rule) :
    K1InfinityTargetRuleSatisfaction model.interpretation
      ((k1InfinityConstitutedRuleSystem theory.objectSignature).encodeRule rule) :=
  model.ruleCodeSound rule.1

def toCheckedRuleModel
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory) :
    CheckedRuleModel.{v}
      (k1InfinityConstitutedRuleSystem theory.objectSignature) where
  Satisfaction := K1InfinityTargetJudgmentSatisfaction model.interpretation
  ruleSound := model.ruleSound

end K1InfinityTargetModel

/-- Canonical extension retains all received split authorities. -/
@[noinline] def extendK1InfinityModel
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory) :
    K1InfinityTargetModel.{v} theory where
  interpretation := model.interpretation
  extendedBaseRules := model.extendedBaseRules
  newRules := model.newRules
  baseCompatibility := model.baseCompatibility
  baseImageExact := model.baseImageExact

/-- Canonical reduction retains all received split authorities. -/
@[noinline] def reduceK1InfinityModel
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory) :
    K1InfinitySourceModel.{v} theory where
  interpretation := model.interpretation
  extendedBaseRules := model.extendedBaseRules
  newRules := model.newRules
  baseCompatibility := model.baseCompatibility
  baseImageExact := model.baseImageExact

/-- Exact checked-model transport along the canonical constituted encoding. -/
def extendK1InfinityExactTransport
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory) :
    ExactCheckedModelTransport (k1InfinityEncodingMorphism theory)
      model.toCheckedRuleModel
      (extendK1InfinityModel model).toCheckedRuleModel where
  satisfactionAt :=
    constituteK1InfinityJudgmentSatisfactionTransport model.interpretation
  ruleSoundAt := by
    intro rule premises
    change K1InfinityChecking.Rule theory.signature at rule
    rcases rule with ⟨code, accepted⟩
    change K1InfinityRuleCode theory.signature at code
    change true = true at accepted
    let returnedExact := @project_constituteK1InfinityRuleCode
      theory.objectSignature code
    have returnedSound :
        model.ruleCodeSound
            (@projectK1InfinityConstitutedRuleCode theory.objectSignature
              (@constituteK1InfinityRuleCode theory.objectSignature code)) =
          transportK1InfinityRuleSatisfaction model.interpretation
            returnedExact.symm
            (model.ruleCodeSound code) :=
      transportK1InfinityRuleSatisfaction_family model.interpretation
        model.ruleCodeSound returnedExact.symm
    unfold K1InfinityTheory.ruleSystem at premises ⊢
    unfold k1InfinityRuleSystem at premises ⊢
    unfold K1InfinitySourceModel.toCheckedRuleModel at premises
    unfold CheckedRuleSystem.premises at premises ⊢
    unfold CheckedRuleSystem.conclusion at ⊢
    dsimp only at premises
    unfold K1InfinitySourceModel.toCheckedRuleModel
      K1InfinitySourceModel.ruleSound
      K1InfinityTargetModel.toCheckedRuleModel
      K1InfinityTargetModel.ruleSound
      K1InfinityTargetModel.ruleCodeSound
      K1InfinityTargetModel.sourceRuleCodeSound
      K1InfinityTargetModel.asSourceModel
      extendK1InfinityModel k1InfinityEncodingMorphism
      constituteK1InfinityAcceptedRule CheckedRuleSystem.encodeRule
    dsimp only
    rw [returnedSound]
    change
      (constituteK1InfinityJudgmentSatisfactionTransport
          model.interpretation code.conclusion).forward
          (model.ruleCodeSound code premises) =
        transportCheckedSatisfaction
          (conclusion_constituteK1InfinityRuleCode
            (signature := theory.objectSignature) code)
          (extendProjectedK1InfinityRuleSatisfaction model.interpretation
            (constituteK1InfinityRuleCode code)
            (transportK1InfinityRuleSatisfaction model.interpretation
              returnedExact.symm (model.ruleCodeSound code))
            (CheckedSatisfactionList.transport
              (premises_constituteK1InfinityRuleCode
                (signature := theory.objectSignature) code).symm
              ((constituteK1InfinitySatisfactionListTransport
                model.interpretation code.premises).forward premises)))
    let targetPremises := CheckedSatisfactionList.transport
      (premises_constituteK1InfinityRuleCode
        (signature := theory.objectSignature) code).symm
      ((constituteK1InfinitySatisfactionListTransport
        model.interpretation code.premises).forward premises)
    have extensionExact :=
      extendProjected_constitutedK1InfinityRuleSatisfaction_at
        model.interpretation code (model.ruleCodeSound code) premises
    calc
      (constituteK1InfinityJudgmentSatisfactionTransport
          model.interpretation code.conclusion).forward
          (model.ruleCodeSound code premises) =
        transportCheckedSatisfaction
          (conclusion_constituteK1InfinityRuleCode
            (signature := theory.objectSignature) code)
          (transportCheckedSatisfaction
            (conclusion_constituteK1InfinityRuleCode
              (signature := theory.objectSignature) code).symm
            ((constituteK1InfinityJudgmentSatisfactionTransport
              model.interpretation code.conclusion).forward
              (model.ruleCodeSound code premises))) := by
                exact (transportCheckedSatisfaction_forward_reverse
                  (conclusion_constituteK1InfinityRuleCode
                    (signature := theory.objectSignature) code)
                  ((constituteK1InfinityJudgmentSatisfactionTransport
                    model.interpretation code.conclusion).forward
                    (model.ruleCodeSound code premises))).symm
      _ = transportCheckedSatisfaction
          (conclusion_constituteK1InfinityRuleCode
            (signature := theory.objectSignature) code)
          (extendProjectedK1InfinityRuleSatisfaction model.interpretation
            (constituteK1InfinityRuleCode code)
            (transportK1InfinityRuleSatisfaction model.interpretation
              returnedExact.symm (model.ruleCodeSound code))
            targetPremises) := by
              exact congrArg
                (transportCheckedSatisfaction
                  (conclusion_constituteK1InfinityRuleCode
                    (signature := theory.objectSignature) code))
                extensionExact.symm

/-- Satisfaction calculated from a received source derivation. -/
def k1InfinitySourceDerivationSatisfaction
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory)
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    K1InfinitySourceJudgmentSatisfaction model.interpretation judgment :=
  checkedDerivationSatisfaction model.toCheckedRuleModel derivation

/-- Satisfaction calculated from a received target derivation. -/
def k1InfinityTargetDerivationSatisfaction
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory)
    {judgment : K1InfinityConstitutedJudgment theory.objectSignature}
    (derivation : K1InfinityConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    K1InfinityTargetJudgmentSatisfaction model.interpretation judgment :=
  checkedDerivationSatisfaction model.toCheckedRuleModel derivation

/-- Derivation soundness commutes with canonical constitution. -/
theorem extendK1InfinityModel_derivationSatisfaction
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory)
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    (constituteK1InfinityJudgmentSatisfactionTransport
      model.interpretation judgment).forward
        (k1InfinitySourceDerivationSatisfaction model derivation) =
      k1InfinityTargetDerivationSatisfaction
        (extendK1InfinityModel model)
        (constituteK1InfinityDerivation derivation) :=
  exactCheckedModelTransport_derivationSatisfaction
    (k1InfinityEncodingMorphism theory) model.toCheckedRuleModel
    (extendK1InfinityModel model).toCheckedRuleModel
    (extendK1InfinityExactTransport model) derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinitySatisfactionListTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.extendProjectedK1InfinityRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectConstitutedK1InfinityRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceRulePremisesReturn
#print axioms ConstitutiveSearch.TheoryReconstruction.extendProjected_constitutedK1InfinityRuleSatisfaction_at
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTargetModel
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTargetModel.asSourceModel
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTargetModel.sourceRuleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTargetModel.ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTargetModel.ruleSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTargetModel.toCheckedRuleModel
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1InfinityModel
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1InfinityModel
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1InfinityExactTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceDerivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetDerivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1InfinityModel_derivationSatisfaction
/- AXIOM_AUDIT_END -/
