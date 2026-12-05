import ConstitutiveCircularity.Theory.Reconstruction.Model.ModelTransport

/-!
# Pointwise exact returns of `K1p` models

The agreements compare interpretations, satisfaction witnesses and the
results of corrections at every received accepted rule. They do not identify
whole proof-relevant model structures.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

theorem reflect_constituteRuleSatisfaction_at
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pRuleCode theory.signature)
    (sound : K1pSourceRuleSatisfaction interpretation code)
    (premises : CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation)
      code.premises) :
    reflectConstitutedRuleSatisfaction interpretation code
        (constituteRuleSatisfaction interpretation code sound) premises =
      sound premises := by
  let premiseTransport :=
    constituteSatisfactionListTransport interpretation code.premises
  let conclusionTransport :=
    constituteJudgmentSatisfactionTransport interpretation code.conclusion
  change
    conclusionTransport.backward
        (transportCheckedSatisfaction (conclusion_constituteRuleCode code)
          (transportCheckedSatisfaction
            (conclusion_constituteRuleCode code).symm
            (conclusionTransport.forward
              (sound
                (premiseTransport.backward
                  (CheckedSatisfactionList.transport
                    (premises_constituteRuleCode code)
                    (CheckedSatisfactionList.transport
                      (premises_constituteRuleCode code).symm
                      (premiseTransport.forward premises)))))))) =
      sound premises
  rw [CheckedSatisfactionList.transport_forward_reverse]
  rw [premiseTransport.forwardBackward]
  rw [transportCheckedSatisfaction_forward_reverse]
  rw [conclusionTransport.forwardBackward]

theorem extend_projectRuleSatisfaction_at
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature)
    (sound : K1pTargetRuleSatisfaction interpretation code)
    (premises : CheckedSatisfactionList
      (TargetJudgmentSatisfaction interpretation)
      (constitutedPremises code)) :
    extendProjectedRuleSatisfaction interpretation code
        (projectRuleSatisfaction interpretation code sound) premises =
      sound premises := by
  let premiseTransport :=
    projectSatisfactionListTransport interpretation (constitutedPremises code)
  let conclusionTransport :=
    projectJudgmentSatisfactionTransport interpretation
      (constitutedConclusion code)
  change
    conclusionTransport.backward
        (transportCheckedSatisfaction (conclusion_projectRuleCode code).symm
          (transportCheckedSatisfaction
            (conclusion_projectRuleCode code)
            (conclusionTransport.forward
              (sound
                (premiseTransport.backward
                  (CheckedSatisfactionList.transport
                    (premises_projectRuleCode code).symm
                    (CheckedSatisfactionList.transport
                      (premises_projectRuleCode code)
                      (premiseTransport.forward premises)))))))) =
      sound premises
  rw [CheckedSatisfactionList.transport_reverse_forward]
  rw [premiseTransport.forwardBackward]
  rw [transportCheckedSatisfaction_reverse_forward]
  rw [conclusionTransport.forwardBackward]

/-- Exact pointwise agreement between two source models. -/
structure K1pExactModelAgreement
    {theory : ReconstructibleTheory}
    (left right : K1pSourceModel.{v} theory) : Type (v + 1) where
  interpretationExact : left.interpretation = right.interpretation
  satisfactionAt :
    (judgment : K1pJudgment theory.signature) →
      ExactTypeTransport
        (SourceJudgmentSatisfaction left.interpretation judgment)
        (SourceJudgmentSatisfaction right.interpretation judgment)
  ruleSoundAt :
    (rule : theory.ruleSystem.Rule) →
    (premises : CheckedSatisfactionList
      (SourceJudgmentSatisfaction left.interpretation)
      (theory.ruleSystem.premises rule)) →
      (satisfactionAt (theory.ruleSystem.conclusion rule)).forward
          (left.ruleSound rule premises) =
        right.ruleSound rule
          ((CheckedSatisfactionList.exactPointwise satisfactionAt
            (theory.ruleSystem.premises rule)).forward premises)

/-- Exact pointwise agreement between two constituted target models. -/
structure K1pExactTargetModelAgreement
    {theory : ReconstructibleTheory}
    (left right : K1pTargetModel.{v} theory) : Type (v + 1) where
  interpretationExact : left.interpretation = right.interpretation
  satisfactionAt :
    (judgment : K1pConstitutedJudgment theory.signature) →
      ExactTypeTransport
        (TargetJudgmentSatisfaction left.interpretation judgment)
        (TargetJudgmentSatisfaction right.interpretation judgment)
  ruleSoundAt :
    (rule : (k1pConstitutedRuleSystem theory.signature).Rule) →
    (premises : CheckedSatisfactionList
      (TargetJudgmentSatisfaction left.interpretation)
      ((k1pConstitutedRuleSystem theory.signature).premises rule)) →
      (satisfactionAt
        ((k1pConstitutedRuleSystem theory.signature).conclusion rule)).forward
          (left.ruleSound rule premises) =
        right.ruleSound rule
          ((CheckedSatisfactionList.exactPointwise satisfactionAt
            ((k1pConstitutedRuleSystem theory.signature).premises rule)).forward
            premises)

def K1pExactModelAgreement.toCheckedRuleModelAgreement
    {theory : ReconstructibleTheory}
    {left right : K1pSourceModel.{v} theory}
    (agreement : K1pExactModelAgreement left right) :
    ExactCheckedModelAgreement left.toCheckedRuleModel
      right.toCheckedRuleModel where
  satisfactionAt := agreement.satisfactionAt
  ruleSoundAt := agreement.ruleSoundAt

def K1pExactTargetModelAgreement.toCheckedRuleModelAgreement
    {theory : ReconstructibleTheory}
    {left right : K1pTargetModel.{v} theory}
    (agreement : K1pExactTargetModelAgreement left right) :
    ExactCheckedModelAgreement left.toCheckedRuleModel
      right.toCheckedRuleModel where
  satisfactionAt := agreement.satisfactionAt
  ruleSoundAt := agreement.ruleSoundAt

theorem sourceModelAgreement_derivationSatisfaction
    {theory : ReconstructibleTheory}
    {left right : K1pSourceModel.{v} theory}
    (agreement : K1pExactModelAgreement left right)
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    (agreement.satisfactionAt judgment).forward
        (k1pSourceDerivationSatisfaction left derivation) =
      k1pSourceDerivationSatisfaction right derivation :=
  exactCheckedModelAgreement_derivationSatisfaction
    left.toCheckedRuleModel right.toCheckedRuleModel
    agreement.toCheckedRuleModelAgreement derivation

theorem sourceModelAgreement_derivationListSatisfaction
    {theory : ReconstructibleTheory}
    {left right : K1pSourceModel.{v} theory}
    (agreement : K1pExactModelAgreement left right)
    {judgments : List (K1pJudgment theory.signature)}
    (derivations : K1pChecking.DerivationList
      theory.signature judgments) :
    (CheckedSatisfactionList.exactPointwise agreement.satisfactionAt
      judgments).forward
        (k1pSourceDerivationListSatisfaction left derivations) =
      k1pSourceDerivationListSatisfaction right derivations :=
  exactCheckedModelAgreement_derivationListSatisfaction
    left.toCheckedRuleModel right.toCheckedRuleModel
    agreement.toCheckedRuleModelAgreement derivations

theorem targetModelAgreement_derivationSatisfaction
    {theory : ReconstructibleTheory}
    {left right : K1pTargetModel.{v} theory}
    (agreement : K1pExactTargetModelAgreement left right)
    {judgment : K1pConstitutedJudgment theory.signature}
    (derivation : K1pConstitutedChecking.Derivation
      theory.signature judgment) :
    (agreement.satisfactionAt judgment).forward
        (k1pTargetDerivationSatisfaction left derivation) =
      k1pTargetDerivationSatisfaction right derivation :=
  exactCheckedModelAgreement_derivationSatisfaction
    left.toCheckedRuleModel right.toCheckedRuleModel
    agreement.toCheckedRuleModelAgreement derivation

theorem targetModelAgreement_derivationListSatisfaction
    {theory : ReconstructibleTheory}
    {left right : K1pTargetModel.{v} theory}
    (agreement : K1pExactTargetModelAgreement left right)
    {judgments : List (K1pConstitutedJudgment theory.signature)}
    (derivations : K1pConstitutedChecking.DerivationList
      theory.signature judgments) :
    (CheckedSatisfactionList.exactPointwise agreement.satisfactionAt
      judgments).forward
        (k1pTargetDerivationListSatisfaction left derivations) =
      k1pTargetDerivationListSatisfaction right derivations :=
  exactCheckedModelAgreement_derivationListSatisfaction
    left.toCheckedRuleModel right.toCheckedRuleModel
    agreement.toCheckedRuleModelAgreement derivations

def sourceModelRoundTrip
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory) :
    K1pExactModelAgreement
      (reduceK1pModel (extendK1pModel model)) model where
  interpretationExact := rfl
  satisfactionAt := fun _ => ExactTypeTransport.reflexive _
  ruleSoundAt := by
    intro rule premises
    unfold reduceK1pModel extendK1pModel at premises ⊢
    rw [CheckedSatisfactionList.exactPointwise_reflexive_forward]
    dsimp only [ExactTypeTransport.reflexive, id]
    let returnedRule := projectAcceptedRule (constituteAcceptedRule rule)
    let returnedExact : returnedRule = rule :=
      project_constituteAcceptedRule rule
    let code := theory.ruleSystem.encodeRule rule
    change
      reflectConstitutedRuleSatisfaction model.interpretation code
          (extendProjectedRuleSatisfaction model.interpretation
            (constituteRuleCode code) (model.ruleSound returnedRule))
          premises = model.ruleSound rule premises
    have returnedSound :
        model.ruleSound returnedRule =
          transportSourceRuleSatisfaction model.interpretation
            (congrArg theory.ruleSystem.encodeRule returnedExact.symm)
            (model.ruleSound rule) :=
      (transportSourceAcceptedRuleSatisfaction_ruleSound
        model returnedExact.symm).symm
    rw [returnedSound]
    exact reflect_extendConstitutedRuleSatisfaction_at
      model.interpretation code (model.ruleSound rule) premises

def targetModelRoundTrip
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory) :
    K1pExactTargetModelAgreement
      (extendK1pModel (reduceK1pModel model)) model where
  interpretationExact := rfl
  satisfactionAt := fun _ => ExactTypeTransport.reflexive _
  ruleSoundAt := by
    intro rule premises
    unfold extendK1pModel reduceK1pModel at premises ⊢
    rw [CheckedSatisfactionList.exactPointwise_reflexive_forward]
    dsimp only [ExactTypeTransport.reflexive, id]
    let returnedRule := constituteAcceptedRule (projectAcceptedRule rule)
    let returnedExact : returnedRule = rule :=
      constitute_projectAcceptedRule rule
    let code : K1pConstitutedRuleCode theory.signature :=
      (k1pConstitutedRuleSystem theory.signature).encodeRule rule
    change
      extendProjectedRuleSatisfaction model.interpretation code
          (reflectConstitutedRuleSatisfaction model.interpretation
            (projectRuleCode code) (model.ruleSound returnedRule)) premises =
        model.ruleSound rule premises
    have returnedSound :
        model.ruleSound returnedRule =
          transportTargetRuleSatisfaction model.interpretation
            (congrArg
              (k1pConstitutedRuleSystem theory.signature).encodeRule
              returnedExact.symm)
            (model.ruleSound rule) :=
      (transportTargetAcceptedRuleSatisfaction_ruleSound
        model returnedExact.symm).symm
    have returnedCodeExact :
        congrArg (k1pConstitutedRuleSystem theory.signature).encodeRule
            returnedExact.symm =
          (constitute_projectRuleCode code).symm :=
      Subsingleton.elim _ _
    rw [returnedCodeExact] at returnedSound
    rw [returnedSound]
    unfold extendProjectedRuleSatisfaction
    dsimp only
    let sourcePremises := CheckedSatisfactionList.transport
      (premises_projectRuleCode code)
      ((projectSatisfactionListTransport model.interpretation
        (constitutedPremises code)).forward premises)
    have reflected :
        reflectConstitutedRuleSatisfaction model.interpretation
            (projectRuleCode code)
            (transportTargetRuleSatisfaction model.interpretation
              (constitute_projectRuleCode code).symm
              (model.ruleSound rule)) sourcePremises =
          projectRuleSatisfaction model.interpretation code
            (model.ruleSound rule) sourcePremises :=
      reflect_transportTargetRuleSatisfaction_at model.interpretation code
        (model.ruleSound rule) sourcePremises
    calc
      (projectJudgmentSatisfactionTransport model.interpretation
          (constitutedConclusion code)).backward
          (transportCheckedSatisfaction
            (conclusion_projectRuleCode code).symm
            (reflectConstitutedRuleSatisfaction model.interpretation
              (projectRuleCode code)
              (transportTargetRuleSatisfaction model.interpretation
                (constitute_projectRuleCode code).symm
                (model.ruleSound rule)) sourcePremises)) =
        (projectJudgmentSatisfactionTransport model.interpretation
          (constitutedConclusion code)).backward
          (transportCheckedSatisfaction
            (conclusion_projectRuleCode code).symm
            (projectRuleSatisfaction model.interpretation code
              (model.ruleSound rule) sourcePremises)) := by
            exact congrArg
              (fun result =>
                (projectJudgmentSatisfactionTransport model.interpretation
                  (constitutedConclusion code)).backward
                  (transportCheckedSatisfaction
                    (conclusion_projectRuleCode code).symm result))
              reflected
      _ = model.ruleSound rule premises :=
        extend_projectRuleSatisfaction_at model.interpretation code
          (model.ruleSound rule) premises

theorem sourceModelRoundTrip_derivationSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    ((sourceModelRoundTrip model).satisfactionAt judgment).forward
        (k1pSourceDerivationSatisfaction
          (reduceK1pModel (extendK1pModel model)) derivation) =
      k1pSourceDerivationSatisfaction model derivation :=
  sourceModelAgreement_derivationSatisfaction
    (sourceModelRoundTrip model) derivation

theorem targetModelRoundTrip_derivationSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    {judgment : K1pConstitutedJudgment theory.signature}
    (derivation : K1pConstitutedChecking.Derivation
      theory.signature judgment) :
    ((targetModelRoundTrip model).satisfactionAt judgment).forward
        (k1pTargetDerivationSatisfaction
          (extendK1pModel (reduceK1pModel model)) derivation) =
      k1pTargetDerivationSatisfaction model derivation :=
  targetModelAgreement_derivationSatisfaction
    (targetModelRoundTrip model) derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.reflect_constituteRuleSatisfaction_at
#print axioms ConstitutiveSearch.TheoryReconstruction.extend_projectRuleSatisfaction_at
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pExactModelAgreement
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pExactTargetModelAgreement
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pExactModelAgreement.toCheckedRuleModelAgreement
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pExactTargetModelAgreement.toCheckedRuleModelAgreement
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceModelAgreement_derivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceModelAgreement_derivationListSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.targetModelAgreement_derivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.targetModelAgreement_derivationListSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceModelRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.targetModelRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceModelRoundTrip_derivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.targetModelRoundTrip_derivationSatisfaction
/- AXIOM_AUDIT_END -/
