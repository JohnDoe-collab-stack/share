import ConstitutiveCircularity.Theory.Model.CheckedRuleModel
import ConstitutiveCircularity.Theory.Reconstruction.RoundTrip
import ConstitutiveCircularity.Theory.Reconstruction.Model.Interpretation

/-!
# Rule satisfaction and `K1p` models

Rule satisfaction consumes the ordered witnesses of the calculated premises
and produces the witness of the calculated conclusion.  Source and target
models fix their satisfaction families to the interpretation of exact
formations.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

def K1pSourceRuleSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pRuleCode theory.signature) : Type v :=
  CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation)
      (K1pRuleCode.premises code) →
    SourceJudgmentSatisfaction interpretation
      (K1pRuleCode.conclusion code)

def K1pTargetRuleSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature) : Type v :=
  CheckedSatisfactionList
      (TargetJudgmentSatisfaction interpretation)
      (constitutedPremises code) →
    TargetJudgmentSatisfaction interpretation
      (constitutedConclusion code)

/-- Transport a source-rule correction along exact equality of its closed
rule code. -/
def transportSourceRuleSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {left right : K1pRuleCode theory.signature}
    (exact : left = right) :
    K1pSourceRuleSatisfaction interpretation left →
      K1pSourceRuleSatisfaction interpretation right :=
  exact ▸ id

/-- Transport a target-rule correction along exact equality of its closed
constituted rule code. -/
def transportTargetRuleSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {left right : K1pConstitutedRuleCode theory.signature}
    (exact : left = right) :
    K1pTargetRuleSatisfaction interpretation left →
      K1pTargetRuleSatisfaction interpretation right :=
  exact ▸ id

theorem transportSourceRuleSatisfaction_apply
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {left right : K1pRuleCode theory.signature}
    (exact : left = right)
    (sound : K1pSourceRuleSatisfaction interpretation left)
    (premises : CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation) right.premises) :
    transportSourceRuleSatisfaction interpretation exact sound premises =
      transportCheckedSatisfaction
        (congrArg K1pRuleCode.conclusion exact)
        (sound
          (CheckedSatisfactionList.transport
            (congrArg K1pRuleCode.premises exact).symm premises)) := by
  cases exact
  rfl

theorem transportTargetRuleSatisfaction_apply
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {left right : K1pConstitutedRuleCode theory.signature}
    (exact : left = right)
    (sound : K1pTargetRuleSatisfaction interpretation left)
    (premises : CheckedSatisfactionList
      (TargetJudgmentSatisfaction interpretation)
      (constitutedPremises right)) :
    transportTargetRuleSatisfaction interpretation exact sound premises =
      transportCheckedSatisfaction
        (congrArg constitutedConclusion exact)
        (sound
          (CheckedSatisfactionList.transport
            (congrArg constitutedPremises exact).symm premises)) := by
  cases exact
  rfl

/-- Exact ordered source-to-target satisfaction transport. -/
def constituteSatisfactionListTransport
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgments : List (K1pJudgment theory.signature)) :
    ExactTypeTransport
      (CheckedSatisfactionList
        (SourceJudgmentSatisfaction interpretation) judgments)
      (CheckedSatisfactionList
        (TargetJudgmentSatisfaction interpretation)
        (judgments.map constituteJudgment)) :=
  CheckedSatisfactionList.exactReindex constituteJudgment
    (constituteJudgmentSatisfactionTransport interpretation) judgments

/-- Exact ordered target-to-source satisfaction transport. -/
def projectSatisfactionListTransport
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgments : List (K1pConstitutedJudgment theory.signature)) :
    ExactTypeTransport
      (CheckedSatisfactionList
        (TargetJudgmentSatisfaction interpretation) judgments)
      (CheckedSatisfactionList
        (SourceJudgmentSatisfaction interpretation)
        (judgments.map projectJudgment)) :=
  CheckedSatisfactionList.exactReindex projectJudgment
    (projectJudgmentSatisfactionTransport interpretation) judgments

/-- Exact returned source indices for an ordered constituted judgment list. -/
theorem projectConstituteJudgmentListExact
    {signature : K1pBindingSignature} :
    (judgments : List (K1pJudgment signature)) →
      (judgments.map constituteJudgment).map projectJudgment = judgments
  | [] => rfl
  | head :: tail =>
      CheckedSatisfactionList.consEquality
        (project_constituteJudgment head)
        (projectConstituteJudgmentListExact tail)

/-- Exact returned target indices for an ordered projected judgment list. -/
theorem constituteProjectJudgmentListExact
    {signature : K1pBindingSignature} :
    (judgments : List (K1pConstitutedJudgment signature)) →
      (judgments.map projectJudgment).map constituteJudgment = judgments
  | [] => rfl
  | head :: tail =>
      CheckedSatisfactionList.consEquality
        (constitute_projectJudgment head)
        (constituteProjectJudgmentListExact tail)

theorem project_constituteSatisfactionList
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory) :
    (judgments : List (K1pJudgment theory.signature)) →
    (witnesses : CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation) judgments) →
    CheckedSatisfactionList.transport
        (projectConstituteJudgmentListExact judgments)
        ((projectSatisfactionListTransport interpretation
          (judgments.map constituteJudgment)).forward
          ((constituteSatisfactionListTransport interpretation
            judgments).forward witnesses)) =
      witnesses
  | [], witnesses => by
      cases witnesses
      rfl
  | head :: tail, witnesses => by
      cases witnesses with
      | mk headWitness tailWitness =>
          dsimp only [List.map, constituteSatisfactionListTransport,
            projectSatisfactionListTransport,
            CheckedSatisfactionList.exactReindex]
          let combined : CheckedSatisfactionList
              (SourceJudgmentSatisfaction interpretation)
              (projectJudgment (constituteJudgment head) ::
                (tail.map constituteJudgment).map projectJudgment) :=
            (((projectJudgmentSatisfactionTransport interpretation
                (constituteJudgment head)).forward
                ((constituteJudgmentSatisfactionTransport interpretation
                  head).forward headWitness)),
              (projectSatisfactionListTransport interpretation
                (tail.map constituteJudgment)).forward
                ((constituteSatisfactionListTransport interpretation
                  tail).forward tailWitness))
          change
            CheckedSatisfactionList.transport
                (CheckedSatisfactionList.consEquality
                  (project_constituteJudgment head)
                  (projectConstituteJudgmentListExact tail))
                combined =
              (headWitness, tailWitness)
          rw [CheckedSatisfactionList.transport_consEquality
            (Satisfaction := SourceJudgmentSatisfaction interpretation)
            (project_constituteJudgment head)
            (projectConstituteJudgmentListExact tail) combined]
          dsimp only [combined]
          apply Prod.ext
          · dsimp only [Prod.fst]
            change
              transportCheckedSatisfaction
                  (project_constituteJudgment head)
                  ((projectJudgmentSatisfactionTransport interpretation
                    (constituteJudgment head)).forward
                    ((constituteJudgmentSatisfactionTransport interpretation
                      head).forward headWitness)) =
                headWitness
            exact project_constituteJudgmentSatisfaction
              interpretation head headWitness
          · dsimp only [Prod.snd]
            exact project_constituteSatisfactionList interpretation
              tail tailWitness

theorem constitute_projectSatisfactionList
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory) :
    (judgments : List (K1pConstitutedJudgment theory.signature)) →
    (witnesses : CheckedSatisfactionList
      (TargetJudgmentSatisfaction interpretation) judgments) →
    CheckedSatisfactionList.transport
        (constituteProjectJudgmentListExact judgments)
        ((constituteSatisfactionListTransport interpretation
          (judgments.map projectJudgment)).forward
          ((projectSatisfactionListTransport interpretation
            judgments).forward witnesses)) =
      witnesses
  | [], witnesses => by
      cases witnesses
      rfl
  | head :: tail, witnesses => by
      cases witnesses with
      | mk headWitness tailWitness =>
          dsimp only [List.map, constituteSatisfactionListTransport,
            projectSatisfactionListTransport,
            CheckedSatisfactionList.exactReindex]
          let combined : CheckedSatisfactionList
              (TargetJudgmentSatisfaction interpretation)
              (constituteJudgment (projectJudgment head) ::
                (tail.map projectJudgment).map constituteJudgment) :=
            (((constituteJudgmentSatisfactionTransport interpretation
                (projectJudgment head)).forward
                ((projectJudgmentSatisfactionTransport interpretation
                  head).forward headWitness)),
              (constituteSatisfactionListTransport interpretation
                (tail.map projectJudgment)).forward
                ((projectSatisfactionListTransport interpretation
                  tail).forward tailWitness))
          change
            CheckedSatisfactionList.transport
                (CheckedSatisfactionList.consEquality
                  (constitute_projectJudgment head)
                  (constituteProjectJudgmentListExact tail))
                combined =
              (headWitness, tailWitness)
          rw [CheckedSatisfactionList.transport_consEquality
            (Satisfaction := TargetJudgmentSatisfaction interpretation)
            (constitute_projectJudgment head)
            (constituteProjectJudgmentListExact tail) combined]
          dsimp only [combined]
          apply Prod.ext
          · dsimp only [Prod.fst]
            change
              transportCheckedSatisfaction
                  (constitute_projectJudgment head)
                  ((constituteJudgmentSatisfactionTransport interpretation
                    (projectJudgment head)).forward
                    ((projectJudgmentSatisfactionTransport interpretation
                      head).forward headWitness)) =
                headWitness
            exact constitute_projectJudgmentSatisfaction
              interpretation head headWitness
          · dsimp only [Prod.snd]
            exact constitute_projectSatisfactionList interpretation
              tail tailWitness

/-- All premise-list transports occurring when a constituted source rule is
projected return the exact received ordered source witnesses. -/
theorem sourceRulePremisesReturn
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pRuleCode theory.signature)
    (witnesses : CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation) code.premises) :
    let targetPremises := CheckedSatisfactionList.transport
      (premises_constituteRuleCode code).symm
      ((constituteSatisfactionListTransport interpretation
        code.premises).forward witnesses)
    let projectedPremises :=
      (projectSatisfactionListTransport interpretation
        (constitutedPremises (constituteRuleCode code))).forward
        targetPremises
    let atReturnedCode := CheckedSatisfactionList.transport
      (premises_projectRuleCode (constituteRuleCode code))
      projectedPremises
    CheckedSatisfactionList.transport
        (congrArg K1pRuleCode.premises
          (project_constituteRuleCode code))
        atReturnedCode = witnesses := by
  let constitutedExact := premises_constituteRuleCode code
  let projectedExact := premises_projectRuleCode (constituteRuleCode code)
  let returnedExact := congrArg K1pRuleCode.premises
    (project_constituteRuleCode code)
  let constitutedWitnesses :=
    (constituteSatisfactionListTransport interpretation
      code.premises).forward witnesses
  change
    CheckedSatisfactionList.transport returnedExact
        (CheckedSatisfactionList.transport projectedExact
          ((projectSatisfactionListTransport interpretation
            (constitutedPremises (constituteRuleCode code))).forward
            (CheckedSatisfactionList.transport constitutedExact.symm
              constitutedWitnesses))) = witnesses
  unfold projectSatisfactionListTransport
  rw [CheckedSatisfactionList.exactReindex_forward_transport]
  rw [CheckedSatisfactionList.transport_trans]
  rw [CheckedSatisfactionList.transport_trans]
  let totalExact :=
    ((congrArg (List.map projectJudgment) constitutedExact.symm).trans
      projectedExact).trans returnedExact
  have pathExact :
      totalExact = projectConstituteJudgmentListExact code.premises :=
    Subsingleton.elim _ _
  change
    CheckedSatisfactionList.transport totalExact
        ((projectSatisfactionListTransport interpretation
          (code.premises.map constituteJudgment)).forward
          constitutedWitnesses) = witnesses
  rw [pathExact]
  exact project_constituteSatisfactionList interpretation
    code.premises witnesses

/-- The conclusion transports of the same source-rule return reduce to the
backward/forward law of the exact constituted judgment transport. -/
theorem sourceRuleConclusionReturn
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pRuleCode theory.signature)
    (witness : SourceJudgmentSatisfaction interpretation code.conclusion) :
    let atReturnedCode := transportCheckedSatisfaction
      (congrArg K1pRuleCode.conclusion
        (project_constituteRuleCode code)).symm witness
    let atProjectedConclusion := transportCheckedSatisfaction
      (conclusion_projectRuleCode (constituteRuleCode code)).symm
      atReturnedCode
    let targetConclusion :=
      (projectJudgmentSatisfactionTransport interpretation
        (constitutedConclusion (constituteRuleCode code))).backward
        atProjectedConclusion
    let atConstitutedConclusion := transportCheckedSatisfaction
      (conclusion_constituteRuleCode code) targetConclusion
    (constituteJudgmentSatisfactionTransport interpretation
      code.conclusion).backward atConstitutedConclusion = witness := by
  let returnedExact := congrArg K1pRuleCode.conclusion
    (project_constituteRuleCode code)
  let projectedExact := conclusion_projectRuleCode (constituteRuleCode code)
  let targetExact := constitute_projectJudgment
    (constitutedConclusion (constituteRuleCode code))
  let constitutedExact := conclusion_constituteRuleCode code
  let sourcePath := returnedExact.symm.trans projectedExact.symm
  let targetPath :=
    ((congrArg constituteJudgment sourcePath).trans targetExact).trans
      constitutedExact
  dsimp only
  unfold projectJudgmentSatisfactionTransport
  dsimp only [ExactTypeTransport.reverse, ExactTypeTransport.compose]
  rw [exactTypeTransportOfEquality_forward]
  change
    (constituteJudgmentSatisfactionTransport interpretation
      code.conclusion).backward
      (transportCheckedSatisfaction constitutedExact
        (transportCheckedSatisfaction targetExact
          ((constituteJudgmentSatisfactionTransport interpretation
            (projectJudgment
              (constitutedConclusion (constituteRuleCode code)))).forward
            (transportCheckedSatisfaction projectedExact.symm
              (transportCheckedSatisfaction returnedExact.symm witness))))) =
      witness
  rw [transportCheckedSatisfaction_trans
    returnedExact.symm projectedExact.symm]
  rw [constituteJudgmentSatisfaction_natural]
  rw [transportCheckedSatisfaction_trans
    (congrArg constituteJudgment sourcePath) targetExact]
  rw [transportCheckedSatisfaction_trans
    ((congrArg constituteJudgment sourcePath).trans targetExact)
    constitutedExact]
  have pathExact : targetPath = rfl := Subsingleton.elim _ _
  change
    (constituteJudgmentSatisfactionTransport interpretation
      code.conclusion).backward
      (transportCheckedSatisfaction targetPath
        ((constituteJudgmentSatisfactionTransport interpretation
          code.conclusion).forward witness)) = witness
  rw [pathExact]
  exact (constituteJudgmentSatisfactionTransport interpretation
    code.conclusion).forwardBackward witness

/-- The premise witnesses produced by projecting a target rule and then
reconstituting its projected rule return the target premise witnesses
calculated by the exact inverse projection. -/
theorem targetRulePremisesReturn
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature)
    (sourcePremises : CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation)
      (projectRuleCode code).premises) :
    let atMappedPremises := CheckedSatisfactionList.transport
      (premises_projectRuleCode code).symm sourcePremises
    let targetPremises :=
      (projectSatisfactionListTransport interpretation
        (constitutedPremises code)).backward atMappedPremises
    let constitutedSourcePremises :=
      (constituteSatisfactionListTransport interpretation
        (projectRuleCode code).premises).forward sourcePremises
    let atReturnedRule := CheckedSatisfactionList.transport
      (premises_constituteRuleCode (projectRuleCode code)).symm
      constitutedSourcePremises
    let atTargetRule := CheckedSatisfactionList.transport
      (congrArg constitutedPremises
        (constitute_projectRuleCode code)) atReturnedRule
    atTargetRule = targetPremises := by
  let projectedExact := premises_projectRuleCode code
  let constitutedExact := premises_constituteRuleCode (projectRuleCode code)
  let returnedExact := congrArg constitutedPremises
    (constitute_projectRuleCode code)
  let projectionTransport :=
    projectSatisfactionListTransport interpretation
      (constitutedPremises code)
  let atMappedPremises := CheckedSatisfactionList.transport
    projectedExact.symm sourcePremises
  let targetPremises := projectionTransport.backward atMappedPremises
  have projectedReturn :
      projectionTransport.forward targetPremises = atMappedPremises :=
    projectionTransport.backwardForward atMappedPremises
  have sourceReturn :
      CheckedSatisfactionList.transport projectedExact
          (projectionTransport.forward targetPremises) = sourcePremises := by
    rw [projectedReturn]
    exact CheckedSatisfactionList.transport_forward_reverse
      projectedExact sourcePremises
  let constitutedFromTarget :=
    (constituteSatisfactionListTransport interpretation
      ((constitutedPremises code).map projectJudgment)).forward
      (projectionTransport.forward targetPremises)
  change
    CheckedSatisfactionList.transport returnedExact
        (CheckedSatisfactionList.transport constitutedExact.symm
          ((constituteSatisfactionListTransport interpretation
            (projectRuleCode code).premises).forward sourcePremises)) =
      targetPremises
  rw [← sourceReturn]
  unfold constituteSatisfactionListTransport
  rw [CheckedSatisfactionList.exactReindex_forward_transport]
  rw [CheckedSatisfactionList.transport_trans]
  rw [CheckedSatisfactionList.transport_trans]
  let totalExact :=
    ((congrArg (List.map constituteJudgment) projectedExact).trans
      constitutedExact.symm).trans returnedExact
  have pathExact :
      totalExact =
        constituteProjectJudgmentListExact (constitutedPremises code) :=
    Subsingleton.elim _ _
  change
    CheckedSatisfactionList.transport totalExact constitutedFromTarget =
      targetPremises
  rw [pathExact]
  exact constitute_projectSatisfactionList interpretation
    (constitutedPremises code) targetPremises

/-- The two exact routes from a target conclusion to the conclusion of its
projected source rule coincide after the retained target reconstruction is
consumed. -/
theorem targetRuleConclusionReturn
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature)
    (witness : TargetJudgmentSatisfaction interpretation
      (constitutedConclusion code)) :
    (constituteJudgmentSatisfactionTransport interpretation
      (projectRuleCode code).conclusion).backward
        (transportCheckedSatisfaction
          (conclusion_constituteRuleCode (projectRuleCode code))
          (transportCheckedSatisfaction
            (congrArg constitutedConclusion
              (constitute_projectRuleCode code)).symm witness)) =
      transportCheckedSatisfaction
        (conclusion_projectRuleCode code)
        ((projectJudgmentSatisfactionTransport interpretation
          (constitutedConclusion code)).forward witness) := by
  let conclusionTransport := constituteJudgmentSatisfactionTransport
    interpretation (projectRuleCode code).conclusion
  apply Function.LeftInverse.injective conclusionTransport.forwardBackward
  rw [conclusionTransport.backwardForward]
  rw [constituteJudgmentSatisfaction_natural]
  rw [transportCheckedSatisfaction_trans]
  have reconstitutedBackward :
      (constituteJudgmentSatisfactionTransport interpretation
        (projectJudgment (constitutedConclusion code))).forward
          ((projectJudgmentSatisfactionTransport interpretation
            (constitutedConclusion code)).forward witness) =
        transportCheckedSatisfaction
          (constitute_projectJudgment (constitutedConclusion code)).symm
          witness := by
    let reconstituted :=
      (constituteJudgmentSatisfactionTransport interpretation
        (projectJudgment (constitutedConclusion code))).forward
          ((projectJudgmentSatisfactionTransport interpretation
            (constitutedConclusion code)).forward witness)
    calc
      reconstituted =
          transportCheckedSatisfaction
            (constitute_projectJudgment
              (constitutedConclusion code)).symm
            (transportCheckedSatisfaction
              (constitute_projectJudgment (constitutedConclusion code))
              reconstituted) := by
                exact (transportCheckedSatisfaction_reverse_forward
                  (constitute_projectJudgment (constitutedConclusion code))
                  reconstituted).symm
      _ = transportCheckedSatisfaction
            (constitute_projectJudgment
              (constitutedConclusion code)).symm witness := by
          rw [constitute_projectJudgmentSatisfaction]
  rw [reconstitutedBackward]
  rw [transportCheckedSatisfaction_trans]

/-- Transport a source rule satisfaction to its constituted target rule. -/
def constituteRuleSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pRuleCode theory.signature) :
    K1pSourceRuleSatisfaction interpretation code →
      K1pTargetRuleSatisfaction interpretation (constituteRuleCode code) :=
  fun sourceSound targetPremises =>
    let atMappedPremises := CheckedSatisfactionList.transport
      (premises_constituteRuleCode code) targetPremises
    let sourcePremises :=
      (constituteSatisfactionListTransport interpretation
        (K1pRuleCode.premises code)).backward atMappedPremises
    let sourceConclusion := sourceSound sourcePremises
    let targetConclusion :=
      (constituteJudgmentSatisfactionTransport interpretation
        (K1pRuleCode.conclusion code)).forward sourceConclusion
    transportCheckedSatisfaction
      (conclusion_constituteRuleCode code).symm targetConclusion

/-- Transport a target rule satisfaction to its projected source rule. -/
def projectRuleSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature) :
    K1pTargetRuleSatisfaction interpretation code →
      K1pSourceRuleSatisfaction interpretation (projectRuleCode code) :=
  fun targetSound sourcePremises =>
    let atMappedPremises := CheckedSatisfactionList.transport
      (premises_projectRuleCode code).symm sourcePremises
    let targetPremises :=
      (projectSatisfactionListTransport interpretation
        (constitutedPremises code)).backward atMappedPremises
    let targetConclusion := targetSound targetPremises
    let projectedConclusion :=
      (projectJudgmentSatisfactionTransport interpretation
        (constitutedConclusion code)).forward targetConclusion
    transportCheckedSatisfaction
      (conclusion_projectRuleCode code) projectedConclusion

/-- Transport a source satisfaction of the projected rule to the received
target rule. -/
def extendProjectedRuleSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature) :
    K1pSourceRuleSatisfaction interpretation (projectRuleCode code) →
      K1pTargetRuleSatisfaction interpretation code :=
  fun sourceSound targetPremises =>
    let projectedPremises :=
      (projectSatisfactionListTransport interpretation
        (constitutedPremises code)).forward targetPremises
    let sourcePremises := CheckedSatisfactionList.transport
      (premises_projectRuleCode code) projectedPremises
    let sourceConclusion := sourceSound sourcePremises
    let atProjectedConclusion := transportCheckedSatisfaction
      (conclusion_projectRuleCode code).symm sourceConclusion
    (projectJudgmentSatisfactionTransport interpretation
      (constitutedConclusion code)).backward atProjectedConclusion

/-- Reflect a satisfaction of a constituted source rule back to that source
rule. -/
def reflectConstitutedRuleSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pRuleCode theory.signature) :
    K1pTargetRuleSatisfaction interpretation (constituteRuleCode code) →
      K1pSourceRuleSatisfaction interpretation code :=
  fun targetSound sourcePremises =>
    let mappedPremises :=
      (constituteSatisfactionListTransport interpretation
        (K1pRuleCode.premises code)).forward sourcePremises
    let targetPremises := CheckedSatisfactionList.transport
      (premises_constituteRuleCode code).symm mappedPremises
    let targetConclusion := targetSound targetPremises
    let atConstitutedConclusion := transportCheckedSatisfaction
      (conclusion_constituteRuleCode code) targetConclusion
    (constituteJudgmentSatisfactionTransport interpretation
      (K1pRuleCode.conclusion code)).backward atConstitutedConclusion

/-- Reflecting the exact returned target correction agrees pointwise with
projecting the received target correction. -/
theorem reflect_transportTargetRuleSatisfaction_at
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature)
    (sound : K1pTargetRuleSatisfaction interpretation code)
    (premises : CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation)
      (projectRuleCode code).premises) :
    reflectConstitutedRuleSatisfaction interpretation (projectRuleCode code)
        (transportTargetRuleSatisfaction interpretation
          (constitute_projectRuleCode code).symm sound)
        premises =
      projectRuleSatisfaction interpretation code sound premises := by
  unfold reflectConstitutedRuleSatisfaction projectRuleSatisfaction
  dsimp only
  rw [transportTargetRuleSatisfaction_apply]
  rw [targetRulePremisesReturn]
  rw [targetRuleConclusionReturn]

/-- Projection consumes the exact projected premise family calculated from
the received target premises and returns the projected target conclusion. -/
theorem projectRuleSatisfaction_atExactPremises
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature)
    (sound : K1pTargetRuleSatisfaction interpretation code)
    (premises : CheckedSatisfactionList
      (TargetJudgmentSatisfaction interpretation)
      (constitutedPremises code)) :
    projectRuleSatisfaction interpretation code sound
        (CheckedSatisfactionList.transport
          (premises_projectRuleCode code)
          ((projectSatisfactionListTransport interpretation
            (constitutedPremises code)).forward premises)) =
      transportCheckedSatisfaction
        (conclusion_projectRuleCode code)
        ((projectJudgmentSatisfactionTransport interpretation
          (constitutedConclusion code)).forward (sound premises)) := by
  unfold projectRuleSatisfaction
  dsimp only
  rw [CheckedSatisfactionList.transport_reverse_forward]
  rw [(projectSatisfactionListTransport interpretation
    (constitutedPremises code)).forwardBackward]

/-- Reflection after canonical extension of a correction transported from the
returned source code consumes the exact premise and conclusion return laws. -/
theorem reflect_extendConstitutedRuleSatisfaction_at
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pRuleCode theory.signature)
    (sound : K1pSourceRuleSatisfaction interpretation code)
    (premises : CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation) code.premises) :
    reflectConstitutedRuleSatisfaction interpretation code
        (extendProjectedRuleSatisfaction interpretation
          (constituteRuleCode code)
          (transportSourceRuleSatisfaction interpretation
            (project_constituteRuleCode code).symm sound))
        premises = sound premises := by
  unfold reflectConstitutedRuleSatisfaction
    extendProjectedRuleSatisfaction
  dsimp only
  rw [transportSourceRuleSatisfaction_apply]
  rw [sourceRulePremisesReturn]
  rw [sourceRuleConclusionReturn]

/-- Canonical extension of the returned source correction agrees pointwise
with direct constitution of that correction. -/
theorem extend_constitutedRuleSatisfaction_at
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (code : K1pRuleCode theory.signature)
    (sound : K1pSourceRuleSatisfaction interpretation code)
    (premises : CheckedSatisfactionList
      (SourceJudgmentSatisfaction interpretation) code.premises) :
    extendProjectedRuleSatisfaction interpretation (constituteRuleCode code)
        (transportSourceRuleSatisfaction interpretation
          (project_constituteRuleCode code).symm sound)
        (CheckedSatisfactionList.transport
          (premises_constituteRuleCode code).symm
          ((constituteSatisfactionListTransport interpretation
            code.premises).forward premises)) =
      transportCheckedSatisfaction
        (conclusion_constituteRuleCode code).symm
        ((constituteJudgmentSatisfactionTransport interpretation
          code.conclusion).forward (sound premises)) := by
  let conclusionTransport :=
    constituteJudgmentSatisfactionTransport interpretation code.conclusion
  have targetIndexInjective : Function.Injective
      (transportCheckedSatisfaction
        (Satisfaction := TargetJudgmentSatisfaction interpretation)
        (conclusion_constituteRuleCode code)) := by
    intro left right exact
    calc
      left = transportCheckedSatisfaction
          (conclusion_constituteRuleCode code).symm
          (transportCheckedSatisfaction
            (conclusion_constituteRuleCode code) left) := by
              exact (transportCheckedSatisfaction_reverse_forward
                (conclusion_constituteRuleCode code) left).symm
      _ = transportCheckedSatisfaction
          (conclusion_constituteRuleCode code).symm
          (transportCheckedSatisfaction
            (conclusion_constituteRuleCode code) right) := by
              exact congrArg
                (transportCheckedSatisfaction
                  (conclusion_constituteRuleCode code).symm) exact
      _ = right := transportCheckedSatisfaction_reverse_forward
        (conclusion_constituteRuleCode code) right
  apply targetIndexInjective
  apply Function.LeftInverse.injective conclusionTransport.backwardForward
  unfold extendProjectedRuleSatisfaction
  dsimp only
  rw [transportSourceRuleSatisfaction_apply]
  rw [sourceRulePremisesReturn]
  rw [sourceRuleConclusionReturn]
  rw [transportCheckedSatisfaction_forward_reverse]
  rw [conclusionTransport.forwardBackward]

/-- A source model whose satisfaction is calculated from exact source
formations. -/
structure K1pSourceModel
    (theory : ReconstructibleTheory) where
  interpretation : K1pInterpretation.{v} theory
  ruleSound :
    (rule : theory.ruleSystem.Rule) →
      K1pSourceRuleSatisfaction interpretation
        (theory.ruleSystem.encodeRule rule)

/-- A target model whose satisfaction is calculated from retained constituted
formations. -/
structure K1pTargetModel
    (theory : ReconstructibleTheory) where
  interpretation : K1pInterpretation.{v} theory
  ruleSound :
    (rule : (k1pConstitutedRuleSystem theory.signature).Rule) →
      K1pTargetRuleSatisfaction interpretation
        ((k1pConstitutedRuleSystem theory.signature).encodeRule rule)

namespace K1pSourceModel

/-- The correction of the canonical accepted rule calculated from a closed
source code. -/
def ruleCodeSound
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    (code : K1pRuleCode theory.signature) :
    K1pSourceRuleSatisfaction model.interpretation code :=
  model.ruleSound (K1pChecking.acceptedRule theory.signature code)

def toCheckedRuleModel
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory) :
    CheckedRuleModel.{v} theory.ruleSystem where
  Satisfaction := SourceJudgmentSatisfaction model.interpretation
  ruleSound := model.ruleSound

end K1pSourceModel

namespace K1pTargetModel

/-- The correction of the canonical accepted rule calculated from a closed
target code. -/
def ruleCodeSound
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    (code : K1pConstitutedRuleCode theory.signature) :
    K1pTargetRuleSatisfaction model.interpretation code :=
  model.ruleSound
    (K1pConstitutedChecking.acceptedRule theory.signature code)

def toCheckedRuleModel
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory) :
    CheckedRuleModel.{v}
      (k1pConstitutedRuleSystem theory.signature) where
  Satisfaction := TargetJudgmentSatisfaction model.interpretation
  ruleSound := model.ruleSound

end K1pTargetModel

theorem transportSourceAcceptedRuleSatisfaction_ruleSound
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {left right : theory.ruleSystem.Rule}
    (exact : left = right) :
    transportSourceRuleSatisfaction model.interpretation
        (congrArg theory.ruleSystem.encodeRule exact)
        (model.ruleSound left) =
      model.ruleSound right := by
  cases exact
  rfl

theorem transportTargetAcceptedRuleSatisfaction_ruleSound
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    {left right : (k1pConstitutedRuleSystem theory.signature).Rule}
    (exact : left = right) :
    transportTargetRuleSatisfaction model.interpretation
        (congrArg
          (k1pConstitutedRuleSystem theory.signature).encodeRule exact)
        (model.ruleSound left) =
      model.ruleSound right := by
  cases exact
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSourceRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTargetRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.transportSourceRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.transportTargetRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.transportSourceRuleSatisfaction_apply
#print axioms ConstitutiveSearch.TheoryReconstruction.transportTargetRuleSatisfaction_apply
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteSatisfactionListTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.projectSatisfactionListTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.projectConstituteJudgmentListExact
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteProjectJudgmentListExact
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteSatisfactionList
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectSatisfactionList
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceRulePremisesReturn
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceRuleConclusionReturn
#print axioms ConstitutiveSearch.TheoryReconstruction.targetRulePremisesReturn
#print axioms ConstitutiveSearch.TheoryReconstruction.targetRuleConclusionReturn
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.projectRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.extendProjectedRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectConstitutedRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.reflect_transportTargetRuleSatisfaction_at
#print axioms ConstitutiveSearch.TheoryReconstruction.projectRuleSatisfaction_atExactPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.reflect_extendConstitutedRuleSatisfaction_at
#print axioms ConstitutiveSearch.TheoryReconstruction.extend_constitutedRuleSatisfaction_at
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSourceModel
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTargetModel
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSourceModel.ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTargetModel.ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSourceModel.toCheckedRuleModel
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTargetModel.toCheckedRuleModel
#print axioms ConstitutiveSearch.TheoryReconstruction.transportSourceAcceptedRuleSatisfaction_ruleSound
#print axioms ConstitutiveSearch.TheoryReconstruction.transportTargetAcceptedRuleSatisfaction_ruleSound
/- AXIOM_AUDIT_END -/
