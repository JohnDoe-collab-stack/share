import ConstitutiveCircularity.TheoryBridge.ReductionOperationalImage

/-!
# Canonical grouping of produced beta reductions

Both sides are first produced by the same operational image. Their target
convergence is derived from their two exact beta payloads and an equality of
the targets calculated from those payloads. The common-payload constructor is
retained as the reflexive special case. The grouping cannot construct,
replace, or reclassify either internal beta-equality derivation from a bare
equality of targets.
-/

open ConstitutiveSearch
open ConstitutiveSearch.ConstitutiveGrouping

structure ReductionGrouping
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (leftProfile rightProfile : ReductionProfile theory history) : Type where
  private mk ::
  grouping :
    ExecutedOperationalGrouping (reductionOperationalImage theory history)
  leftExact :
    grouping.left =
      (reductionOperationalImage theory history).produce leftProfile
  rightExact :
    grouping.right =
      (reductionOperationalImage theory history).produce rightProfile
  leftPayload : RawBetaRulePayload theory.signature
  rightPayload : RawBetaRulePayload theory.signature
  leftRuleExact :
    (history.nodeRule leftProfile.focusSlot).1 = .beta leftPayload
  rightRuleExact :
    (history.nodeRule rightProfile.focusSlot).1 = .beta rightPayload
  payloadTargetsConverge :
    ReductionProfile.targetOfBetaPayload (theory := theory) leftPayload =
      ReductionProfile.targetOfBetaPayload (theory := theory) rightPayload

def reductionGroupingOfConvergentPayloads
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (leftProfile rightProfile : ReductionProfile theory history)
    (leftPayload rightPayload : RawBetaRulePayload theory.signature)
    (leftRuleExact :
      (history.nodeRule leftProfile.focusSlot).1 = .beta leftPayload)
    (rightRuleExact :
      (history.nodeRule rightProfile.focusSlot).1 = .beta rightPayload)
    (payloadTargetsConverge :
      ReductionProfile.targetOfBetaPayload (theory := theory) leftPayload =
        ReductionProfile.targetOfBetaPayload (theory := theory) rightPayload) :
    ReductionGrouping theory leftProfile rightProfile :=
  let image := reductionOperationalImage theory history
  let left := image.produce leftProfile
  let right := image.produce rightProfile
  let targetsConverge :=
    ReductionProfile.targetsEqualOfConvergentBetaPayloads
      leftProfile rightProfile leftPayload rightPayload leftRuleExact
      rightRuleExact payloadTargetsConverge
  {
    grouping := {
      left := left
      right := right
      targetsConverge := targetsConverge
    }
    leftExact := rfl
    rightExact := rfl
    leftPayload := leftPayload
    rightPayload := rightPayload
    leftRuleExact := leftRuleExact
    rightRuleExact := rightRuleExact
    payloadTargetsConverge := payloadTargetsConverge
  }

def reductionGrouping
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (leftProfile rightProfile : ReductionProfile theory history)
    (commonPayload : RawBetaRulePayload theory.signature)
    (leftRuleExact :
      (history.nodeRule leftProfile.focusSlot).1 = .beta commonPayload)
    (rightRuleExact :
      (history.nodeRule rightProfile.focusSlot).1 = .beta commonPayload) :
    ReductionGrouping theory leftProfile rightProfile :=
  reductionGroupingOfConvergentPayloads theory leftProfile rightProfile
    commonPayload commonPayload leftRuleExact rightRuleExact rfl

namespace ReductionGrouping

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {leftProfile rightProfile : ReductionProfile theory history}

theorem leftSourceExact
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    bridge.grouping.left.source = leftProfile :=
  congrArg ProducedTargetOccurrence.source bridge.leftExact

theorem rightSourceExact
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    bridge.grouping.right.source = rightProfile :=
  congrArg ProducedTargetOccurrence.source bridge.rightExact

theorem leftTargetExact
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    bridge.grouping.left.target = leftProfile.target :=
  congrArg ProducedTargetOccurrence.target bridge.leftExact

theorem rightTargetExact
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    bridge.grouping.right.target = rightProfile.target :=
  congrArg ProducedTargetOccurrence.target bridge.rightExact

theorem targetsConverge
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    leftProfile.target = rightProfile.target :=
  bridge.leftTargetExact.symm.trans
    (bridge.grouping.targetsConverge.trans bridge.rightTargetExact)

theorem groupingConsumesCommonPayload
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    leftProfile.target = rightProfile.target :=
  ReductionProfile.targetsEqualOfConvergentBetaPayloads
    leftProfile rightProfile bridge.leftPayload bridge.rightPayload
    bridge.leftRuleExact bridge.rightRuleExact bridge.payloadTargetsConverge

theorem leftFocusSlotExact
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    bridge.grouping.left.source.focusSlot = leftProfile.focusSlot := by
  rw [bridge.leftSourceExact]

theorem rightFocusSlotExact
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    bridge.grouping.right.source.focusSlot = rightProfile.focusSlot := by
  rw [bridge.rightSourceExact]

theorem nontrivial
    (bridge : ReductionGrouping theory leftProfile rightProfile)
    (sourcesDistinct : leftProfile ≠ rightProfile) :
    NontrivialOperationalGrouping bridge.grouping where
  sourcesDistinct := by
    intro groupedSourcesEqual
    apply sourcesDistinct
    exact (bridge.leftSourceExact.symm.trans groupedSourcesEqual).trans
      bridge.rightSourceExact

end ReductionGrouping

/- AXIOM_AUDIT_BEGIN -/
#print axioms ReductionGrouping
#print axioms reductionGroupingOfConvergentPayloads
#print axioms reductionGrouping
#print axioms ReductionGrouping.leftSourceExact
#print axioms ReductionGrouping.rightSourceExact
#print axioms ReductionGrouping.leftTargetExact
#print axioms ReductionGrouping.rightTargetExact
#print axioms ReductionGrouping.targetsConverge
#print axioms ReductionGrouping.groupingConsumesCommonPayload
#print axioms ReductionGrouping.leftFocusSlotExact
#print axioms ReductionGrouping.rightFocusSlotExact
#print axioms ReductionGrouping.nontrivial
/- AXIOM_AUDIT_END -/
