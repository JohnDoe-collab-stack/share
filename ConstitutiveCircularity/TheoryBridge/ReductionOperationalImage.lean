import ConstitutiveCircularity.TheoryBridge.ReductionProfiles
import ConstitutiveCircularity.Grouping.Production

/-!
# Operational image of certified reductions

The target is only the contextualized code of the reduced term.  The dependent
production retains the certified reduction, the focused receipt, the exact
historical component, and the target typing.  Equal targets therefore express
code convergence without identifying proof-relevant derivations.
-/

open ConstitutiveSearch
open ConstitutiveSearch.ConstitutiveGrouping

def ReductionTarget (theory : FinitaryContextualTheory) : Type :=
  Sigma fun context : RawContextCode theory.signature =>
    RawTermCode theory.signature context

namespace ReductionProfile

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}

def target (profile : ReductionProfile theory history) :
    ReductionTarget theory :=
  ⟨rawContextCode profile.focusBetaNode.2.context,
    betaTargetTerm profile.focusBetaNode.2.body
      profile.focusBetaNode.2.argument⟩

def BetaReductionView.payload
    {slot : history.DerivationNode}
    (view : BetaReductionView theory history slot) :
    RawBetaRulePayload theory.signature where
  scope := view.scope
  context := view.context
  domain := view.domain
  codomain := view.codomain
  body := view.body
  argument := view.argument

def targetOfBetaPayload
    (payload : RawBetaRulePayload theory.signature) :
    ReductionTarget theory :=
  ⟨rawContextCode payload.context,
    betaTargetTerm payload.body payload.argument⟩

theorem targetsEqualOfCommonBetaPayload
    (left right : ReductionProfile theory history)
    (payload : RawBetaRulePayload theory.signature)
    (leftExact :
      (history.nodeRule left.focusSlot).1 = .beta payload)
    (rightExact :
      (history.nodeRule right.focusSlot).1 = .beta payload) :
    left.target = right.target := by
  have leftPayloadExact := RawRuleCode.beta.inj
    (left.focusBetaNode.2.ruleCodeExact.symm.trans leftExact)
  have rightPayloadExact := RawRuleCode.beta.inj
    (right.focusBetaNode.2.ruleCodeExact.symm.trans rightExact)
  exact
    (congrArg (targetOfBetaPayload (theory := theory)) leftPayloadExact).trans
      (congrArg (targetOfBetaPayload (theory := theory)) rightPayloadExact).symm

theorem targetsEqualOfConvergentBetaPayloads
    (left right : ReductionProfile theory history)
    (leftPayload rightPayload : RawBetaRulePayload theory.signature)
    (leftExact :
      (history.nodeRule left.focusSlot).1 = .beta leftPayload)
    (rightExact :
      (history.nodeRule right.focusSlot).1 = .beta rightPayload)
    (payloadTargetsConverge :
      targetOfBetaPayload (theory := theory) leftPayload =
        targetOfBetaPayload (theory := theory) rightPayload) :
    left.target = right.target := by
  have leftPayloadExact := RawRuleCode.beta.inj
    (left.focusBetaNode.2.ruleCodeExact.symm.trans leftExact)
  have rightPayloadExact := RawRuleCode.beta.inj
    (right.focusBetaNode.2.ruleCodeExact.symm.trans rightExact)
  exact
    (congrArg (targetOfBetaPayload (theory := theory)) leftPayloadExact).trans
      (payloadTargetsConverge.trans
        (congrArg (targetOfBetaPayload (theory := theory))
          rightPayloadExact).symm)

end ReductionProfile

structure ReductionProduction
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (profile : ReductionProfile theory history)
    (target : ReductionTarget theory) : Type where
  private mk ::
  reduction :
    CertifiedReductionOccurrence theory history profile.focusBetaNode
  provenance : ReductionFocusReceipt reduction
  componentExact :
    ((history.reductionProfiles theory).component profile
      profile.focusSlot).occurrence.1 = reduction.occurrence
  targetTyping :
    theory.toPresentation.Derivation
      (.hasType (rawContextCode profile.focusBetaNode.2.context)
        (betaTargetTerm profile.focusBetaNode.2.body
          profile.focusBetaNode.2.argument)
        (betaTargetType profile.focusBetaNode.2.codomain
          profile.focusBetaNode.2.argument))
  targetTypingExact : HEq targetTyping reduction.targetTyping
  targetExact : target = profile.target

def reductionProduction
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (profile : ReductionProfile theory history) :
    ReductionProduction theory profile profile.target :=
  {
    reduction := profile.focusReduction
    provenance := profile.focusReceipt
    componentExact := profile.focusExact
    targetTyping := profile.focusReduction.targetTyping
    targetTypingExact := HEq.rfl
    targetExact := rfl
  }

def reductionOperationalImage
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) :
    ProducedOperationalImage (history.reductionProfiles theory) where
  Target := ReductionTarget theory
  Production := ReductionProduction theory
  execute := fun profile =>
    ⟨profile.target, reductionProduction theory profile⟩

namespace ReductionProduction

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {profile : ReductionProfile theory history}
  {target : ReductionTarget theory}

theorem sourceOccurrenceExact
    (production : ReductionProduction theory profile target) :
    ((history.reductionProfiles theory).component profile
      profile.focusSlot).occurrence.1 = production.reduction.occurrence :=
  production.componentExact

theorem targetCodeExact
    (production : ReductionProduction theory profile target) :
    target = profile.target :=
  production.targetExact

end ReductionProduction

/- AXIOM_AUDIT_BEGIN -/
#print axioms ReductionTarget
#print axioms ReductionProfile.target
#print axioms ReductionProfile.BetaReductionView.payload
#print axioms ReductionProfile.targetOfBetaPayload
#print axioms ReductionProfile.targetsEqualOfCommonBetaPayload
#print axioms ReductionProfile.targetsEqualOfConvergentBetaPayloads
#print axioms ReductionProduction
#print axioms reductionProduction
#print axioms reductionOperationalImage
#print axioms ReductionProduction.sourceOccurrenceExact
#print axioms ReductionProduction.targetCodeExact
/- AXIOM_AUDIT_END -/
