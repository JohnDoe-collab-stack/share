import ConstitutiveCircularity.Reference.FinitaryDependent.ClosedBetaNodes
import ConstitutiveCircularity.TheoryBridge.Continuation
import ConstitutiveCircularity.TheoryBridge.ProducedGroupingContinuationAdapter

/-!
# Produced beta separation in the independent finitary reference

The two stored beta occurrences of the closed reference history are consumed
as focused reduction profiles. Their exact productions, singleton
continuations, distinct terminal slot observations, and universal exact-memory
necessity are all derived from that same history.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

open ConstitutiveSearch
open ConstitutiveSearch.ConstitutiveGrouping
open ConstitutiveSearch.ContinuationSignatures
open StrongPerimetralTurning

def referenceProfileOfBetaNode
    (node : BetaReductionNode referenceTheory referenceBetaHistory) :
    ReductionProfile referenceTheory referenceBetaHistory :=
  let reduction :=
    certifiedReductionOccurrence referenceTheory referenceBetaHistory node
  ⟨node, reduction, reductionFocusReceipt reduction⟩

def referenceLeftProfile :
    ReductionProfile referenceTheory referenceBetaHistory :=
  referenceProfileOfBetaNode referenceLeftBetaNode

def referenceRightProfile :
    ReductionProfile referenceTheory referenceBetaHistory :=
  referenceProfileOfBetaNode referenceRightBetaNode

theorem referenceLeftProfileFocusSlotExact :
    referenceLeftProfile.focusSlot = referenceLeftBetaSlot :=
  rfl

theorem referenceRightProfileFocusSlotExact :
    referenceRightProfile.focusSlot = referenceRightBetaSlot :=
  rfl

theorem referenceLeftProfileRuleExact :
    (referenceBetaHistory.nodeRule referenceLeftProfile.focusSlot).1 =
      .beta referenceBetaPayload := by
  rw [referenceLeftProfileFocusSlotExact]
  exact referenceLeftBetaRuleExact

theorem referenceRightProfileRuleExact :
    (referenceBetaHistory.nodeRule referenceRightProfile.focusSlot).1 =
      .beta referenceSecondBetaPayload := by
  rw [referenceRightProfileFocusSlotExact]
  exact referenceRightBetaRuleExact

theorem referenceBetaPayloadTargetsConverge :
    ReductionProfile.targetOfBetaPayload
        (theory := referenceTheory) referenceBetaPayload =
      ReductionProfile.targetOfBetaPayload
        (theory := referenceTheory) referenceSecondBetaPayload :=
  rfl

theorem referenceBetaHistorySlotsDistinct :
    referenceLeftBetaSlot ≠ referenceRightBetaSlot := by
  have baseLt : referenceFirstBetaInSecondSlot.val <
      referenceSecondBetaSlot.val := by
    unfold referenceFirstBetaInSecondSlot referenceSecondBetaSlot
    rw [DerivationHistoryPrefixExtension.embedSlotVal]
    unfold referenceSecondBetaAppend appendReferenceStep
    rw [snocLastSlotVal]
    exact referenceFirstBetaSlot.isLt
  have leftVal : referenceLeftBetaSlot.val =
      referenceFirstBetaInSecondSlot.val := by
    calc
      referenceLeftBetaSlot.val = referenceFirstBetaInSymmetrySlot.val :=
        referenceRootExtension.embedSlotVal referenceFirstBetaInSymmetrySlot
      _ = referenceFirstBetaInSecondSlot.val :=
        referenceSymmetryExtension.embedSlotVal referenceFirstBetaInSecondSlot
  have rightVal : referenceRightBetaSlot.val =
      referenceSecondBetaSlot.val := by
    calc
      referenceRightBetaSlot.val = referenceSecondBetaInSymmetrySlot.val :=
        referenceRootExtension.embedSlotVal referenceSecondBetaInSymmetrySlot
      _ = referenceSecondBetaSlot.val :=
        referenceSymmetryExtension.embedSlotVal referenceSecondBetaSlot
  intro same
  have values := congrArg Fin.val same
  exact (Nat.ne_of_lt baseLt) (leftVal.symm.trans (values.trans rightVal))

theorem referenceBetaSlotsDistinct :
    referenceLeftProfile.focusSlot ≠ referenceRightProfile.focusSlot := by
  rw [referenceLeftProfileFocusSlotExact, referenceRightProfileFocusSlotExact]
  exact referenceBetaHistorySlotsDistinct

theorem referenceBetaProfilesDistinct :
    referenceLeftProfile ≠ referenceRightProfile := by
  intro same
  apply referenceBetaSlotsDistinct
  exact congrArg ReductionProfile.focusSlot same

def referenceReductionGrouping :
    ReductionGrouping referenceTheory referenceLeftProfile
      referenceRightProfile :=
  reductionGroupingOfConvergentPayloads referenceTheory referenceLeftProfile
    referenceRightProfile referenceBetaPayload referenceSecondBetaPayload
    referenceLeftProfileRuleExact referenceRightProfileRuleExact
    referenceBetaPayloadTargetsConverge

theorem referenceReductionGroupingNontrivial :
    NontrivialOperationalGrouping referenceReductionGrouping.grouping :=
  referenceReductionGrouping.nontrivial referenceBetaProfilesDistinct

def referenceProducedAlignment :
    ProducedGroupingContinuationAlignment referenceReductionGrouping :=
  producedGroupingContinuationAlignment referenceReductionGrouping

def referenceProducedSeparation :
    ProducedGroupingContinuationSeparation referenceProducedAlignment :=
  producedGroupingContinuationSeparation referenceProducedAlignment
    (by
      intro same
      apply referenceBetaSlotsDistinct
      exact
        ((profileProductionSlotExact
          referenceReductionGrouping.grouping.left.production).symm.trans
          same).trans
          (profileProductionSlotExact
            referenceReductionGrouping.grouping.right.production))

def referenceProducedOutcomeDisagreement :
    ProducedGroupingOutcomeDisagreement referenceProducedAlignment.semantics
      referenceReductionGrouping.grouping :=
  referenceProducedSeparation.outcomeDisagreement

theorem referenceProducedExactRepresentationNecessity :
    ExactRepresentationNecessity
      (producedContinuationContract referenceTheory referenceBetaHistory)
      (referenceProducedAlignment.semantics.occurrenceTerminal
        referenceReductionGrouping.grouping.left)
      (referenceProducedAlignment.semantics.occurrenceTerminal
        referenceReductionGrouping.grouping.right) :=
  referenceProducedSeparation.exactRepresentationNecessity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceProfileOfBetaNode
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftProfile
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightProfile
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftProfileFocusSlotExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightProfileFocusSlotExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftProfileRuleExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightProfileRuleExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaPayloadTargetsConverge
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaHistorySlotsDistinct
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaSlotsDistinct
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaProfilesDistinct
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceReductionGrouping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceReductionGroupingNontrivial
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceProducedAlignment
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceProducedSeparation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceProducedOutcomeDisagreement
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceProducedExactRepresentationNecessity
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
