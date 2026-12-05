import ConstitutiveCircularity.Reference.FinitaryDependent.ClosedBetaHistory

/-!
# Certified beta nodes of the closed reference history

This module constitutes the two beta-reduction views and nodes directly from
the stored closed history.  It is the common authority consumed independently
by the produced-separation application and by the executable-reduction
application; neither application depends on the other.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceLeftBetaView :
    BetaReductionView referenceTheory referenceBetaHistory
      referenceLeftBetaSlot :=
  betaReductionViewOfStoredTyping referenceTheory referenceBetaHistory
    referenceLeftBetaSlot ⟨referenceBetaPayload, referenceLeftBetaRuleExact⟩
    referenceLeftSourceHistorySlot referenceTargetHistorySlot
    referenceBetaSourceTyping referenceBetaTargetTyping
    referenceLeftSourceHistoryExact referenceTargetHistoryExact

def referenceRightBetaView :
    BetaReductionView referenceTheory referenceBetaHistory
      referenceRightBetaSlot :=
  betaReductionViewOfStoredTyping referenceTheory referenceBetaHistory
    referenceRightBetaSlot
    ⟨referenceSecondBetaPayload, referenceRightBetaRuleExact⟩
    referenceRightSourceHistorySlot referenceTargetHistorySlot
    referenceSecondBetaSourceTyping referenceSecondBetaTargetTyping
    referenceRightSourceHistoryExact referenceTargetHistoryExact

def referenceLeftBetaNode :
    BetaReductionNode referenceTheory referenceBetaHistory :=
  ⟨referenceLeftBetaSlot, referenceLeftBetaView⟩

def referenceRightBetaNode :
    BetaReductionNode referenceTheory referenceBetaHistory :=
  ⟨referenceRightBetaSlot, referenceRightBetaView⟩

theorem referenceLeftBetaContextExact :
    referenceLeftBetaView.context = referenceEmptyContext :=
  rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftBetaView
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightBetaView
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftBetaNode
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightBetaNode
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftBetaContextExact
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
