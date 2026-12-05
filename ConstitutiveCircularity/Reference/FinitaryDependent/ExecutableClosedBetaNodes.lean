import ConstitutiveCircularity.Reference.FinitaryDependent.ClosedBetaNodes
import ConstitutiveCircularity.TheoryBridge.ModelOperationalAdequacy

/-!
# Executed nodes for the closed beta reference

This module exposes the certified reduction, its stored source and target
nodes, and the exact empty context shared by those nodes.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceExecutableReduction :
    CertifiedReductionOccurrence referenceTheory referenceBetaHistory
      referenceLeftBetaNode :=
  certifiedReductionOccurrence referenceTheory referenceBetaHistory
    referenceLeftBetaNode

theorem referenceExecutableReduction_canonical :
    referenceExecutableReduction =
      certifiedReductionOccurrence referenceTheory referenceBetaHistory
        referenceLeftBetaNode :=
  rfl

def referenceSourceExecutedNode :
    ExecutedTypedNode referenceTheory referenceBetaHistory :=
  referenceExecutableReduction.sourceExecutedNode

def referenceTargetExecutedNode :
    ExecutedTypedNode referenceTheory referenceBetaHistory :=
  referenceExecutableReduction.targetExecutedNode

theorem referenceEqualityContextExact :
    referenceExecutableReduction.equalityData.context.code =
      rawContextCode referenceEmptyContext := by
  exact referenceExecutableReduction.equalityContextCodeExact.trans
    (congrArg rawContextCode referenceLeftBetaContextExact)

def referenceSourceContextExact :
    SameFormedContext referenceSourceExecutedNode.typed.context
      referenceExecutableReduction.equalityData.context :=
  certifiedReductionSourceContextExact referenceSourceExecutedNode
    referenceExecutableReduction
    referenceExecutableReduction.sourceExecutedNode_slotExact

def referenceTargetContextExact :
    SameFormedContext referenceExecutableReduction.equalityData.context
      referenceTargetExecutedNode.typed.context :=
  certifiedReductionTargetContextExact referenceTargetExecutedNode
    referenceExecutableReduction
    referenceExecutableReduction.targetExecutedNode_slotExact

theorem referenceSourceContextCodeExact :
    referenceSourceExecutedNode.typed.context.code =
      rawContextCode referenceEmptyContext :=
  referenceSourceContextExact.contextCodeExact.trans
    referenceEqualityContextExact

theorem referenceTargetContextCodeExact :
    referenceTargetExecutedNode.typed.context.code =
      rawContextCode referenceEmptyContext :=
  referenceTargetContextExact.contextCodeExact.symm.trans
    referenceEqualityContextExact

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableReduction
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableReduction_canonical
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceExecutedNode
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetExecutedNode
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEqualityContextExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceContextExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetContextExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceContextCodeExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetContextCodeExact
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
