import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaNodes

/-!
# Executable-node indicator for the closed beta reference

This module selects exactly the source and target nodes already produced by
the certified closed beta reduction.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceExecutableIndicator
    (node : ExecutedTypedNode referenceTheory referenceBetaHistory) : Bool :=
  twoNodeExecutableIndicator referenceSourceExecutedNode
    referenceTargetExecutedNode node

theorem referenceSourceExecutable :
    referenceExecutableIndicator referenceSourceExecutedNode = true := by
  exact twoNodeExecutableIndicator_left _ _

theorem referenceTargetExecutable :
    referenceExecutableIndicator referenceTargetExecutedNode = true := by
  exact twoNodeExecutableIndicator_right _ _

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableIndicator
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceExecutable
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetExecutable
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
