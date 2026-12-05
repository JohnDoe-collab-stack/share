import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaScope

/-!
# Executable target configuration for the closed beta reference

The target configuration consumes the stored target node and the exact
admission theorem exposed by the previously constituted executable scope.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceTargetConfiguration :
    Configuration referenceExecutableModel referenceExecutableScope :=
  ⟨⟨referenceTargetExecutedNode, by
    rw [referenceExecutableScope_indicator]
    exact referenceTargetExecutable⟩⟩

theorem referenceTargetConfiguration_node :
    referenceTargetConfiguration.node = referenceTargetExecutedNode :=
  rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetConfiguration
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetConfiguration_node
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
