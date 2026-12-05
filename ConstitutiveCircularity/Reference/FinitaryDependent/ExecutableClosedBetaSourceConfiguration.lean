import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaScope

/-!
# Executable source configuration for the closed beta reference

The source configuration consumes the stored source node and the exact
admission theorem exposed by the previously constituted executable scope.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceSourceConfiguration :
    Configuration referenceExecutableModel referenceExecutableScope :=
  ⟨⟨referenceSourceExecutedNode, by
    rw [referenceExecutableScope_indicator]
    exact referenceSourceExecutable⟩⟩

theorem referenceSourceConfiguration_node :
    referenceSourceConfiguration.node = referenceSourceExecutedNode :=
  rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceConfiguration
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceConfiguration_node
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
