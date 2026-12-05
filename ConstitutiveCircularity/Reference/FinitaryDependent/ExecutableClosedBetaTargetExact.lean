import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaNodes
import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaTargetConfiguration

/-!
# Exact executable target data for the closed beta reference

The target certificate consumes the canonical target occurrence already
stored by the certified beta reduction.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceTargetExactData :
    CertifiedReductionTargetExactData referenceTargetConfiguration
      referenceExecutableReduction :=
  canonicalCertifiedReductionTargetExactData referenceTargetConfiguration
    referenceExecutableReduction referenceExecutableReduction_canonical
    referenceTargetConfiguration_node

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetExactData
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
