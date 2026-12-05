import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaEnvironmentExact
import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaSourceExact
import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaTargetExact

/-!
# Certified executable closed beta reduction

This module performs the final assembly of source, target, context and
environment exactness data constituted in the preceding modules.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceExecutableCertifiedReduction :
    ExecutableCertifiedReduction referenceTheory referenceBetaHistory
      referenceExecutableModel referenceExecutableScope where
  betaNode := referenceLeftBetaNode
  reduction := referenceExecutableReduction
  source := referenceSourceConfiguration
  target := referenceTargetConfiguration
  sourceExact := referenceSourceExactData
  targetExact := referenceTargetExactData
  contextExact := referenceContextExactData
  environmentExact := referenceEnvironmentExact

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableCertifiedReduction
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
