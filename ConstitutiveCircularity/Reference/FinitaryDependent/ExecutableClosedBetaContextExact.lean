import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaNodes
import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaSourceConfiguration
import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaTargetConfiguration

/-!
# Exact executable context data for the closed beta reference

The context certificate composes the source-to-equality and
equality-to-target witnesses produced from the stored reduction.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceContextExactData :
    CertifiedReductionContextExactData referenceSourceConfiguration
      referenceTargetConfiguration referenceExecutableReduction where
  sourceToEquality := referenceSourceContextExact
  equalityToTarget := referenceTargetContextExact

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextExactData
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
