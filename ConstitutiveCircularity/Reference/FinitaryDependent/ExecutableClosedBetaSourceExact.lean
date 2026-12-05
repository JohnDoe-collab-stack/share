import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaNodes
import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaSourceConfiguration

/-!
# Exact executable source data for the closed beta reference

The source certificate consumes the canonical source occurrence already
stored by the certified beta reduction.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceSourceExactData :
    CertifiedReductionSourceExactData referenceSourceConfiguration
      referenceExecutableReduction :=
  canonicalCertifiedReductionSourceExactData referenceSourceConfiguration
    referenceExecutableReduction referenceExecutableReduction_canonical
    referenceSourceConfiguration_node

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceExactData
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
