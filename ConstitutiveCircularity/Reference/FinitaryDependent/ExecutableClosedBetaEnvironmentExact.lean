import ConstitutiveCircularity.Theory.Model.OnePoint
import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaContextExact

/-!
# Exact executable environment data for the closed beta reference

The canonical one-point agreement witnesses that the source and target
environments coincide along the exact context transport.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceEnvironmentExact :
    CertifiedReductionEnvironmentExact referenceSourceConfiguration
      referenceTargetConfiguration referenceExecutableReduction
      referenceContextExactData :=
  onePointValue

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEnvironmentExact
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
