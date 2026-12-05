import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaIndicator
import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaModel

/-!
# Executable environment for the closed beta reference

The one-point execution model assigns its canonical positive environment to
every admitted node.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceExecutableEnvironment
    (node : ExecutedTypedNode referenceTheory referenceBetaHistory)
    (_admitted : referenceExecutableIndicator node = true) :
    (referenceExecutableModel.interpretation.ContextEnvironment
      node.typed.context).Carrier :=
  onePointValue

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableEnvironment
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
