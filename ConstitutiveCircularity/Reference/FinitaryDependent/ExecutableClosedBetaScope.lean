import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaEnvironment

/-!
# Executable scope for the closed beta reference

This module forms only the executable scope.  Source and target configurations
are constituted in later modules, so their dependent admission proofs consume
the compiled scope interface instead of unfolding the complete stored history.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceExecutableScope :
    ExecutableInterpretation referenceTheory referenceBetaHistory
      referenceExecutableModel where
  isExecutable := referenceExecutableIndicator
  environment := referenceExecutableEnvironment

theorem referenceExecutableScope_indicator
    (node : ExecutedTypedNode referenceTheory referenceBetaHistory) :
    referenceExecutableScope.isExecutable node =
      referenceExecutableIndicator node :=
  rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableScope
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableScope_indicator
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
