import ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaCertification
import ConstitutiveCircularity.TheoryBridge.Continuation

/-!
# Executable closed beta reduction in the independent reference

The upstream modules form the executable configurations and certify their
exact relation to the stored beta occurrence.  This module consumes that
certificate to build and execute the actual singleton command.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

open ConstitutiveSearch.ContinuationSignatures

def referenceCertifiedCommand :
    Input referenceTheory referenceBetaHistory referenceExecutableModel
      referenceExecutableScope :=
  commandOfCertifiedReduction referenceExecutableCertifiedReduction

def referenceCommandAuthorization :
    sourceAllow referenceSourceConfiguration referenceCertifiedCommand :=
  ⟨rfl⟩

def referenceExecutableExactRealization :
    ExactRealization
      (sourceContract referenceTheory referenceBetaHistory referenceExecutableModel
        referenceExecutableScope)
      (SemanticConfiguration referenceExecutableModel referenceExecutableScope) :=
  ExecutableInterpretation.toExactRealization

def referenceExecutedReduction :
    ExecutedRun
      (sourceContract referenceTheory referenceBetaHistory referenceExecutableModel
        referenceExecutableScope)
      referenceSourceConfiguration [referenceCertifiedCommand]
      referenceTargetConfiguration
      [⟨referenceLeftBetaNode, referenceExecutableReduction⟩] :=
  ExecutableInterpretation.executeCertifiedReduction
    referenceSourceConfiguration referenceCertifiedCommand
    referenceCommandAuthorization

theorem referenceExecutedReduction_isCons :
    referenceExecutedReduction =
      .cons
        (perform
          (sourceContract referenceTheory referenceBetaHistory referenceExecutableModel
            referenceExecutableScope)
          referenceSourceConfiguration referenceCertifiedCommand
          referenceCommandAuthorization)
        (.nil referenceTargetConfiguration) :=
  rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceCertifiedCommand
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceCommandAuthorization
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableExactRealization
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutedReduction
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutedReduction_isCons
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
