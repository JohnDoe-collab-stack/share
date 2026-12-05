import ConstitutiveCircularity.Continuation.Execution
import ConstitutiveCircularity.Continuation.OperationalRealization
import ConstitutiveCircularity.TheoryBridge.ModelOperationalAdequacy

/-!
# Continuation contracts derived from model adequacy

The source and semantic contracts are calculated from the same executable
scope.  Their exact realization is derived from the already proved adequacy
laws; it is never accepted as a free field.
-/


open ConstitutiveSearch.ContinuationSignatures

universe u

def sourceContract
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (model : Model.{u} theory.toPresentation)
    (scope : ExecutableInterpretation theory history model) :
    FutureContract.{u, 0}
      (Configuration model scope)
      (Input theory history model scope)
      (Event theory history)
      (Observation history) where
  next := sourceNext
  event := sourceEvent
  read := sourceRead
  Allow := sourceAllow
  decision := sourceDecision

def semanticContract
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (model : Model.{u} theory.toPresentation)
    (scope : ExecutableInterpretation theory history model) :
    FutureContract.{u, 0}
      (SemanticConfiguration model scope)
      (Input theory history model scope)
      (Event theory history)
      (Observation history) where
  next := semanticNext
  event := semanticEvent
  read := semanticRead
  Allow := semanticAllow
  decision := semanticDecision

namespace ExecutableInterpretation

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {model : Model.{u} theory.toPresentation}
  {scope : ExecutableInterpretation theory history model}

def toExactRealization :
    ExactRealization (sourceContract theory history model scope)
      (SemanticConfiguration model scope) where
  reduced := semanticContract theory history model scope
  project := interpretConfiguration
  forward := fun source input witness =>
    (allowTransport source input).forward witness
  backward := fun source input witness =>
    (allowTransport source input).backward witness
  backward_forward := fun source input witness =>
    (allowTransport source input).forwardBackward witness
  forward_backward := fun source input witness =>
    (allowTransport source input).backwardForward witness
  next_exact := nextAdequate
  event_exact := eventAdequate
  read_exact := readAdequate

def toOperationalRealization :
    OperationalRealization (sourceContract theory history model scope)
      (SemanticConfiguration model scope) :=
  toExactRealization.toOperational

theorem internalStep_next
    (configuration : Configuration model scope)
    (command : Input theory history model scope) :
    interpretConfiguration
        ((sourceContract theory history model scope).next configuration command) =
      (semanticContract theory history model scope).next
        (interpretConfiguration configuration) command :=
  toExactRealization.next_exact configuration command

theorem internalEvent_exact
    (configuration : Configuration model scope)
    (command : Input theory history model scope) :
    (sourceContract theory history model scope).event configuration command =
      (semanticContract theory history model scope).event
        (interpretConfiguration configuration) command :=
  toExactRealization.event_exact configuration command

theorem internalRead_exact
    (configuration : Configuration model scope) :
    (sourceContract theory history model scope).read configuration =
      (semanticContract theory history model scope).read
        (interpretConfiguration configuration) :=
  toExactRealization.read_exact configuration

def satisfaction_exact
    (configuration : Configuration model scope)
    (command : Input theory history model scope)
    (authorization : sourceAllow configuration command) :
    CertifiedReductionSemanticStep configuration command authorization :=
  satisfactionAdequate configuration command authorization

def executeCertifiedReduction
    (current : Configuration model scope)
    (command : Input theory history model scope)
    (authorization : sourceAllow current command) :
    ExecutedRun (sourceContract theory history model scope)
      current [command] command.target [⟨command.betaNode, command.reduction⟩] :=
  .cons
    (perform (sourceContract theory history model scope)
      current command authorization)
    (.nil command.target)

end ExecutableInterpretation

/- AXIOM_AUDIT_BEGIN -/
#print axioms sourceContract
#print axioms semanticContract
#print axioms ExecutableInterpretation.toExactRealization
#print axioms ExecutableInterpretation.toOperationalRealization
#print axioms ExecutableInterpretation.internalStep_next
#print axioms ExecutableInterpretation.internalEvent_exact
#print axioms ExecutableInterpretation.internalRead_exact
#print axioms ExecutableInterpretation.satisfaction_exact
#print axioms ExecutableInterpretation.executeCertifiedReduction
/- AXIOM_AUDIT_END -/
