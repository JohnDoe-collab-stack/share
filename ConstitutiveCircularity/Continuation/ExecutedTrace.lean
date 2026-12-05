import ConstitutiveCircularity.Continuation.Execution
import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Relation.Grouping.Traces

/-!
# Executed continuation traces

An executed continuation edge retains the request, the exact authorization
witness already stored by `ExecutedStep`, and the equality identifying its
computed target with the target index of the relational trace.  The resulting
trace is constructively equivalent to the complete executed run; neither
direction calls the contract decision procedure again.
-/

set_option genInjectivity false
namespace ConstitutiveSearch.ContinuationSignatures
universe u v
variable {S I : Type u} {E O : Type v}

inductive ExecutedContinuationStep
    (contract : FutureContract S I E O) : S → S → Type u where
  | ofExecutedStep {source : S} {input : I}
      (execution : ExecutedStep contract source input) :
      ExecutedContinuationStep contract source execution.target

namespace ExecutedContinuationStep
variable {contract : FutureContract S I E O} {source target : S}

def input : ExecutedContinuationStep contract source target → I
  | .ofExecutedStep (input := input) _ => input

def execution (step : ExecutedContinuationStep contract source target) :
    ExecutedStep contract source step.input :=
  match step with
  | .ofExecutedStep execution => execution

def authorized (step : ExecutedContinuationStep contract source target) :
    contract.Allow source step.input := step.execution.authorized

def producedEvent : ExecutedContinuationStep contract source target → E
  | .ofExecutedStep execution => execution.producedEvent

end ExecutedContinuationStep

structure ExecutedContinuationEdge
    (contract : FutureContract S I E O) where
  source : S
  target : S
  step : ExecutedContinuationStep contract source target

namespace ExecutedContinuationEdge
variable {contract : FutureContract S I E O}

def input (edge : ExecutedContinuationEdge contract) : I := edge.step.input

def authorized (edge : ExecutedContinuationEdge contract) :
    contract.Allow edge.source edge.input := edge.step.authorized

def producedEvent (edge : ExecutedContinuationEdge contract) : E :=
  edge.step.producedEvent

end ExecutedContinuationEdge

namespace ExecutedContinuationTrace
variable {contract : FutureContract S I E O}

def requests {source target : S} :
    Grouping.Trace (ExecutedContinuationStep contract) source target → List I
  | .nil _ => []
  | .cons step tail => step.input :: requests tail

def events {source target : S} :
    Grouping.Trace (ExecutedContinuationStep contract) source target → List E
  | .nil _ => []
  | .cons step tail => step.producedEvent :: events tail

def edges {source target : S} :
    Grouping.Trace (ExecutedContinuationStep contract) source target →
      List (ExecutedContinuationEdge contract)
  | .nil _ => []
  | .cons (x := edgeSource) (y := edgeTarget) step tail =>
      { source := edgeSource
        target := edgeTarget
        step := step } :: edges tail

def edgeAt {source target : S}
    (trace : Grouping.Trace (ExecutedContinuationStep contract) source target)
    (position : Fin (edges trace).length) : ExecutedContinuationEdge contract :=
  (edges trace).get position

def toRun {source target : S}
    (trace : Grouping.Trace (ExecutedContinuationStep contract) source target) :
    ExecutedRun contract source (requests trace) target (events trace) :=
  match trace with
  | .nil source => .nil source
  | .cons (.ofExecutedStep execution) tail =>
      .cons execution (toRun tail)

end ExecutedContinuationTrace

namespace ExecutedRun
variable {contract : FutureContract S I E O}

def toTrace {source terminal : S} {requests : List I} {events : List E} :
    ExecutedRun contract source requests terminal events →
      Grouping.Trace (ExecutedContinuationStep contract) source terminal
  | .nil source => .nil source
  | .cons step tail =>
      .cons (.ofExecutedStep step) (toTrace tail)

theorem toTrace_requests {source terminal : S} {requests : List I} {events : List E}
    (execution : ExecutedRun contract source requests terminal events) :
    ExecutedContinuationTrace.requests execution.toTrace = requests := by
  induction execution with
  | nil => rfl
  | cons step tail ih => exact congrArg (List.cons _) ih

theorem toTrace_events {source terminal : S} {requests : List I} {events : List E}
    (execution : ExecutedRun contract source requests terminal events) :
    ExecutedContinuationTrace.events execution.toTrace = events := by
  induction execution with
  | nil => rfl
  | cons step tail ih => exact congrArg (List.cons step.producedEvent) ih

end ExecutedRun

namespace ExecutedContinuationTrace
variable {contract : FutureContract S I E O}

theorem toRun_toTrace {source target : S}
    (trace : Grouping.Trace (ExecutedContinuationStep contract) source target) :
    (toRun trace).toTrace = trace := by
  induction trace with
  | nil => rfl
  | cons step tail ih =>
      cases step with
      | ofExecutedStep execution =>
          exact congrArg (Grouping.Trace.cons (.ofExecutedStep execution)) ih

end ExecutedContinuationTrace

structure ExecutedRunPackage
    (contract : FutureContract S I E O) (source : S) where
  requests : List I
  terminal : S
  events : List E
  execution : ExecutedRun contract source requests terminal events

structure ExecutedTracePackage
    (contract : FutureContract S I E O) (source : S) where
  run : ExecutedRunPackage contract source
  trace : Grouping.Trace (ExecutedContinuationStep contract) source run.terminal
  traceExact : trace = run.execution.toTrace

namespace ExecutedRunPackage
variable {contract : FutureContract S I E O} {source : S}

def toTrace (run : ExecutedRunPackage contract source) :
    ExecutedTracePackage contract source :=
  { run := run
    trace := run.execution.toTrace
    traceExact := rfl }

end ExecutedRunPackage

namespace ExecutedTracePackage
variable {contract : FutureContract S I E O} {source : S}

def toRun (trace : ExecutedTracePackage contract source) :
    ExecutedRunPackage contract source := trace.run

theorem toRun_toTrace (trace : ExecutedTracePackage contract source) :
    trace.toRun.toTrace = trace := by
  cases trace with
  | mk run path pathExact =>
      cases pathExact
      rfl

end ExecutedTracePackage

namespace ExecutedRunPackage
variable {contract : FutureContract S I E O} {source : S}

theorem toTrace_toRun (run : ExecutedRunPackage contract source) :
    run.toTrace.toRun = run := by
  rfl

def exactTraceTransport (contract : FutureContract S I E O) (source : S) :
    ExactTypeTransport
      (ExecutedRunPackage contract source)
      (ExecutedTracePackage contract source) :=
  { forward := toTrace
    backward := ExecutedTracePackage.toRun
    forwardBackward := toTrace_toRun
    backwardForward := ExecutedTracePackage.toRun_toTrace }

end ExecutedRunPackage

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationStep
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationStep.input
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationStep.execution
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationStep.authorized
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationStep.producedEvent
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationEdge
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationEdge.input
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationEdge.authorized
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationEdge.producedEvent
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationTrace.requests
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationTrace.events
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationTrace.edges
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationTrace.edgeAt
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationTrace.toRun
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedRun.toTrace
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedRun.toTrace_requests
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedRun.toTrace_events
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedContinuationTrace.toRun_toTrace
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedRunPackage
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedTracePackage
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedRunPackage.toTrace
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedTracePackage.toRun
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedTracePackage.toRun_toTrace
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedRunPackage.toTrace_toRun
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedRunPackage.exactTraceTransport
/- AXIOM_AUDIT_END -/
