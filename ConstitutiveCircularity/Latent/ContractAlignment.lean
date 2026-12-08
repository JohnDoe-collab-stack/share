import ConstitutiveCircularity.Continuation.ExactContinuationComparison
import ConstitutiveCircularity.Continuation.RepresentationNecessity
import ConstitutiveCircularity.Latent.BehavioralMinimality
import ConstitutiveCircularity.Latent.Rollout

/-!
# Exact constitutive alignment of latent rollouts

A refinement already carries exact seed and reachable-transition laws.  This
module derives their terminal consequences without strengthening the
refinement interface: future outcomes, proof-relevant admissions, positive
executed-run projections, and latent distinctions forced by produced
separators.  It also exposes the exact obstruction preventing a purely
behavioral minimal memory from erasing incompatible admission types.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {realization : ExactRealization contract Memory}
variable {dynamics : NeuralDynamics coverage ModelInput Latent}

theorem Refinement.futureOutcomeExact
    (refinement : Refinement coverage realization dynamics)
    (covered : CoveredSource coverage)
    (history future : List Input) :
    contract.outcome
        (ConstitutiveSearch.Grouping.Continuation.run
          contract.next covered.1 history)
        future =
      realization.reduced.outcome
        (refinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
            (dynamics.encode (dynamics.modelInput covered.1)) history))
        future := by
  let sourceTerminal :=
    ConstitutiveSearch.Grouping.Continuation.run
      contract.next covered.1 history
  let latentTerminal :=
    ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
      (dynamics.encode (dynamics.modelInput covered.1)) history
  calc
    contract.outcome sourceTerminal future =
        realization.reduced.outcome
          (realization.project sourceTerminal) future :=
      realization.outcome_exact sourceTerminal future
    _ = realization.reduced.outcome
          (refinement.abstract latentTerminal) future :=
      congrArg
        (fun memory => realization.reduced.outcome memory future)
        (refinement.run_from_source_exact covered history).symm

def Refinement.allowTransportAfterRun
    (refinement : Refinement coverage realization dynamics)
    (covered : CoveredSource coverage)
    (history : List Input)
    (input : Input) :
    ExactTypeTransport
      (contract.Allow
        (ConstitutiveSearch.Grouping.Continuation.run
          contract.next covered.1 history)
        input)
      (realization.reduced.Allow
        (refinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
            (dynamics.encode (dynamics.modelInput covered.1)) history))
        input) :=
  ExactTypeTransport.compose
    (realization.allowTransport
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next covered.1 history)
      input)
    (ExactTypeTransport.ofEquality
      (congrArg
        (fun memory => realization.reduced.Allow memory input)
        (refinement.run_from_source_exact covered history).symm))

/-- One authorized source run, its exact reduced projection, and the latent
terminal computed from the same requests. -/
structure ExactAlignedRunProjection
    (refinement : Refinement coverage realization dynamics)
    (covered : CoveredSource coverage)
    {terminal : Source}
    {requests : List Input}
    {events : List Event}
    (execution : ExecutedRun contract covered.1 requests terminal events) where
  projection : ExactRunProjection realization execution
  latentTerminalExact :
    refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput covered.1)) requests) =
      realization.project terminal

def Refinement.alignExecutedRun
    (refinement : Refinement coverage realization dynamics)
    (covered : CoveredSource coverage)
    {terminal : Source}
    {requests : List Input}
    {events : List Event}
    (execution : ExecutedRun contract covered.1 requests terminal events) :
    ExactAlignedRunProjection refinement covered execution :=
  let mapped := realization.mapExecutedRun execution
  { projection := mapped
    latentTerminalExact := by
      calc
        refinement.abstract
            (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
              (dynamics.encode (dynamics.modelInput covered.1)) requests) =
          realization.project
            (ConstitutiveSearch.Grouping.Continuation.run
              contract.next covered.1 requests) :=
          refinement.run_from_source_exact covered requests
        _ = ConstitutiveSearch.Grouping.Continuation.run
              realization.reduced.next
              (realization.project covered.1) requests :=
          realization.continuationBridge.run_exact covered.1 requests
        _ = realization.project terminal := mapped.terminalExact.symm }

theorem Refinement.abstractRunsDistinctOfFutureSeparator
    (refinement : Refinement coverage realization dynamics)
    (left right : CoveredSource coverage)
    (leftHistory rightHistory : List Input)
    (separator : FutureSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory)) :
    refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput left.1)) leftHistory) ≠
      refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput right.1)) rightHistory) := by
  intro same
  apply realization.distinct_memory_of_separator separator
  calc
    realization.project
        (ConstitutiveSearch.Grouping.Continuation.run
          contract.next left.1 leftHistory) =
      refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput left.1)) leftHistory) :=
      (refinement.run_from_source_exact left leftHistory).symm
    _ = refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput right.1)) rightHistory) := same
    _ = realization.project
        (ConstitutiveSearch.Grouping.Continuation.run
          contract.next right.1 rightHistory) :=
      refinement.run_from_source_exact right rightHistory

theorem Refinement.abstractRunsDistinctOfAdmissionSeparator
    (refinement : Refinement coverage realization dynamics)
    (left right : CoveredSource coverage)
    (leftHistory rightHistory : List Input)
    (separator : AdmissionWitnessSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory)) :
    refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput left.1)) leftHistory) ≠
      refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput right.1)) rightHistory) := by
  intro same
  apply separator.exactRepresentationNecessity Memory realization
  calc
    realization.project
        (ConstitutiveSearch.Grouping.Continuation.run
          contract.next left.1 leftHistory) =
      refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput left.1)) leftHistory) :=
      (refinement.run_from_source_exact left leftHistory).symm
    _ = refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput right.1)) rightHistory) := same
    _ = realization.project
        (ConstitutiveSearch.Grouping.Continuation.run
          contract.next right.1 rightHistory) :=
      refinement.run_from_source_exact right rightHistory

theorem Refinement.runsDistinctOfFutureSeparator
    (refinement : Refinement coverage realization dynamics)
    (left right : CoveredSource coverage)
    (leftHistory rightHistory : List Input)
    (separator : FutureSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory)) :
    ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        (dynamics.encode (dynamics.modelInput left.1)) leftHistory ≠
      ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        (dynamics.encode (dynamics.modelInput right.1)) rightHistory := by
  intro same
  exact refinement.abstractRunsDistinctOfFutureSeparator
    left right leftHistory rightHistory separator
    (congrArg refinement.abstract same)

theorem Refinement.runsDistinctOfAdmissionSeparator
    (refinement : Refinement coverage realization dynamics)
    (left right : CoveredSource coverage)
    (leftHistory rightHistory : List Input)
    (separator : AdmissionWitnessSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory)) :
    ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        (dynamics.encode (dynamics.modelInput left.1)) leftHistory ≠
      ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        (dynamics.encode (dynamics.modelInput right.1)) rightHistory := by
  intro same
  exact refinement.abstractRunsDistinctOfAdmissionSeparator
    left right leftHistory rightHistory separator
    (congrArg refinement.abstract same)

theorem Refinement.executedRunsDistinctOfFutureSeparator
    (refinement : Refinement coverage realization dynamics)
    (left right : CoveredSource coverage)
    {leftTerminal rightTerminal : Source}
    {leftHistory rightHistory : List Input}
    {leftEvents rightEvents : List Event}
    (leftExecution : ExecutedRun contract left.1 leftHistory
      leftTerminal leftEvents)
    (rightExecution : ExecutedRun contract right.1 rightHistory
      rightTerminal rightEvents)
    (separator : FutureSeparator contract leftTerminal rightTerminal) :
    ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        (dynamics.encode (dynamics.modelInput left.1)) leftHistory ≠
      ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        (dynamics.encode (dynamics.modelInput right.1)) rightHistory := by
  let leftAligned := refinement.alignExecutedRun left leftExecution
  let rightAligned := refinement.alignExecutedRun right rightExecution
  intro same
  apply realization.distinct_memory_of_separator separator
  calc
    realization.project leftTerminal =
        refinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
            (dynamics.encode (dynamics.modelInput left.1)) leftHistory) :=
      leftAligned.latentTerminalExact.symm
    _ = refinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
            (dynamics.encode (dynamics.modelInput right.1)) rightHistory) :=
      congrArg refinement.abstract same
    _ = realization.project rightTerminal :=
      rightAligned.latentTerminalExact

theorem Refinement.executedRunsDistinctOfAdmissionSeparator
    (refinement : Refinement coverage realization dynamics)
    (left right : CoveredSource coverage)
    {leftTerminal rightTerminal : Source}
    {leftHistory rightHistory : List Input}
    {leftEvents rightEvents : List Event}
    (leftExecution : ExecutedRun contract left.1 leftHistory
      leftTerminal leftEvents)
    (rightExecution : ExecutedRun contract right.1 rightHistory
      rightTerminal rightEvents)
    (separator : AdmissionWitnessSeparator contract leftTerminal rightTerminal) :
    ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        (dynamics.encode (dynamics.modelInput left.1)) leftHistory ≠
      ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        (dynamics.encode (dynamics.modelInput right.1)) rightHistory := by
  let leftAligned := refinement.alignExecutedRun left leftExecution
  let rightAligned := refinement.alignExecutedRun right rightExecution
  intro same
  apply separator.exactRepresentationNecessity Memory realization
  calc
    realization.project leftTerminal =
        refinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
            (dynamics.encode (dynamics.modelInput left.1)) leftHistory) :=
      leftAligned.latentTerminalExact.symm
    _ = refinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
            (dynamics.encode (dynamics.modelInput right.1)) rightHistory) :=
      congrArg refinement.abstract same
    _ = realization.project rightTerminal :=
      rightAligned.latentTerminalExact

theorem AdmissionWitnessSeparator.noBehavioralMinimality
    {left right : Source}
    (separator : AdmissionWitnessSeparator contract left right)
    (same : FutureEquivalent contract left right)
    (minimality : BehavioralMinimality contract Memory) : False := by
  apply separator.exactRepresentationNecessity Memory minimality.realization
  exact (minimality.fibers_exact left right).2 same

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.futureOutcomeExact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.allowTransportAfterRun
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ExactAlignedRunProjection
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.alignExecutedRun
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.abstractRunsDistinctOfFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.abstractRunsDistinctOfAdmissionSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.runsDistinctOfFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.runsDistinctOfAdmissionSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.executedRunsDistinctOfFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.executedRunsDistinctOfAdmissionSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.AdmissionWitnessSeparator.noBehavioralMinimality
/- AXIOM_AUDIT_END -/
