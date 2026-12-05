import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Continuation.FiniteMemoryPresentation

/-!
# Universe-separated continuation authority for the reconstructive branch

The historical continuation layer keeps its original universe discipline.
This branch-local authority retains distinct universes for sources, inputs,
events, observations, admissions and memories, and reconstructs only the
operations consumed by the reconstructive development.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Reconstruction

universe uSource uInput uMemory uEvent uObservation uAllow

structure FutureContract
    (Source : Type uSource) (Input : Type uInput)
    (Event : Type uEvent) (Observation : Type uObservation) where
  next : Source → Input → Source
  event : Source → Input → Event
  read : Source → Observation
  Allow : Source → Input → Type uAllow
  decision : ∀ source input,
    PSum (Allow source input) (Allow source input → False)

inductive Outcome (Event : Type uEvent) (Observation : Type uObservation) where
  | stop (read : Observation)
  | step (read : Observation) (allowed : Bool) (event : Event)
      (tail : Outcome Event Observation)
  deriving DecidableEq

variable {Source : Type uSource} {Input : Type uInput}
  {Memory : Type uMemory} {Event : Type uEvent}
  {Observation : Type uObservation}

def FutureContract.enabled
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (source : Source) (input : Input) : Bool :=
  match contract.decision source input with
  | .inl _ => true
  | .inr _ => false

theorem FutureContract.enabled_of_admitted
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (source : Source) (input : Input) (witness : contract.Allow source input) :
    contract.enabled source input = true := by
  unfold enabled
  cases contract.decision source input with
  | inl _ => rfl
  | inr impossible => exact False.elim (impossible witness)

def FutureContract.admissionOfEnabled
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (source : Source) (input : Input)
    (yes : contract.enabled source input = true) :
    contract.Allow source input := by
  cases chosen : contract.decision source input with
  | inl witness => exact witness
  | inr _ =>
      unfold enabled at yes
      rw [chosen] at yes
      cases yes

def FutureContract.outcome
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation) :
    Source → List Input → Outcome Event Observation
  | source, [] => .stop (contract.read source)
  | source, input :: rest =>
      .step (contract.read source) (contract.enabled source input)
        (contract.event source input)
        (contract.outcome (contract.next source input) rest)

def FutureEquivalent
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (left right : Source) : Prop :=
  ∀ requests, contract.outcome left requests = contract.outcome right requests

theorem FutureEquivalent.refl
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (source : Source) :
    FutureEquivalent contract source source :=
  fun _ => rfl

theorem FutureEquivalent.symm
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {left right : Source}
    (same : FutureEquivalent contract left right) :
    FutureEquivalent contract right left :=
  fun requests => (same requests).symm

theorem FutureEquivalent.trans
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {left middle right : Source}
    (first : FutureEquivalent contract left middle)
    (second : FutureEquivalent contract middle right) :
    FutureEquivalent contract left right :=
  fun requests => (first requests).trans (second requests)

def Outcome.read : Outcome Event Observation → Observation
  | .stop value => value
  | .step value _ _ _ => value

def Outcome.tail : Outcome Event Observation → Outcome Event Observation
  | .stop value => .stop value
  | .step _ _ _ rest => rest

def Outcome.right : Outcome Event Observation → Bool
  | .stop _ => false
  | .step _ allowed _ _ => allowed

theorem FutureEquivalent.read
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {left right : Source} (same : FutureEquivalent contract left right) :
    contract.read left = contract.read right :=
  congrArg Outcome.read (same [])

theorem FutureEquivalent.enabled
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {left right : Source} (same : FutureEquivalent contract left right)
    (input : Input) :
    contract.enabled left input = contract.enabled right input :=
  congrArg Outcome.right (same [input])

def FutureEquivalent.admission
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {left right : Source} (same : FutureEquivalent contract left right)
    (input : Input) (witness : contract.Allow left input) :
    contract.Allow right input :=
  contract.admissionOfEnabled right input
    ((same.enabled input).symm.trans
      (contract.enabled_of_admitted left input witness))

theorem FutureEquivalent.next
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {left right : Source} (same : FutureEquivalent contract left right)
    (input : Input) :
    FutureEquivalent contract (contract.next left input)
      (contract.next right input) :=
  fun requests => congrArg Outcome.tail (same (input :: requests))

structure FutureSeparator
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (left right : Source) where
  requests : List Input
  different : contract.outcome left requests ≠ contract.outcome right requests

theorem FutureSeparator.not_equivalent
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {left right : Source} (separator : FutureSeparator contract left right) :
    ¬ FutureEquivalent contract left right :=
  fun same => separator.different (same separator.requests)

structure ExactRealization
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (Memory : Type uMemory) where
  reduced : FutureContract.{uMemory, uInput, uEvent, uObservation, uAllow}
    Memory Input Event Observation
  project : Source → Memory
  forward : ∀ source input,
    contract.Allow source input → reduced.Allow (project source) input
  backward : ∀ source input,
    reduced.Allow (project source) input → contract.Allow source input
  backward_forward : ∀ source input witness,
    backward source input (forward source input witness) = witness
  forward_backward : ∀ source input witness,
    forward source input (backward source input witness) = witness
  next_exact : ∀ source input,
    project (contract.next source input) = reduced.next (project source) input
  event_exact : ∀ source input,
    contract.event source input = reduced.event (project source) input
  read_exact : ∀ source, contract.read source = reduced.read (project source)

def identityRealization
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation) :
    ExactRealization contract Source where
  reduced := contract
  project := id
  forward := fun _ _ witness => witness
  backward := fun _ _ witness => witness
  backward_forward := fun _ _ _ => rfl
  forward_backward := fun _ _ _ => rfl
  next_exact := fun _ _ => rfl
  event_exact := fun _ _ => rfl
  read_exact := fun _ => rfl

variable
  {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
    Source Input Event Observation}

def ExactRealization.allowTransport
    (realization : ExactRealization contract Memory)
    (source : Source) (input : Input) :
    ExactTypeTransport (contract.Allow source input)
      (realization.reduced.Allow (realization.project source) input) where
  forward := realization.forward source input
  backward := realization.backward source input
  forwardBackward := realization.backward_forward source input
  backwardForward := realization.forward_backward source input

def ExactRealization.allowTransportOfEqualMemory
    (realization : ExactRealization contract Memory)
    {left right : Source}
    (sameMemory : realization.project left = realization.project right)
    (input : Input) :
    ExactTypeTransport (contract.Allow left input)
      (contract.Allow right input) :=
  ExactTypeTransport.compose
    (realization.allowTransport left input)
    (ExactTypeTransport.compose
      (ExactTypeTransport.ofEquality (congrArg
        (fun memory => realization.reduced.Allow memory input) sameMemory))
      (ExactTypeTransport.reverse (realization.allowTransport right input)))

theorem ExactRealization.enabled_exact
    (realization : ExactRealization contract Memory)
    (source : Source) (input : Input) :
    contract.enabled source input =
      realization.reduced.enabled (realization.project source) input := by
  unfold FutureContract.enabled
  cases contract.decision source input with
  | inl admitted =>
      cases realization.reduced.decision (realization.project source) input with
      | inl _ => rfl
      | inr impossible =>
          exact False.elim (impossible
            (realization.forward source input admitted))
  | inr impossible =>
      cases realization.reduced.decision (realization.project source) input with
      | inl admitted =>
          exact False.elim (impossible
            (realization.backward source input admitted))
      | inr _ => rfl

theorem ExactRealization.outcome_exact
    (realization : ExactRealization contract Memory)
    (source : Source) (requests : List Input) :
    contract.outcome source requests =
      realization.reduced.outcome (realization.project source) requests := by
  induction requests generalizing source with
  | nil => exact congrArg Outcome.stop (realization.read_exact source)
  | cons input rest ih =>
      change Outcome.step _ _ _ _ = Outcome.step _ _ _ _
      rw [realization.read_exact, realization.enabled_exact,
        realization.event_exact]
      apply congrArg (Outcome.step _ _ _)
      exact (ih _).trans (congrArg
        (fun memory => realization.reduced.outcome memory rest)
        (realization.next_exact source input))

theorem ExactRealization.equal_memory_same_futures
    (realization : ExactRealization contract Memory)
    {left right : Source}
    (same : realization.project left = realization.project right) :
    FutureEquivalent contract left right := fun requests =>
  (realization.outcome_exact left requests).trans
    ((congrArg (fun memory => realization.reduced.outcome memory requests) same).trans
      (realization.outcome_exact right requests).symm)

theorem ExactRealization.distinct_memory_of_not_future_equivalent
    (realization : ExactRealization contract Memory)
    {left right : Source}
    (different : ¬ FutureEquivalent contract left right) :
    realization.project left ≠ realization.project right := by
  intro same
  exact different (realization.equal_memory_same_futures same)

theorem ExactRealization.distinct_memory_of_separator
    (realization : ExactRealization contract Memory)
    {left right : Source}
    (separator : FutureSeparator contract left right) :
    realization.project left ≠ realization.project right :=
  realization.distinct_memory_of_not_future_equivalent separator.not_equivalent

def ExactRepresentationNecessityAt
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (Memory : Type uMemory) (left right : Source) : Prop :=
  (realization : ExactRealization contract Memory) →
    realization.project left ≠ realization.project right

namespace ExactRepresentationNecessityAt

theorem ofFutureSeparator
    {left right : Source}
    (separator : FutureSeparator contract left right) :
    ExactRepresentationNecessityAt contract Memory left right := by
  intro realization
  exact realization.distinct_memory_of_separator separator

end ExactRepresentationNecessityAt

structure AdmissionWitnessSeparator
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (left right : Source) : Type (max uInput uAllow) where
  input : Input
  incompatible :
    ExactTypeTransport (contract.Allow left input)
      (contract.Allow right input) → False

namespace AdmissionWitnessSeparator

theorem exactRepresentationNecessityAt
    {left right : Source}
    (separator : AdmissionWitnessSeparator contract left right) :
    ExactRepresentationNecessityAt contract Memory left right := by
  intro realization sameMemory
  exact separator.incompatible
    (realization.allowTransportOfEqualMemory sameMemory separator.input)

end AdmissionWitnessSeparator

structure CountableFutureSeparation
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation) where
  source : Nat → Source
  separator : ∀ {left right : Nat}, left ≠ right →
    FutureSeparator contract (source left) (source right)

namespace CountableFutureSeparation

def exactMemoryEmbedding
    (separation : CountableFutureSeparation contract)
    (realization : ExactRealization contract Memory) : Nat → Memory :=
  fun index => realization.project (separation.source index)

theorem exactMemoryEmbedding_injective
    (separation : CountableFutureSeparation contract)
    (realization : ExactRealization contract Memory) :
    Function.Injective (separation.exactMemoryEmbedding realization) := by
  intro left right sameMemory
  by_cases sameIndex : left = right
  · exact sameIndex
  · have memoryDifferent :=
      ExactRepresentationNecessityAt.ofFutureSeparator
        (separation.separator sameIndex) realization
    exact False.elim (memoryDifferent sameMemory)

theorem noFiniteExactMemory
    (separation : CountableFutureSeparation contract)
    (finite : FiniteMemoryPresentation Memory) :
    ExactRealization contract Memory → False := by
  intro realization
  exact finite.no_nat_injection
    (separation.exactMemoryEmbedding realization)
    (separation.exactMemoryEmbedding_injective realization)

end CountableFutureSeparation

structure ExecutedStep
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (source : Source) (input : Input) where
  authorized : contract.Allow source input

def ExecutedStep.target
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {source : Source} {input : Input}
    (_step : ExecutedStep contract source input) : Source :=
  contract.next source input

def ExecutedStep.producedEvent
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {source : Source} {input : Input}
    (_step : ExecutedStep contract source input) : Event :=
  contract.event source input

def perform
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (source : Source) (input : Input)
    (authorized : contract.Allow source input) :
    ExecutedStep contract source input :=
  ⟨authorized⟩

end Reconstruction
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.FutureContract
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.Outcome
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.FutureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.FutureEquivalent.refl
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.FutureEquivalent.symm
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.FutureEquivalent.trans
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.Outcome.read
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.FutureEquivalent.read
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.FutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ExactRealization
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.identityRealization
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ExactRepresentationNecessityAt
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissionWitnessSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.CountableFutureSeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ExecutedStep
/- AXIOM_AUDIT_END -/
