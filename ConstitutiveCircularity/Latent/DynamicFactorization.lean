import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Continuation.Composition
import ConstitutiveCircularity.Latent.MemoryImage
import ConstitutiveCircularity.Latent.ObservationalFactorization

/-! Dynamic signature structure is positive additional data, never inferred from observation alone. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure DynamicFactorization
    (basis : FiniteFutureBasis contract)
    (realization : ExactRealization contract Memory) where
  dynamics : SignatureDynamics basis
  event : List (Outcome Event Observation) → Input → Event
  read : List (Outcome Event Observation) → Observation
  Allow : List (Outcome Event Observation) → Input → Type u
  decision : (signature : List (Outcome Event Observation)) → (input : Input) →
    PSum (Allow signature input) (Allow signature input → False)
  event_exact : (source : Source) → (input : Input) →
    event (producedSignature basis source) input = contract.event source input
  read_exact : (source : Source) →
    read (producedSignature basis source) = contract.read source
  admission : (source : Source) → (input : Input) →
    ExactTypeTransport
      (realization.reduced.Allow (realization.project source) input)
      (Allow (producedSignature basis source) input)

/-- Admission remains computational even though signatures and requests may
live in different universes and therefore cannot in general be packed into the
same `FutureContract` source/request universe. -/
def DynamicFactorization.enabled
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (signature : List (Outcome Event Observation))
    (input : Input) : Bool :=
  match factorization.decision signature input with
  | .inl _ => true
  | .inr _ => false

def DynamicFactorization.outcome
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization) :
    List (Outcome Event Observation) → List Input → Outcome Event Observation
  | signature, [] => .stop (factorization.read signature)
  | signature, input :: rest =>
      .step (factorization.read signature)
        (factorization.enabled signature input)
        (factorization.event signature input)
        (factorization.outcome
          (factorization.dynamics.update signature input) rest)

theorem DynamicFactorization.update_project
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (source : Source) (input : Input) :
    factorization.dynamics.update
        (observationalSignature basis realization (realization.project source)) input =
      observationalSignature basis realization
        (realization.reduced.next (realization.project source) input) := by
  calc
    factorization.dynamics.update
        (observationalSignature basis realization (realization.project source)) input =
      factorization.dynamics.update (producedSignature basis source) input :=
        congrArg (fun signature => factorization.dynamics.update signature input)
          (observationalSignature_project basis realization source)
    _ = producedSignature basis (contract.next source input) :=
      factorization.dynamics.update_exact source input
    _ = observationalSignature basis realization
          (realization.project (contract.next source input)) :=
      (observationalSignature_project basis realization
        (contract.next source input)).symm
    _ = observationalSignature basis realization
          (realization.reduced.next (realization.project source) input) :=
      congrArg (observationalSignature basis realization)
        (realization.next_exact source input)

theorem DynamicFactorization.run_project
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (source : Source) (inputs : List Input) :
    factorization.dynamics.run
        (observationalSignature basis realization (realization.project source)) inputs =
      observationalSignature basis realization
        (ConstitutiveSearch.Grouping.Continuation.run
          realization.reduced.next (realization.project source) inputs) := by
  calc
    factorization.dynamics.run
        (observationalSignature basis realization (realization.project source)) inputs =
      factorization.dynamics.run (producedSignature basis source) inputs :=
      congrArg (fun signature => factorization.dynamics.run signature inputs)
        (observationalSignature_project basis realization source)
    _ = producedSignature basis
          (ConstitutiveSearch.Grouping.Continuation.run contract.next source inputs) :=
      factorization.dynamics.run_exact source inputs
    _ = observationalSignature basis realization
          (realization.project
            (ConstitutiveSearch.Grouping.Continuation.run contract.next source inputs)) :=
      (observationalSignature_project basis realization _).symm
    _ = observationalSignature basis realization
          (ConstitutiveSearch.Grouping.Continuation.run
            realization.reduced.next (realization.project source) inputs) :=
      congrArg (observationalSignature basis realization)
        (realization.continuationBridge.run_exact source inputs)

theorem DynamicFactorization.signature_exact_of_project
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (_factorization : DynamicFactorization basis realization)
    (source : Source)
    (memory : Memory)
    (projectExact : realization.project source = memory) :
    observationalSignature basis realization memory =
      producedSignature basis source := by
  calc
    observationalSignature basis realization memory =
        observationalSignature basis realization
          (realization.project source) :=
      congrArg (observationalSignature basis realization) projectExact.symm
    _ = producedSignature basis source :=
      observationalSignature_project basis realization source

theorem DynamicFactorization.next_exact_of_project
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (source : Source)
    (memory : Memory)
    (projectExact : realization.project source = memory)
    (input : Input) :
    observationalSignature basis realization
        (realization.reduced.next memory input) =
      factorization.dynamics.update
        (observationalSignature basis realization memory) input := by
  symm
  calc
    factorization.dynamics.update
        (observationalSignature basis realization memory) input =
      factorization.dynamics.update
        (observationalSignature basis realization
          (realization.project source)) input :=
      congrArg (fun signature => factorization.dynamics.update signature input)
        (congrArg (observationalSignature basis realization) projectExact.symm)
    _ = observationalSignature basis realization
          (realization.reduced.next (realization.project source) input) :=
      factorization.update_project source input
    _ = observationalSignature basis realization
          (realization.reduced.next memory input) :=
      congrArg (observationalSignature basis realization)
        (congrArg (fun current => realization.reduced.next current input)
          projectExact)

theorem DynamicFactorization.event_exact_of_project
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (source : Source)
    (memory : Memory)
    (projectExact : realization.project source = memory)
    (input : Input) :
    realization.reduced.event memory input =
      factorization.event
        (observationalSignature basis realization memory) input := by
  calc
    realization.reduced.event memory input =
        realization.reduced.event (realization.project source) input :=
      congrArg (fun current => realization.reduced.event current input)
        projectExact.symm
    _ = contract.event source input :=
      (realization.event_exact source input).symm
    _ = factorization.event (producedSignature basis source) input :=
      (factorization.event_exact source input).symm
    _ = factorization.event
          (observationalSignature basis realization memory) input :=
      congrArg (fun signature => factorization.event signature input)
        (factorization.signature_exact_of_project
          source memory projectExact).symm

theorem DynamicFactorization.read_exact_of_project
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (source : Source)
    (memory : Memory)
    (projectExact : realization.project source = memory) :
    realization.reduced.read memory =
      factorization.read (observationalSignature basis realization memory) := by
  calc
    realization.reduced.read memory =
        realization.reduced.read (realization.project source) :=
      congrArg realization.reduced.read projectExact.symm
    _ = contract.read source :=
      (realization.read_exact source).symm
    _ = factorization.read (producedSignature basis source) :=
      (factorization.read_exact source).symm
    _ = factorization.read
          (observationalSignature basis realization memory) :=
      congrArg factorization.read
        (factorization.signature_exact_of_project
          source memory projectExact).symm

def DynamicFactorization.admission_of_project
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (source : Source)
    (memory : Memory)
    (projectExact : realization.project source = memory)
    (input : Input) :
    ExactTypeTransport
      (realization.reduced.Allow memory input)
      (factorization.Allow
        (observationalSignature basis realization memory) input) :=
  ExactTypeTransport.compose
    (ExactTypeTransport.ofEquality
      (congrArg (fun current => realization.reduced.Allow current input)
        projectExact.symm))
    (ExactTypeTransport.compose
      (factorization.admission source input)
      (ExactTypeTransport.ofEquality
        (congrArg (fun signature => factorization.Allow signature input)
          (factorization.signature_exact_of_project
            source memory projectExact).symm)))

/-- A dynamic factorization becomes global only after every reduced-memory
value receives a positive source representative. -/
structure CoveredDynamicFactorization
    (basis : FiniteFutureBasis contract)
    (realization : ExactRealization contract Memory)
    (factorization : DynamicFactorization basis realization) where
  next_exact : (memory : Memory) → (input : Input) →
    observationalSignature basis realization
        (realization.reduced.next memory input) =
      factorization.dynamics.update
        (observationalSignature basis realization memory) input
  event_exact : (memory : Memory) → (input : Input) →
    realization.reduced.event memory input =
      factorization.event
        (observationalSignature basis realization memory) input
  read_exact : (memory : Memory) →
    realization.reduced.read memory =
      factorization.read (observationalSignature basis realization memory)
  admission : (memory : Memory) → (input : Input) →
    ExactTypeTransport
      (realization.reduced.Allow memory input)
      (factorization.Allow
        (observationalSignature basis realization memory) input)

/-- The dynamic morphism restricted to memory values carrying their positive
covered-image witness. -/
structure ImageDynamicFactorization
    (coverage : Coverage contract)
    (basis : FiniteFutureBasis contract)
    (realization : ExactRealization contract Memory)
    (factorization : DynamicFactorization basis realization) where
  next_exact : (state : MemoryImageState coverage realization) →
    (input : Input) →
    observationalSignature basis realization
        ((memoryImageContract coverage realization).next state input).memory =
      factorization.dynamics.update
        (observationalSignature basis realization state.memory) input
  event_exact : (state : MemoryImageState coverage realization) →
    (input : Input) →
    (memoryImageContract coverage realization).event state input =
      factorization.event
        (observationalSignature basis realization state.memory) input
  read_exact : (state : MemoryImageState coverage realization) →
    (memoryImageContract coverage realization).read state =
      factorization.read
        (observationalSignature basis realization state.memory)
  admission : (state : MemoryImageState coverage realization) →
    (input : Input) →
    ExactTypeTransport
      ((memoryImageContract coverage realization).Allow state input)
      (factorization.Allow
        (observationalSignature basis realization state.memory) input)

def DynamicFactorization.covered
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (coverage : PositiveCoverage realization) :
    CoveredDynamicFactorization basis realization factorization where
  next_exact := by
    intro memory input
    exact factorization.next_exact_of_project
      (coverage.representative memory).1 memory
      (coverage.representative memory).2 input
  event_exact := by
    intro memory input
    exact factorization.event_exact_of_project
      (coverage.representative memory).1 memory
      (coverage.representative memory).2 input
  read_exact := by
    intro memory
    exact factorization.read_exact_of_project
      (coverage.representative memory).1 memory
      (coverage.representative memory).2
  admission := by
    intro memory input
    exact factorization.admission_of_project
      (coverage.representative memory).1 memory
      (coverage.representative memory).2 input

def DynamicFactorization.onImage
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    (factorization : DynamicFactorization basis realization)
    (coverage : Coverage contract) :
    ImageDynamicFactorization coverage basis realization factorization where
  next_exact := by
    intro state input
    exact factorization.next_exact_of_project
      state.witness.covered.1 state.memory
      state.witness.project_exact input
  event_exact := by
    intro state input
    exact factorization.event_exact_of_project
      state.witness.covered.1 state.memory
      state.witness.project_exact input
  read_exact := by
    intro state
    exact factorization.read_exact_of_project
      state.witness.covered.1 state.memory
      state.witness.project_exact
  admission := by
    intro state input
    exact factorization.admission_of_project
      state.witness.covered.1 state.memory
      state.witness.project_exact input

theorem CoveredDynamicFactorization.enabled_exact
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    {factorization : DynamicFactorization basis realization}
    (morphism : CoveredDynamicFactorization basis realization factorization)
    (memory : Memory)
    (input : Input) :
    realization.reduced.enabled memory input =
      factorization.enabled
        (observationalSignature basis realization memory) input := by
  unfold FutureContract.enabled DynamicFactorization.enabled
  cases realization.reduced.decision memory input with
  | inl admitted =>
      cases factorization.decision
          (observationalSignature basis realization memory) input with
      | inl _ => rfl
      | inr impossible =>
          exact False.elim
            (impossible ((morphism.admission memory input).forward admitted))
  | inr impossible =>
      cases factorization.decision
          (observationalSignature basis realization memory) input with
      | inl admitted =>
          exact False.elim
            (impossible ((morphism.admission memory input).backward admitted))
      | inr _ => rfl

theorem CoveredDynamicFactorization.outcome_exact
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    {factorization : DynamicFactorization basis realization}
    (morphism : CoveredDynamicFactorization basis realization factorization)
    (memory : Memory)
    (inputs : List Input) :
    realization.reduced.outcome memory inputs =
      factorization.outcome
        (observationalSignature basis realization memory) inputs := by
  induction inputs generalizing memory with
  | nil =>
      exact congrArg Outcome.stop (morphism.read_exact memory)
  | cons input rest inductionHypothesis =>
      change Outcome.step _ _ _ _ = Outcome.step _ _ _ _
      rw [morphism.read_exact, morphism.enabled_exact, morphism.event_exact]
      apply congrArg (Outcome.step _ _ _)
      rw [← morphism.next_exact]
      exact inductionHypothesis _

theorem ImageDynamicFactorization.enabled_exact
    {coverage : Coverage contract}
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    {factorization : DynamicFactorization basis realization}
    (morphism : ImageDynamicFactorization
      coverage basis realization factorization)
    (state : MemoryImageState coverage realization)
    (input : Input) :
    (memoryImageContract coverage realization).enabled state input =
      factorization.enabled
        (observationalSignature basis realization state.memory) input := by
  unfold FutureContract.enabled DynamicFactorization.enabled
  cases (memoryImageContract coverage realization).decision state input with
  | inl admitted =>
      cases factorization.decision
          (observationalSignature basis realization state.memory) input with
      | inl _ => rfl
      | inr impossible =>
          exact False.elim
            (impossible ((morphism.admission state input).forward admitted))
  | inr impossible =>
      cases factorization.decision
          (observationalSignature basis realization state.memory) input with
      | inl admitted =>
          exact False.elim
            (impossible ((morphism.admission state input).backward admitted))
      | inr _ => rfl

theorem ImageDynamicFactorization.outcome_exact
    {coverage : Coverage contract}
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    {factorization : DynamicFactorization basis realization}
    (morphism : ImageDynamicFactorization
      coverage basis realization factorization)
    (state : MemoryImageState coverage realization)
    (inputs : List Input) :
    (memoryImageContract coverage realization).outcome state inputs =
      factorization.outcome
        (observationalSignature basis realization state.memory) inputs := by
  induction inputs generalizing state with
  | nil =>
      exact congrArg Outcome.stop (morphism.read_exact state)
  | cons input rest inductionHypothesis =>
      change Outcome.step _ _ _ _ = Outcome.step _ _ _ _
      rw [morphism.read_exact, morphism.enabled_exact, morphism.event_exact]
      apply congrArg (Outcome.step _ _ _)
      rw [← morphism.next_exact]
      exact inductionHypothesis
        ((memoryImageContract coverage realization).next state input)

/-- Forgetting the positive image witness recovers the corresponding exact
factorization theorem for the underlying reduced-memory outcome. -/
theorem ImageDynamicFactorization.reduced_outcome_exact
    {coverage : Coverage contract}
    {basis : FiniteFutureBasis contract}
    {realization : ExactRealization contract Memory}
    {factorization : DynamicFactorization basis realization}
    (morphism : ImageDynamicFactorization
      coverage basis realization factorization)
    (state : MemoryImageState coverage realization)
    (inputs : List Input) :
    realization.reduced.outcome state.memory inputs =
      factorization.outcome
        (observationalSignature basis realization state.memory) inputs := by
  rw [← memoryImageContract_outcome_eq_reduced coverage realization state inputs]
  exact morphism.outcome_exact state inputs

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.enabled
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.outcome
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.update_project
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.run_project
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.signature_exact_of_project
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.next_exact_of_project
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.event_exact_of_project
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.read_exact_of_project
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.admission_of_project
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredDynamicFactorization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ImageDynamicFactorization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.covered
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicFactorization.onImage
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredDynamicFactorization.enabled_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredDynamicFactorization.outcome_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ImageDynamicFactorization.enabled_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ImageDynamicFactorization.outcome_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ImageDynamicFactorization.reduced_outcome_exact
/- AXIOM_AUDIT_END -/
