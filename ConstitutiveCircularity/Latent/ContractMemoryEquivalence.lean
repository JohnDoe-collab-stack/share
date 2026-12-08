import ConstitutiveCircularity.Latent.CoveredContractMemory

/-! Exact equivalence between two covered minimal memories. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input LeftMemory RightMemory : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

structure ContractMemoryEquivalence
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory) where
  forward : LeftMemory → RightMemory
  backward : RightMemory → LeftMemory
  backward_forward : (memory : LeftMemory) → backward (forward memory) = memory
  forward_backward : (memory : RightMemory) → forward (backward memory) = memory
  project_exact : (source : Source) →
    forward (left.minimality.realization.project source) =
      right.minimality.realization.project source
  next_exact : (memory : LeftMemory) → (input : Input) →
    forward (left.minimality.reduced.next memory input) =
      right.minimality.reduced.next (forward memory) input
  event_exact : (memory : LeftMemory) → (input : Input) →
    left.minimality.reduced.event memory input =
      right.minimality.reduced.event (forward memory) input
  read_exact : (memory : LeftMemory) →
    left.minimality.reduced.read memory =
      right.minimality.reduced.read (forward memory)
  admission : (memory : LeftMemory) → (input : Input) →
    ExactTypeTransport
      (left.minimality.reduced.Allow memory input)
      (right.minimality.reduced.Allow (forward memory) input)

def ContractMemoryEquivalence.forwardMemory
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory)
    (memory : LeftMemory) : RightMemory :=
  right.minimality.realization.project
    (left.covered.coverMemory memory).1.1

def ContractMemoryEquivalence.backwardMemory
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory)
    (memory : RightMemory) : LeftMemory :=
  left.minimality.realization.project
    (right.covered.coverMemory memory).1.1

theorem ContractMemoryEquivalence.transfer_projection
    (first : BehavioralMinimality contract LeftMemory)
    (second : BehavioralMinimality contract RightMemory)
    {leftSource rightSource : Source}
    (same : first.realization.project leftSource =
      first.realization.project rightSource) :
    second.realization.project leftSource =
      second.realization.project rightSource :=
  (second.fibers_exact leftSource rightSource).2
    ((first.fibers_exact leftSource rightSource).1 same)

def ContractMemoryEquivalence.construct
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory) :
    ContractMemoryEquivalence left right where
  forward := ContractMemoryEquivalence.forwardMemory left right
  backward := ContractMemoryEquivalence.backwardMemory left right
  backward_forward := by
    intro memory
    let leftRepresentative := left.covered.coverMemory memory
    let rightRepresentative := right.covered.coverMemory
      (right.minimality.realization.project leftRepresentative.1.1)
    change left.minimality.realization.project rightRepresentative.1.1 = memory
    calc
      left.minimality.realization.project rightRepresentative.1.1 =
          left.minimality.realization.project leftRepresentative.1.1 :=
        ContractMemoryEquivalence.transfer_projection
          right.minimality left.minimality rightRepresentative.2
      _ = memory := leftRepresentative.2
  forward_backward := by
    intro memory
    let rightRepresentative := right.covered.coverMemory memory
    let leftRepresentative := left.covered.coverMemory
      (left.minimality.realization.project rightRepresentative.1.1)
    change right.minimality.realization.project leftRepresentative.1.1 = memory
    calc
      right.minimality.realization.project leftRepresentative.1.1 =
          right.minimality.realization.project rightRepresentative.1.1 :=
        ContractMemoryEquivalence.transfer_projection
          left.minimality right.minimality leftRepresentative.2
      _ = memory := rightRepresentative.2
  project_exact := by
    intro source
    exact ContractMemoryEquivalence.transfer_projection
      left.minimality right.minimality
      (left.covered.coverMemory (left.minimality.realization.project source)).2
  next_exact := by
    intro memory input
    let representative := left.covered.coverMemory memory
    calc
      ContractMemoryEquivalence.forwardMemory left right
          (left.minimality.reduced.next memory input) =
          ContractMemoryEquivalence.forwardMemory left right
            (left.minimality.reduced.next
              (left.minimality.realization.project representative.1.1) input) := by
        rw [representative.2]
      _ = ContractMemoryEquivalence.forwardMemory left right
            (left.minimality.realization.project
              (contract.next representative.1.1 input)) := by
        exact congrArg (ContractMemoryEquivalence.forwardMemory left right)
          (left.minimality.realization.next_exact representative.1.1 input).symm
      _ = right.minimality.realization.project
            (contract.next representative.1.1 input) :=
        ContractMemoryEquivalence.transfer_projection
          left.minimality right.minimality
          (left.covered.coverMemory
            (left.minimality.realization.project
              (contract.next representative.1.1 input))).2
      _ = right.minimality.reduced.next
            (right.minimality.realization.project representative.1.1) input :=
        right.minimality.realization.next_exact representative.1.1 input
      _ = right.minimality.reduced.next
            (ContractMemoryEquivalence.forwardMemory left right memory) input := by
        rfl
  event_exact := by
    intro memory input
    let representative := left.covered.coverMemory memory
    calc
      left.minimality.reduced.event memory input =
          left.minimality.reduced.event
            (left.minimality.realization.project representative.1.1) input := by
        rw [representative.2]
      _ = contract.event representative.1.1 input :=
        (left.minimality.realization.event_exact representative.1.1 input).symm
      _ = right.minimality.reduced.event
            (right.minimality.realization.project representative.1.1) input :=
        right.minimality.realization.event_exact representative.1.1 input
      _ = right.minimality.reduced.event
            (ContractMemoryEquivalence.forwardMemory left right memory) input := by
        rfl
  read_exact := by
    intro memory
    let representative := left.covered.coverMemory memory
    calc
      left.minimality.reduced.read memory =
          left.minimality.reduced.read
            (left.minimality.realization.project representative.1.1) := by
        rw [representative.2]
      _ = contract.read representative.1.1 :=
        (left.minimality.realization.read_exact representative.1.1).symm
      _ = right.minimality.reduced.read
            (right.minimality.realization.project representative.1.1) :=
        right.minimality.realization.read_exact representative.1.1
      _ = right.minimality.reduced.read
            (ContractMemoryEquivalence.forwardMemory left right memory) := by
        rfl
  admission := by
    intro memory input
    let representative := left.covered.coverMemory memory
    exact ExactTypeTransport.compose
      (ExactTypeTransport.ofEquality
        (congrArg (fun current => left.minimality.reduced.Allow current input)
          representative.2.symm))
      (ExactTypeTransport.compose
        (ExactTypeTransport.reverse
          (left.minimality.admission.transport representative.1.1 input))
        (right.minimality.admission.transport representative.1.1 input))

theorem ContractMemoryEquivalence.forward_injective
    {left : CoveredContractMemory coverage LeftMemory}
    {right : CoveredContractMemory coverage RightMemory}
    (equivalence : ContractMemoryEquivalence left right) :
    Function.Injective equivalence.forward := by
  intro first second same
  calc
    first = equivalence.backward (equivalence.forward first) :=
      (equivalence.backward_forward first).symm
    _ = equivalence.backward (equivalence.forward second) := congrArg equivalence.backward same
    _ = second := equivalence.backward_forward second

/-- A map between fixed covered minimal memories is determined by its action
on projected sources. -/
theorem ContractMemoryEquivalence.forward_unique
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory)
    (candidate : LeftMemory → RightMemory)
    (candidate_project : (source : Source) →
      candidate (left.minimality.realization.project source) =
        right.minimality.realization.project source)
    (memory : LeftMemory) :
    candidate memory = ContractMemoryEquivalence.forwardMemory left right memory := by
  let representative := left.covered.coverMemory memory
  calc
    candidate memory =
        candidate (left.minimality.realization.project representative.1.1) :=
      congrArg candidate representative.2.symm
    _ = right.minimality.realization.project representative.1.1 :=
      candidate_project representative.1.1
    _ = ContractMemoryEquivalence.forwardMemory left right memory := rfl

/-- The inverse carrier map is determined by its action on projected sources. -/
theorem ContractMemoryEquivalence.backward_unique
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory)
    (candidate : RightMemory → LeftMemory)
    (candidate_project : (source : Source) →
      candidate (right.minimality.realization.project source) =
        left.minimality.realization.project source)
    (memory : RightMemory) :
    candidate memory = ContractMemoryEquivalence.backwardMemory left right memory := by
  let representative := right.covered.coverMemory memory
  calc
    candidate memory =
        candidate (right.minimality.realization.project representative.1.1) :=
      congrArg candidate representative.2.symm
    _ = left.minimality.realization.project representative.1.1 :=
      candidate_project representative.1.1
    _ = ContractMemoryEquivalence.backwardMemory left right memory := rfl

theorem ContractMemoryEquivalence.forward_identity
    (memoryData : CoveredContractMemory coverage LeftMemory)
    (memory : LeftMemory) :
    ContractMemoryEquivalence.forwardMemory memoryData memoryData memory = memory := by
  exact (ContractMemoryEquivalence.forward_unique
    memoryData memoryData id (fun _ => rfl) memory).symm

theorem ContractMemoryEquivalence.forward_compose
    {MiddleMemory RightMemory : Type u}
    (first : CoveredContractMemory coverage LeftMemory)
    (second : CoveredContractMemory coverage MiddleMemory)
    (third : CoveredContractMemory coverage RightMemory)
    (memory : LeftMemory) :
    ContractMemoryEquivalence.forwardMemory first third memory =
      ContractMemoryEquivalence.forwardMemory second third
        (ContractMemoryEquivalence.forwardMemory first second memory) := by
  let firstSecond := ContractMemoryEquivalence.construct first second
  let secondThird := ContractMemoryEquivalence.construct second third
  exact (ContractMemoryEquivalence.forward_unique first third
    (fun current => ContractMemoryEquivalence.forwardMemory second third
      (ContractMemoryEquivalence.forwardMemory first second current))
    (fun source => by
      calc
        ContractMemoryEquivalence.forwardMemory second third
            (ContractMemoryEquivalence.forwardMemory first second
              (first.minimality.realization.project source)) =
            ContractMemoryEquivalence.forwardMemory second third
              (second.minimality.realization.project source) :=
          congrArg (ContractMemoryEquivalence.forwardMemory second third)
            (firstSecond.project_exact source)
        _ = third.minimality.realization.project source :=
          secondThird.project_exact source)
    memory).symm

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.forwardMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.backwardMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.transfer_projection
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.construct
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.forward_injective
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.forward_unique
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.backward_unique
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.forward_identity
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.forward_compose
/- AXIOM_AUDIT_END -/
