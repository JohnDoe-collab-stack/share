import ConstitutiveCircularity.Latent.BehavioralMinimality
import ConstitutiveCircularity.Latent.MemoryImage

/-! Exact equivalence of minimal memories on their positively covered images. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input LeftMemory RightMemory : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

structure ContractMemoryEquivalenceOnImage
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory) where
  forward : (memory : LeftMemory) →
    MemoryImageWitness coverage left.realization memory → RightMemory
  backward : (memory : RightMemory) →
    MemoryImageWitness coverage right.realization memory → LeftMemory
  forward_witness : (memory : LeftMemory) →
    (witness : MemoryImageWitness coverage left.realization memory) →
    MemoryImageWitness coverage right.realization (forward memory witness)
  backward_witness : (memory : RightMemory) →
    (witness : MemoryImageWitness coverage right.realization memory) →
    MemoryImageWitness coverage left.realization (backward memory witness)
  forward_exact : (memory : LeftMemory) →
    (witness : MemoryImageWitness coverage left.realization memory) →
    forward memory witness = right.realization.project witness.covered.1
  backward_exact : (memory : RightMemory) →
    (witness : MemoryImageWitness coverage right.realization memory) →
    backward memory witness = left.realization.project witness.covered.1
  backward_forward : (memory : LeftMemory) →
    (witness : MemoryImageWitness coverage left.realization memory) →
    backward (forward memory witness) (forward_witness memory witness) = memory
  forward_backward : (memory : RightMemory) →
    (witness : MemoryImageWitness coverage right.realization memory) →
    forward (backward memory witness) (backward_witness memory witness) = memory
  project_exact : (covered : CoveredSource coverage) →
    forward (left.realization.project covered.1)
        (MemoryImageWitness.ofCovered left.realization covered) =
      right.realization.project covered.1
  next_exact : (memory : LeftMemory) →
    (witness : MemoryImageWitness coverage left.realization memory) →
    (input : Input) →
    forward (left.reduced.next memory input) (witness.next input) =
      right.reduced.next (forward memory witness) input
  event_exact : (memory : LeftMemory) →
    (witness : MemoryImageWitness coverage left.realization memory) →
    (input : Input) →
    left.reduced.event memory input =
      right.reduced.event (forward memory witness) input
  read_exact : (memory : LeftMemory) →
    (witness : MemoryImageWitness coverage left.realization memory) →
    left.reduced.read memory = right.reduced.read (forward memory witness)
  admission : (memory : LeftMemory) →
    (witness : MemoryImageWitness coverage left.realization memory) →
    (input : Input) →
    ExactTypeTransport
      (left.reduced.Allow memory input)
      (right.reduced.Allow (forward memory witness) input)

def ContractMemoryEquivalenceOnImage.forwardMemory
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory)
    (memory : LeftMemory)
    (witness : MemoryImageWitness coverage left.realization memory) :
    RightMemory :=
  right.realization.project witness.covered.1

def ContractMemoryEquivalenceOnImage.backwardMemory
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory)
    (memory : RightMemory)
    (witness : MemoryImageWitness coverage right.realization memory) :
    LeftMemory :=
  left.realization.project witness.covered.1

def ContractMemoryEquivalenceOnImage.construct
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory) :
    ContractMemoryEquivalenceOnImage (coverage := coverage) left right where
  forward := ContractMemoryEquivalenceOnImage.forwardMemory left right
  backward := ContractMemoryEquivalenceOnImage.backwardMemory left right
  forward_witness := by
    intro memory witness
    exact
      { covered := witness.covered
        project_exact := rfl }
  backward_witness := by
    intro memory witness
    exact
      { covered := witness.covered
        project_exact := rfl }
  forward_exact := fun _ _ => rfl
  backward_exact := fun _ _ => rfl
  backward_forward := by
    intro memory witness
    exact witness.project_exact
  forward_backward := by
    intro memory witness
    exact witness.project_exact
  project_exact := fun _ => rfl
  next_exact := by
    intro memory witness input
    let nextCovered := coverage.nextCovered witness.covered input
    calc
      right.realization.project nextCovered.1 =
          right.realization.project
            (contract.next witness.covered.1 input) :=
        congrArg right.realization.project
          (coverage.next_exact witness.covered input)
      _ = right.reduced.next
            (right.realization.project witness.covered.1) input :=
        right.realization.next_exact witness.covered.1 input
  event_exact := by
    intro memory witness input
    calc
      left.reduced.event memory input =
          left.reduced.event (left.realization.project witness.covered.1) input :=
        congrArg (fun current => left.reduced.event current input)
          witness.project_exact.symm
      _ = contract.event witness.covered.1 input :=
        (left.realization.event_exact witness.covered.1 input).symm
      _ = right.reduced.event
            (right.realization.project witness.covered.1) input :=
        right.realization.event_exact witness.covered.1 input
  read_exact := by
    intro memory witness
    calc
      left.reduced.read memory =
          left.reduced.read (left.realization.project witness.covered.1) :=
        congrArg left.reduced.read witness.project_exact.symm
      _ = contract.read witness.covered.1 :=
        (left.realization.read_exact witness.covered.1).symm
      _ = right.reduced.read
            (right.realization.project witness.covered.1) :=
        right.realization.read_exact witness.covered.1
  admission := by
    intro memory witness input
    exact ExactTypeTransport.compose
      (ExactTypeTransport.ofEquality
        (congrArg (fun current => left.reduced.Allow current input)
          witness.project_exact.symm))
      (ExactTypeTransport.compose
        (ExactTypeTransport.reverse
          (left.admission.transport witness.covered.1 input))
        (right.admission.transport witness.covered.1 input))

theorem ContractMemoryEquivalenceOnImage.forward_injective
    {left : BehavioralMinimality contract LeftMemory}
    {right : BehavioralMinimality contract RightMemory}
    (equivalence : ContractMemoryEquivalenceOnImage
      (coverage := coverage) left right)
    (first second : LeftMemory)
    (firstWitness : MemoryImageWitness coverage left.realization first)
    (secondWitness : MemoryImageWitness coverage left.realization second)
    (same : equivalence.forward first firstWitness =
      equivalence.forward second secondWitness) :
    first = second := by
  have rightProjects :
      right.realization.project firstWitness.covered.1 =
        right.realization.project secondWitness.covered.1 := by
    calc
      right.realization.project firstWitness.covered.1 =
          equivalence.forward first firstWitness :=
        (equivalence.forward_exact first firstWitness).symm
      _ = equivalence.forward second secondWitness := same
      _ = right.realization.project secondWitness.covered.1 :=
        equivalence.forward_exact second secondWitness
  have leftProjects :
      left.realization.project firstWitness.covered.1 =
        left.realization.project secondWitness.covered.1 :=
    (left.fibers_exact _ _).2 ((right.fibers_exact _ _).1 rightProjects)
  calc
    first = left.realization.project firstWitness.covered.1 :=
      firstWitness.project_exact.symm
    _ = left.realization.project secondWitness.covered.1 := leftProjects
    _ = second := secondWitness.project_exact

theorem ContractMemoryEquivalenceOnImage.forward_witness_independent
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory)
    (memory : LeftMemory)
    (first second : MemoryImageWitness coverage left.realization memory) :
    ContractMemoryEquivalenceOnImage.forwardMemory left right memory first =
      ContractMemoryEquivalenceOnImage.forwardMemory left right memory second := by
  apply (right.fibers_exact _ _).2
  apply (left.fibers_exact _ _).1
  exact first.project_exact.trans second.project_exact.symm

theorem ContractMemoryEquivalenceOnImage.backward_witness_independent
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory)
    (memory : RightMemory)
    (first second : MemoryImageWitness coverage right.realization memory) :
    ContractMemoryEquivalenceOnImage.backwardMemory left right memory first =
      ContractMemoryEquivalenceOnImage.backwardMemory left right memory second := by
  apply (left.fibers_exact _ _).2
  apply (right.fibers_exact _ _).1
  exact first.project_exact.trans second.project_exact.symm

theorem ContractMemoryEquivalenceOnImage.forward_unique_on_image
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory)
    (candidate : LeftMemory → RightMemory)
    (candidate_project : (covered : CoveredSource coverage) →
      candidate (left.realization.project covered.1) =
        right.realization.project covered.1)
    (memory : LeftMemory)
    (witness : MemoryImageWitness coverage left.realization memory) :
    candidate memory =
      ContractMemoryEquivalenceOnImage.forwardMemory left right memory witness := by
  calc
    candidate memory = candidate (left.realization.project witness.covered.1) :=
      congrArg candidate witness.project_exact.symm
    _ = right.realization.project witness.covered.1 :=
      candidate_project witness.covered
    _ = ContractMemoryEquivalenceOnImage.forwardMemory
          left right memory witness := rfl

theorem ContractMemoryEquivalenceOnImage.backward_unique_on_image
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory)
    (candidate : RightMemory → LeftMemory)
    (candidate_project : (covered : CoveredSource coverage) →
      candidate (right.realization.project covered.1) =
        left.realization.project covered.1)
    (memory : RightMemory)
    (witness : MemoryImageWitness coverage right.realization memory) :
    candidate memory =
      ContractMemoryEquivalenceOnImage.backwardMemory left right memory witness := by
  calc
    candidate memory = candidate (right.realization.project witness.covered.1) :=
      congrArg candidate witness.project_exact.symm
    _ = left.realization.project witness.covered.1 :=
      candidate_project witness.covered
    _ = ContractMemoryEquivalenceOnImage.backwardMemory
          left right memory witness := rfl

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.forwardMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.backwardMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.construct
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.forward_injective
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.forward_witness_independent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.backward_witness_independent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.forward_unique_on_image
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.backward_unique_on_image
/- AXIOM_AUDIT_END -/
