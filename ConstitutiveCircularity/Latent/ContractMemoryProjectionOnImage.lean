import ConstitutiveCircularity.Latent.BehavioralMinimality
import ConstitutiveCircularity.Latent.MemoryImage

/-! Projection from a fine exact memory into a minimal memory on the covered image. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input FineMemory ContractMemory : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {fineRealization : ExactRealization contract FineMemory}

structure ContractMemoryProjectionOnImage
    (fineRealization : ExactRealization contract FineMemory)
    (target : BehavioralMinimality contract ContractMemory) where
  forget : (memory : FineMemory) →
    MemoryImageWitness coverage fineRealization memory → ContractMemory
  forget_witness : (memory : FineMemory) →
    (witness : MemoryImageWitness coverage fineRealization memory) →
    MemoryImageWitness coverage target.realization (forget memory witness)
  forget_exact : (memory : FineMemory) →
    (witness : MemoryImageWitness coverage fineRealization memory) →
    forget memory witness = target.realization.project witness.covered.1
  project_exact : (covered : CoveredSource coverage) →
    forget (fineRealization.project covered.1)
        (MemoryImageWitness.ofCovered fineRealization covered) =
      target.realization.project covered.1
  next_exact : (memory : FineMemory) →
    (witness : MemoryImageWitness coverage fineRealization memory) →
    (input : Input) →
    forget (fineRealization.reduced.next memory input) (witness.next input) =
      target.reduced.next (forget memory witness) input
  event_exact : (memory : FineMemory) →
    (witness : MemoryImageWitness coverage fineRealization memory) →
    (input : Input) →
    fineRealization.reduced.event memory input =
      target.reduced.event (forget memory witness) input
  read_exact : (memory : FineMemory) →
    (witness : MemoryImageWitness coverage fineRealization memory) →
    fineRealization.reduced.read memory =
      target.reduced.read (forget memory witness)
  admission : (memory : FineMemory) →
    (witness : MemoryImageWitness coverage fineRealization memory) →
    (input : Input) →
    ExactTypeTransport
      (fineRealization.reduced.Allow memory input)
      (target.reduced.Allow (forget memory witness) input)

def ContractMemoryProjectionOnImage.forgetMemory
    (target : BehavioralMinimality contract ContractMemory)
    (memory : FineMemory)
    (witness : MemoryImageWitness coverage fineRealization memory) :
    ContractMemory :=
  target.realization.project witness.covered.1

def ContractMemoryProjectionOnImage.construct
    (fineRealization : ExactRealization contract FineMemory)
    (target : BehavioralMinimality contract ContractMemory) :
    ContractMemoryProjectionOnImage (coverage := coverage)
      fineRealization target where
  forget := ContractMemoryProjectionOnImage.forgetMemory target
  forget_witness := by
    intro memory witness
    exact
      { covered := witness.covered
        project_exact := rfl }
  forget_exact := fun _ _ => rfl
  project_exact := fun _ => rfl
  next_exact := by
    intro memory witness input
    let nextCovered := coverage.nextCovered witness.covered input
    calc
      target.realization.project nextCovered.1 =
          target.realization.project
            (contract.next witness.covered.1 input) :=
        congrArg target.realization.project
          (coverage.next_exact witness.covered input)
      _ = target.reduced.next
            (target.realization.project witness.covered.1) input :=
        target.realization.next_exact witness.covered.1 input
  event_exact := by
    intro memory witness input
    calc
      fineRealization.reduced.event memory input =
          fineRealization.reduced.event
            (fineRealization.project witness.covered.1) input :=
        congrArg (fun current => fineRealization.reduced.event current input)
          witness.project_exact.symm
      _ = contract.event witness.covered.1 input :=
        (fineRealization.event_exact witness.covered.1 input).symm
      _ = target.reduced.event
            (target.realization.project witness.covered.1) input :=
        target.realization.event_exact witness.covered.1 input
  read_exact := by
    intro memory witness
    calc
      fineRealization.reduced.read memory =
          fineRealization.reduced.read
            (fineRealization.project witness.covered.1) :=
        congrArg fineRealization.reduced.read witness.project_exact.symm
      _ = contract.read witness.covered.1 :=
        (fineRealization.read_exact witness.covered.1).symm
      _ = target.reduced.read
            (target.realization.project witness.covered.1) :=
        target.realization.read_exact witness.covered.1
  admission := by
    intro memory witness input
    exact ExactTypeTransport.compose
      (ExactTypeTransport.ofEquality
        (congrArg (fun current => fineRealization.reduced.Allow current input)
          witness.project_exact.symm))
      (ExactTypeTransport.compose
        (ExactTypeTransport.reverse
          (fineRealization.allowTransport witness.covered.1 input))
        (target.admission.transport witness.covered.1 input))

theorem ContractMemoryProjectionOnImage.forget_witness_independent
    (target : BehavioralMinimality contract ContractMemory)
    (memory : FineMemory)
    (first second : MemoryImageWitness coverage fineRealization memory) :
    ContractMemoryProjectionOnImage.forgetMemory target memory first =
      ContractMemoryProjectionOnImage.forgetMemory target memory second := by
  apply (target.fibers_exact _ _).2
  apply fineRealization.equal_memory_same_futures
  exact first.project_exact.trans second.project_exact.symm

theorem ContractMemoryProjectionOnImage.forget_unique_on_image
    (target : BehavioralMinimality contract ContractMemory)
    (candidate : FineMemory → ContractMemory)
    (candidate_project : (covered : CoveredSource coverage) →
      candidate (fineRealization.project covered.1) =
        target.realization.project covered.1)
    (memory : FineMemory)
    (witness : MemoryImageWitness coverage fineRealization memory) :
    candidate memory =
      ContractMemoryProjectionOnImage.forgetMemory target memory witness := by
  calc
    candidate memory = candidate (fineRealization.project witness.covered.1) :=
      congrArg candidate witness.project_exact.symm
    _ = target.realization.project witness.covered.1 :=
      candidate_project witness.covered
    _ = ContractMemoryProjectionOnImage.forgetMemory
          target memory witness := rfl

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjectionOnImage
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjectionOnImage.forgetMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjectionOnImage.construct
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjectionOnImage.forget_witness_independent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjectionOnImage.forget_unique_on_image
/- AXIOM_AUDIT_END -/
