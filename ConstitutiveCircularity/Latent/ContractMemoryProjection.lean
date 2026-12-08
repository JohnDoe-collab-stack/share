import ConstitutiveCircularity.Latent.CoveredExactMemory
import ConstitutiveCircularity.Latent.BehavioralMinimality

/-! A covered fine exact memory forgets into an independently minimal target. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input FineMemory ContractMemory : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {fineRealization : ExactRealization contract FineMemory}

structure ContractMemoryProjection
    (fine : CoveredExactMemory coverage fineRealization)
    (target : BehavioralMinimality contract ContractMemory) where
  forget : FineMemory → ContractMemory
  project_exact : (source : Source) →
    forget (fineRealization.project source) =
      target.realization.project source
  next_exact : (memory : FineMemory) → (input : Input) →
    forget (fineRealization.reduced.next memory input) =
      target.reduced.next (forget memory) input
  event_exact : (memory : FineMemory) → (input : Input) →
    fineRealization.reduced.event memory input =
      target.reduced.event (forget memory) input
  read_exact : (memory : FineMemory) →
    fineRealization.reduced.read memory =
      target.reduced.read (forget memory)
  admission : (memory : FineMemory) → (input : Input) →
    ExactTypeTransport
      (fineRealization.reduced.Allow memory input)
      (target.reduced.Allow (forget memory) input)

def ContractMemoryProjection.forgetMemory
    (fine : CoveredExactMemory coverage fineRealization)
    (target : BehavioralMinimality contract ContractMemory)
    (memory : FineMemory) : ContractMemory :=
  target.realization.project (fine.coverMemory memory).1.1

theorem ContractMemoryProjection.transfer_projection
    (target : BehavioralMinimality contract ContractMemory)
    {leftSource rightSource : Source}
    (same : fineRealization.project leftSource =
      fineRealization.project rightSource) :
    target.realization.project leftSource =
      target.realization.project rightSource :=
  (target.fibers_exact leftSource rightSource).2
    (fineRealization.equal_memory_same_futures same)

def ContractMemoryProjection.construct
    (fine : CoveredExactMemory coverage fineRealization)
    (target : BehavioralMinimality contract ContractMemory) :
    ContractMemoryProjection fine target where
  forget := ContractMemoryProjection.forgetMemory fine target
  project_exact := by
    intro source
    exact ContractMemoryProjection.transfer_projection target
      (fine.coverMemory (fineRealization.project source)).2
  next_exact := by
    intro memory input
    let representative := fine.coverMemory memory
    calc
      ContractMemoryProjection.forgetMemory fine target
          (fineRealization.reduced.next memory input) =
          ContractMemoryProjection.forgetMemory fine target
            (fineRealization.reduced.next
              (fineRealization.project representative.1.1) input) := by
        rw [representative.2]
      _ = ContractMemoryProjection.forgetMemory fine target
            (fineRealization.project
              (contract.next representative.1.1 input)) := by
        exact congrArg (ContractMemoryProjection.forgetMemory fine target)
          (fineRealization.next_exact representative.1.1 input).symm
      _ = target.realization.project
            (contract.next representative.1.1 input) :=
        ContractMemoryProjection.transfer_projection target
          (fine.coverMemory
            (fineRealization.project
              (contract.next representative.1.1 input))).2
      _ = target.reduced.next
            (target.realization.project representative.1.1) input :=
        target.realization.next_exact representative.1.1 input
      _ = target.reduced.next
            (ContractMemoryProjection.forgetMemory fine target memory) input := by
        rfl
  event_exact := by
    intro memory input
    let representative := fine.coverMemory memory
    calc
      fineRealization.reduced.event memory input =
          fineRealization.reduced.event
            (fineRealization.project representative.1.1) input := by
        rw [representative.2]
      _ = contract.event representative.1.1 input :=
        (fineRealization.event_exact representative.1.1 input).symm
      _ = target.reduced.event
            (target.realization.project representative.1.1) input :=
        target.realization.event_exact representative.1.1 input
      _ = target.reduced.event
            (ContractMemoryProjection.forgetMemory fine target memory) input := by
        rfl
  read_exact := by
    intro memory
    let representative := fine.coverMemory memory
    calc
      fineRealization.reduced.read memory =
          fineRealization.reduced.read
            (fineRealization.project representative.1.1) := by
        rw [representative.2]
      _ = contract.read representative.1.1 :=
        (fineRealization.read_exact representative.1.1).symm
      _ = target.reduced.read
            (target.realization.project representative.1.1) :=
        target.realization.read_exact representative.1.1
      _ = target.reduced.read
            (ContractMemoryProjection.forgetMemory fine target memory) := by
        rfl
  admission := by
    intro memory input
    let representative := fine.coverMemory memory
    exact ExactTypeTransport.compose
      (ExactTypeTransport.ofEquality
        (congrArg (fun current => fineRealization.reduced.Allow current input)
          representative.2.symm))
      (ExactTypeTransport.compose
        (ExactTypeTransport.reverse
          (fineRealization.allowTransport representative.1.1 input))
        (target.admission.transport representative.1.1 input))

/-- Compatibility with projected sources uniquely determines the forgetting
map on a positively covered fine memory. -/
theorem ContractMemoryProjection.forget_unique
    (fine : CoveredExactMemory coverage fineRealization)
    (target : BehavioralMinimality contract ContractMemory)
    (candidate : FineMemory → ContractMemory)
    (candidate_project : (source : Source) →
      candidate (fineRealization.project source) =
        target.realization.project source)
    (memory : FineMemory) :
    candidate memory = ContractMemoryProjection.forgetMemory fine target memory := by
  let representative := fine.coverMemory memory
  calc
    candidate memory = candidate (fineRealization.project representative.1.1) :=
      congrArg candidate representative.2.symm
    _ = target.realization.project representative.1.1 :=
      candidate_project representative.1.1
    _ = ContractMemoryProjection.forgetMemory fine target memory := rfl

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.forgetMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.transfer_projection
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.construct
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.forget_unique
/- AXIOM_AUDIT_END -/
