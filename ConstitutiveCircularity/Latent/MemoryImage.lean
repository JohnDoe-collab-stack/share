import ConstitutiveCircularity.Continuation.Minimality
import ConstitutiveCircularity.Latent.Coverage

/-! Positive membership in the covered image of an exact realization. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {realization : ExactRealization contract Memory}

structure MemoryImageWitness
    (coverage : Coverage contract)
    (realization : ExactRealization contract Memory)
    (memory : Memory) : Type u where
  covered : CoveredSource coverage
  project_exact : realization.project covered.1 = memory

def MemoryImageWitness.ofCovered
    (realization : ExactRealization contract Memory)
    (covered : CoveredSource coverage) :
    MemoryImageWitness coverage realization
      (realization.project covered.1) :=
  { covered := covered
    project_exact := rfl }

def MemoryImageWitness.next
    {memory : Memory}
    (witness : MemoryImageWitness coverage realization memory)
    (input : Input) :
    MemoryImageWitness coverage realization
      (realization.reduced.next memory input) := by
  let nextCovered := coverage.nextCovered witness.covered input
  exact
    { covered := nextCovered
      project_exact := by
        calc
          realization.project nextCovered.1 =
              realization.project (contract.next witness.covered.1 input) :=
            congrArg realization.project
              (coverage.next_exact witness.covered input)
          _ = realization.reduced.next
                (realization.project witness.covered.1) input :=
            realization.next_exact witness.covered.1 input
          _ = realization.reduced.next memory input :=
            congrArg (fun current => realization.reduced.next current input)
              witness.project_exact }

/-- A reduced-memory state is admitted into the covered image only with its
positively carried source witness. -/
structure MemoryImageState
    (coverage : Coverage contract)
    (realization : ExactRealization contract Memory) : Type u where
  memory : Memory
  witness : MemoryImageWitness coverage realization memory

def MemoryImageState.ofCovered
    (realization : ExactRealization contract Memory)
    (covered : CoveredSource coverage) :
    MemoryImageState coverage realization :=
  { memory := realization.project covered.1
    witness := MemoryImageWitness.ofCovered realization covered }

def MemoryImageState.next
    (state : MemoryImageState coverage realization)
    (input : Input) : MemoryImageState coverage realization :=
  { memory := realization.reduced.next state.memory input
    witness := state.witness.next input }

/-- The exact reduced contract restricted to memories that carry a positive
witness of belonging to the covered source image. -/
def memoryImageContract
    (coverage : Coverage contract)
    (realization : ExactRealization contract Memory) :
    FutureContract (MemoryImageState coverage realization)
      Input Event Observation where
  next := MemoryImageState.next
  event := fun state input => realization.reduced.event state.memory input
  read := fun state => realization.reduced.read state.memory
  Allow := fun state input => realization.reduced.Allow state.memory input
  decision := fun state input => realization.reduced.decision state.memory input

/-- Forgetting the positive image witness is itself an exact realization of
the witnessed-image contract by the underlying reduced memory. -/
def memoryImageRealization
    (coverage : Coverage contract)
    (realization : ExactRealization contract Memory) :
    ExactRealization (memoryImageContract coverage realization) Memory where
  reduced := realization.reduced
  project := MemoryImageState.memory
  forward := fun _ _ witness => witness
  backward := fun _ _ witness => witness
  backward_forward := fun _ _ _ => rfl
  forward_backward := fun _ _ _ => rfl
  next_exact := fun _ _ => rfl
  event_exact := fun _ _ => rfl
  read_exact := fun _ => rfl

/-- Running the witnessed-image contract is exactly running the reduced
contract from the memory carried by the witnessed state. -/
theorem memoryImageContract_outcome_eq_reduced
    (coverage : Coverage contract)
    (realization : ExactRealization contract Memory)
    (state : MemoryImageState coverage realization)
    (inputs : List Input) :
    (memoryImageContract coverage realization).outcome state inputs =
      realization.reduced.outcome state.memory inputs := by
  exact (memoryImageRealization coverage realization).outcome_exact state inputs

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.MemoryImageWitness
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.MemoryImageWitness.ofCovered
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.MemoryImageWitness.next
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.MemoryImageState
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.MemoryImageState.ofCovered
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.MemoryImageState.next
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.memoryImageContract
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.memoryImageRealization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.memoryImageContract_outcome_eq_reduced
/- AXIOM_AUDIT_END -/
