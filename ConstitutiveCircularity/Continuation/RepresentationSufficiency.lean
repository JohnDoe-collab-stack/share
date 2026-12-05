import ConstitutiveCircularity.Continuation.Reconstruction.GeneralContract
import ConstitutiveCircularity.Continuation.SplitProjection

/-!
# Contract-relative authority of a projection

Fiber exactness states precisely which distinctions a projection may identify
for one future contract.  A constructive section plus these fiber laws
compiles an exact reduced realization.  Conversely, every exact realization
whose projection is pointwise the supplied map yields the fiber laws.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Reconstruction

universe uSource uInput uMemory uEvent uObservation uAllow

variable {Source : Type uSource} {Input : Type uInput}
  {Memory : Type uMemory} {Event : Type uEvent}
  {Observation : Type uObservation}

/-- Exact constancy of one contract on every fiber of a projection. -/
structure ContractFiberExact
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (project : Source → Memory) where
  next : ∀ {left right}, project left = project right → (input : Input) →
    project (contract.next left input) =
      project (contract.next right input)
  event : ∀ {left right}, project left = project right → (input : Input) →
    contract.event left input = contract.event right input
  read : ∀ {left right}, project left = project right →
    contract.read left = contract.read right
  allow : ∀ {left right}, project left = project right → (input : Input) →
    ExactTypeTransport
      (contract.Allow left input) (contract.Allow right input)

/-- Positive certificate that a supplied projection has full
representation authority for one contract. -/
structure RepresentationSufficient
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (project : Source → Memory) where
  realization : ExactRealization contract Memory
  project_exact : (source : Source) →
    realization.project source = project source

namespace RepresentationSufficient

variable
  {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
    Source Input Event Observation}
  {project : Source → Memory}

/-- Compile a reduced contract from positively supplied representatives and
fiber laws. -/
def compileRepresentation
    (split : SplitProjection project)
    (fiber : ContractFiberExact contract project) :
    RepresentationSufficient contract project :=
  let representativeSame := fun source =>
    (split.source_exact (project source)).symm
  let allowAt := fun source input =>
    fiber.allow (representativeSame source) input
  { realization :=
      { reduced :=
          { next := fun memory input =>
              project (contract.next (split.source memory) input)
            event := fun memory input =>
              contract.event (split.source memory) input
            read := fun memory => contract.read (split.source memory)
            Allow := fun memory input =>
              contract.Allow (split.source memory) input
            decision := fun memory input =>
              contract.decision (split.source memory) input }
        project := project
        forward := fun source input witness =>
          (allowAt source input).forward witness
        backward := fun source input witness =>
          (allowAt source input).backward witness
        backward_forward := fun source input witness =>
          (allowAt source input).forwardBackward witness
        forward_backward := fun source input witness =>
          (allowAt source input).backwardForward witness
        next_exact := fun source input =>
          fiber.next (representativeSame source) input
        event_exact := fun source input =>
          fiber.event (representativeSame source) input
        read_exact := fun source =>
          fiber.read (representativeSame source) }
    project_exact := fun _ => rfl }

/-- Extract the fiber laws from an exact realization with the declared
projection. -/
def extractFiberExactness
    (sufficient : RepresentationSufficient contract project) :
    ContractFiberExact contract project where
  next {left right} same input := by
    have sameMemory :
        sufficient.realization.project left =
          sufficient.realization.project right :=
      (sufficient.project_exact left).trans
        (same.trans (sufficient.project_exact right).symm)
    calc
      project (contract.next left input) =
          sufficient.realization.project (contract.next left input) :=
        (sufficient.project_exact _).symm
      _ = sufficient.realization.reduced.next
          (sufficient.realization.project left) input :=
        sufficient.realization.next_exact left input
      _ = sufficient.realization.reduced.next
          (sufficient.realization.project right) input :=
        congrArg
          (fun memory => sufficient.realization.reduced.next memory input)
          sameMemory
      _ = sufficient.realization.project (contract.next right input) :=
        (sufficient.realization.next_exact right input).symm
      _ = project (contract.next right input) :=
        sufficient.project_exact _
  event {left right} same input := by
    have sameMemory :
        sufficient.realization.project left =
          sufficient.realization.project right :=
      (sufficient.project_exact left).trans
        (same.trans (sufficient.project_exact right).symm)
    calc
      contract.event left input =
          sufficient.realization.reduced.event
            (sufficient.realization.project left) input :=
        sufficient.realization.event_exact left input
      _ = sufficient.realization.reduced.event
          (sufficient.realization.project right) input :=
        congrArg
          (fun memory => sufficient.realization.reduced.event memory input)
          sameMemory
      _ = contract.event right input :=
        (sufficient.realization.event_exact right input).symm
  read {left right} same := by
    have sameMemory :
        sufficient.realization.project left =
          sufficient.realization.project right :=
      (sufficient.project_exact left).trans
        (same.trans (sufficient.project_exact right).symm)
    calc
      contract.read left =
          sufficient.realization.reduced.read
            (sufficient.realization.project left) :=
        sufficient.realization.read_exact left
      _ = sufficient.realization.reduced.read
          (sufficient.realization.project right) :=
        congrArg sufficient.realization.reduced.read sameMemory
      _ = contract.read right :=
        (sufficient.realization.read_exact right).symm
  allow {left right} same input :=
    sufficient.realization.allowTransportOfEqualMemory
      ((sufficient.project_exact left).trans
        (same.trans (sufficient.project_exact right).symm))
      input

/-- A projected collision contradicted by one positive future separator rules
out representation sufficiency for that contract. -/
theorem impossibleOfSeparator
    {left right : Source}
    (sameProjection : project left = project right)
    (separator : FutureSeparator contract left right) :
    RepresentationSufficient contract project → False := by
  intro sufficient
  exact sufficient.realization.distinct_memory_of_separator separator
    ((sufficient.project_exact left).trans
      (sameProjection.trans (sufficient.project_exact right).symm))

end RepresentationSufficient
end Reconstruction
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ContractFiberExact
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.RepresentationSufficient
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.RepresentationSufficient.compileRepresentation
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.RepresentationSufficient.extractFiberExactness
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.RepresentationSufficient.impossibleOfSeparator
/- AXIOM_AUDIT_END -/
