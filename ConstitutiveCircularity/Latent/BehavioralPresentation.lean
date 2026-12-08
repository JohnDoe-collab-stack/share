import ConstitutiveCircularity.Continuation.Signature

/-! A behavioral presentation is produced from evaluated finite signatures. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure BehavioralPresentation
    (contract : FutureContract Source Input Event Observation)
    (Memory : Type u) where
  basis : FiniteFutureBasis contract
  project : Source → Memory
  next : Memory → Input → Memory
  event : Memory → Input → Event
  read : Memory → Observation
  next_exact : (source : Source) → (input : Input) →
    project (contract.next source input) = next (project source) input
  event_exact : (source : Source) → (input : Input) →
    contract.event source input = event (project source) input
  read_exact : (source : Source) →
    contract.read source = read (project source)
  signatureOfMemory : Memory → List (Outcome Event Observation)
  signature_project : (source : Source) →
    signatureOfMemory (project source) = producedSignature basis source
  signature_injective : Function.Injective signatureOfMemory

theorem BehavioralPresentation.fibers_exact
    (presentation : BehavioralPresentation contract Memory)
    (left right : Source) :
    presentation.project left = presentation.project right ↔
      FutureEquivalent contract left right := by
  constructor
  · intro same
    apply signature_sound presentation.basis
    calc
      producedSignature presentation.basis left =
          presentation.signatureOfMemory (presentation.project left) :=
        (presentation.signature_project left).symm
      _ = presentation.signatureOfMemory (presentation.project right) :=
        congrArg presentation.signatureOfMemory same
      _ = producedSignature presentation.basis right :=
        presentation.signature_project right
  · intro same
    apply presentation.signature_injective
    calc
      presentation.signatureOfMemory (presentation.project left) =
          producedSignature presentation.basis left :=
        presentation.signature_project left
      _ = producedSignature presentation.basis right :=
        signature_complete presentation.basis same
      _ = presentation.signatureOfMemory (presentation.project right) :=
        (presentation.signature_project right).symm

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralPresentation
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralPresentation.fibers_exact
/- AXIOM_AUDIT_END -/
