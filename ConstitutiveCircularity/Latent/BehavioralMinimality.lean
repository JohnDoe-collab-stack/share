import ConstitutiveCircularity.Continuation.Minimality
import ConstitutiveCircularity.Latent.AdmissionPresentation

/-! Exact minimal memory is constructed from behavioral and admission presentations. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure BehavioralMinimality
    (contract : FutureContract Source Input Event Observation)
    (Memory : Type u) where
  behavior : BehavioralPresentation contract Memory
  admission : AdmissionPresentation behavior

def BehavioralMinimality.reduced
    (minimality : BehavioralMinimality contract Memory) :
    FutureContract Memory Input Event Observation where
  next := minimality.behavior.next
  event := minimality.behavior.event
  read := minimality.behavior.read
  Allow := minimality.admission.Allow
  decision := minimality.admission.decision

def BehavioralMinimality.realization
    (minimality : BehavioralMinimality contract Memory) :
    ExactRealization contract Memory where
  reduced := minimality.reduced
  project := minimality.behavior.project
  forward := fun source input witness =>
    (minimality.admission.transport source input).forward witness
  backward := fun source input witness =>
    (minimality.admission.transport source input).backward witness
  backward_forward := fun source input witness =>
    (minimality.admission.transport source input).forwardBackward witness
  forward_backward := fun source input witness =>
    (minimality.admission.transport source input).backwardForward witness
  next_exact := minimality.behavior.next_exact
  event_exact := minimality.behavior.event_exact
  read_exact := minimality.behavior.read_exact

theorem BehavioralMinimality.fibers_exact
    (minimality : BehavioralMinimality contract Memory)
    (left right : Source) :
    minimality.realization.project left = minimality.realization.project right ↔
      FutureEquivalent contract left right :=
  minimality.behavior.fibers_exact left right

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.reduced
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.realization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.fibers_exact
/- AXIOM_AUDIT_END -/
