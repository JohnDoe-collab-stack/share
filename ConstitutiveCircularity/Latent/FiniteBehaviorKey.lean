import ConstitutiveCircularity.Continuation.FiniteMemoryPresentation
import ConstitutiveCircularity.Latent.BehavioralMinimality

/-! Finite canonical recovery of minimal memories from produced signatures. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

def findBehaviorKey
    [DecidableEq Event]
    [DecidableEq Observation]
    (behavior : BehavioralPresentation contract Memory)
    (signature : List (Outcome Event Observation)) :
    List Memory → Option Memory
  | [] => none
  | memory :: tail =>
      if behavior.signatureOfMemory memory = signature then
        some memory
      else
        findBehaviorKey behavior signature tail

theorem findBehaviorKey_of_member
    [DecidableEq Event]
    [DecidableEq Observation]
    (behavior : BehavioralPresentation contract Memory)
    {memory : Memory}
    {memories : List Memory}
    (member : memory ∈ memories) :
    findBehaviorKey behavior (behavior.signatureOfMemory memory) memories =
      some memory := by
  induction memories with
  | nil => exact nomatch member
  | cons head tail inductionHypothesis =>
      unfold findBehaviorKey
      split
      next same =>
        have exactMemory : head = memory :=
          behavior.signature_injective same
        exact congrArg some exactMemory
      next different =>
        cases member with
        | head => exact False.elim (different rfl)
        | tail _ prior => exact inductionHypothesis prior

structure FiniteBehaviorKey
    [DecidableEq Event]
    [DecidableEq Observation]
    (contract : FutureContract Source Input Event Observation)
    (Memory : Type u) where
  minimality : BehavioralMinimality contract Memory
  finite : FiniteMemoryPresentation Memory

def FiniteBehaviorKey.canonicalize
    [DecidableEq Event]
    [DecidableEq Observation]
    (keys : FiniteBehaviorKey contract Memory)
    (signature : List (Outcome Event Observation)) : Option Memory :=
  findBehaviorKey keys.minimality.behavior signature keys.finite.values

theorem FiniteBehaviorKey.canonicalize_memory
    [DecidableEq Event]
    [DecidableEq Observation]
    (keys : FiniteBehaviorKey contract Memory)
    (memory : Memory) :
    keys.canonicalize
        (keys.minimality.behavior.signatureOfMemory memory) =
      some memory :=
  findBehaviorKey_of_member keys.minimality.behavior
    (keys.finite.complete memory)

theorem FiniteBehaviorKey.canonicalize_produced
    [DecidableEq Event]
    [DecidableEq Observation]
    (keys : FiniteBehaviorKey contract Memory)
    (source : Source) :
    keys.canonicalize
        (producedSignature keys.minimality.behavior.basis source) =
      some (keys.minimality.behavior.project source) := by
  rw [← keys.minimality.behavior.signature_project source]
  exact keys.canonicalize_memory _

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.findBehaviorKey
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.findBehaviorKey_of_member
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteBehaviorKey
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteBehaviorKey.canonicalize
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteBehaviorKey.canonicalize_memory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteBehaviorKey.canonicalize_produced
/- AXIOM_AUDIT_END -/
