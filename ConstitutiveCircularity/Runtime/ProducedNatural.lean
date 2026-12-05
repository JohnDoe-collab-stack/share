import ConstitutiveCircularity.Runtime.CanonicalUnaryGeneration

/-!
# The produced natural

The first constituted natural is the canonical closure of the concrete unary
producer.  Its deployment, generation receipt, reached state and exact
realization are projections of its constructors.  No numerical field and no
arbitrary history constructor occur in this type.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open StrongPerimetralTurning
open GeneratedHistoryRuntime

/-- Canonical unary histories, before every numerical readout. -/
inductive ProducedNatural : Type
  | zeroC
  | succC (prior : ProducedNatural)

namespace ProducedNatural

/-- The relational deployment prescribed by a produced natural. -/
def deployment : ProducedNatural → UnaryDeploymentSpecification
  | .zeroC => .root
  | .succC prior => prior.deployment.extend

/-- The unique producer-generated receipt carried by a produced natural. -/
def generation : (source : ProducedNatural) →
    CanonicalUnaryGeneration UnaryProductionRegime.canonical source.deployment
  | .zeroC => .root
  | .succC prior => .extend prior.generation

/-- The exact state reached by executing the stored producer. -/
def reached (source : ProducedNatural) :
    RuntimeState UnaryProductionRegime.canonical.parameters :=
  source.generation.reached

/-- The exact relational realization is calculated from the generation
receipt; it is not a freely supplied field. -/
def realization (source : ProducedNatural) :
    UnaryDeploymentRealization
      UnaryProductionRegime.canonical source.deployment :=
  source.generation.realization

@[simp] theorem deployment_zero : zeroC.deployment = .root := rfl

@[simp] theorem deployment_succ (source : ProducedNatural) :
    source.succC.deployment = source.deployment.extend := rfl

@[simp] theorem generation_zero :
    zeroC.generation = CanonicalUnaryGeneration.root := rfl

@[simp] theorem generation_succ (source : ProducedNatural) :
    source.succC.generation = source.generation.extend := rfl

@[simp] theorem reached_zero :
    zeroC.reached = RuntimeState.root
      UnaryProductionRegime.canonical.parameters := rfl

@[simp] theorem reached_succ (source : ProducedNatural) :
    source.succC.reached = source.generation.lastAdvance.next := rfl

theorem zero_ne_succ (source : ProducedNatural) :
    zeroC ≠ succC source := by
  intro same
  cases same

theorem succ_injective : Function.Injective succC := by
  intro left right same
  exact ProducedNatural.succC.inj same

/-- Every produced natural exposes its canonical root/successor view. -/
def view (source : ProducedNatural) :
    Unit ⊕ { prior : ProducedNatural // source = prior.succC } :=
  match source with
  | .zeroC => .inl ()
  | .succC prior => .inr ⟨prior, rfl⟩

/-- There is exactly one canonical generation receipt of the prescribed shape
for the fixed unary regime. -/
theorem generation_unique
    (source : ProducedNatural)
    (candidate : CanonicalUnaryGeneration
      UnaryProductionRegime.canonical source.deployment) :
    candidate = source.generation := by
  induction source with
  | zeroC =>
      cases candidate
      rfl
  | succC prior inductionHypothesis =>
      cases candidate with
      | extend candidatePrior =>
          exact congrArg CanonicalUnaryGeneration.extend
            (inductionHypothesis candidatePrior)

/-- Equality of canonical receipts yields equality of their calculated reached
states without reconstructing an endpoint or a formation. -/
theorem reached_eq_of_generation_eq
    {source : ProducedNatural}
    {left right : CanonicalUnaryGeneration
      UnaryProductionRegime.canonical source.deployment}
    (same : left = right) :
    left.reached = right.reached :=
  congrArg CanonicalUnaryGeneration.reached same

/-- Pointwise agreement of the exact role transports follows from canonical
receipt equality; no equality of functions is requested. -/
theorem role_transport_agrees
    {source : ProducedNatural}
    (candidate : CanonicalUnaryGeneration
      UnaryProductionRegime.canonical source.deployment)
    (role : source.deployment.Role) :
    HEq (candidate.roleOccurrence.forward role)
      (source.generation.roleOccurrence.forward role) := by
  rw [source.generation_unique candidate]

end ProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.deployment
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.generation
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.reached
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.realization
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.zero_ne_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.succ_injective
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.view
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.generation_unique
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.reached_eq_of_generation_eq
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.role_transport_agrees
/- AXIOM_AUDIT_END -/
