import ConstitutiveCircularity.Runtime.UnaryDeploymentRealization

/-!
# Canonical unary generation

The generation receipt is generated solely by repeated execution of the
regime's stored producer. Its reached state is calculated from that receipt;
it is not an input field. Consequently neither an arbitrary history nor an
arbitrary runtime state can be inserted into the closure.
-/

set_option autoImplicit false
set_option linter.defProp false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open StrongPerimetralTurning
open GeneratedHistoryRuntime
open ConstitutiveRuntimeAuthority

universe uState uStep

inductive CanonicalUnaryGeneration
    (regime : UnaryProductionRegime.{uState, uStep}) :
    UnaryDeploymentSpecification → Type (max (uState + 1) (uStep + 1))
  | root : CanonicalUnaryGeneration regime .root
  | extend
      {deployment : UnaryDeploymentSpecification}
      (prior : CanonicalUnaryGeneration regime deployment) :
      CanonicalUnaryGeneration regime deployment.extend

namespace CanonicalUnaryGeneration

variable {regime : UnaryProductionRegime.{uState, uStep}}

/-- The exact runtime state is a projection of the receipt. Every successor
executes the one producer stored by the regime. -/
def reached :
    {deployment : UnaryDeploymentSpecification} →
    CanonicalUnaryGeneration regime deployment →
      RuntimeState regime.parameters
  | _, .root => RuntimeState.root regime.parameters
  | _, .extend prior =>
      (regime.producer.execute prior.reached).next

/-- The advance consumed by one canonical extension. -/
def lastAdvance
    {deployment : UnaryDeploymentSpecification}
    (prior : CanonicalUnaryGeneration regime deployment) :
    ExecutedAdvance prior.reached :=
  regime.producer.execute prior.reached

/-- Every canonical state carries the complete receipt of the producer
executions that reached it. -/
def productionReceipt :
    {deployment : UnaryDeploymentSpecification} →
    (generation : CanonicalUnaryGeneration regime deployment) →
      UnaryProductionReceipt regime generation.reached
  | _, .root => .root
  | _, .extend prior => .extend prior.productionReceipt

/-- The exact transport is calculated from the prescribed old/fresh split,
the prior receipt, and the occurrence split of the very advance that produced
the successor state. -/
def roleOccurrence :
    {deployment : UnaryDeploymentSpecification} →
    (generation : CanonicalUnaryGeneration regime deployment) →
      ExactTypeTransport deployment.Role
        (History.Occurrence generation.reached.history)
  | _, .root =>
      { forward := fun role => nomatch role
        backward := fun occurrence => nomatch occurrence
        forwardBackward := fun role => nomatch role
        backwardForward := fun occurrence => nomatch occurrence }
  | _, .extend (deployment := priorDeployment) prior =>
      ExactTypeTransport.compose
        (ExactTypeTransport.reverse priorDeployment.roleSplit)
        (ExactTypeTransport.compose
          (ExactTypeTransport.sumUnit (roleOccurrence prior))
          prior.lastAdvance.occurrenceSplit)

@[simp] theorem roleOccurrence_old
    {deployment : UnaryDeploymentSpecification}
    (prior : CanonicalUnaryGeneration regime deployment)
    (role : deployment.Role) :
    (roleOccurrence (.extend prior)).forward (deployment.oldRole role) =
      prior.lastAdvance.oldOccurrence
        ((roleOccurrence prior).forward role) :=
  rfl

@[simp] theorem roleOccurrence_fresh
    {deployment : UnaryDeploymentSpecification}
    (prior : CanonicalUnaryGeneration regime deployment) :
    (roleOccurrence (.extend prior)).forward deployment.freshRole =
      prior.lastAdvance.freshOccurrence :=
  rfl

/-- The realized fresh role is exactly the last occurrence introduced by the
stored advance.  This exposes the common runtime's fresh-summand law instead
of relying on cardinality. -/
@[simp] theorem realizedFresh_is_last
    {deployment : UnaryDeploymentSpecification}
    (prior : CanonicalUnaryGeneration regime deployment) :
    (roleOccurrence (.extend prior)).forward deployment.freshRole =
      History.Occurrence.last := by
  rw [roleOccurrence_fresh]
  exact prior.lastAdvance.occurrenceSplit_fresh

/-- The location of the realized fresh role retains the exact dependent step
returned by the stored producer advance. -/
theorem freshLocatedByProduction
    {deployment : UnaryDeploymentSpecification}
    (prior : CanonicalUnaryGeneration regime deployment) :
    ((roleOccurrence (.extend prior)).forward
        deployment.freshRole).locatedStep =
      { source := prior.reached.endpoint
        target := prior.lastAdvance.target
        step := prior.lastAdvance.step } :=
  rfl

def precedesForward :
    {deployment : UnaryDeploymentSpecification} →
    (generation : CanonicalUnaryGeneration regime deployment) →
    ∀ {left right : deployment.Role},
      deployment.Precedes left right →
      History.OccurrencePrecedes
        ((roleOccurrence generation).forward left)
        ((roleOccurrence generation).forward right)
  | _, .root, _, _, relation => nomatch relation
  | _, .extend prior, _, _, .earlier_last role =>
      .earlier_last ((roleOccurrence prior).forward role)
  | _, .extend prior, _, _, .earlier_earlier relation =>
      .earlier_earlier (precedesForward prior relation)

def precedesBackward :
    {deployment : UnaryDeploymentSpecification} →
    (generation : CanonicalUnaryGeneration regime deployment) →
    ∀ {left right : History.Occurrence generation.reached.history},
      History.OccurrencePrecedes left right →
      deployment.Precedes
        ((roleOccurrence generation).backward left)
        ((roleOccurrence generation).backward right)
  | _, .root, _, _, relation => nomatch relation
  | _, .extend prior, left, right, relation => by
      change History.OccurrencePrecedes
        (history := .extend prior.reached.history prior.lastAdvance.step)
        left right at relation
      cases relation with
      | earlier_last occurrence =>
          exact .earlier_last
            ((roleOccurrence prior).backward occurrence)
      | earlier_earlier oldRelation =>
          exact .earlier_earlier
            (precedesBackward prior oldRelation)

def adjacentForward :
    {deployment : UnaryDeploymentSpecification} →
    (generation : CanonicalUnaryGeneration regime deployment) →
    ∀ {left right : deployment.Role},
      deployment.Adjacent left right →
      History.OccurrenceNext
        ((roleOccurrence generation).forward left)
        ((roleOccurrence generation).forward right)
  | _, .root, left, _, _ => nomatch left
  | _, .extend .root, _, _, relation => nomatch relation
  | _, .extend (.extend _prior), _, _, .previous_last =>
      .previous_last
  | _, .extend (.extend prior), _, _, .earlier_earlier relation =>
      .earlier_earlier (adjacentForward (.extend prior) relation)

def adjacentBackward :
    {deployment : UnaryDeploymentSpecification} →
    (generation : CanonicalUnaryGeneration regime deployment) →
    ∀ {left right : History.Occurrence generation.reached.history},
      History.OccurrenceNext left right →
      deployment.Adjacent
        ((roleOccurrence generation).backward left)
        ((roleOccurrence generation).backward right)
  | _, .root, left, _, _ => nomatch left
  | _, .extend prior, left, right, relation => by
      change History.OccurrenceNext
        (history := .extend prior.reached.history prior.lastAdvance.step)
        left right at relation
      cases prior with
      | root => exact nomatch relation
      | extend older =>
          cases relation with
          | previous_last => exact .previous_last
          | earlier_earlier oldRelation =>
              exact .earlier_earlier
                (adjacentBackward (.extend older) oldRelation)

/-- The exact realization calculated from one canonical receipt. -/
def realization
    {deployment : UnaryDeploymentSpecification}
    (generation : CanonicalUnaryGeneration regime deployment) :
    UnaryDeploymentRealization regime deployment where
  reached := generation.reached
  production := generation.productionReceipt
  relational :=
    { roleOccurrence := generation.roleOccurrence
      precedesForward := generation.precedesForward
      precedesBackward := generation.precedesBackward
      adjacentForward := generation.adjacentForward
      adjacentBackward := generation.adjacentBackward }

/-- The common runtime authority certifies unchanged localization of every old
occurrence of the executed advance. -/
theorem oldLocatedByAuthority
    {deployment : UnaryDeploymentSpecification}
    (generation : CanonicalUnaryGeneration regime deployment)
    (old : History.Occurrence generation.reached.history) :
    (GeneratedHistoryRuntime.authority regime.parameters).located
        (generation.lastAdvance.toAuthority.oldOccurrence old) =
      (GeneratedHistoryRuntime.authority regime.parameters).located old :=
  generation.lastAdvance.toAuthority.oldLocated old

/-- The same common advance separates every retained occurrence from the
freshly produced occurrence. -/
theorem oldFreshDisjointByAuthority
    {deployment : UnaryDeploymentSpecification}
    (generation : CanonicalUnaryGeneration regime deployment)
    (old : History.Occurrence generation.reached.history) :
    generation.lastAdvance.oldOccurrence old ≠
      generation.lastAdvance.freshOccurrence :=
  generation.lastAdvance.toAuthority.old_fresh_disjoint old

end CanonicalUnaryGeneration
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.reached
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.lastAdvance
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.productionReceipt
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.roleOccurrence
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.realizedFresh_is_last
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.freshLocatedByProduction
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.precedesForward
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.precedesBackward
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.adjacentForward
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.adjacentBackward
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.realization
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.oldLocatedByAuthority
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalUnaryGeneration.oldFreshDisjointByAuthority
/- AXIOM_AUDIT_END -/
