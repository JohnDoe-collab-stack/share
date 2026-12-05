import ConstitutiveCircularity.Foundation.History
import ConstitutiveCircularity.Foundation.RelationalGlobality

/-!
# Unary deployment specifications

A unary deployment prescribes its roles and their chronology before any
runtime realizes them.  The prescription is structural: no numerical depth
or finite cardinal is used in its definition.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open StrongPerimetralTurning

/-- The unique kind of prescribed unary passage. -/
inductive UnaryRoleStep : Unit → Unit → Type
  | next : UnaryRoleStep () ()

/-- A prescribed finite unary deployment, generated without a numerical
index. -/
inductive UnaryDeploymentSpecification : Type
  | root
  | extend (prior : UnaryDeploymentSpecification)

namespace UnaryDeploymentSpecification

/-- The proof-relevant role history prescribed by a deployment. -/
def roleHistory : UnaryDeploymentSpecification →
    History UnaryRoleStep () ()
  | .root => .root
  | .extend prior => .extend prior.roleHistory .next

/-- The roles prescribed by a deployment are its step occurrences. -/
abbrev Role (deployment : UnaryDeploymentSpecification) : Type :=
  History.Occurrence deployment.roleHistory

/-- Structural precedence between prescribed roles. -/
abbrev Precedes (deployment : UnaryDeploymentSpecification) :
    deployment.Role → deployment.Role → Prop :=
  History.OccurrencePrecedes

/-- Structural adjacency between prescribed roles. -/
abbrev Adjacent (deployment : UnaryDeploymentSpecification) :
    deployment.Role → deployment.Role → Prop :=
  History.OccurrenceNext

/-- The relational globality determined by the prescribed deployment. -/
def relationalGlobality (deployment : UnaryDeploymentSpecification) :
    RelationalGlobality where
  Role := deployment.Role
  Precedes := deployment.Precedes
  Adjacent := deployment.Adjacent

/-- Persist an old role into the extended deployment. -/
def oldRole {deployment : UnaryDeploymentSpecification} :
    deployment.Role → deployment.extend.Role :=
  History.Occurrence.earlier

/-- The fresh role of an extended deployment. -/
def freshRole {deployment : UnaryDeploymentSpecification} :
    deployment.extend.Role :=
  History.Occurrence.last

/-- The prescribed extension contains exactly the old roles and one fresh
role. -/
def roleSplit (deployment : UnaryDeploymentSpecification) :
    ExactTypeTransport (deployment.Role ⊕ Unit) deployment.extend.Role where
  forward
    | .inl old => deployment.oldRole old
    | .inr _ => deployment.freshRole
  backward
    | .earlier old => .inl old
    | .last => .inr ()
  forwardBackward source := by
    cases source with
    | inl old => rfl
    | inr witness => cases witness; rfl
  backwardForward target := by
    cases target with
    | earlier old => rfl
    | last => rfl

theorem oldRole_injective
    {deployment : UnaryDeploymentSpecification} :
    Function.Injective (@oldRole deployment) := by
  intro left right same
  exact History.Occurrence.earlier.inj same

theorem old_fresh_disjoint
    {deployment : UnaryDeploymentSpecification}
    (old : deployment.Role) :
    deployment.oldRole old ≠ deployment.freshRole := by
  intro same
  cases same

theorem old_precedes_exact
    {deployment : UnaryDeploymentSpecification}
    {left right : deployment.Role} :
    deployment.Precedes left right ↔
      deployment.extend.Precedes
        (deployment.oldRole left)
        (deployment.oldRole right) := by
  constructor
  · exact History.OccurrencePrecedes.earlier_earlier
  · intro extended
    cases extended with
    | earlier_earlier prior => exact prior

end UnaryDeploymentSpecification
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryRoleStep
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentSpecification
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentSpecification.roleHistory
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentSpecification.relationalGlobality
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentSpecification.roleSplit
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentSpecification.oldRole_injective
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentSpecification.old_fresh_disjoint
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentSpecification.old_precedes_exact
/- AXIOM_AUDIT_END -/
