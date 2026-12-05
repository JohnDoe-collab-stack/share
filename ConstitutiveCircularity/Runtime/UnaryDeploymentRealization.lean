import ConstitutiveCircularity.Foundation.RelationalGlobality
import ConstitutiveCircularity.Foundation.UnaryDeploymentSpecification
import ConstitutiveCircularity.Runtime.UnaryProductionRegime

/-!
# Exact realizations of unary deployments

This interface keeps a prescribed relational deployment distinct from the
generated-history state that realizes it.  Exactness includes a two-sided
role/occurrence transport and pointwise preservation and reflection of the
two chronological relations.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open StrongPerimetralTurning
open GeneratedHistoryRuntime

universe uState uStep

structure UnaryDeploymentRealization
    (regime : UnaryProductionRegime.{uState, uStep})
    (deployment : UnaryDeploymentSpecification) where
  reached : RuntimeState regime.parameters
  production : UnaryProductionReceipt regime reached
  relational : ExactRelationalRealization
    deployment.relationalGlobality
    (History.Occurrence reached.history)
    History.OccurrencePrecedes
    History.OccurrenceNext

namespace UnaryDeploymentRealization

def roleOccurrence
    {regime : UnaryProductionRegime.{uState, uStep}}
    {deployment : UnaryDeploymentSpecification}
    (realization : UnaryDeploymentRealization regime deployment) :
    ExactTypeTransport deployment.Role
      (History.Occurrence realization.reached.history) :=
  realization.relational.roleOccurrence

/-- The concrete located formation of a prescribed role. -/
def locatedRole
    {regime : UnaryProductionRegime.{uState, uStep}}
    {deployment : UnaryDeploymentSpecification}
    (realization : UnaryDeploymentRealization regime deployment)
    (role : deployment.Role) :
    History.LocatedStep regime.parameters.Step :=
  (realization.roleOccurrence.forward role).locatedStep

end UnaryDeploymentRealization
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentRealization
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentRealization.roleOccurrence
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryDeploymentRealization.locatedRole
/- AXIOM_AUDIT_END -/
