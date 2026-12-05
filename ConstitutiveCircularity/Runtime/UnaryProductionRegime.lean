import ConstitutiveCircularity.Foundation.UnaryDeploymentSpecification
import ConstitutiveCircularity.Runtime.GeneratedHistory

/-!
# Unary production regimes

A unary production regime packages the canonical generated-history parameters
with the one positive producer that is actually executed.  No alternative
successor operation is introduced here.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open GeneratedHistoryRuntime

universe uState uStep

set_option linter.checkUnivs false in
structure UnaryProductionRegime where
  parameters : Parameters.{uState, uStep}
  producer : TotalProducer parameters

namespace UnaryProductionRegime

/-- The canonical unary regime used to constitute the first internal natural
object. -/
def canonical : UnaryProductionRegime where
  parameters :=
    { State := Unit
      Step := UnaryRoleStep
      origin := () }
  producer :=
    { produce := fun _ => ⟨(), UnaryRoleStep.next⟩ }

end UnaryProductionRegime

/-- Positive receipt that a runtime state was reached solely by repeated
execution of the one producer stored by the unary regime. The reached state is
an index, so an independently assembled history cannot be substituted for the
producer's exact output. -/
inductive UnaryProductionReceipt
    (regime : UnaryProductionRegime.{uState, uStep}) :
    RuntimeState regime.parameters → Type (max (uState + 1) (uStep + 1))
  | root : UnaryProductionReceipt regime (RuntimeState.root regime.parameters)
  | extend {source : RuntimeState regime.parameters}
      (prior : UnaryProductionReceipt regime source) :
      UnaryProductionReceipt regime (regime.producer.execute source).next

end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryProductionRegime
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryProductionRegime.canonical
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryProductionReceipt
/- AXIOM_AUDIT_END -/
