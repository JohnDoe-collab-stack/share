import ConstitutiveCircularity.Relation.Grouping.Normalization
set_option genInjectivity false
namespace ConstitutiveSearch.Grouping
universe u v

structure AcceptanceAction (rules : Rules.{u}) where
  Payload : rules.State → Type v
  Accept : (x : rules.State) → Payload x → Prop
  act : ∀ {x y}, rules.Step x y → Payload x → Payload y
  preserves : ∀ {x y} (step : rules.Step x y) (data : Payload x),
    Accept x data → Accept y (act step data)

namespace AcceptanceAction
variable {rules : Rules.{u}}
def transport (norm : AcceptanceAction.{u,v} rules) {x y} (path : Trace rules.Step x y) :
    norm.Payload x → norm.Payload y := Trace.act (Step := rules.Step) (D := norm.Payload) norm.act path

theorem transport_preserves (norm : AcceptanceAction.{u,v} rules) {x y}
    (path : Trace rules.Step x y) (data : norm.Payload x) (accepted : norm.Accept x data) :
    norm.Accept y (norm.transport path data) :=
  Trace.act_preserves (Step := rules.Step) (D := norm.Payload) norm.act norm.Accept norm.preserves path data accepted

theorem transport_composes (norm : AcceptanceAction.{u,v} rules) {x y z}
    (first : Trace rules.Step x y) (second : Trace rules.Step y z) (data : norm.Payload x) :
    norm.transport (first.append second) data = norm.transport second (norm.transport first data) :=
  Trace.act_append (Step := rules.Step) (D := norm.Payload) norm.act first second data

/-- Endpoint confluence does not supply this extra law on payload transports. -/
def Coherent (norm : AcceptanceAction.{u,v} rules) : Prop :=
  ∀ {x y} (first second : Trace rules.Step x y) (data : norm.Payload x),
    norm.transport first data = norm.transport second data
end AcceptanceAction
end ConstitutiveSearch.Grouping
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.Grouping.AcceptanceAction.transport
#print axioms ConstitutiveSearch.Grouping.AcceptanceAction.transport_preserves
#print axioms ConstitutiveSearch.Grouping.AcceptanceAction.transport_composes
/- AXIOM_AUDIT_END -/
