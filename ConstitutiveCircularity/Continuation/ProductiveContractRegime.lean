import ConstitutiveCircularity.Continuation.Reconstruction.GeneralContract
import ConstitutiveCircularity.Foundation.ProductiveCoalgebra

/-!
# Locally productive continuation contracts

A productive regime returns the next request, its exact admission witness, the
next control and the equality relating that control to the contract transition
in one dependent result.  The unary coalgebra adapter retains this same result
as its proof-relevant production receipt.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Reconstruction

open ConstitutiveReconstruction

universe uSource uInput uEvent uObservation uAllow uControl

variable {Source : Type uSource} {Input : Type uInput}
  {Event : Type uEvent} {Observation : Type uObservation}

/-- Proof-relevant receipt that a produced control realizes the contract
transition selected by a produced request. -/
structure ControlSourceExact
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    {Control : Type uControl}
    (source : Control → Source)
    (control : Control) (input : Input) (nextControl : Control) :
    Type (max uSource uControl) where
  exact : source nextControl = contract.next (source control) input

/-- A local controller that positively produces one admitted continuation at
every control. -/
structure ProductiveContractRegime
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation) where
  Control : Type uControl
  initial : Control
  source : Control → Source
  produce : (control : Control) →
    Σ input : Input,
      Σ _authorized : contract.Allow (source control) input,
        Σ nextControl : Control,
          ControlSourceExact contract source control input nextControl

namespace ProductiveContractRegime

/-- The complete dependent result of one local contract production. -/
abbrev ProductionAt
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (control : regime.Control) :=
  Σ input : Input,
    Σ _authorized : contract.Allow (regime.source control) input,
      Σ nextControl : regime.Control,
        ControlSourceExact contract regime.source control input nextControl

/-- A named result of the one stored producer. -/
structure CanonicalContractProductionAt
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (control : regime.Control) where
  production : regime.ProductionAt control
  exact : production = regime.produce control

namespace CanonicalContractProductionAt

/-- Execute the local producer once and retain that exact dependent result. -/
def calculate
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (control : regime.Control) :
    CanonicalContractProductionAt regime control :=
  let production := regime.produce control
  { production := production
    exact := rfl }

def input
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    (production : CanonicalContractProductionAt regime control) : Input :=
  production.production.1

def authorized
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    (production : CanonicalContractProductionAt regime control) :
    contract.Allow (regime.source control) production.input :=
  production.production.2.1

def nextControl
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    (production : CanonicalContractProductionAt regime control) :
    regime.Control :=
  production.production.2.2.1

theorem sourceExact
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    (production : CanonicalContractProductionAt regime control) :
    regime.source production.nextControl =
      contract.next (regime.source control) production.input :=
  production.production.2.2.2.exact

/-- Execute exactly the request and admission witness returned by the named
production. -/
def executedStep
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    (production : CanonicalContractProductionAt regime control) :
    ExecutedStep contract (regime.source control) production.input :=
  perform contract (regime.source control) production.input
    production.authorized

@[simp] theorem executedStep_target
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    (production : CanonicalContractProductionAt regime control) :
    regime.source production.nextControl = production.executedStep.target :=
  production.sourceExact

/-- The produced event is read from the contract after the request was
produced; it is not a free annotation of the regime. -/
def producedEvent
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    (production : CanonicalContractProductionAt regime control) : Event :=
  production.executedStep.producedEvent

/-- The current observation is likewise read from the computed source. -/
def observation
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    (_production : CanonicalContractProductionAt regime control) :
    Observation :=
  contract.read (regime.source control)

end CanonicalContractProductionAt

/-- A finite request for successive locally produced contract steps.  Its
next index is calculated from the canonical production at the current
control. -/
inductive FiniteProductiveContractDemand
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract) :
    regime.Control →
      Type (max (max (max uSource uInput) uAllow) uControl)
  | stop (control : regime.Control) :
      FiniteProductiveContractDemand regime control
  | deepen (control : regime.Control)
      (tail : FiniteProductiveContractDemand regime
        (CanonicalContractProductionAt.calculate regime control).nextControl) :
      FiniteProductiveContractDemand regime control

namespace FiniteProductiveContractDemand

def depth
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control} :
    FiniteProductiveContractDemand regime control → Nat
  | .stop _ => 0
  | .deepen _ tail => tail.depth + 1

def terminalControl
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract} :
    {control : regime.Control} →
    FiniteProductiveContractDemand regime control → regime.Control
  | _, .stop control => control
  | _, .deepen _ tail => tail.terminalControl

end FiniteProductiveContractDemand

/-- A finite trace retaining, at every requested step, the named canonical
production actually used to continue. -/
inductive ProductiveContractTrace
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract) :
    {control : regime.Control} →
    FiniteProductiveContractDemand regime control →
      Type (max (max (max (max uSource uInput) uAllow) uControl) uEvent)
  | stop (control : regime.Control) :
      ProductiveContractTrace regime (.stop control)
  | deepen (control : regime.Control)
      (production : CanonicalContractProductionAt regime control)
      (productionExact : production =
        CanonicalContractProductionAt.calculate regime control)
      {tailDemand : FiniteProductiveContractDemand regime
        (CanonicalContractProductionAt.calculate regime control).nextControl}
      (tail : ProductiveContractTrace regime tailDemand) :
      ProductiveContractTrace regime (.deepen control tailDemand)

namespace ProductiveContractTrace

/-- Calculate the trace by structural recursion on the positive finite
demand. -/
def calculate
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract) :
    {control : regime.Control} →
    (demand : FiniteProductiveContractDemand regime control) →
      ProductiveContractTrace regime demand
  | _, .stop control => .stop control
  | _, .deepen control tail =>
      .deepen control
        (CanonicalContractProductionAt.calculate regime control) rfl
        (calculate regime tail)

def requests
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    {demand : FiniteProductiveContractDemand regime control} :
    ProductiveContractTrace regime demand → List Input
  | .stop _ => []
  | .deepen _ production _ tail => production.input :: tail.requests

def events
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    {demand : FiniteProductiveContractDemand regime control} :
    ProductiveContractTrace regime demand → List Event
  | .stop _ => []
  | .deepen _ production _ tail =>
      production.producedEvent :: tail.events

/-- The source of the produced next control is exactly the target of the
executed step retained at the head of a nonempty trace. -/
theorem headTargetExact
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    {regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract}
    {control : regime.Control}
    {tailDemand : FiniteProductiveContractDemand regime
      (CanonicalContractProductionAt.calculate regime control).nextControl}
    (trace : ProductiveContractTrace regime
      (.deepen control tailDemand)) :
    regime.source
        (CanonicalContractProductionAt.calculate regime control).nextControl =
      (CanonicalContractProductionAt.calculate regime control).executedStep.target := by
  cases trace with
  | deepen _ production productionExact _ =>
      cases productionExact
      exact CanonicalContractProductionAt.executedStep_target
        (CanonicalContractProductionAt.calculate regime control)

end ProductiveContractTrace

/-- The one-shape, one-position signature used by the contract adapter. -/
abbrev unarySignature : PolynomialContainerSignature where
  Shape := Unit
  Position := fun _ => Unit

/-- Receipt for the unary layer.  It stores the complete named contract
production whose next control indexes the layer successor. -/
inductive UnaryProduced
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (control : regime.Control) :
    CoalgebraLayer unarySignature regime.Control →
      Type (max (max (max uInput uAllow) uControl) uSource)
  | exact (production : CanonicalContractProductionAt regime control) :
      UnaryProduced regime control
        { shape := ()
          successor := fun _ => production.nextControl }

/-- Adapt the local contract producer to the generic productive-coalgebra
kernel. The same named production supplies both the successor and receipt. -/
def toUnaryProductiveCoalgebra
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation}
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract) :
    ProductiveCoalgebra unarySignature where
  State := regime.Control
  Produced := UnaryProduced regime
  produce := fun control =>
    let production := CanonicalContractProductionAt.calculate regime control
    ⟨{ shape := ()
       successor := fun _ => production.nextControl },
      UnaryProduced.exact production⟩

end ProductiveContractRegime
end Reconstruction
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ControlSourceExact
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.ProductionAt
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.calculate
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.input
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.authorized
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.nextControl
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.sourceExact
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.executedStep
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.executedStep_target
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.producedEvent
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.CanonicalContractProductionAt.observation
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.FiniteProductiveContractDemand
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.FiniteProductiveContractDemand.depth
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.FiniteProductiveContractDemand.terminalControl
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.ProductiveContractTrace
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.ProductiveContractTrace.calculate
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.ProductiveContractTrace.requests
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.ProductiveContractTrace.events
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.ProductiveContractTrace.headTargetExact
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.unarySignature
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.UnaryProduced
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.ProductiveContractRegime.toUnaryProductiveCoalgebra
/- AXIOM_AUDIT_END -/
