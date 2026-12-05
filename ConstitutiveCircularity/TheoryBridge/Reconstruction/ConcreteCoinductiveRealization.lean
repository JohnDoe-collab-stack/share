import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Foundation.ProofRelevantBisimulation
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.NuFormation

/-!
# Conditional concrete realization of one internal coinductive polynomial

This is the first module allowed to see both the internal `K1Infinity`
signature and the foundation-level productive-coalgebra kernel.  It receives a
concrete decoder and exact transports; none is extracted from the relative
model.  A received concrete step is then the sole source of the local
producer.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryBridge
namespace Reconstruction

open ConstitutiveReconstruction
open TheoryReconstruction

universe uCarrier uLayer uDecoded uShape uPosition

/-- Exact agreement between one closed internal polynomial action and a
received concrete action.  The decoder is local to this realization. -/
structure ConcreteInterpretationAgreement
    (base : ReconstructibleTheory)
    (code : K1pPolynomialCode base.signature 0)
    (Carrier : Type uCarrier)
    (Action : Type uCarrier → Type uLayer) where
  carrierCode : K1pRawType base.signature 0
  carrierFormed :
    K1pChecking.Derivation base.signature
      (.wellFormedType .empty carrierCode)
  actionFormed :
    K1pChecking.Derivation base.signature
      (.wellFormedType .empty (code.action carrierCode))
  decodeClosedType : K1pRawType base.signature 0 → Type uDecoded
  carrierMeaning :
    ExactTypeTransport (decodeClosedType carrierCode) Carrier
  actionMeaning :
    ExactTypeTransport (decodeClosedType (code.action carrierCode))
      (Action Carrier)

/-- Positive concrete realization of one received coinductive symbol. -/
structure ConcretePolynomialRealization
    {base : ReconstructibleTheory}
    (extension : K1InfinitySignature base)
    (symbol : Fin extension.coalgebraCount) where
  Carrier : Type uCarrier
  Action : Type uCarrier → Type uLayer
  mapAction : {Source Target : Type uCarrier} →
    (Source → Target) → Action Source → Action Target
  container : PolynomialContainerSignature.{uShape, uPosition}
  actionLayer : (State : Type uCarrier) →
    ExactTypeTransport (Action State)
      (CoalgebraLayer container State)
  mapAction_identity : (State : Type uCarrier) →
    (layer : Action State) →
      mapAction (fun value => value) layer = layer
  mapAction_composition : {First Middle Last : Type uCarrier} →
    (first : First → Middle) → (second : Middle → Last) →
    (layer : Action First) →
      mapAction second (mapAction first layer) =
        mapAction (fun value => second (first value)) layer
  actionLayer_map : {Source Target : Type uCarrier} →
    (transform : Source → Target) → (layer : Action Source) →
      CoalgebraLayer.Related Eq
        ((actionLayer Target).forward (mapAction transform layer))
        (CoalgebraLayer.map transform
          ((actionLayer Source).forward layer))
  internalActionAgreement :
    ConcreteInterpretationAgreement.{uCarrier, uLayer, uDecoded} base
      (extension.polynomial symbol) Carrier Action

/-- Proof-relevant receipt that the retained layer is exactly the one obtained
by transporting the concrete step through `actionLayer`. -/
structure ConcretePolynomialProductionReceipt
    {base : ReconstructibleTheory}
    {extension : K1InfinitySignature base}
    {symbol : Fin extension.coalgebraCount}
    (realization : ConcretePolynomialRealization extension symbol)
    (step : realization.Carrier → realization.Action realization.Carrier)
    (source : realization.Carrier)
    (layer : CoalgebraLayer realization.container realization.Carrier) where
  retained : Unit
  exact : layer =
    (realization.actionLayer realization.Carrier).forward (step source)

namespace ConcretePolynomialRealization

/-- A received concrete step generates one local productive coalgebra.  The
layer and its receipt are returned in the same dependent pair. -/
def toProductiveCoalgebra
    {base : ReconstructibleTheory}
    {extension : K1InfinitySignature base}
    {symbol : Fin extension.coalgebraCount}
    (realization : ConcretePolynomialRealization extension symbol)
    (step : realization.Carrier → realization.Action realization.Carrier) :
    ProductiveCoalgebra realization.container where
  State := realization.Carrier
  Produced := ConcretePolynomialProductionReceipt realization step
  produce := fun source =>
    let layer :=
      (realization.actionLayer realization.Carrier).forward (step source)
    ⟨layer, ⟨(), rfl⟩⟩

@[simp] theorem toProductiveCoalgebra_layer
    {base : ReconstructibleTheory}
    {extension : K1InfinitySignature base}
    {symbol : Fin extension.coalgebraCount}
    (realization : ConcretePolynomialRealization extension symbol)
    (step : realization.Carrier → realization.Action realization.Carrier)
    (source : realization.Carrier) :
    ((realization.toProductiveCoalgebra step).produce source).1 =
      (realization.actionLayer realization.Carrier).forward (step source) :=
  rfl

/-- The concrete functor action and the foundation-level layer map agree
pointwise through the received exact realization. -/
def actionLayerMapAgreement
    {base : ReconstructibleTheory}
    {extension : K1InfinitySignature base}
    {symbol : Fin extension.coalgebraCount}
    (realization : ConcretePolynomialRealization extension symbol)
    {Source Target : Type uCarrier}
    (transform : Source → Target)
    (layer : realization.Action Source) :
    CoalgebraLayer.Related Eq
      ((realization.actionLayer Target).forward
        (realization.mapAction transform layer))
      (CoalgebraLayer.map transform
        ((realization.actionLayer Source).forward layer)) :=
  realization.actionLayer_map transform layer

end ConcretePolynomialRealization

/-- A concrete bisimulation transports each finite demand and proves exact
agreement of the resulting canonical observations. -/
def concreteCoinductiveObservationAgreement
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {left : ProductiveCoalgebra signature}
    {right : ProductiveCoalgebra signature}
    (bisimulation : ProofRelevantBisimulation left right)
    {leftState : left.State} {rightState : right.State}
    (related : bisimulation.Relation leftState rightState)
    (demand : FiniteObservationDemand left leftState) :
    FiniteObservationAgreement signature
      (canonicalPrefix left demand).observe
      (canonicalPrefix right
        (bisimulation.transportDemand related demand)).observe :=
  bisimulation.canonicalObservationAgreement related demand

/-- Any already received container has a canonical exact realization whose
concrete action is its layer type. -/
def layerActionRealization
    {base : ReconstructibleTheory}
    {extension : K1InfinitySignature base}
    {symbol : Fin extension.coalgebraCount}
    (Carrier : Type uCarrier)
    (container : PolynomialContainerSignature.{uShape, uPosition})
    (agreement : ConcreteInterpretationAgreement base
      (extension.polynomial symbol) Carrier
      (fun State => CoalgebraLayer container State)) :
    ConcretePolynomialRealization extension symbol where
  Carrier := Carrier
  Action := fun State => CoalgebraLayer container State
  mapAction := CoalgebraLayer.map
  container := container
  actionLayer := fun State => ExactTypeTransport.reflexive _
  mapAction_identity := by
    intro State layer
    rfl
  mapAction_composition := by
    intro First Middle Last first second layer
    rfl
  actionLayer_map := fun transform layer =>
    CoalgebraLayer.mapComposition (fun value => value) transform layer
  internalActionAgreement := agreement

/-- Container with no recursive position: the minimal constant instance. -/
def constantPolynomialContainer : PolynomialContainerSignature where
  Shape := Unit
  Position := fun _ => Empty

/-- Container with one recursive position: the minimal unary instance. -/
def unaryPolynomialContainer : PolynomialContainerSignature where
  Shape := Unit
  Position := fun _ => Unit

/-- Minimal exact realization of the constant container, conditional only on
the explicitly received internal-action agreement. -/
def constantPolynomialRealization
    {base : ReconstructibleTheory}
    {extension : K1InfinitySignature base}
    {symbol : Fin extension.coalgebraCount}
    (Carrier : Type uCarrier)
    (agreement : ConcreteInterpretationAgreement base
      (extension.polynomial symbol) Carrier
      (fun State => CoalgebraLayer constantPolynomialContainer State)) :
    ConcretePolynomialRealization extension symbol :=
  layerActionRealization Carrier constantPolynomialContainer agreement

/-- Minimal exact realization of the unary container, conditional only on
the explicitly received internal-action agreement. -/
def unaryPolynomialRealization
    {base : ReconstructibleTheory}
    {extension : K1InfinitySignature base}
    {symbol : Fin extension.coalgebraCount}
    (Carrier : Type uCarrier)
    (agreement : ConcreteInterpretationAgreement base
      (extension.polynomial symbol) Carrier
      (fun State => CoalgebraLayer unaryPolynomialContainer State)) :
    ConcretePolynomialRealization extension symbol :=
  layerActionRealization Carrier unaryPolynomialContainer agreement

end Reconstruction
end TheoryBridge
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ConcreteInterpretationAgreement
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ConcretePolynomialRealization
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ConcretePolynomialProductionReceipt
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ConcretePolynomialRealization.toProductiveCoalgebra
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ConcretePolynomialRealization.toProductiveCoalgebra_layer
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ConcretePolynomialRealization.actionLayerMapAgreement
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.concreteCoinductiveObservationAgreement
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.layerActionRealization
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.constantPolynomialContainer
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.unaryPolynomialContainer
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.constantPolynomialRealization
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.unaryPolynomialRealization
/- AXIOM_AUDIT_END -/
