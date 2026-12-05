import ConstitutiveCircularity.TheoryBridge.Reconstruction.ConcreteCoinductiveRealization
import ConstitutiveCircularity.TheoryBridge.Reconstruction.ProductiveRepresentationalInfinity

/-!
# Terminal conditional reconstruction interfaces

The concrete step, productive regime and future separators stay visible
inputs.  This module exposes no unconditional concrete realization or
representational infinity.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Integration
namespace Reconstruction

open ConstitutiveSearch
open ConstitutiveSearch.ConstitutiveReconstruction
open ConstitutiveSearch.ContinuationSignatures.Reconstruction
open ConstitutiveSearch.TheoryReconstruction

universe uCarrier uLayer uDecoded uShape uPosition
universe uSource uInput uMemory uEvent uObservation uAllow uControl

set_option linter.checkUnivs false in
structure ConditionalReconstructionInterfaces where
  concreteCoalgebra :
    {base : ReconstructibleTheory} →
    {extension : K1InfinitySignature base} →
    {symbol : Fin extension.coalgebraCount} →
    (realization :
      TheoryBridge.Reconstruction.ConcretePolynomialRealization.{
        uCarrier, uLayer, uDecoded, uShape, uPosition} extension symbol) →
    (step : realization.Carrier → realization.Action realization.Carrier) →
      ProductiveCoalgebra.{uShape, uPosition, uCarrier, 0}
        realization.container
  productiveInfinity :
    {Source : Type uSource} →
    {Input : Type uInput} →
    {Memory : Type uMemory} →
    {Event : Type uEvent} →
    {Observation : Type uObservation} →
    {contract : FutureContract.{uSource, uInput, uEvent, uObservation,
      uAllow} Source Input Event Observation} →
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract) →
    (separator : ∀ {left right : ProducedNatural}, left ≠ right →
      FutureSeparator contract
        ((TheoryBridge.Reconstruction.toProducedNaturalExecutedOrbit
          regime).data.source left)
        ((TheoryBridge.Reconstruction.toProducedNaturalExecutedOrbit
          regime).data.source right)) →
      RepresentationallyInfiniteAt contract Memory

@[noinline] def conditionalReconstructionInterfaces :
    ConditionalReconstructionInterfaces.{uCarrier, uLayer, uDecoded,
      uShape, uPosition, uSource, uInput, uMemory, uEvent, uObservation,
      uAllow, uControl} where
  concreteCoalgebra :=
    TheoryBridge.Reconstruction.ConcretePolynomialRealization.toProductiveCoalgebra
  productiveInfinity :=
    TheoryBridge.Reconstruction.productiveRepresentationallyInfiniteAt

end Reconstruction
end Integration
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Integration.Reconstruction.ConditionalReconstructionInterfaces
#print axioms ConstitutiveCircularity.Integration.Reconstruction.conditionalReconstructionInterfaces
/- AXIOM_AUDIT_END -/
