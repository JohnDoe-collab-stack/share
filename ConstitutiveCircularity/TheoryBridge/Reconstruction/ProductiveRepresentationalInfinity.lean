import ConstitutiveCircularity.TheoryBridge.Reconstruction.ProductiveOrbit
import ConstitutiveCircularity.TheoryBridge.Reconstruction.RepresentationalInfinity

/-!
# Productive separation and representational infinity

Productivity and separation remain independent inputs.  Once both are
received, the established P13 chain supplies an injection into every exact
memory and rejects every positive finite presentation of that memory.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryBridge
namespace Reconstruction

open ContinuationSignatures.Reconstruction
open ConstitutiveReconstruction

universe uSource uInput uMemory uEvent uObservation uAllow uControl

variable {Source : Type uSource} {Input : Type uInput}
  {Memory : Type uMemory} {Event : Type uEvent}
  {Observation : Type uObservation}
  {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
    Source Input Event Observation}

/-- The P13 orbit data whose requests are those already derived from the local
producer. -/
def productiveProducedNaturalOrbitData
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract) :
    ProducedNaturalOrbitData contract where
  initial := productiveSource regime .zeroC
  request := productiveRequest regime

@[simp] theorem productiveProducedNaturalOrbitData_source
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract) :
    (index : ProducedNatural) →
      (productiveProducedNaturalOrbitData regime).source index =
        productiveSource regime index
  | .zeroC => rfl
  | .succC prior => by
      change
        contract.next
            ((productiveProducedNaturalOrbitData regime).source prior)
            (productiveRequest regime prior) =
          productiveSource regime prior.succC
      rw [productiveProducedNaturalOrbitData_source regime prior]
      exact (productiveSource_successor regime prior).symm

/-- Adapt the already derived local orbit to the P13 executed-orbit interface.
This is the first P16 module that imports the P13 representational-infinity
chain. -/
def toProducedNaturalExecutedOrbit
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract) :
    ProducedNaturalExecutedOrbit contract where
  data := productiveProducedNaturalOrbitData regime
  authorized prior :=
    (productiveProducedNaturalOrbitData_source regime prior).symm ▸
      productiveAuthorization regime prior

@[simp] theorem toProducedNaturalExecutedOrbit_source
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (index : ProducedNatural) :
    (toProducedNaturalExecutedOrbit regime).data.source index =
      productiveSource regime index :=
  productiveProducedNaturalOrbitData_source regime index

@[simp] theorem toProducedNaturalExecutedOrbit_request
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (index : ProducedNatural) :
    (toProducedNaturalExecutedOrbit regime).data.request index =
      productiveRequest regime index :=
  rfl

/-- Attach positively received future separators to the independently
generated productive orbit. -/
def separatedProductiveOrbit
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (separator : ∀ {left right : ProducedNatural}, left ≠ right →
      FutureSeparator contract
        ((toProducedNaturalExecutedOrbit regime).data.source left)
        ((toProducedNaturalExecutedOrbit regime).data.source right)) :
    ProducedNaturalFutureSeparation contract where
  orbit := toProducedNaturalExecutedOrbit regime
  separator := separator

/-- Every exact memory contains an injective image of the produced indices. -/
theorem productiveExactMemoryEmbedding_injective
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (separator : ∀ {left right : ProducedNatural}, left ≠ right →
      FutureSeparator contract
        ((toProducedNaturalExecutedOrbit regime).data.source left)
        ((toProducedNaturalExecutedOrbit regime).data.source right))
    (realization : ExactRealization contract Memory) :
    Function.Injective
      ((separatedProductiveOrbit regime separator).exactMemoryEmbedding
        realization) :=
  (separatedProductiveOrbit regime separator).exactMemoryEmbedding_injective
    realization

/-- A productive orbit equipped with received separators is
representationally infinite in every exact memory carrier. -/
theorem productiveRepresentationallyInfiniteAt
    (regime : ProductiveContractRegime.{uSource, uInput, uEvent,
      uObservation, uAllow, uControl} contract)
    (separator : ∀ {left right : ProducedNatural}, left ≠ right →
      FutureSeparator contract
        ((toProducedNaturalExecutedOrbit regime).data.source left)
        ((toProducedNaturalExecutedOrbit regime).data.source right)) :
    RepresentationallyInfiniteAt contract Memory :=
  (separatedProductiveOrbit regime separator).representationallyInfiniteAt
    Memory

end Reconstruction
end TheoryBridge
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.productiveProducedNaturalOrbitData
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.productiveProducedNaturalOrbitData_source
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.toProducedNaturalExecutedOrbit
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.toProducedNaturalExecutedOrbit_source
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.toProducedNaturalExecutedOrbit_request
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.separatedProductiveOrbit
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.productiveExactMemoryEmbedding_injective
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.productiveRepresentationallyInfiniteAt
/- AXIOM_AUDIT_END -/
