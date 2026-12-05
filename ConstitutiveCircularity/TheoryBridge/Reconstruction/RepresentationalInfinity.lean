import ConstitutiveCircularity.Runtime.ProducedNatural
import ConstitutiveCircularity.TheoryBridge.Reconstruction.InternalNaturalComparison
import ConstitutiveCircularity.Continuation.Execution
import ConstitutiveCircularity.Continuation.RepresentationalInfinity
import ConstitutiveCircularity.TheoryBridge.ProducedNaturalComparison

/-!
# Produced-natural orbits and exact-memory infinity

The indexed sources below are calculated from one initial source and the
executed requests. An arbitrary host function into the source type is not part
of the interface.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryBridge
namespace Reconstruction

open ConstitutiveReconstruction
open ContinuationSignatures.Reconstruction
open TheoryReconstruction

universe uSource uInput uMemory uEvent uObservation uAllow

variable {Source : Type uSource} {Input : Type uInput}
  {Memory : Type uMemory} {Event : Type uEvent}
  {Observation : Type uObservation}
  {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
    Source Input Event Observation}

structure ProducedNaturalOrbitData
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation) where
  initial : Source
  request : ProducedNatural → Input

def ProducedNaturalOrbitData.source
    (orbit : ProducedNaturalOrbitData contract) : ProducedNatural → Source
  | .zeroC => orbit.initial
  | .succC prior =>
      contract.next (orbit.source prior) (orbit.request prior)

namespace ProducedNaturalOrbitData

@[simp] theorem source_zero
    (orbit : ProducedNaturalOrbitData contract) :
    orbit.source .zeroC = orbit.initial :=
  rfl

@[simp] theorem source_succ
    (orbit : ProducedNaturalOrbitData contract)
    (prior : ProducedNatural) :
    orbit.source prior.succC =
      contract.next (orbit.source prior) (orbit.request prior) :=
  rfl

end ProducedNaturalOrbitData

structure ProducedNaturalExecutedOrbit
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation) where
  data : ProducedNaturalOrbitData contract
  authorized : (prior : ProducedNatural) →
    contract.Allow (data.source prior) (data.request prior)

namespace ProducedNaturalExecutedOrbit

def executedStep
    (orbit : ProducedNaturalExecutedOrbit contract)
    (prior : ProducedNatural) :
    ExecutedStep contract (orbit.data.source prior)
      (orbit.data.request prior) where
  authorized := orbit.authorized prior

@[simp] theorem executedStep_target
    (orbit : ProducedNaturalExecutedOrbit contract)
    (prior : ProducedNatural) :
    (orbit.executedStep prior).target = orbit.data.source prior.succC :=
  rfl

end ProducedNaturalExecutedOrbit

structure ProducedNaturalFutureSeparation
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation) where
  orbit : ProducedNaturalExecutedOrbit contract
  separator : ∀ {left right}, left ≠ right →
    FutureSeparator contract
      (orbit.data.source left) (orbit.data.source right)

namespace ProducedNaturalFutureSeparation

def indexDecidableEq : (left right : ProducedNatural) → Decidable (left = right)
  | .zeroC, .zeroC => isTrue rfl
  | .zeroC, .succC _ => isFalse (fun same => by cases same)
  | .succC _, .zeroC => isFalse (fun same => by cases same)
  | .succC left, .succC right =>
      match indexDecidableEq left right with
      | isTrue same => isTrue (congrArg ProducedNatural.succC same)
      | isFalse different => isFalse (fun same =>
          different (ProducedNatural.succC.inj same))

def exactMemoryEmbedding
    (separation : ProducedNaturalFutureSeparation contract)
    (realization : ExactRealization contract Memory) :
    ProducedNatural → Memory :=
  fun index => realization.project (separation.orbit.data.source index)

theorem exactMemoryEmbedding_injective
    (separation : ProducedNaturalFutureSeparation contract)
    (realization : ExactRealization contract Memory) :
    Function.Injective (separation.exactMemoryEmbedding realization) := by
  intro left right sameMemory
  cases indexDecidableEq left right with
  | isTrue sameIndex => exact sameIndex
  | isFalse different =>
      exact False.elim
        ((realization.distinct_memory_of_separator
          (separation.separator different)) sameMemory)

def countableSeparation
    (separation : ProducedNaturalFutureSeparation contract) :
    CountableFutureSeparation contract where
  source depth :=
    separation.orbit.data.source (ProducedNatural.constituteNat depth)
  separator {left right} different :=
    separation.separator (by
      intro sameProduced
      apply different
      calc
        left = ProducedNatural.readNat
            (ProducedNatural.constituteNat left) :=
          (ProducedNatural.read_constitute left).symm
        _ = ProducedNatural.readNat
            (ProducedNatural.constituteNat right) :=
          congrArg ProducedNatural.readNat sameProduced
        _ = right := ProducedNatural.read_constitute right)

@[simp] theorem countableSeparation_source
    (separation : ProducedNaturalFutureSeparation contract)
    (depth : Nat) :
    separation.countableSeparation.source depth =
      separation.orbit.data.source
        (ProducedNatural.constituteNat depth) :=
  rfl

theorem representationallyInfiniteAt
    (separation : ProducedNaturalFutureSeparation contract)
    (Memory : Type uMemory) :
    RepresentationallyInfiniteAt contract Memory :=
  RepresentationallyInfiniteAt.ofCountableFutureSeparation
    separation.countableSeparation Memory

theorem source_nat_roundTrip
    (separation : ProducedNaturalFutureSeparation contract)
    (index : ProducedNatural) :
    separation.orbit.data.source
        (ProducedNatural.constituteNat (ProducedNatural.readNat index)) =
      separation.orbit.data.source index :=
  congrArg separation.orbit.data.source
    (ProducedNatural.constitute_read index)

theorem internalNaturalIndex_injective
    (signature : K1pBindingSignature) (scope : Nat) :
    Function.Injective
      (internalNaturalTermOfProduced signature scope) :=
  internalNaturalTermOfProduced_injective signature scope

def separatorFromInternalDifference
    (separation : ProducedNaturalFutureSeparation contract)
    (signature : K1pBindingSignature) (scope : Nat)
    {left right : ProducedNatural}
    (different :
      internalNaturalTermOfProduced signature scope left ≠
        internalNaturalTermOfProduced signature scope right) :
    FutureSeparator contract
      (separation.orbit.data.source left)
      (separation.orbit.data.source right) :=
  separation.separator (fun sameIndex =>
    different (congrArg
      (internalNaturalTermOfProduced signature scope) sameIndex))

end ProducedNaturalFutureSeparation
end Reconstruction
end TheoryBridge
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalOrbitData
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalOrbitData.source
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalOrbitData.source_zero
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalOrbitData.source_succ
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalExecutedOrbit
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalExecutedOrbit.executedStep
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalExecutedOrbit.executedStep_target
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.indexDecidableEq
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.exactMemoryEmbedding
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.exactMemoryEmbedding_injective
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.countableSeparation
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.countableSeparation_source
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.representationallyInfiniteAt
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.source_nat_roundTrip
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.internalNaturalIndex_injective
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.ProducedNaturalFutureSeparation.separatorFromInternalDifference
/- AXIOM_AUDIT_END -/
