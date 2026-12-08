import ConstitutiveCircularity.Latent.MemoryImage
import ConstitutiveCircularity.Latent.ContractMemoryEquivalenceOnImage
import ConstitutiveCircularity.Latent.ContractMemoryProjectionOnImage
import ConstitutiveCircularity.Latent.DynamicFactorization
import ConstitutiveCircularity.Latent.FoundationAdapter
import ConstitutiveCircularity.Continuation.AdmissibleIdentification

/-!
# Foundation compatibility on positively witnessed images

Every conclusion in this module consumes the image witnesses actually
provided.  No section of the whole memory carrier and no global effective
quotient is constructed.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Latent

universe u v

variable {Source Input Memory LeftMemory RightMemory FineMemory : Type u}
  {Event Observation : Type v}
  {contract : FutureContract Source Input Event Observation}
  {coverage : Coverage contract}

/-- Two witnessed image memories that are actually equal yield an admissible
identification of their carried sources in the adapted reconstructive
contract. -/
def BehavioralMinimality.admissibleIdentificationOfImageEquality
    (minimality : BehavioralMinimality contract Memory)
    {leftMemory rightMemory : Memory}
    (leftWitness :
      MemoryImageWitness coverage minimality.realization leftMemory)
    (rightWitness :
      MemoryImageWitness coverage minimality.realization rightMemory)
    (sameMemory : leftMemory = rightMemory) :
    Reconstruction.AdmissibleIdentification
      (Reconstruction.contractOfHistorical contract)
      minimality.realization.project
      leftWitness.covered.1 rightWitness.covered.1 where
  sufficient := minimality.representationSufficient
  identified :=
    leftWitness.project_exact.trans
      (sameMemory.trans rightWitness.project_exact.symm)

/-- The image-scoped admissible identification reflects to historical future
equivalence. -/
theorem BehavioralMinimality.imageEquality_futureEquivalent
    (minimality : BehavioralMinimality contract Memory)
    {leftMemory rightMemory : Memory}
    (leftWitness :
      MemoryImageWitness coverage minimality.realization leftMemory)
    (rightWitness :
      MemoryImageWitness coverage minimality.realization rightMemory)
    (sameMemory : leftMemory = rightMemory) :
    FutureEquivalent contract
      leftWitness.covered.1 rightWitness.covered.1 :=
  Reconstruction.futureEquivalentToHistorical
    (minimality.admissibleIdentificationOfImageEquality
      leftWitness rightWitness sameMemory).futureEquivalent

/-- A historical separator rejects an identification built from actually
equal witnessed image memories. -/
theorem BehavioralMinimality.imageEquality_rejectedByFutureSeparator
    (minimality : BehavioralMinimality contract Memory)
    {leftMemory rightMemory : Memory}
    (leftWitness :
      MemoryImageWitness coverage minimality.realization leftMemory)
    (rightWitness :
      MemoryImageWitness coverage minimality.realization rightMemory)
    (sameMemory : leftMemory = rightMemory)
    (separator : FutureSeparator contract
      leftWitness.covered.1 rightWitness.covered.1) : False :=
  (minimality.admissibleIdentificationOfImageEquality
      leftWitness rightWitness sameMemory)
    |>.rejectedByFutureSeparator
      (Reconstruction.futureSeparatorOfHistorical separator)

/-- The forward image witness supplied by an on-image equivalence determines
an admissible identification of its two carried source representatives. -/
def ContractMemoryEquivalenceOnImage.forwardAdmissibleIdentification
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory)
    (equivalence : ContractMemoryEquivalenceOnImage
      (coverage := coverage) left right)
    (memory : LeftMemory)
    (witness : MemoryImageWitness coverage left.realization memory) :
    Reconstruction.AdmissibleIdentification
      (Reconstruction.contractOfHistorical contract)
      right.realization.project
      witness.covered.1
      (equivalence.forward_witness memory witness).covered.1 :=
  right.admissibleIdentificationOfImageEquality
    (MemoryImageWitness.ofCovered right.realization witness.covered)
    (equivalence.forward_witness memory witness)
    (equivalence.forward_exact memory witness).symm

/-- The backward image witness supplied by an on-image equivalence determines
the corresponding admissible identification. -/
def ContractMemoryEquivalenceOnImage.backwardAdmissibleIdentification
    (left : BehavioralMinimality contract LeftMemory)
    (right : BehavioralMinimality contract RightMemory)
    (equivalence : ContractMemoryEquivalenceOnImage
      (coverage := coverage) left right)
    (memory : RightMemory)
    (witness : MemoryImageWitness coverage right.realization memory) :
    Reconstruction.AdmissibleIdentification
      (Reconstruction.contractOfHistorical contract)
      left.realization.project
      witness.covered.1
      (equivalence.backward_witness memory witness).covered.1 :=
  left.admissibleIdentificationOfImageEquality
    (MemoryImageWitness.ofCovered left.realization witness.covered)
    (equivalence.backward_witness memory witness)
    (equivalence.backward_exact memory witness).symm

/-- The witness supplied by an on-image forgetting map determines an
admissible identification in the target behavioral memory. -/
def ContractMemoryProjectionOnImage.forgetAdmissibleIdentification
    {fineRealization : ExactRealization contract FineMemory}
    (target : BehavioralMinimality contract Memory)
    (projection : ContractMemoryProjectionOnImage
      (coverage := coverage) fineRealization target)
    (memory : FineMemory)
    (witness : MemoryImageWitness coverage fineRealization memory) :
    Reconstruction.AdmissibleIdentification
      (Reconstruction.contractOfHistorical contract)
      target.realization.project
      witness.covered.1
      (projection.forget_witness memory witness).covered.1 :=
  target.admissibleIdentificationOfImageEquality
    (MemoryImageWitness.ofCovered target.realization witness.covered)
    (projection.forget_witness memory witness)
    (projection.forget_exact memory witness).symm

/-- The dynamic image morphism agrees with the historical source outcome
carried by the state's positive witness. -/
theorem ImageDynamicFactorization.source_outcome_exact
    {basis : FiniteFutureBasis contract}
    (minimality : BehavioralMinimality contract Memory)
    {factorization : DynamicFactorization basis minimality.realization}
    (morphism : ImageDynamicFactorization
      coverage basis minimality.realization factorization)
    (state : MemoryImageState coverage minimality.realization)
    (inputs : List Input) :
    contract.outcome state.witness.covered.1 inputs =
      factorization.outcome
        (observationalSignature basis minimality.realization state.memory)
        inputs := by
  calc
    contract.outcome state.witness.covered.1 inputs =
        minimality.reduced.outcome
          (minimality.realization.project state.witness.covered.1) inputs :=
      minimality.realization.outcome_exact state.witness.covered.1 inputs
    _ = minimality.reduced.outcome state.memory inputs :=
      congrArg (fun memory => minimality.reduced.outcome memory inputs)
        state.witness.project_exact
    _ = factorization.outcome
          (observationalSignature basis minimality.realization state.memory)
          inputs :=
      morphism.reduced_outcome_exact state inputs

/-- The same on-image dynamic equality is visible through the adapted
reconstructive contract, without changing the historical outcome data. -/
theorem ImageDynamicFactorization.reconstructive_source_outcome_exact
    {basis : FiniteFutureBasis contract}
    (minimality : BehavioralMinimality contract Memory)
    {factorization : DynamicFactorization basis minimality.realization}
    (morphism : ImageDynamicFactorization
      coverage basis minimality.realization factorization)
    (state : MemoryImageState coverage minimality.realization)
    (inputs : List Input) :
    (Reconstruction.contractOfHistorical contract).outcome
        state.witness.covered.1 inputs =
      Reconstruction.outcomeOfHistorical
        (factorization.outcome
          (observationalSignature basis minimality.realization state.memory)
          inputs) := by
  calc
    (Reconstruction.contractOfHistorical contract).outcome
        state.witness.covered.1 inputs =
      Reconstruction.outcomeOfHistorical
        (contract.outcome state.witness.covered.1 inputs) :=
      Reconstruction.contractOfHistorical_outcome contract
        state.witness.covered.1 inputs
    _ = Reconstruction.outcomeOfHistorical
        (factorization.outcome
          (observationalSignature basis minimality.realization state.memory)
          inputs) :=
      congrArg Reconstruction.outcomeOfHistorical
        (morphism.source_outcome_exact minimality state inputs)

end Latent
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.admissibleIdentificationOfImageEquality
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.imageEquality_futureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.imageEquality_rejectedByFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.forwardAdmissibleIdentification
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalenceOnImage.backwardAdmissibleIdentification
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjectionOnImage.forgetAdmissibleIdentification
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ImageDynamicFactorization.source_outcome_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ImageDynamicFactorization.reconstructive_source_outcome_exact
/- AXIOM_AUDIT_END -/
