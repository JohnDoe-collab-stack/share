import ConstitutiveCircularity.Latent.FoundationAdapter
import ConstitutiveCircularity.Latent.EffectiveBehavioralQuotient
import ConstitutiveCircularity.Continuation.AdmissibleIdentification
import ConstitutiveCircularity.Latent.ContractMemoryEquivalence
import ConstitutiveCircularity.Latent.ContractMemoryProjection

/-!
# Global compatibility with the reconstructive foundation

This terminal module connects the effective fiber presentations to the latent
maps already constructed from global coverage.  The generic pointwise
factorization and its uniqueness are consumed directly, while the existing
latent uniqueness theorems remain the authority for the concrete carrier maps.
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

/-- An equality in behavioral memory is an admissible identification for the
adapted reconstructive contract, using the same sufficient realization. -/
def BehavioralMinimality.admissibleIdentification
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (related : BehavioralFiberRelation minimality left right) :
    Reconstruction.AdmissibleIdentification
      (Reconstruction.contractOfHistorical contract)
      minimality.realization.project left right where
  sufficient := minimality.representationSufficient
  identified := related.sameMemory

/-- The reconstructive admissible-identification theorem reflects to the
historical future contract. -/
theorem BehavioralMinimality.admissibleIdentification_futureEquivalent
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (related : BehavioralFiberRelation minimality left right) :
    FutureEquivalent contract left right :=
  Reconstruction.futureEquivalentToHistorical
    (minimality.admissibleIdentification related).futureEquivalent

/-- The foundation route and the direct latent route establish the same
propositional future equivalence. -/
theorem BehavioralMinimality.admissibleIdentification_futureEquivalent_agrees
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (related : BehavioralFiberRelation minimality left right) :
    minimality.admissibleIdentification_futureEquivalent related =
      related.futureEquivalent minimality :=
  Subsingleton.elim _ _

/-- A historical finite separator rejects the adapted admissible
identification. -/
theorem BehavioralMinimality.rejectedByHistoricalFutureSeparator
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (related : BehavioralFiberRelation minimality left right)
    (separator : FutureSeparator contract left right) : False :=
  (minimality.admissibleIdentification related).rejectedByFutureSeparator
    (Reconstruction.futureSeparatorOfHistorical separator)

/-- A historical admission separator is converted before the generic
admissible-identification rejection is applied. -/
theorem BehavioralMinimality.rejectedByHistoricalAdmissionSeparator
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (related : BehavioralFiberRelation minimality left right)
    (separator : AdmissionWitnessSeparator contract left right) : False :=
  (minimality.admissibleIdentification related)
    |>.rejectedByAdmissionWitnessSeparator
      (Reconstruction.admissionWitnessSeparatorOfHistorical separator)

/-- The right minimal memory projection is invariant on every left behavioral
fiber. -/
def ContractMemoryEquivalence.forwardInvariant
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory) :
    ConstitutiveReconstruction.ClassInvariantMap
      (BehavioralFiberRelation left.minimality) RightMemory where
  map := right.minimality.realization.project
  respects := fun related =>
    (right.minimality.fibers_exact _ _).2
      (related.futureEquivalent left.minimality)

/-- The existing forward map, packaged as a factorization of the effective
left behavioral quotient. -/
def ContractMemoryEquivalence.forwardFactorization
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory) :
    ConstitutiveReconstruction.PointwiseQuotientFactorization
      left.effectiveBehavioralQuotient
      (ContractMemoryEquivalence.forwardInvariant left right) where
  factor := ContractMemoryEquivalence.forwardMemory left right
  commutes := (ContractMemoryEquivalence.construct left right).project_exact

/-- Generic quotient uniqueness identifies the existing forward map with the
canonical descended map. -/
theorem ContractMemoryEquivalence.forwardFactorization_uniqueAt
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory)
    (memory : LeftMemory) :
    (ContractMemoryEquivalence.forwardFactorization left right).factor memory =
      (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
        left.effectiveBehavioralQuotient
        (ContractMemoryEquivalence.forwardInvariant left right)).factor memory :=
  ConstitutiveReconstruction.PointwiseQuotientFactorization.uniqueAt
    left.effectiveBehavioralQuotient
    (ContractMemoryEquivalence.forwardInvariant left right)
    (ContractMemoryEquivalence.forwardFactorization left right)
    memory

/-- The latent uniqueness authority independently recognizes the canonical
descended map as the already constructed forward map. -/
theorem ContractMemoryEquivalence.canonicalForward_eq_forwardMemory
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory)
    (memory : LeftMemory) :
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
        left.effectiveBehavioralQuotient
        (ContractMemoryEquivalence.forwardInvariant left right)).factor memory =
      ContractMemoryEquivalence.forwardMemory left right memory :=
  ContractMemoryEquivalence.forward_unique left right
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
      left.effectiveBehavioralQuotient
      (ContractMemoryEquivalence.forwardInvariant left right)).factor
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
      left.effectiveBehavioralQuotient
      (ContractMemoryEquivalence.forwardInvariant left right)).commutes
    memory

/-- The left minimal memory projection is invariant on every right behavioral
fiber. -/
def ContractMemoryEquivalence.backwardInvariant
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory) :
    ConstitutiveReconstruction.ClassInvariantMap
      (BehavioralFiberRelation right.minimality) LeftMemory where
  map := left.minimality.realization.project
  respects := fun related =>
    (left.minimality.fibers_exact _ _).2
      (related.futureEquivalent right.minimality)

/-- The existing backward map, packaged as the opposite factorization. -/
def ContractMemoryEquivalence.backwardFactorization
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory) :
    ConstitutiveReconstruction.PointwiseQuotientFactorization
      right.effectiveBehavioralQuotient
      (ContractMemoryEquivalence.backwardInvariant left right) where
  factor := ContractMemoryEquivalence.backwardMemory left right
  commutes := by
    intro source
    let equivalence := ContractMemoryEquivalence.construct left right
    change equivalence.backward
        (right.minimality.realization.project source) =
      left.minimality.realization.project source
    rw [← equivalence.project_exact source]
    exact equivalence.backward_forward
      (left.minimality.realization.project source)

/-- Generic quotient uniqueness identifies the existing backward map with the
canonical opposite descended map. -/
theorem ContractMemoryEquivalence.backwardFactorization_uniqueAt
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory)
    (memory : RightMemory) :
    (ContractMemoryEquivalence.backwardFactorization left right).factor memory =
      (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
        right.effectiveBehavioralQuotient
        (ContractMemoryEquivalence.backwardInvariant left right)).factor memory :=
  ConstitutiveReconstruction.PointwiseQuotientFactorization.uniqueAt
    right.effectiveBehavioralQuotient
    (ContractMemoryEquivalence.backwardInvariant left right)
    (ContractMemoryEquivalence.backwardFactorization left right)
    memory

/-- The latent inverse uniqueness authority recognizes the canonical opposite
descended map. -/
theorem ContractMemoryEquivalence.canonicalBackward_eq_backwardMemory
    (left : CoveredContractMemory coverage LeftMemory)
    (right : CoveredContractMemory coverage RightMemory)
    (memory : RightMemory) :
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
        right.effectiveBehavioralQuotient
        (ContractMemoryEquivalence.backwardInvariant left right)).factor memory =
      ContractMemoryEquivalence.backwardMemory left right memory :=
  ContractMemoryEquivalence.backward_unique left right
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
      right.effectiveBehavioralQuotient
      (ContractMemoryEquivalence.backwardInvariant left right)).factor
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
      right.effectiveBehavioralQuotient
      (ContractMemoryEquivalence.backwardInvariant left right)).commutes
    memory

/-- The target minimal projection is invariant on each fiber of a fine exact
realization. -/
def ContractMemoryProjection.targetInvariant
    {fineRealization : ExactRealization contract FineMemory}
    (_fine : CoveredExactMemory coverage fineRealization)
    (target : BehavioralMinimality contract Memory) :
    ConstitutiveReconstruction.ClassInvariantMap
      (ProjectionFiberRelation fineRealization.project) Memory where
  map := target.realization.project
  respects := fun related =>
    (target.fibers_exact _ _).2
      (fineRealization.equal_memory_same_futures related.sameMemory)

/-- The existing forgetting map, packaged as a factorization through the fine
effective quotient. -/
def ContractMemoryProjection.forgetFactorization
    {fineRealization : ExactRealization contract FineMemory}
    (fine : CoveredExactMemory coverage fineRealization)
    (target : BehavioralMinimality contract Memory) :
    ConstitutiveReconstruction.PointwiseQuotientFactorization
      fine.effectiveProjectionQuotient
      (ContractMemoryProjection.targetInvariant fine target) where
  factor := ContractMemoryProjection.forgetMemory fine target
  commutes := (ContractMemoryProjection.construct fine target).project_exact

/-- Generic quotient uniqueness identifies the existing forgetting map with
the canonical descended map. -/
theorem ContractMemoryProjection.forgetFactorization_uniqueAt
    {fineRealization : ExactRealization contract FineMemory}
    (fine : CoveredExactMemory coverage fineRealization)
    (target : BehavioralMinimality contract Memory)
    (memory : FineMemory) :
    (ContractMemoryProjection.forgetFactorization fine target).factor memory =
      (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
        fine.effectiveProjectionQuotient
        (ContractMemoryProjection.targetInvariant fine target)).factor memory :=
  ConstitutiveReconstruction.PointwiseQuotientFactorization.uniqueAt
    fine.effectiveProjectionQuotient
    (ContractMemoryProjection.targetInvariant fine target)
    (ContractMemoryProjection.forgetFactorization fine target)
    memory

/-- The existing latent uniqueness theorem recognizes the canonical
factorization as the already constructed forgetting map. -/
theorem ContractMemoryProjection.canonicalForget_eq_forgetMemory
    {fineRealization : ExactRealization contract FineMemory}
    (fine : CoveredExactMemory coverage fineRealization)
    (target : BehavioralMinimality contract Memory)
    (memory : FineMemory) :
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
        fine.effectiveProjectionQuotient
        (ContractMemoryProjection.targetInvariant fine target)).factor memory =
      ContractMemoryProjection.forgetMemory fine target memory :=
  ContractMemoryProjection.forget_unique fine target
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
      fine.effectiveProjectionQuotient
      (ContractMemoryProjection.targetInvariant fine target)).factor
    (ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
      fine.effectiveProjectionQuotient
      (ContractMemoryProjection.targetInvariant fine target)).commutes
    memory

end Latent
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.admissibleIdentification
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.admissibleIdentification_futureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.admissibleIdentification_futureEquivalent_agrees
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.rejectedByHistoricalFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.rejectedByHistoricalAdmissionSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.forwardInvariant
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.forwardFactorization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.forwardFactorization_uniqueAt
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.canonicalForward_eq_forwardMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.backwardInvariant
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.backwardFactorization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.backwardFactorization_uniqueAt
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryEquivalence.canonicalBackward_eq_backwardMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.targetInvariant
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.forgetFactorization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.forgetFactorization_uniqueAt
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.canonicalForget_eq_forgetMemory
/- AXIOM_AUDIT_END -/
