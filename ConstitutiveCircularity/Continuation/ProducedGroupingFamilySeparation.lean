import ConstitutiveCircularity.Grouping.FanGrouping
import ConstitutiveCircularity.Continuation.ProducedGroupingNonFactorization
import ConstitutiveCircularity.Continuation.CountableFutureSeparation

/-!
# Family separation inside one retained operational fan

The positive package receives one retained fan, one contractual
semantics for its dependent receipts, and a readout disagreement for every
pair of distinct indices.  Its common projection supplies the retained
outcome family consumed downstream.  Neither layer reconstructs occurrences
or receipts.

The pairwise data yields four downstream readings: exact-memory distinction,
an injection when equality of the index carrier is positively decidable,
non-factorization through the common operational target, and a countable view
for every received injective indexing by `Nat`.
-/

namespace ConstitutiveSearch.ContinuationSignatures

open ConstitutiveGrouping
open ConstitutiveRuntimeAuthority

universe uS uE uIndex

variable {Source Input Memory : Type uS}
  {Event Observation : Type uE}
  {authority : Authority}
  {runtime : RuntimeState authority}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}
  {contract : FutureContract Source Input Event Observation}

/-- Pairwise produced readout disagreements over one operational fan.  This is
the positive family authority from which terminal-outcome separation can be
projected. -/
def ProducedGroupingReadoutFamilySeparation
    (fan : OperationalGroupingFan.{uIndex} image)
    (semantics : ProducedContractSemantics image contract) : Type _ :=
  ∀ {left right : fan.Index}, left ≠ right →
    ProducedGroupingReadoutDisagreement semantics (fan.grouping left right)

/-- Pairwise produced future disagreements over one operational fan. -/
structure ProducedGroupingFamilySeparation
    (fan : OperationalGroupingFan.{uIndex} image)
    (semantics : ProducedContractSemantics image contract) where
  disagreement : ∀ {left right : fan.Index}, left ≠ right →
    ProducedGroupingOutcomeDisagreement semantics (fan.grouping left right)

namespace ProducedGroupingReadoutFamilySeparation

variable {fan : OperationalGroupingFan.{uIndex} image}
  {semantics : ProducedContractSemantics image contract}

/-- Project every readout disagreement of the same retained fan through the
common exact-readout conversion. -/
def toOutcomeFamilySeparation
    (family : ProducedGroupingReadoutFamilySeparation fan semantics) :
    ProducedGroupingFamilySeparation fan semantics where
  disagreement different := (family different).toOutcomeDisagreement

/-- The contractual terminal readouts of one positively separated produced
fan are injective.  The proof consumes the readout disagreement indexed by
the exact pair of fan occurrences, then the two exact terminal-readout laws.
-/
theorem terminalReadEmbedding_injective
    (family : ProducedGroupingReadoutFamilySeparation fan semantics)
    (indexEquality : DecidableEq fan.Index) :
    Function.Injective (fun index =>
      contract.read
        (semantics.occurrenceTerminal (fan.occurrence index))) := by
  letI : DecidableEq fan.Index := indexEquality
  intro left right sameTerminalRead
  by_cases sameIndex : left = right
  · exact sameIndex
  · exact False.elim ((family sameIndex).readoutsDifferent
      ((semantics.occurrenceReadoutExact (fan.occurrence left)).symm.trans
        (sameTerminalRead.trans
          (semantics.occurrenceReadoutExact (fan.occurrence right)))))

end ProducedGroupingReadoutFamilySeparation

namespace ProducedGroupingFamilySeparation

variable {fan : OperationalGroupingFan.{uIndex} image}
  {semantics : ProducedContractSemantics image contract}

/-- The exact memory reached by the retained occurrence at one fan index. -/
def exactMemoryEmbedding
    (fan : OperationalGroupingFan.{uIndex} image)
    (semantics : ProducedContractSemantics image contract)
    (realization : ExactRealization contract Memory) : fan.Index → Memory :=
  fun index => realization.project
    (semantics.occurrenceTerminal (fan.occurrence index))

/-- Every distinct pair in the received fan supplies the universal
representation necessity carried by its exact grouping disagreement. -/
theorem exactRepresentationNecessity
    (family : ProducedGroupingFamilySeparation fan semantics)
    {left right : fan.Index}
    (different : left ≠ right) :
    ExactRepresentationNecessity contract
      (semantics.occurrenceTerminal (fan.occurrence left))
      (semantics.occurrenceTerminal (fan.occurrence right)) :=
  (family.disagreement different).exactRepresentationNecessity

/-- Distinct fan indices have distinct exact memories, directly from the
received disagreement for that pair. -/
theorem exactMemory_distinct
    (family : ProducedGroupingFamilySeparation fan semantics)
    (realization : ExactRealization contract Memory)
    {left right : fan.Index}
    (different : left ≠ right) :
    exactMemoryEmbedding fan semantics realization left ≠
      exactMemoryEmbedding fan semantics realization right :=
  family.exactRepresentationNecessity different Memory realization

/-- Pairwise separation becomes ordinary injectivity when equality of the
index carrier is supplied as positive decidable data. -/
theorem exactMemoryEmbedding_injective
    (family : ProducedGroupingFamilySeparation fan semantics)
    (indexEquality : DecidableEq fan.Index)
    (realization : ExactRealization contract Memory) :
    Function.Injective (exactMemoryEmbedding fan semantics realization) := by
  letI : DecidableEq fan.Index := indexEquality
  intro left right sameMemory
  by_cases sameIndex : left = right
  · exact sameIndex
  · exact False.elim
      (family.exactMemory_distinct realization sameIndex sameMemory)

/-- Any separated pair in the fan delegates to the pairwise theorem on the
complete produced-occurrence carrier. -/
theorem exactMemory_not_factors_through_target
    (family : ProducedGroupingFamilySeparation fan semantics)
    (realization : ExactRealization contract Memory)
    {left right : fan.Index}
    (different : left ≠ right) :
    ¬ ValueFactorsThrough
      (fun occurrence : ProducedTargetOccurrence image => occurrence.target)
      (fun occurrence =>
        realization.project (semantics.occurrenceTerminal occurrence)) :=
  (family.disagreement different).exactMemory_not_factors_through_target
    realization

/-- The exact-memory reading of the fan indices cannot factor through their
common operational-target reading. -/
theorem indexedMemory_not_factors_through_target
    (family : ProducedGroupingFamilySeparation fan semantics)
    (realization : ExactRealization contract Memory)
    {left right : fan.Index}
    (different : left ≠ right) :
    ¬ ValueFactorsThrough
      (fun index => (fan.occurrence index).target)
      (exactMemoryEmbedding fan semantics realization) :=
  value_not_factors_of_same_projection
    (fun index => (fan.occurrence index).target)
    (exactMemoryEmbedding fan semantics realization)
    left right
    ((fan.converges left).trans (fan.converges right).symm)
    (family.exactMemory_distinct realization different)

/-- Restrict the same retained fan to any received injective countable
subfamily. -/
def toCountableFutureSeparation
    (family : ProducedGroupingFamilySeparation fan semantics)
    (index : Nat → fan.Index)
    (indexInjective : Function.Injective index) :
    CountableFutureSeparation contract where
  source depth :=
    semantics.occurrenceTerminal (fan.occurrence (index depth))
  separator {left right} different := by
    have indexDifferent : index left ≠ index right := by
      intro sameIndex
      exact different (indexInjective sameIndex)
    exact (family.disagreement indexDifferent).futureSeparator

/-- A positively finite exact memory is impossible for every injected
countable subfamily of the retained fan. -/
theorem noFiniteExactMemory
    (family : ProducedGroupingFamilySeparation fan semantics)
    (index : Nat → fan.Index)
    (indexInjective : Function.Injective index)
    (finite : FiniteMemoryPresentation Memory) :
    ExactRealization contract Memory → False :=
  (family.toCountableFutureSeparation index indexInjective).noFiniteExactMemory
    finite

end ProducedGroupingFamilySeparation

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingReadoutFamilySeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingReadoutFamilySeparation.toOutcomeFamilySeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingReadoutFamilySeparation.terminalReadEmbedding_injective
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation.exactMemoryEmbedding
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation.exactRepresentationNecessity
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation.exactMemory_distinct
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation.exactMemoryEmbedding_injective
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation.exactMemory_not_factors_through_target
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation.indexedMemory_not_factors_through_target
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation.toCountableFutureSeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingFamilySeparation.noFiniteExactMemory
/- AXIOM_AUDIT_END -/
