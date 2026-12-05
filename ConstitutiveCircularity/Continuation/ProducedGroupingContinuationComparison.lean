import ConstitutiveCircularity.Continuation.ProducedContinuationSeparation
import ConstitutiveCircularity.Continuation.ProducedGroupingNonFactorization

/-!
# Produced grouping branches as compared continuations

The two dependent productions retained by an executed operational grouping
already carry two complete contractual runs through `ProducedContractSemantics`.
This module packages those exact runs as one compared continuation pair.  A
grouping separation then requires a positive finite-outcome receipt indexed by
the terminals of that very pair; it is never reconstructed from target
convergence alone.
-/

set_option genInjectivity false
namespace ConstitutiveSearch.ContinuationSignatures

open ConstitutiveGrouping
open ConstitutiveRuntimeAuthority

universe uS uE

variable {Source Input Memory : Type uS} {Event Observation : Type uE}
  {authority : Authority}
  {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}
  {contract : FutureContract Source Input Event Observation}

namespace ProducedContractSemantics

variable (semantics : ProducedContractSemantics image contract)

/-- The complete executed run already retained by one produced occurrence. -/
def occurrenceRunPackage (occurrence : ProducedTargetOccurrence image) :
    ExecutedRunPackage contract (semantics.occurrenceInitial occurrence) :=
  { requests := semantics.occurrenceRequests occurrence
    terminal := semantics.occurrenceTerminal occurrence
    events := semantics.occurrenceEvents occurrence
    execution := semantics.occurrenceRun occurrence }

/-- The canonical executed trace of the run retained by one occurrence. -/
def occurrenceTracePackage (occurrence : ProducedTargetOccurrence image) :
    ExecutedTracePackage contract (semantics.occurrenceInitial occurrence) :=
  (semantics.occurrenceRunPackage occurrence).toTrace

/-- The two exact contractual branches retained by one executed grouping. -/
def continuationPair (grouping : ExecutedOperationalGrouping image) :
    ProducedContinuationPair contract
      (semantics.occurrenceInitial grouping.left)
      (semantics.occurrenceInitial grouping.right) :=
  { left := semantics.occurrenceTracePackage grouping.left
    right := semantics.occurrenceTracePackage grouping.right }

theorem continuationPair_leftTerminal
    (grouping : ExecutedOperationalGrouping image) :
    (semantics.continuationPair grouping).leftTerminal =
      semantics.occurrenceTerminal grouping.left :=
  rfl

theorem continuationPair_rightTerminal
    (grouping : ExecutedOperationalGrouping image) :
    (semantics.continuationPair grouping).rightTerminal =
      semantics.occurrenceTerminal grouping.right :=
  rfl

end ProducedContractSemantics

/-- A continuation pair packaged together with both of its dependent source
indices. -/
def PackedProducedContinuationPair
    (contract : FutureContract Source Input Event Observation) :=
  Σ leftSource : Source, Σ rightSource : Source,
    ProducedContinuationPair contract leftSource rightSource

namespace PackedProducedContinuationPair

def ofPair {leftSource rightSource : Source}
    (pair : ProducedContinuationPair contract leftSource rightSource) :
    PackedProducedContinuationPair contract :=
  ⟨leftSource, rightSource, pair⟩

def Separation (packed : PackedProducedContinuationPair contract) : Type _ :=
  ProducedContinuationSeparation packed.2.2

end PackedProducedContinuationPair

/-- Exact alignment of an already produced continuation pair with the two
dependent productions retained by one grouping.  One equality covers both
source indices and both complete executed trace packages. -/
structure ProducedGroupingContinuationAlignment
    (semantics : ProducedContractSemantics image contract)
    (grouping : ExecutedOperationalGrouping image)
    {leftSource rightSource : Source}
    (pair : ProducedContinuationPair contract leftSource rightSource) where
  pairExact : PackedProducedContinuationPair.ofPair pair =
    PackedProducedContinuationPair.ofPair
      (semantics.continuationPair grouping)

namespace ProducedGroupingContinuationAlignment

variable {semantics : ProducedContractSemantics image contract}
  {grouping : ExecutedOperationalGrouping image}
  {leftSource rightSource : Source}
  {pair : ProducedContinuationPair contract leftSource rightSource}

theorem leftSourceExact
    (alignment : ProducedGroupingContinuationAlignment semantics grouping pair) :
    leftSource = semantics.occurrenceInitial grouping.left :=
  congrArg (fun packed : PackedProducedContinuationPair contract => packed.1)
    alignment.pairExact

theorem rightSourceExact
    (alignment : ProducedGroupingContinuationAlignment semantics grouping pair) :
    rightSource = semantics.occurrenceInitial grouping.right :=
  congrArg (fun packed : PackedProducedContinuationPair contract => packed.2.1)
    alignment.pairExact

end ProducedGroupingContinuationAlignment

/-- A positive finite separation indexed by the exact two runs retained by one
executed operational grouping.  Target convergence remains the grouping's
authority; the receipt remains the contractual separation authority. -/
def ProducedGroupingContinuationSeparation
    (semantics : ProducedContractSemantics image contract)
    (grouping : ExecutedOperationalGrouping image) : Type _ :=
  ProducedContinuationSeparation (semantics.continuationPair grouping)

namespace ProducedGroupingContinuationSeparation

variable {semantics : ProducedContractSemantics image contract}
  {grouping : ExecutedOperationalGrouping image}

/-- Forget only the retained outcome values after they have supplied the
existing grouping-disagreement interface. -/
def toOutcomeDisagreement
    (separation : ProducedGroupingContinuationSeparation semantics grouping) :
    ProducedGroupingOutcomeDisagreement semantics grouping :=
  ⟨separation.receipt.requests,
    separation.receipt.futureSeparator.different⟩

theorem exactRepresentationNecessity
    (separation : ProducedGroupingContinuationSeparation semantics grouping) :
    ExactRepresentationNecessity contract
      (semantics.occurrenceTerminal grouping.left)
      (semantics.occurrenceTerminal grouping.right) :=
  ProducedContinuationSeparation.exactRepresentationNecessity separation

/-- The existing non-factorization theorem consumes the same grouping and the
same positive receipt, after the exact comparison bridge has exposed their
common terminals. -/
theorem exactMemory_not_factors_through_target
    (separation : ProducedGroupingContinuationSeparation semantics grouping)
    (realization : ExactRealization contract Memory) :
    ¬ ValueFactorsThrough
      (fun occurrence : ProducedTargetOccurrence image => occurrence.target)
      (fun occurrence =>
        realization.project (semantics.occurrenceTerminal occurrence)) :=
  separation.toOutcomeDisagreement.exactMemory_not_factors_through_target
    realization

end ProducedGroupingContinuationSeparation

namespace ProducedGroupingContinuationAlignment

variable {semantics : ProducedContractSemantics image contract}
  {grouping : ExecutedOperationalGrouping image}
  {leftSource rightSource : Source}
  {pair : ProducedContinuationPair contract leftSource rightSource}

/-- Transport a separation of the received pair to the exact pair retained by
the grouping.  Only the stored source and trace-package equalities are
eliminated; no run or future experiment is reconstructed. -/
def groupingSeparation
    (alignment : ProducedGroupingContinuationAlignment semantics grouping pair)
    (separation : ProducedContinuationSeparation pair) :
    ProducedGroupingContinuationSeparation semantics grouping :=
  Eq.mp
    (congrArg PackedProducedContinuationPair.Separation alignment.pairExact)
    separation

theorem exactRepresentationNecessity
    (alignment : ProducedGroupingContinuationAlignment semantics grouping pair)
    (separation : ProducedContinuationSeparation pair) :
    ExactRepresentationNecessity contract
      (semantics.occurrenceTerminal grouping.left)
      (semantics.occurrenceTerminal grouping.right) :=
  (alignment.groupingSeparation separation).exactRepresentationNecessity

theorem exactMemory_not_factors_through_target
    (alignment : ProducedGroupingContinuationAlignment semantics grouping pair)
    (separation : ProducedContinuationSeparation pair)
    (realization : ExactRealization contract Memory) :
    ¬ ValueFactorsThrough
      (fun occurrence : ProducedTargetOccurrence image => occurrence.target)
      (fun occurrence =>
        realization.project (semantics.occurrenceTerminal occurrence)) :=
  (alignment.groupingSeparation separation)
    |>.exactMemory_not_factors_through_target realization

end ProducedGroupingContinuationAlignment

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceRunPackage
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceTracePackage
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.continuationPair
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.continuationPair_leftTerminal
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.continuationPair_rightTerminal
#print axioms ConstitutiveSearch.ContinuationSignatures.PackedProducedContinuationPair
#print axioms ConstitutiveSearch.ContinuationSignatures.PackedProducedContinuationPair.ofPair
#print axioms ConstitutiveSearch.ContinuationSignatures.PackedProducedContinuationPair.Separation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationAlignment
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationAlignment.leftSourceExact
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationAlignment.rightSourceExact
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationSeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationSeparation.toOutcomeDisagreement
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationSeparation.exactRepresentationNecessity
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationSeparation.exactMemory_not_factors_through_target
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationAlignment.groupingSeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationAlignment.exactRepresentationNecessity
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingContinuationAlignment.exactMemory_not_factors_through_target
/- AXIOM_AUDIT_END -/
