import ConstitutiveCircularity.Grouping.Production
import ConstitutiveCircularity.Continuation.RepresentationNecessity
import ConstitutiveCircularity.Continuation.Execution

/-!
# From produced grouping receipts to finite future separation

This downstream bridge interprets the dependent receipts retained by one
canonical operational image as executed runs of an independently fixed future
contract. A positive disagreement between the readouts of the two exact
productions projects to a finite terminal experiment, then constructs a
separator and the exact-memory obligation that follows from it.
-/

namespace ConstitutiveSearch.ContinuationSignatures

open ConstitutiveGrouping
open ConstitutiveRuntimeAuthority

universe uS uE

variable {Source Input : Type uS} {Event Observation : Type uE}
  {authority : Authority}
  {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}
  {producedContract : FutureContract Source Input Event Observation}

/-- Contractual data indexed by the exact production retained by a produced
image.  Every component is assigned to that same dependent production; the
generic interface does not require every component to consume the production's
internal receipt content. -/
def ProducedContractSemantics
    (image : ProducedOperationalImage profiles)
    (contract : FutureContract Source Input Event Observation) : Type _ :=
  Σ initial : profiles.Profile → Source,
  Σ requests : {source : profiles.Profile} → {target : image.Target} →
    image.Production source target → List Input,
  Σ terminal : {source : profiles.Profile} → {target : image.Target} →
    image.Production source target → Source,
  Σ events : {source : profiles.Profile} → {target : image.Target} →
    image.Production source target → List Event,
  Σ _run : {source : profiles.Profile} → {target : image.Target} →
    (production : image.Production source target) →
      ExecutedRun contract (initial source) (requests production)
        (terminal production) (events production),
  PSigma fun readout : {source : profiles.Profile} →
      {target : image.Target} → image.Production source target → Observation =>
    {source : profiles.Profile} → {target : image.Target} →
      (production : image.Production source target) →
        contract.read (terminal production) = readout production

namespace ProducedContractSemantics

variable (semantics : ProducedContractSemantics image producedContract)

def initial : profiles.Profile → Source := semantics.1

def requests {source : profiles.Profile} {target : image.Target}
    (production : image.Production source target) : List Input :=
  semantics.2.1 production

def terminal {source : profiles.Profile} {target : image.Target}
    (production : image.Production source target) : Source :=
  semantics.2.2.1 production

def events {source : profiles.Profile} {target : image.Target}
    (production : image.Production source target) : List Event :=
  semantics.2.2.2.1 production

def run {source : profiles.Profile} {target : image.Target}
    (production : image.Production source target) :
      ExecutedRun producedContract (semantics.initial source)
        (semantics.requests production) (semantics.terminal production)
        (semantics.events production) :=
  semantics.2.2.2.2.1 production

def readout : {source : profiles.Profile} → {target : image.Target} →
    image.Production source target → Observation :=
  semantics.2.2.2.2.2.1

theorem readoutExact {source : profiles.Profile} {target : image.Target}
    (production : image.Production source target) :
    producedContract.read (semantics.terminal production) =
      semantics.readout production :=
  semantics.2.2.2.2.2.2 production

def occurrenceInitial (occurrence : ProducedTargetOccurrence image) : Source :=
  semantics.initial occurrence.source

def occurrenceRequests (occurrence : ProducedTargetOccurrence image) : List Input :=
  semantics.requests occurrence.production

def occurrenceTerminal (occurrence : ProducedTargetOccurrence image) : Source :=
  semantics.terminal occurrence.production

def occurrenceEvents (occurrence : ProducedTargetOccurrence image) : List Event :=
  semantics.events occurrence.production

def occurrenceRun (occurrence : ProducedTargetOccurrence image) :
    ExecutedRun producedContract (semantics.occurrenceInitial occurrence)
      (semantics.occurrenceRequests occurrence)
      (semantics.occurrenceTerminal occurrence)
      (semantics.occurrenceEvents occurrence) :=
  semantics.run occurrence.production

def occurrenceReadout (occurrence : ProducedTargetOccurrence image) : Observation :=
  semantics.readout occurrence.production

theorem occurrenceReadoutExact (occurrence : ProducedTargetOccurrence image) :
    producedContract.read (semantics.occurrenceTerminal occurrence) =
      semantics.occurrenceReadout occurrence :=
  semantics.readoutExact occurrence.production

end ProducedContractSemantics

/-- A positive disagreement between the readouts of the two exact productions
retained by one executed operational grouping.  The type itself keeps the
authority indexed by those productions. -/
structure ProducedGroupingReadoutDisagreement
    (semantics : ProducedContractSemantics image producedContract)
    (grouping : ExecutedOperationalGrouping image) : Type where
  readoutsDifferent :
    semantics.occurrenceReadout grouping.left ≠
      semantics.occurrenceReadout grouping.right

/-- A finite outcome disagreement between the contractual terminals retained
by one executed operational grouping. -/
def ProducedGroupingOutcomeDisagreement
    (semantics : ProducedContractSemantics image producedContract)
    (grouping : ExecutedOperationalGrouping image) : Type _ :=
  { requests : List Input //
    producedContract.outcome
        (semantics.occurrenceTerminal grouping.left) requests ≠
      producedContract.outcome
        (semantics.occurrenceTerminal grouping.right) requests }

namespace ProducedGroupingReadoutDisagreement

variable {semantics : ProducedContractSemantics image producedContract}
  {grouping : ExecutedOperationalGrouping image}

/-- Project a produced readout disagreement to the empty-request outcome
experiment.  Both exact readout laws are consumed by this common conversion. -/
def toOutcomeDisagreement
    (disagreement : ProducedGroupingReadoutDisagreement semantics grouping) :
    ProducedGroupingOutcomeDisagreement semantics grouping :=
  ⟨[], by
    intro sameOutcome
    apply disagreement.readoutsDifferent
    exact
      (semantics.occurrenceReadoutExact grouping.left).symm.trans
        ((congrArg Outcome.read sameOutcome).trans
          (semantics.occurrenceReadoutExact grouping.right))⟩

end ProducedGroupingReadoutDisagreement

namespace ProducedGroupingOutcomeDisagreement

variable {semantics : ProducedContractSemantics image producedContract}
  {grouping : ExecutedOperationalGrouping image}

def requests
    (disagreement : ProducedGroupingOutcomeDisagreement semantics grouping) :
    List Input := disagreement.1

theorem different
    (disagreement : ProducedGroupingOutcomeDisagreement semantics grouping) :
    producedContract.outcome
        (semantics.occurrenceTerminal grouping.left) disagreement.requests ≠
      producedContract.outcome
        (semantics.occurrenceTerminal grouping.right) disagreement.requests :=
  disagreement.2

def futureSeparator
    (disagreement : ProducedGroupingOutcomeDisagreement semantics grouping) :
    FutureSeparator producedContract
      (semantics.occurrenceTerminal grouping.left)
      (semantics.occurrenceTerminal grouping.right) where
  requests := disagreement.requests
  different := disagreement.different

theorem exactRepresentationNecessity
    (disagreement : ProducedGroupingOutcomeDisagreement semantics grouping) :
    ExactRepresentationNecessity producedContract
      (semantics.occurrenceTerminal grouping.left)
      (semantics.occurrenceTerminal grouping.right) :=
  ExactRepresentationNecessity.ofFutureSeparator disagreement.futureSeparator

theorem distinctMemory
    {Memory : Type uS} (realization : ExactRealization producedContract Memory)
    (disagreement : ProducedGroupingOutcomeDisagreement semantics grouping) :
    realization.project (semantics.occurrenceTerminal grouping.left) ≠
      realization.project (semantics.occurrenceTerminal grouping.right) :=
  disagreement.exactRepresentationNecessity Memory realization

end ProducedGroupingOutcomeDisagreement

namespace ProducedGroupingReadoutDisagreement

variable {semantics : ProducedContractSemantics image producedContract}
  {grouping : ExecutedOperationalGrouping image}

theorem exactRepresentationNecessity
    (disagreement : ProducedGroupingReadoutDisagreement semantics grouping) :
    ExactRepresentationNecessity producedContract
      (semantics.occurrenceTerminal grouping.left)
      (semantics.occurrenceTerminal grouping.right) :=
  disagreement.toOutcomeDisagreement.exactRepresentationNecessity

end ProducedGroupingReadoutDisagreement

/-- A finite disagreement between the initial contract sources indexed by the
two receipts of one executed grouping.  Concrete instances must construct the
disagreement from data retained by those receipts; this generic eliminator
only records the experiment after that construction has taken place. -/
def ProducedGroupingInitialOutcomeDisagreement
    (semantics : ProducedContractSemantics image producedContract)
    (grouping : ExecutedOperationalGrouping image) : Type _ :=
  { requests : List Input //
    producedContract.outcome
        (semantics.initial grouping.left.source) requests ≠
      producedContract.outcome
        (semantics.initial grouping.right.source) requests }

namespace ProducedGroupingInitialOutcomeDisagreement

variable {semantics : ProducedContractSemantics image producedContract}
  {grouping : ExecutedOperationalGrouping image}

def requests
    (disagreement :
      ProducedGroupingInitialOutcomeDisagreement semantics grouping) :
    List Input :=
  disagreement.1

theorem different
    (disagreement :
      ProducedGroupingInitialOutcomeDisagreement semantics grouping) :
    producedContract.outcome
        (semantics.initial grouping.left.source) disagreement.requests ≠
      producedContract.outcome
        (semantics.initial grouping.right.source) disagreement.requests :=
  disagreement.2

def futureSeparator
    (disagreement :
      ProducedGroupingInitialOutcomeDisagreement semantics grouping) :
    FutureSeparator producedContract
      (semantics.initial grouping.left.source)
      (semantics.initial grouping.right.source) where
  requests := disagreement.requests
  different := disagreement.different

theorem exactRepresentationNecessity
    (disagreement :
      ProducedGroupingInitialOutcomeDisagreement semantics grouping) :
    ExactRepresentationNecessity producedContract
      (semantics.initial grouping.left.source)
      (semantics.initial grouping.right.source) :=
  ExactRepresentationNecessity.ofFutureSeparator disagreement.futureSeparator

end ProducedGroupingInitialOutcomeDisagreement

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.initial
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.requests
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.terminal
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.events
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.run
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.readout
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.readoutExact
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceInitial
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceRequests
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceTerminal
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceEvents
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceRun
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceReadout
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContractSemantics.occurrenceReadoutExact
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingReadoutDisagreement
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingReadoutDisagreement.readoutsDifferent
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingReadoutDisagreement.toOutcomeDisagreement
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingReadoutDisagreement.exactRepresentationNecessity
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingOutcomeDisagreement
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingOutcomeDisagreement.requests
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingOutcomeDisagreement.different
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingOutcomeDisagreement.futureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingOutcomeDisagreement.exactRepresentationNecessity
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingOutcomeDisagreement.distinctMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingInitialOutcomeDisagreement
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingInitialOutcomeDisagreement.requests
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingInitialOutcomeDisagreement.different
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingInitialOutcomeDisagreement.futureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingInitialOutcomeDisagreement.exactRepresentationNecessity
/- AXIOM_AUDIT_END -/
