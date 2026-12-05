import ConstitutiveCircularity.TheoryBridge.Grouping
import ConstitutiveCircularity.TheoryBridge.SlotAuthorization
import ConstitutiveCircularity.Continuation.ProducedGroupingNonFactorization

/-!
# Produced grouping continuation adapter

Each request retains the exact dependent production selected from the
operational image.  Its singleton executed run reaches a terminal state that
retains that same production, and the terminal readout is calculated from the
reduction receipt stored by the production.

The adapter constructs the inputs of the existing continuation separation and
non-factorization authorities.  It does not define a second representation
necessity or a second non-factorization theorem.
-/

open ConstitutiveSearch
open ConstitutiveSearch.ConstitutiveGrouping
open ConstitutiveSearch.ContinuationSignatures

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}

abbrev ReductionProducedImage
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) :=
  reductionOperationalImage theory history

def ProducedContinuationRequest
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type :=
  Σ source : (history.reductionProfiles theory).Profile,
    Σ target : (ReductionProducedImage theory history).Target,
      (ReductionProducedImage theory history).Production source target

inductive ProducedContinuationState
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type
  | initial (profile : (history.reductionProfiles theory).Profile)
  | consumed
      {source : (history.reductionProfiles theory).Profile}
      {target : (ReductionProducedImage theory history).Target}
      (production :
        (ReductionProducedImage theory history).Production source target)

def profileSlotId
    (profile : ReductionProfile theory history) : Fin history.nodeCount :=
  profile.focusReduction.reductionReceipt.slotId

def productionReceiptSlotId
    {profile : ReductionProfile theory history}
    {target : ReductionTarget theory}
    (production : ReductionProduction theory profile target) :
    Fin history.nodeCount :=
  production.reduction.reductionReceipt.slotId

theorem profileProductionSlotExact
    {profile : ReductionProfile theory history}
    {target : ReductionTarget theory}
    (production : ReductionProduction theory profile target) :
    profileSlotId profile = productionReceiptSlotId production :=
  profile.focusReduction.reductionReceipt.slotIdExact |>.trans
    (congrArg history.slotId
      profile.focusReduction.reductionReceiptNodeExact) |>.trans
    (congrArg history.slotId
      production.reduction.reductionReceiptNodeExact).symm |>.trans
    production.reduction.reductionReceipt.slotIdExact.symm

def producedContinuationAllow
    (state : ProducedContinuationState theory history)
    (request : ProducedContinuationRequest theory history) : Type :=
  match state with
  | .initial profile =>
      SlotAuthorization.{0} (profileSlotId profile)
        (productionReceiptSlotId request.2.2)
  | .consumed _ => Empty

def producedContinuationDecision
    (state : ProducedContinuationState theory history)
    (request : ProducedContinuationRequest theory history) :
    PSum (producedContinuationAllow state request)
      (producedContinuationAllow state request → False) :=
  match state with
  | .initial profile =>
      slotAuthorizationDecision (profileSlotId profile)
        (productionReceiptSlotId request.2.2)
  | .consumed _ => .inr (fun impossible => nomatch impossible)

def producedContinuationNext
    (_state : ProducedContinuationState theory history)
    (request : ProducedContinuationRequest theory history) :
    ProducedContinuationState theory history :=
  .consumed request.2.2

def producedContinuationRead :
    ProducedContinuationState theory history → Option (Fin history.nodeCount)
  | .initial _ => none
  | .consumed production => some (productionReceiptSlotId production)

def producedContinuationContract
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) :
    FutureContract.{0, 0}
      (ProducedContinuationState theory history)
      (ProducedContinuationRequest theory history)
      Unit (Option (Fin history.nodeCount)) where
  next := producedContinuationNext
  event := fun _ _ => ()
  read := producedContinuationRead
  Allow := producedContinuationAllow
  decision := producedContinuationDecision

def producedContinuationRequest
    {profile : ReductionProfile theory history}
    {target : ReductionTarget theory}
    (production : ReductionProduction theory profile target) :
    ProducedContinuationRequest theory history :=
  ⟨profile, target, production⟩

def producedContinuationAuthorization
    {profile : ReductionProfile theory history}
    {target : ReductionTarget theory}
    (production : ReductionProduction theory profile target) :
    (producedContinuationContract theory history).Allow
      (.initial profile) (producedContinuationRequest production) :=
  ⟨profileProductionSlotExact production⟩

def producedContinuationRun
    {profile : ReductionProfile theory history}
    {target : ReductionTarget theory}
    (production : ReductionProduction theory profile target) :
    ExecutedRun (producedContinuationContract theory history)
      (.initial profile) [producedContinuationRequest production]
      (.consumed production) [()] :=
  .cons
    (perform (producedContinuationContract theory history)
      (.initial profile) (producedContinuationRequest production)
      (producedContinuationAuthorization production))
    (.nil (ProducedContinuationState.consumed production))

def reductionProducedContractSemantics
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) :
    ProducedContractSemantics
      (reductionOperationalImage theory history)
      (producedContinuationContract theory history) :=
  ⟨fun profile => .initial profile,
    fun production => [producedContinuationRequest production],
    fun production => .consumed production,
    fun _production => [()],
    fun production => producedContinuationRun production,
    fun production => some (productionReceiptSlotId production),
    fun _production => rfl⟩

structure ProducedGroupingContinuationAlignment
    {leftProfile rightProfile : ReductionProfile theory history}
    (bridge : ReductionGrouping theory leftProfile rightProfile) : Type where
  private mk ::
  witness : Unit

def producedGroupingContinuationAlignment
    {leftProfile rightProfile : ReductionProfile theory history}
    (bridge : ReductionGrouping theory leftProfile rightProfile) :
    ProducedGroupingContinuationAlignment bridge :=
  ⟨()⟩

namespace ProducedGroupingContinuationAlignment

variable {leftProfile rightProfile : ReductionProfile theory history}
  {bridge : ReductionGrouping theory leftProfile rightProfile}

def semantics
    (_alignment : ProducedGroupingContinuationAlignment bridge) :=
  reductionProducedContractSemantics theory history

theorem occurrenceInitialExact
    (alignment : ProducedGroupingContinuationAlignment bridge)
    (occurrence : ProducedTargetOccurrence
      (reductionOperationalImage theory history)) :
    alignment.semantics.occurrenceInitial occurrence =
      .initial occurrence.source :=
  rfl

theorem occurrenceRequestsExact
    (alignment : ProducedGroupingContinuationAlignment bridge)
    (occurrence : ProducedTargetOccurrence
      (reductionOperationalImage theory history)) :
    alignment.semantics.occurrenceRequests occurrence =
      [⟨occurrence.source, occurrence.target, occurrence.production⟩] :=
  rfl

theorem occurrenceTerminalExact
    (alignment : ProducedGroupingContinuationAlignment bridge)
    (occurrence : ProducedTargetOccurrence
      (reductionOperationalImage theory history)) :
    alignment.semantics.occurrenceTerminal occurrence =
      .consumed occurrence.production :=
  rfl

theorem occurrenceEventsExact
    (alignment : ProducedGroupingContinuationAlignment bridge)
    (occurrence : ProducedTargetOccurrence
      (reductionOperationalImage theory history)) :
    alignment.semantics.occurrenceEvents occurrence = [()] :=
  rfl

theorem occurrenceRunExact
    (alignment : ProducedGroupingContinuationAlignment bridge)
    (occurrence : ProducedTargetOccurrence
      (reductionOperationalImage theory history)) :
    HEq (alignment.semantics.occurrenceRun occurrence)
      (producedContinuationRun occurrence.production) :=
  HEq.rfl

theorem occurrenceReadoutExact
    (alignment : ProducedGroupingContinuationAlignment bridge)
    (occurrence : ProducedTargetOccurrence
      (reductionOperationalImage theory history)) :
    alignment.semantics.occurrenceReadout occurrence =
      some (productionReceiptSlotId occurrence.production) :=
  rfl

end ProducedGroupingContinuationAlignment

structure ProducedGroupingContinuationSeparation
    {leftProfile rightProfile : ReductionProfile theory history}
    {bridge : ReductionGrouping theory leftProfile rightProfile}
    (alignment : ProducedGroupingContinuationAlignment bridge) : Type where
  private mk ::
  disagreement : ProducedGroupingReadoutDisagreement
    alignment.semantics bridge.grouping

def producedGroupingContinuationSeparation
    {leftProfile rightProfile : ReductionProfile theory history}
    {bridge : ReductionGrouping theory leftProfile rightProfile}
    (alignment : ProducedGroupingContinuationAlignment bridge)
    (slotsDistinct :
      productionReceiptSlotId bridge.grouping.left.production ≠
        productionReceiptSlotId bridge.grouping.right.production) :
    ProducedGroupingContinuationSeparation alignment :=
  ⟨⟨by
    intro readoutsEqual
    exact slotsDistinct (Option.some.inj readoutsEqual)⟩⟩

namespace ProducedGroupingContinuationSeparation

variable {leftProfile rightProfile : ReductionProfile theory history}
  {bridge : ReductionGrouping theory leftProfile rightProfile}
  {alignment : ProducedGroupingContinuationAlignment bridge}

def outcomeDisagreement
    (separation : ProducedGroupingContinuationSeparation alignment) :
    ProducedGroupingOutcomeDisagreement alignment.semantics bridge.grouping :=
  separation.disagreement.toOutcomeDisagreement

theorem exactRepresentationNecessity
    (separation : ProducedGroupingContinuationSeparation alignment) :
    ExactRepresentationNecessity (producedContinuationContract theory history)
      (alignment.semantics.occurrenceTerminal bridge.grouping.left)
      (alignment.semantics.occurrenceTerminal bridge.grouping.right) :=
  separation.outcomeDisagreement.exactRepresentationNecessity

theorem exactMemory_not_factors_through_target
    {Memory : Type}
    (separation : ProducedGroupingContinuationSeparation alignment)
    (realization : ExactRealization
      (producedContinuationContract theory history) Memory) :
    ¬ ValueFactorsThrough
      (fun occurrence : ProducedTargetOccurrence
        (reductionOperationalImage theory history) => occurrence.target)
      (fun occurrence => realization.project
        (alignment.semantics.occurrenceTerminal occurrence)) :=
  separation.outcomeDisagreement.exactMemory_not_factors_through_target
    realization

end ProducedGroupingContinuationSeparation

/- AXIOM_AUDIT_BEGIN -/
#print axioms ReductionProducedImage
#print axioms ProducedContinuationRequest
#print axioms ProducedContinuationState
#print axioms profileSlotId
#print axioms productionReceiptSlotId
#print axioms profileProductionSlotExact
#print axioms producedContinuationAllow
#print axioms producedContinuationDecision
#print axioms producedContinuationNext
#print axioms producedContinuationRead
#print axioms producedContinuationContract
#print axioms producedContinuationRequest
#print axioms producedContinuationAuthorization
#print axioms producedContinuationRun
#print axioms reductionProducedContractSemantics
#print axioms ProducedGroupingContinuationAlignment
#print axioms producedGroupingContinuationAlignment
#print axioms ProducedGroupingContinuationAlignment.semantics
#print axioms ProducedGroupingContinuationAlignment.occurrenceInitialExact
#print axioms ProducedGroupingContinuationAlignment.occurrenceRequestsExact
#print axioms ProducedGroupingContinuationAlignment.occurrenceTerminalExact
#print axioms ProducedGroupingContinuationAlignment.occurrenceEventsExact
#print axioms ProducedGroupingContinuationAlignment.occurrenceRunExact
#print axioms ProducedGroupingContinuationAlignment.occurrenceReadoutExact
#print axioms ProducedGroupingContinuationSeparation
#print axioms producedGroupingContinuationSeparation
#print axioms ProducedGroupingContinuationSeparation.outcomeDisagreement
#print axioms ProducedGroupingContinuationSeparation.exactRepresentationNecessity
#print axioms ProducedGroupingContinuationSeparation.exactMemory_not_factors_through_target
/- AXIOM_AUDIT_END -/
