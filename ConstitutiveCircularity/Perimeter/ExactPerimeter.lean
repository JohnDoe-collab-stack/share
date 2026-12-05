import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Perimeter.Deployment

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

abbrev ExactCompatibleTransport := ExactTypeTransport

abbrev ExactProvenanceTransport := ExactTypeTransport

/- A generated occurrence in a rooted history is determined by its source
   cursor.  The proof stays at the structural layer: it follows the unary
   formation depth, uses the canonical generated successor, and excludes two
   distinct depths at one cursor by `CursorFuture.irreflexive`.  No numerical
   rank or readout is used. -/
private theorem freeKCore_uniqueForCursorAgreement
    {P : CircularPresentation}
    {cursor : PerimeterCursor P}
    {code : BoundaryDifferenceCode P cursor}
    (first second : FreeKCore P cursor code) : first = second := by
  cases first with
  | mk formationTerm formationExact obstruction obstructionExact
      provenance provenanceExact =>
    cases second with
    | mk formationTerm' formationExact' obstruction' obstructionExact'
        provenance' provenanceExact' =>
      cases formationExact
      cases formationExact'
      cases obstructionExact
      cases obstructionExact'
      cases provenanceExact
      cases provenanceExact'
      rfl

private theorem freeK_uniqueForCursorAgreement
    {P : CircularPresentation}
    {cursor : PerimeterCursor P}
    {previous : FreeConstitution P cursor}
    {difference : BoundaryDifference P previous}
    (first second : FreeK P previous difference) : first = second := by
  cases first with
  | mk core =>
    cases second with
    | mk core' =>
      exact congrArg FreeK.mk
        (freeKCore_uniqueForCursorAgreement core core')

private theorem integrates_uniqueForCursorAgreement
    {P : CircularPresentation}
    {source : PositiveConstitution P}
    (first second : Integrates source) : first = second := by
  cases first with
  | mk firstLayer firstExact =>
    cases second with
    | mk secondLayer secondExact =>
      have layerExact : firstLayer = secondLayer :=
        freeK_uniqueForCursorAgreement firstLayer secondLayer
      cases layerExact
      rfl

private theorem preservesProvenance_uniqueForCursorAgreement
    {P : CircularPresentation}
    {source target : PositiveConstitution P}
    (first second : PreservesProvenance source target) : first = second := by
  cases first with
  | mk firstTarget firstIntegrated =>
    cases second with
    | mk secondTarget secondIntegrated =>
      cases firstTarget
      cases secondTarget
      exact congrArg (PreservesProvenance.mk rfl)
        (integrates_uniqueForCursorAgreement firstIntegrated secondIntegrated)

private theorem integratesClosureObstruction_uniqueForCursorAgreement
    {P : CircularPresentation}
    {source : PositiveConstitution P}
    (first second : IntegratesClosureObstruction source) : first = second := by
  cases first
  cases second
  rfl

private theorem continuesDifference_uniqueForCursorAgreement
    {P : CircularPresentation}
    {source : PositiveConstitution P}
    (first second : ContinuesDifference source) : first = second := by
  cases first
  cases second
  rfl

private theorem freshBoundaryDifference_uniqueForCursorAgreement
    {P : CircularPresentation}
    {source : PositiveConstitution P}
    (first second : FreshBoundaryDifference source) : first = second := by
  cases first with
  | mk firstContinuation firstRecord firstRecordExact firstFresh =>
    cases second with
    | mk secondContinuation secondRecord secondRecordExact secondFresh =>
      have continuationExact : firstContinuation = secondContinuation :=
        continuesDifference_uniqueForCursorAgreement
          firstContinuation secondContinuation
      have recordExact : firstRecord = secondRecord :=
        firstRecordExact.trans secondRecordExact.symm
      cases continuationExact
      cases recordExact
      rfl

private theorem canonicalGeneratedLaws_uniqueForCursorAgreement
    {P : CircularPresentation}
    {source : PositiveConstitution P}
    (first second : CanonicalGeneratedLaws source) : first = second := by
  cases first with
  | mk firstCompatibility firstCompatibilityExact firstProvenance
      firstObstruction firstDifference firstFresh =>
    cases second with
    | mk secondCompatibility secondCompatibilityExact secondProvenance
      secondObstruction secondDifference secondFresh =>
      have compatibilityExact : firstCompatibility = secondCompatibility :=
        firstCompatibilityExact.trans secondCompatibilityExact.symm
      have provenanceExact : firstProvenance = secondProvenance :=
        preservesProvenance_uniqueForCursorAgreement
          firstProvenance secondProvenance
      have obstructionExact : firstObstruction = secondObstruction :=
        integratesClosureObstruction_uniqueForCursorAgreement
          firstObstruction secondObstruction
      have differenceExact : firstDifference = secondDifference :=
        continuesDifference_uniqueForCursorAgreement
          firstDifference secondDifference
      have freshExact : firstFresh = secondFresh :=
        freshBoundaryDifference_uniqueForCursorAgreement firstFresh secondFresh
      cases compatibilityExact
      cases provenanceExact
      cases obstructionExact
      cases differenceExact
      cases freshExact
      rfl

private theorem generatedStep_uniqueForCursorAgreement
    {P : CircularPresentation}
    {source target : PositiveConstitution P}
    (first second : GeneratedStep source target) : first = second := by
  cases first with
  | mk firstTarget firstLaws =>
    cases second with
    | mk secondTarget secondLaws =>
      exact congrArg (GeneratedStep.mk firstTarget)
        (canonicalGeneratedLaws_uniqueForCursorAgreement
          firstLaws secondLaws)

private theorem locatedStep_eq_of_source_eq
    {P : CircularPresentation}
    (first second : History.LocatedStep (@GeneratedStep P))
    (sourceExact : first.source = second.source) : first = second := by
  cases first with
  | mk firstSource firstTarget firstStep =>
    cases second with
    | mk secondSource secondTarget secondStep =>
      cases sourceExact
      have targetExact : firstTarget = secondTarget :=
        firstStep.formedByFreeLayer.trans secondStep.formedByFreeLayer.symm
      cases targetExact
      exact congrArg (History.LocatedStep.mk firstSource firstTarget)
        (generatedStep_uniqueForCursorAgreement firstStep secondStep)

private def iterateStructuralDepth
    {P : CircularPresentation}
    (source : PositiveConstitution P) :
    StructuralDepth → PositiveConstitution P
  | .root => source
  | .next depth => canonicalTarget (iterateStructuralDepth source depth)

private def historyStructuralDepth
    {State : Type uA}
    {Step : State → State → Type uB}
    {source target : State} :
    History Step source target → StructuralDepth
  | .root => .root
  | .extend history _ => .next (historyStructuralDepth history)

private def rootProperDepth :
    (depth : StructuralDepth) →
      ProperStructuralDepth .root (.next depth)
  | .root => .direct .root
  | .next depth => .later (rootProperDepth depth)

private def nextProperDepth :
    {first second : StructuralDepth} →
    ProperStructuralDepth first second →
      ProperStructuralDepth (.next first) (.next second)
  | _, _, .direct depth => .direct (.next depth)
  | _, _, .later earlier => .later (nextProperDepth earlier)

private inductive StructuralDepthComparison
    (first second : StructuralDepth) : Type
  | equal : first = second → StructuralDepthComparison first second
  | forward : ProperStructuralDepth first second →
      StructuralDepthComparison first second
  | backward : ProperStructuralDepth second first →
      StructuralDepthComparison first second

private def compareStructuralDepth :
    (first second : StructuralDepth) → StructuralDepthComparison first second
  | .root, .root => .equal rfl
  | .root, .next second => .forward (rootProperDepth second)
  | .next first, .root => .backward (rootProperDepth first)
  | .next first, .next second =>
      match compareStructuralDepth first second with
      | .equal equality => .equal (congrArg StructuralDepth.next equality)
      | .forward proper => .forward (nextProperDepth proper)
      | .backward proper => .backward (nextProperDepth proper)

private def iterateStructuralDepth_future
    {P : CircularPresentation}
    (source : PositiveConstitution P) :
    {first second : StructuralDepth} →
    ProperStructuralDepth first second →
      CursorFuture P
        (iterateStructuralDepth source first).1
        (iterateStructuralDepth source second).1
  | _, _, .direct depth =>
      (generatedStepCursorAdvance
        (generatedStepOfFreeK (iterateStructuralDepth source depth))).toFuture
  | _, _, .later proper =>
      (iterateStructuralDepth_future source proper).trans
        (generatedStepCursorAdvance
          (generatedStepOfFreeK
            (iterateStructuralDepth source _))).toFuture

private theorem iterateStructuralDepth_cursor_injective
    {P : CircularPresentation}
    (source : PositiveConstitution P) :
    Function.Injective
      (fun depth => (iterateStructuralDepth source depth).1) := by
  intro first second cursorExact
  cases compareStructuralDepth first second with
  | equal depthExact => exact depthExact
  | forward proper =>
      have future := iterateStructuralDepth_future source proper
      have loop : CursorFuture P
          (iterateStructuralDepth source first).1
          (iterateStructuralDepth source first).1 :=
        cast
          (congrArg
            (CursorFuture P (iterateStructuralDepth source first).1)
            cursorExact.symm)
          future
      exact False.elim (CursorFuture.irreflexive _ loop)
  | backward proper =>
      have future := iterateStructuralDepth_future source proper
      have loop : CursorFuture P
          (iterateStructuralDepth source second).1
          (iterateStructuralDepth source second).1 :=
        cast
          (congrArg
            (CursorFuture P (iterateStructuralDepth source second).1)
            cursorExact)
          future
      exact False.elim (CursorFuture.irreflexive _ loop)

private theorem generatedHistory_endpoint_eq_iterateStructuralDepth
    {P : CircularPresentation}
    {source target : PositiveConstitution P}
    (history : GeneratedHistory source target) :
    target =
      iterateStructuralDepth source (historyStructuralDepth history) := by
  induction history with
  | root => rfl
  | extend history step inductionHypothesis =>
      exact step.formedByFreeLayer.trans
        (congrArg canonicalTarget inductionHypothesis)

private theorem rootedGeneratedHistory_endpoint_eq_of_cursor_eq
    {P : CircularPresentation}
    (first second : RootedGeneratedHistory P)
    (cursorExact : first.endpoint.1 = second.endpoint.1) :
    first.endpoint = second.endpoint := by
  have firstExact :=
    generatedHistory_endpoint_eq_iterateStructuralDepth first.history
  have secondExact :=
    generatedHistory_endpoint_eq_iterateStructuralDepth second.history
  have firstCursorExact := congrArg Sigma.fst firstExact
  have secondCursorExact := congrArg Sigma.fst secondExact
  have depthExact :
      historyStructuralDepth first.history =
        historyStructuralDepth second.history :=
    iterateStructuralDepth_cursor_injective (initialPositive P)
      (firstCursorExact.symm.trans (cursorExact.trans secondCursorExact))
  exact firstExact.trans
    ((congrArg (iterateStructuralDepth (initialPositive P)) depthExact).trans
      secondExact.symm)

private def occurrenceSourceHistory
    {State : Type uA}
    {Step : State → State → Type uB}
    {source target : State} :
    (history : History Step source target) →
    (occurrence : History.Occurrence history) →
      History Step source occurrence.locatedStep.source
  | .extend previous _step, .last => previous
  | .extend previous _step, .earlier occurrence =>
      occurrenceSourceHistory previous occurrence

theorem rootedOccurrence_source_eq_of_cursor_eq
    {P : CircularPresentation}
    (history : RootedGeneratedHistory P)
    (occurrence : History.Occurrence history.history)
    (position : NonClosingPosition P.perimeter)
    (cursorExact : occurrence.locatedStep.source.1 =
      (perimeterPositionSource P position).1) :
    occurrence.locatedStep.source = perimeterPositionSource P position := by
  let canonicalOccurrence := requirementToOccurrence P position
  let actualPrefix : RootedGeneratedHistory P :=
    { endpoint := occurrence.locatedStep.source
      history := occurrenceSourceHistory history.history occurrence }
  let canonicalPrefix : RootedGeneratedHistory P :=
    { endpoint := canonicalOccurrence.locatedStep.source
      history := occurrenceSourceHistory
        (perimeterDeployment P).history canonicalOccurrence }
  have canonicalLocatedExact : canonicalOccurrence.locatedStep =
      positionLocatedStep P FreeConstitution.root
        BoundaryDifference.initial position :=
    deployPosition_locatedStep P FreeConstitution.root
      BoundaryDifference.initial position
  have canonicalSourceExact : canonicalOccurrence.locatedStep.source =
      perimeterPositionSource P position :=
    congrArg History.LocatedStep.source canonicalLocatedExact
  have canonicalCursorExact : canonicalOccurrence.locatedStep.source.1 =
      (perimeterPositionSource P position).1 :=
    congrArg Sigma.fst canonicalSourceExact
  have prefixCursorExact : actualPrefix.endpoint.1 =
      canonicalPrefix.endpoint.1 :=
    cursorExact.trans canonicalCursorExact.symm
  exact
    (rootedGeneratedHistory_endpoint_eq_of_cursor_eq
      actualPrefix canonicalPrefix prefixCursorExact).trans
      canonicalSourceExact

/- The primitive agreement records only the exact structural address of the
   occurrence.  In a rooted generated history this cursor determines the full
   source state and therefore the canonical target and generated step. -/
structure RequirementOccurrenceAgreement
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P)
    (position : NonClosingPosition P.perimeter)
    (occurrence : History.Occurrence history.history) : Type _ where
  sourceCursorExact :
    occurrence.locatedStep.source.1 =
      (perimeterPositionSource P position).1

namespace RequirementOccurrenceAgreement

def transportOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {first second : History.Occurrence history.history}
    (equality : first = second) :
    RequirementOccurrenceAgreement P history position first →
      RequirementOccurrenceAgreement P history position second := by
  cases equality
  exact id

private def locatedStep_stepHEq
    {P : CircularPresentation}
    {first second : History.LocatedStep (@GeneratedStep P)}
    (equality : first = second) : HEq first.step second.step := by
  cases equality
  exact HEq.rfl

private def locatedStep_compatibilityHEq
    {P : CircularPresentation}
    {first second : History.LocatedStep (@GeneratedStep P)}
    (equality : first = second) :
    HEq first.step.compatibility second.step.compatibility := by
  cases equality
  exact HEq.rfl

private def locatedStep_provenanceHEq
    {P : CircularPresentation}
    {first second : History.LocatedStep (@GeneratedStep P)}
    (equality : first = second) :
    HEq first.step.preservesProvenance.exactProvenance
      second.step.preservesProvenance.exactProvenance := by
  cases equality
  exact HEq.rfl

private def compatibleTransportOfReadoutEqualities
    {P : CircularPresentation}
    {implicitSource implicitTarget : ReturnedImplicit P}
    {explicitSource explicitTarget : ReturnedExplicit P}
    (implicitEquality : implicitSource = implicitTarget)
    (explicitEquality : explicitSource = explicitTarget) :
    ExactCompatibleTransport
      (ReturnedCompatible P implicitSource explicitSource)
      (ReturnedCompatible P implicitTarget explicitTarget) := by
  cases implicitEquality
  cases explicitEquality
  exact ExactTypeTransport.reflexive _

def sourceStateExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    occurrence.locatedStep.source = perimeterPositionSource P position :=
  rootedOccurrence_source_eq_of_cursor_eq history occurrence position
    agreement.sourceCursorExact

def locatedStepExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    occurrence.locatedStep =
      positionLocatedStep P FreeConstitution.root
        BoundaryDifference.initial position :=
  locatedStep_eq_of_source_eq occurrence.locatedStep
    (positionLocatedStep P FreeConstitution.root
      BoundaryDifference.initial position)
    agreement.sourceStateExact

def targetStateExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    occurrence.locatedStep.target = perimeterPositionTarget P position :=
  congrArg History.LocatedStep.target agreement.locatedStepExact

def targetCursorExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    occurrence.locatedStep.target.1 =
      (perimeterPositionTarget P position).1 :=
  congrArg Sigma.fst agreement.targetStateExact

def explicitReadoutExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    explicitRead occurrence.locatedStep.target =
      explicitRead (perimeterPositionTarget P position) :=
  congrArg explicitRead agreement.targetStateExact

def implicitReadoutExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    implicitRead occurrence.locatedStep.source =
      implicitRead (perimeterPositionSource P position) :=
  congrArg implicitRead agreement.sourceStateExact

def differenceReadoutExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    boundaryDifferenceReadout occurrence.locatedStep.source.2.2 =
      boundaryDifferenceReadout
        (perimeterPositionSource P position).2.2 :=
  congrArg
    (fun state : PositiveConstitution P =>
      boundaryDifferenceReadout state.2.2)
    agreement.sourceStateExact

def stepExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    HEq occurrence.locatedStep.step
      (positionLocatedStep P FreeConstitution.root
        BoundaryDifference.initial position).step :=
  locatedStep_stepHEq agreement.locatedStepExact

def compatibilityTransport
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    ExactCompatibleTransport
      (ReturnedCompatible P
        (implicitRead occurrence.locatedStep.source)
        (explicitRead occurrence.locatedStep.target))
      (ReturnedCompatible P
        (implicitRead (perimeterPositionSource P position))
        (explicitRead (perimeterPositionTarget P position))) :=
  compatibleTransportOfReadoutEqualities
    agreement.implicitReadoutExact agreement.explicitReadoutExact

def compatibilityWitnessExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    HEq occurrence.locatedStep.step.compatibility
      (stepCompatibleAt (perimeterPositionSource P position).1) :=
  (locatedStep_compatibilityHEq agreement.locatedStepExact).trans
    (GeneratedStep.compatibilityWitnessExact
      (positionLocatedStep P FreeConstitution.root
        BoundaryDifference.initial position).step)

def provenanceTransport
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    ExactProvenanceTransport
      (ReturnedProvenance P
        (boundaryDifferenceReadout occurrence.locatedStep.source.2.2))
      (ReturnedProvenance P
        (boundaryDifferenceReadout
          (perimeterPositionSource P position).2.2)) :=
  ExactTypeTransport.ofEquality
    (congrArg (ReturnedProvenance P) agreement.differenceReadoutExact)

def provenanceWitnessExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {position : NonClosingPosition P.perimeter}
    {occurrence : History.Occurrence history.history}
    (agreement : RequirementOccurrenceAgreement P history position occurrence) :
    HEq
      occurrence.locatedStep.step.preservesProvenance.exactProvenance
      (boundaryProvenanceReadout
        (perimeterPositionSource P position).2.2) :=
  (locatedStep_provenanceHEq agreement.locatedStepExact).trans
    (heq_of_eq (GeneratedStep.provenanceWitnessExact
      (positionLocatedStep P FreeConstitution.root
        BoundaryDifference.initial position).step))

end RequirementOccurrenceAgreement

def canonicalRequirementAgreement
    (P : CircularPresentation)
    (position : NonClosingPosition P.perimeter) :
    RequirementOccurrenceAgreement P (perimeterDeployment P) position
      (requirementToOccurrence P position) :=
  ⟨congrArg
    (fun located : History.LocatedStep (@GeneratedStep P) => located.source.1)
    (deployPosition_locatedStep P
      FreeConstitution.root BoundaryDifference.initial position)⟩

/- `Exact` refers to the exact realization of each non-closing requirement.
   Exact source-cursor agreement reconstructs the canonical located step and
   already forces the realization map to be
   injective; it does not assert that these occurrences exhaust the history. -/
structure ExactNonClosingRealization
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  realize :
    NonClosingPosition P.perimeter → History.Occurrence history.history
  agreement :
    (position : NonClosingPosition P.perimeter) →
      RequirementOccurrenceAgreement P history position (realize position)

namespace ExactNonClosingRealization

/- Distinct perimeter requirements cannot be absorbed by one occurrence when
   exact source-cursor agreement is available.  Equality of their realized
   occurrences would identify their canonical located steps; the strict cursor
   order between distinct canonical occurrences then yields an impossible
   cursor loop.  Injectivity is therefore a theorem, not an independent field
   of `ExactNonClosingRealization`. -/
theorem realize_injective
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : ExactNonClosingRealization P history) :
    Function.Injective realization.realize := by
  intro first second equality
  have canonicalFirst :=
    (canonicalRequirementAgreement P first).locatedStepExact
  have canonicalSecond :=
    (canonicalRequirementAgreement P second).locatedStepExact
  have realizedFirst := (realization.agreement first).locatedStepExact
  have realizedSecond := (realization.agreement second).locatedStepExact
  have realizedAgree :
      (realization.realize first).locatedStep =
        (realization.realize second).locatedStep :=
    congrArg (fun occurrence => occurrence.locatedStep) equality
  have stepsAgree :
      (requirementToOccurrence P first).locatedStep =
        (requirementToOccurrence P second).locatedStep :=
    canonicalFirst.trans
      ((realizedFirst.symm.trans (realizedAgree.trans realizedSecond)).trans
        canonicalSecond.symm)
  rcases History.OccurrencePrecedes.trichotomy
      (requirementToOccurrence P first)
      (requirementToOccurrence P second) with
    occurrenceEquality | forward | backward
  · exact requirementToOccurrence_injective P occurrenceEquality
  · rcases forward.sourceCursorFuture with ⟨future⟩
    exact False.elim
      (CursorFuture.irreflexive _
        (congrArg
          (fun step : History.LocatedStep (@GeneratedStep P) => step.source.1)
          stepsAgree ▸ future))
  · rcases backward.sourceCursorFuture with ⟨future⟩
    exact False.elim
      (CursorFuture.irreflexive _
        (congrArg
          (fun step : History.LocatedStep (@GeneratedStep P) => step.source.1)
          stepsAgree ▸ future))

/- A locally exact realization inside a genuine generated history must preserve
   the structural precedence of the perimeter.  The proof excludes reversed
   chronology by composing the two strict cursor futures into an impossible
   cursor loop. -/
theorem preservesPrecedence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : ExactNonClosingRealization P history)
    {first second : NonClosingPosition P.perimeter}
    (precedes : NonClosingPrecedes P.perimeter first second) :
    History.OccurrencePrecedes
      (realization.realize first) (realization.realize second) := by
  rcases History.OccurrencePrecedes.trichotomy
      (realization.realize first) (realization.realize second) with
    equality | forward | backward
  · have positionEquality : first = second :=
      realization.realize_injective equality
    exact False.elim (precedes.ne positionEquality)
  · exact forward
  · rcases precedes.sourceCursorFuture with ⟨canonicalForward⟩
    rcases backward.sourceCursorFuture with ⟨realizedBackward⟩
    have firstCursorExact := (realization.agreement first).sourceCursorExact
    have secondCursorExact := (realization.agreement second).sourceCursorExact
    have forwardRealized : CursorFuture P
        (realization.realize first).locatedStep.source.1
        (realization.realize second).locatedStep.source.1 :=
      firstCursorExact.symm ▸ secondCursorExact.symm ▸ canonicalForward
    exact False.elim
      (CursorFuture.irreflexive _
        (forwardRealized.trans realizedBackward))

/- Canonically adjacent requirements are realized by immediately adjacent
   occurrences in a genuine generated history.  Any positive gap would become
   a strict cursor future from a cursor to itself after transporting the exact
   endpoint data. -/
theorem preservesNext
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : ExactNonClosingRealization P history)
    {first second : NonClosingPosition P.perimeter}
    (next : NonClosingNext P.perimeter first second) :
    History.OccurrenceNext
      (realization.realize first) (realization.realize second) := by
  have occurrencePrecedes : History.OccurrencePrecedes
      (realization.realize first) (realization.realize second) :=
    realization.preservesPrecedence next.toPrecedes
  rcases occurrencePrecedes.next_or_positiveGap with immediate | gap
  · exact immediate
  · rcases gap with ⟨future⟩
    have canonicalEndpointEquality :=
      NonClosingNext.target_eq_source next
        FreeConstitution.root BoundaryDifference.initial
    have endpointEquality :
        (realization.realize first).locatedStep.target =
          (realization.realize second).locatedStep.source :=
      (realization.agreement first).targetStateExact.trans
        (canonicalEndpointEquality.trans
          (realization.agreement second).sourceStateExact.symm)
    have cursorEquality := congrArg Sigma.fst endpointEquality
    have futureLoop : CursorFuture P
        (realization.realize second).locatedStep.source.1
        (realization.realize second).locatedStep.source.1 :=
      cursorEquality ▸ future
    exact False.elim (CursorFuture.irreflexive _ futureLoop)

/- The canonical perimeter occurrences can be read inside any exact local
   realization without introducing a second realization structure. -/
def embedPerimeterOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : ExactNonClosingRealization P history) :
    History.Occurrence (perimeterHistory P) →
      History.Occurrence history.history :=
  fun occurrence =>
    realization.realize (occurrenceToRequirement P occurrence)

theorem embedPerimeterOccurrence_locatedStep
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : ExactNonClosingRealization P history)
    (occurrence : History.Occurrence (perimeterHistory P)) :
    (realization.embedPerimeterOccurrence occurrence).locatedStep =
      occurrence.locatedStep := by
  calc
    (realization.embedPerimeterOccurrence occurrence).locatedStep
        = positionLocatedStep P FreeConstitution.root
            BoundaryDifference.initial (occurrenceToRequirement P occurrence) :=
      (realization.agreement (occurrenceToRequirement P occurrence)).locatedStepExact
    _ = (requirementToOccurrence P
          (occurrenceToRequirement P occurrence)).locatedStep :=
      (canonicalRequirementAgreement P
        (occurrenceToRequirement P occurrence)).locatedStepExact.symm
    _ = occurrence.locatedStep := by
      rw [occurrenceToRequirement_toOccurrence]

theorem embedPerimeterOccurrence_injective
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : ExactNonClosingRealization P history) :
    Function.Injective realization.embedPerimeterOccurrence := by
  intro first second equality
  have positionEquality :
      occurrenceToRequirement P first = occurrenceToRequirement P second :=
    realization.realize_injective equality
  calc
    first = requirementToOccurrence P (occurrenceToRequirement P first) :=
      (occurrenceToRequirement_toOccurrence P first).symm
    _ = requirementToOccurrence P (occurrenceToRequirement P second) :=
      congrArg (requirementToOccurrence P) positionEquality
    _ = second := occurrenceToRequirement_toOccurrence P second

end ExactNonClosingRealization

def deployRemaining_positive
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (_ : NonClosingPosition remaining) :
    Σ positive : History.Positive (@GeneratedStep P)
      (positiveAtRemaining P remaining data difference)
      (deployRemaining P remaining data difference).1,
      PLift (positive.toHistory =
        (deployRemaining P remaining data difference).2) := by
  cases remaining with
  | boundary node => contradiction
  | @advance node nextNode compatible tail =>
      exact positiveStepThenHistory
        (generatedStepOfFreeK
          (positiveAtRemaining P (.advance compatible tail) data difference))
        (deployRemaining P tail
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail) data difference)).2.1
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail) data difference)).2.2).2

def perimeterDeployment_positive
    (P : CircularPresentation) :
    Σ positive : History.Positive (@GeneratedStep P)
      (initialPositive P) (perimeterEndpoint P),
      PLift (positive.toHistory = perimeterHistory P) :=
  deployRemaining_positive P FreeConstitution.root
    BoundaryDifference.initial P.perimeterPositive

namespace History.Vertex

def boundaryReadout
    {State : Type uA}
    {Step : State → State → Type uB}
    {source target : State}
    {history : History Step source target}
    {Endpoint : Type uEnd}
    (left right : Endpoint) : Vertex history → Endpoint
  | .root => left
  | .earlier vertex => boundaryReadout left right vertex
  | .final => right

theorem initial_reads_left
    {State : Type uA}
    {Step : State → State → Type uB}
    {source target : State}
    (history : History Step source target)
    {Endpoint : Type uEnd}
    (left right : Endpoint) :
    boundaryReadout left right (History.initialVertex history) = left := by
  induction history with
  | root => rfl
  | extend history step ih => exact ih

theorem positive_final_reads_right
    {State : Type uA}
    {Step : State → State → Type uB}
    {source target : State}
    (positive : History.Positive Step source target)
    {Endpoint : Type uEnd}
    (left right : Endpoint) :
    boundaryReadout left right
      (History.finalVertex positive.toHistory) = right := rfl

theorem positive_final_reads_right_after_history_equality
    {State : Type uA}
    {Step : State → State → Type uB}
    {source target : State}
    (positive : History.Positive Step source target)
    (history : History Step source target)
    (historyEquality : positive.toHistory = history)
    {Endpoint : Type uEnd}
    (left right : Endpoint) :
    boundaryReadout left right (History.finalVertex history) = right := by
  cases historyEquality
  exact positive_final_reads_right positive left right

end History.Vertex

structure ExactPerimeterRealization
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  requirementToOccurrence :
    NonClosingPosition P.perimeter → History.Occurrence history.history
  occurrenceToRequirement :
    History.Occurrence history.history → NonClosingPosition P.perimeter
  occurrenceRoundTrip :
    (occurrence : History.Occurrence history.history) →
      requirementToOccurrence (occurrenceToRequirement occurrence) = occurrence
  requirementRoundTrip :
    (position : NonClosingPosition P.perimeter) →
      occurrenceToRequirement (requirementToOccurrence position) = position
  localAgreement :
    (position : NonClosingPosition P.perimeter) →
      RequirementOccurrenceAgreement P history position
        (requirementToOccurrence position)
  leftBoundary : History.Vertex history.history
  rightBoundary : History.Vertex history.history
  boundaryReadout : History.Vertex history.history → P.Endpoint
  readsLeftBoundary : boundaryReadout leftBoundary = P.leftEndpoint
  readsRightBoundary : boundaryReadout rightBoundary = P.rightEndpoint
  boundariesSeparated : leftBoundary ≠ rightBoundary

namespace ExactPerimeterRealization

def toExactTypeTransport
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : ExactPerimeterRealization P history) :
    ExactTypeTransport
      (NonClosingPosition P.perimeter)
      (History.Occurrence history.history) :=
  { forward := realization.requirementToOccurrence
    backward := realization.occurrenceToRequirement
    forwardBackward := realization.requirementRoundTrip
    backwardForward := realization.occurrenceRoundTrip }

end ExactPerimeterRealization

def perimeterRealization (P : CircularPresentation) :
    ExactPerimeterRealization P (perimeterDeployment P) := by
  let positive := (perimeterDeployment_positive P).1
  have historyEquality := (perimeterDeployment_positive P).2.down
  exact
    { requirementToOccurrence := requirementToOccurrence P
      occurrenceToRequirement := occurrenceToRequirement P
      occurrenceRoundTrip := occurrenceToRequirement_toOccurrence P
      requirementRoundTrip := requirementToOccurrence_toRequirement P
      localAgreement := canonicalRequirementAgreement P
      leftBoundary := History.initialVertex (perimeterHistory P)
      rightBoundary := History.finalVertex (perimeterHistory P)
      boundaryReadout :=
        History.Vertex.boundaryReadout P.leftEndpoint P.rightEndpoint
      readsLeftBoundary :=
        History.Vertex.initial_reads_left (perimeterHistory P)
          P.leftEndpoint P.rightEndpoint
      readsRightBoundary :=
        History.Vertex.positive_final_reads_right_after_history_equality
          positive (perimeterHistory P) historyEquality
          P.leftEndpoint P.rightEndpoint
      boundariesSeparated :=
        History.Vertex.positive_initial_ne_final_after_history_equality
          positive (perimeterHistory P) historyEquality }

/- The exact non-closing part of the perimeter is an instance of the generic
   internal-role realization.  No circular junction or totalization enters
   this adapter. -/

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.ExactCompatibleTransport
#print axioms StrongPerimetralTurning.ExactProvenanceTransport
#print axioms StrongPerimetralTurning.rootedOccurrence_source_eq_of_cursor_eq
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.transportOccurrence
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.sourceStateExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.locatedStepExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.targetStateExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.targetCursorExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.explicitReadoutExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.implicitReadoutExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.differenceReadoutExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.stepExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.compatibilityTransport
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.compatibilityWitnessExact
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.provenanceTransport
#print axioms StrongPerimetralTurning.RequirementOccurrenceAgreement.provenanceWitnessExact
#print axioms StrongPerimetralTurning.canonicalRequirementAgreement
#print axioms StrongPerimetralTurning.ExactNonClosingRealization
#print axioms StrongPerimetralTurning.ExactNonClosingRealization.realize_injective
#print axioms StrongPerimetralTurning.ExactNonClosingRealization.preservesPrecedence
#print axioms StrongPerimetralTurning.ExactNonClosingRealization.preservesNext
#print axioms StrongPerimetralTurning.ExactNonClosingRealization.embedPerimeterOccurrence
#print axioms StrongPerimetralTurning.ExactNonClosingRealization.embedPerimeterOccurrence_locatedStep
#print axioms StrongPerimetralTurning.ExactNonClosingRealization.embedPerimeterOccurrence_injective
#print axioms StrongPerimetralTurning.deployRemaining_positive
#print axioms StrongPerimetralTurning.perimeterDeployment_positive
#print axioms StrongPerimetralTurning.History.Vertex.boundaryReadout
#print axioms StrongPerimetralTurning.History.Vertex.initial_reads_left
#print axioms StrongPerimetralTurning.History.Vertex.positive_final_reads_right
#print axioms StrongPerimetralTurning.History.Vertex.positive_final_reads_right_after_history_equality
#print axioms StrongPerimetralTurning.ExactPerimeterRealization
#print axioms StrongPerimetralTurning.ExactPerimeterRealization.toExactTypeTransport
#print axioms StrongPerimetralTurning.perimeterRealization
/- AXIOM_AUDIT_END -/
