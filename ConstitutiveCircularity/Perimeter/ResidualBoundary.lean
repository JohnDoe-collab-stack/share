import ConstitutiveCircularity.Segmented.ResidualBoundary
import ConstitutiveCircularity.Perimeter.ExactPerimeter
import ConstitutiveCircularity.Perimeter.Extension
import ConstitutiveCircularity.Perimeter.GeneratedOccurrencePersistence

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

inductive FinalRequirement (P : CircularPresentation) : Type
  | distinguished : FinalRequirement P

def finalRequirementContractible
    (P : CircularPresentation) :
    SegmentedResidualRole.ContractibleRole (FinalRequirement P) :=
  { center := .distinguished
    contracts := fun requirement => by
      cases requirement
      rfl }

def CircularRequirement (P : CircularPresentation) : Type _ :=
  NonClosingPosition P.perimeter ⊕ FinalRequirement P

/- The exact non-closing part of the perimeter is an instance of the generic
   internal-role realization.  No circular junction or totalization enters
   this adapter. -/
def perimeterInternalRoleRealization
    (P : CircularPresentation) :
    SegmentedResidualRole.ExactInternalRealization
      (NonClosingPosition P.perimeter)
      (History.Occurrence (perimeterHistory P)) :=
  { roleToOccurrence := requirementToOccurrence P
    occurrenceToRole := occurrenceToRequirement P
    occurrenceRoundTrip := occurrenceToRequirement_toOccurrence P
    roleRoundTrip := requirementToOccurrence_toRequirement P }

/-! ## Direct circular residual-determination core

This is the core consumed by the canonical one-step construction.  Its label
is defined directly on the exactly-one continuation occurrence; no rich
perimeter realization or residual-labelling adapter is involved. -/
def oneStepResidualDeterminationCore
    (P : CircularPresentation) :
    SegmentedResidualRole.ResidualDeterminationCore
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence
        (oneStepAfterPerimeter_is_extension P).continuation)
      (finalRequirementContractible P) := by
  let exactlyOne :
      History.ExactlyOne
        (oneStepAfterPerimeter_is_extension P).continuation := by
    change History.ExactlyOne
      (.extend .root (generate_after_perimeter P).2)
    exact .single (generate_after_perimeter P).2
  refine
    { newLabel := fun _ => .inr .distinguished
      newLabelInjective := ?_
      noInternalReuse := ?_ }
  · intro first second _
    exact (exactlyOne.occurrence_unique first).trans
      (exactlyOne.occurrence_unique second).symm
  · intro occurrence role equality
    cases equality

def oneStepCorePositive
    (P : CircularPresentation) :
    SegmentedResidualRole.PositiveNewPart
      (History.Occurrence
        (oneStepAfterPerimeter_is_extension P).continuation) :=
  { occurrence := .last }

def oneStepCoreResidualOccurrence
    (P : CircularPresentation) :
    SegmentedResidualRole.CoreUniqueResidualOccurrence
      (oneStepResidualDeterminationCore P) :=
  SegmentedResidualRole.positiveCore_hasUniqueResidualOccurrence
    (oneStepResidualDeterminationCore P)
    (oneStepCorePositive P)

def oneStepCoreSegmentedBoundary
    (P : CircularPresentation) :
    AbstractSegmentedTurning.CoreSegmentedBoundary
      (perimetralBoundaryGenerator P)
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence
        (oneStepAfterPerimeter_is_extension P).continuation)
      (finalRequirementContractible P) :=
  { core := oneStepResidualDeterminationCore P
    positive := oneStepCorePositive P }

structure FaithfulPerimeterLabelling
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P)
    (extension : PerimeterExtension P history) where
  label : History.Occurrence history.history → CircularRequirement P
  preservesNonClosingLabels :
    (position : NonClosingPosition P.perimeter) →
      label (extension.oldOccurrence position) = .inl position
  requirementFaithful :
    (first second : History.Occurrence history.history) →
      label first = label second → first = second

/- This weak positive layer contains only the constitutive extension and its
   faithful circular labelling.  It deliberately precedes every semantic
   realization and every totalization. -/
structure FaithfullyLabelledPerimeterExtension
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  extension : PerimeterExtension P history
  labelling : FaithfulPerimeterLabelling P history extension

namespace FaithfullyLabelledPerimeterExtension

def continuation
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history) :
    GeneratedHistory (perimeterEndpoint P) history.endpoint :=
  labelled.extension.continuation

def label
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history) :
    History.Occurrence history.history → CircularRequirement P :=
  labelled.labelling.label

def oldOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (position : NonClosingPosition P.perimeter) :
    History.Occurrence history.history :=
  labelled.extension.oldOccurrence position

def newOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (occurrence : History.Occurrence labelled.continuation) :
    History.Occurrence history.history :=
  labelled.extension.newOccurrence occurrence

def preservesNonClosingLabels
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (position : NonClosingPosition P.perimeter) :
    labelled.label (labelled.oldOccurrence position) = .inl position :=
  labelled.labelling.preservesNonClosingLabels position

def requirementFaithful
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (first second : History.Occurrence history.history) :
    labelled.label first = labelled.label second → first = second :=
  labelled.labelling.requirementFaithful first second

theorem old_new_occurrences_disjoint
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (position : NonClosingPosition P.perimeter)
    (occurrence : History.Occurrence labelled.continuation) :
    labelled.oldOccurrence position ≠ labelled.newOccurrence occurrence :=
  labelled.extension.old_new_occurrences_disjoint position occurrence

/- Every faithfully labelled perimeter extension instantiates the abstract
   segmented residual-role interface. -/
def toSegmentedResidualExtension
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history) :
    SegmentedResidualRole.FaithfulExtension
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence (perimeterHistory P))
      (History.Occurrence labelled.continuation)
      (History.Occurrence history.history)
      (perimeterInternalRoleRealization P)
      (finalRequirementContractible P) :=
  { embedOld := fun occurrence =>
      transportOccurrence labelled.extension.recompose
        (History.embedLeftOccurrence occurrence labelled.continuation)
    embedNew := labelled.newOccurrence
    oldNewDisjoint := by
      intro oldOccurrence newOccurrence equality
      have beforeTransport :=
        transportOccurrence_injective
          labelled.extension.recompose equality
      exact History.leftRightDisjoint
        oldOccurrence newOccurrence beforeTransport
    embedNewInjective := by
      intro first second equality
      have beforeTransport :=
        transportOccurrence_injective
          labelled.extension.recompose equality
      exact History.embedRightOccurrence_injective
        (perimeterHistory P) beforeTransport
    label := labelled.label
    preservesInternal := labelled.preservesNonClosingLabels
    labelFaithful := labelled.requirementFaithful }

theorem segmentedResidualExtension_embedOld_injective
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history) :
    Function.Injective labelled.toSegmentedResidualExtension.embedOld := by
  intro first second equality
  have embeddedEquality :=
    transportOccurrence_injective labelled.extension.recompose equality
  exact History.embedLeftOccurrence_injective
    labelled.continuation embeddedEquality

theorem newOccurrence_cannotReuseNonClosingRequirement
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (occurrence : History.Occurrence labelled.continuation)
    (position : NonClosingPosition P.perimeter)
    (labelEquality :
      labelled.label (labelled.newOccurrence occurrence) = .inl position) :
    False :=
  labelled.toSegmentedResidualExtension
    |>.newOccurrence_cannotReuseInternalRole
      occurrence position labelEquality

theorem newOccurrence_label_is_final
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (occurrence : History.Occurrence labelled.continuation) :
    labelled.label (labelled.newOccurrence occurrence) =
      .inr .distinguished :=
  labelled.toSegmentedResidualExtension
    |>.newOccurrence_label_is_residual occurrence

theorem continuation_occurrences_unique
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (first second : History.Occurrence labelled.continuation) :
    first = second :=
  labelled.toSegmentedResidualExtension
    |>.newOccurrences_unique first second

end FaithfullyLabelledPerimeterExtension

structure PositiveContinuation
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (extension : PerimeterExtension P history) where
  path : History.Positive
    (@GeneratedStep P) (perimeterEndpoint P) history.endpoint
  historyExact : extension.continuation = path.toHistory

namespace PositiveContinuation

def toResidualPositive
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {labelled : FaithfullyLabelledPerimeterExtension P history}
    (positive : PositiveContinuation labelled.extension) :
    SegmentedResidualRole.PositiveNewPart
      (History.Occurrence labelled.continuation) :=
  { occurrence :=
      transportOccurrence positive.historyExact.symm
        positive.path.lastOccurrence }

end PositiveContinuation

namespace FaithfullyLabelledPerimeterExtension

def reconstructedInternalCompletion
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (positive : PositiveContinuation labelled.extension) :
    SegmentedResidualRole.ExactInternalCompletion
      labelled.toSegmentedResidualExtension.toResidualUniquenessKernel :=
  labelled.toSegmentedResidualExtension.reconstructInternalCompletion
    positive.toResidualPositive

theorem reconstructed_roleToOccurrence_agrees
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (positive : PositiveContinuation labelled.extension)
    (position : NonClosingPosition P.perimeter) :
    (labelled.reconstructedInternalCompletion positive
      |>.toExactInternalRealization).roleToOccurrence position =
        requirementToOccurrence P position :=
  labelled.toSegmentedResidualExtension
    |>.reconstructed_roleToOccurrence_agrees
      positive.toResidualPositive position

theorem reconstructed_occurrenceToRole_agrees
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (positive : PositiveContinuation labelled.extension)
    (occurrence : History.Occurrence (perimeterHistory P)) :
    (labelled.reconstructedInternalCompletion positive).occurrenceToRole
        occurrence = occurrenceToRequirement P occurrence :=
  labelled.toSegmentedResidualExtension
    |>.reconstructed_occurrenceToRole_agrees
      positive.toResidualPositive occurrence

end FaithfullyLabelledPerimeterExtension

def oneStepAfterPerimeter_positiveContinuation
    (P : CircularPresentation) :
    PositiveContinuation (oneStepAfterPerimeter_is_extension P) :=
  { path :=
      { predecessor := perimeterEndpoint P
        priorHistory := .root
        lastStep := (generate_after_perimeter P).2 }
    historyExact := rfl }

def positiveContinuation_exactlyOne
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (positive : PositiveContinuation labelled.extension) :
    History.ExactlyOne labelled.continuation :=
  let pathExactlyOne : History.ExactlyOne positive.path.toHistory :=
    History.exactlyOneOfPositiveAndUnique positive.path fun first second =>
      transportOccurrence_injective positive.historyExact.symm
        (labelled.continuation_occurrences_unique
          (transportOccurrence positive.historyExact.symm first)
          (transportOccurrence positive.historyExact.symm second))
  cast
    (congrArg
      (fun continuation => History.ExactlyOne continuation)
      positive.historyExact.symm)
    pathExactlyOne

theorem rootContinuation_not_positive
    (P : CircularPresentation) :
    PositiveContinuation (identityPerimeterExtension P) → False := by
  intro positive
  have equality := positive.historyExact
  cases positive.path with
  | mk predecessor priorHistory lastStep =>
      cases equality

structure FinalBoundaryOccurrence
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  labelled : FaithfullyLabelledPerimeterExtension P history
  positive : PositiveContinuation labelled.extension
  continuationOccurrence : History.Occurrence labelled.continuation
  occurrenceIsCanonical :
    continuationOccurrence =
      transportOccurrence positive.historyExact.symm
        positive.path.lastOccurrence
  labelIsFinal :
    labelled.label (labelled.newOccurrence continuationOccurrence) =
      .inr .distinguished

def finalBoundaryOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (labelled : FaithfullyLabelledPerimeterExtension P history)
    (positive : PositiveContinuation labelled.extension) :
    FinalBoundaryOccurrence P history :=
  let occurrence :=
    transportOccurrence positive.historyExact.symm
      positive.path.lastOccurrence
  { labelled := labelled
    positive := positive
    continuationOccurrence := occurrence
    occurrenceIsCanonical := rfl
    labelIsFinal := labelled.newOccurrence_label_is_final occurrence }

namespace FinalBoundaryOccurrence

def historyOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    History.Occurrence history.history :=
  boundary.labelled.newOccurrence boundary.continuationOccurrence

def locatedStep
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    History.LocatedStep (@GeneratedStep P) :=
  boundary.continuationOccurrence.locatedStep

def source
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    PositiveConstitution P :=
  boundary.locatedStep.source

def target
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    PositiveConstitution P :=
  boundary.locatedStep.target

def step
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    GeneratedStep boundary.source boundary.target :=
  boundary.locatedStep.step

def step_is_generatedStep
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    GeneratedStep boundary.source boundary.target :=
  boundary.step

def continuationExactlyOne
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    History.ExactlyOne boundary.labelled.continuation :=
  positiveContinuation_exactlyOne boundary.labelled boundary.positive

theorem uniqueContinuationOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history)
    (occurrence : History.Occurrence boundary.labelled.continuation) :
    occurrence = boundary.continuationOccurrence :=
  boundary.labelled.continuation_occurrences_unique
    occurrence boundary.continuationOccurrence

theorem source_is_perimeterEndpoint
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    boundary.source = perimeterEndpoint P :=
  boundary.continuationExactlyOne.locatedStep_source
    boundary.continuationOccurrence

theorem target_is_historyEndpoint
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    boundary.target = history.endpoint :=
  boundary.continuationExactlyOne.locatedStep_target
    boundary.continuationOccurrence

theorem target_is_canonicalTarget
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    boundary.target = canonicalTarget (perimeterEndpoint P) := by
  exact boundary.step.formedByFreeLayer.trans
    (congrArg canonicalTarget boundary.source_is_perimeterEndpoint)

theorem source_cursor_is_boundary
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    boundary.source.1 = .within (.boundary P.perimeter.finalNode) :=
  (congrArg Sigma.fst boundary.source_is_perimeterEndpoint).trans
    (perimeterEndpoint_cursor_boundary P)

theorem target_cursor_is_beyond_first
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    boundary.target.1 = .beyond .first := by
  exact (congrArg Sigma.fst boundary.target_is_canonicalTarget).trans
    (generate_after_perimeter_is_beyond P)

theorem compatibility_is_leaveBoundary
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    HEq boundary.step.compatibility
      (ReturnedCompatible.leaveBoundary P.perimeter.finalNode) := by
  have exactCompatibility := boundary.step.compatibilityWitnessExact
  exact exactCompatibility.trans (by
    rw [boundary.source_cursor_is_boundary]
    rfl)

end FinalBoundaryOccurrence
structure CoreCircularResidualContext
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  extension : PerimeterExtension P history
  positive : PositiveContinuation extension

def coreCircularBoundaryType
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) : Type _ :=
  AbstractSegmentedTurning.CorePositiveResidualBoundary
    (perimetralBoundaryGenerator P)
    (fun _candidate => CoreCircularResidualContext P _candidate)
    (fun {_candidate} context =>
      History.Occurrence context.extension.continuation)
    (NonClosingPosition P.perimeter)
    (FinalRequirement P)
    (finalRequirementContractible P)
    history

def coreCircularPositiveResidualBoundary
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (extension : PerimeterExtension P history)
    (positive : PositiveContinuation extension)
    (core : SegmentedResidualRole.ResidualDeterminationCore
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence extension.continuation)
      (finalRequirementContractible P)) :
    coreCircularBoundaryType P history :=
  { context := { extension := extension, positive := positive }
    strict :=
      { continuation := positive.path
        historyExact := by
          change History.append (perimeterHistory P)
            positive.path.toHistory = history.history
          rw [← positive.historyExact]
          exact extension.recompose }
    core := core
    positive :=
      { occurrence :=
          transportOccurrence positive.historyExact.symm
            positive.path.lastOccurrence } }
def oneStepFaithfulLabelling
    (P : CircularPresentation) :
    FaithfulPerimeterLabelling P (oneStepAfterPerimeter P)
      (oneStepAfterPerimeter_is_extension P) :=
  { label := fun occurrence =>
      match occurrence with
      | .last => .inr .distinguished
      | .earlier earlier => .inl (occurrenceToRequirement P earlier)
    preservesNonClosingLabels := by
      intro position
      exact congrArg Sum.inl
        (requirementToOccurrence_toRequirement P position)
    requirementFaithful := by
      intro first second labelEquality
      cases first with
      | last =>
          cases second with
          | last => rfl
          | earlier earlier => cases labelEquality
      | earlier firstEarlier =>
          cases second with
          | last => cases labelEquality
          | earlier secondEarlier =>
              have positionEquality :
                  occurrenceToRequirement P firstEarlier =
                    occurrenceToRequirement P secondEarlier :=
                Sum.inl.inj labelEquality
              exact congrArg History.Occurrence.earlier
                ((occurrenceToRequirement_toOccurrence P firstEarlier).symm.trans
                  ((congrArg (requirementToOccurrence P) positionEquality).trans
                    (occurrenceToRequirement_toOccurrence P secondEarlier))) }

def oneStepFaithfullyLabelledExtension
    (P : CircularPresentation) :
    FaithfullyLabelledPerimeterExtension P (oneStepAfterPerimeter P) :=
  { extension := oneStepAfterPerimeter_is_extension P
    labelling := oneStepFaithfulLabelling P }

/- The one-step boundary occurrence is the segmented component of the
   abstract turning.  Circular closure data is absent from this adapter. -/
def oneStepSegmentedBoundary
    (P : CircularPresentation) :
    AbstractSegmentedTurning.SegmentedBoundary
      (perimetralBoundaryGenerator P)
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence (perimeterHistory P))
      (History.Occurrence
        (oneStepFaithfullyLabelledExtension P).continuation)
      (History.Occurrence (oneStepAfterPerimeter P).history)
      (perimeterInternalRoleRealization P)
      (finalRequirementContractible P) :=
  let positive := oneStepAfterPerimeter_positiveContinuation P
  { extension :=
      (oneStepFaithfullyLabelledExtension P).toSegmentedResidualExtension
    positive :=
      { occurrence :=
          transportOccurrence positive.historyExact.symm
            positive.path.lastOccurrence } }

def oneStepResidualPositive
    (P : CircularPresentation) :
    SegmentedResidualRole.PositiveNewPart
      (History.Occurrence
        (oneStepFaithfullyLabelledExtension P).continuation) :=
  (oneStepAfterPerimeter_positiveContinuation P).toResidualPositive

/- This is the positive occurrence stored by the segmented boundary itself.
   The equality is exported so the residual result can be checked against the
   exact producer field rather than only against an adapter defined alongside
   it. -/
theorem oneStepResidualPositive_agrees_with_segmentedBoundary
    (P : CircularPresentation) :
    (oneStepResidualPositive P).occurrence =
      (oneStepSegmentedBoundary P).positive.occurrence :=
  rfl

def oneStepReconstructedInternalCompletion
    (P : CircularPresentation) :
    SegmentedResidualRole.ExactInternalCompletion
      ((oneStepFaithfullyLabelledExtension P).toSegmentedResidualExtension
        |>.toResidualUniquenessKernel) :=
  (oneStepFaithfullyLabelledExtension P).reconstructedInternalCompletion
    (oneStepAfterPerimeter_positiveContinuation P)

def oneStepReconstructedInternalRealization
    (P : CircularPresentation) :
    SegmentedResidualRole.ExactInternalRealization
      (NonClosingPosition P.perimeter)
      (History.Occurrence (perimeterHistory P)) :=
  (oneStepReconstructedInternalCompletion P).toExactInternalRealization

theorem oneStepReconstructed_roleToOccurrence_agrees
    (P : CircularPresentation)
    (position : NonClosingPosition P.perimeter) :
    (oneStepReconstructedInternalRealization P).roleToOccurrence position =
      requirementToOccurrence P position :=
  (oneStepFaithfullyLabelledExtension P)
    |>.reconstructed_roleToOccurrence_agrees
      (oneStepAfterPerimeter_positiveContinuation P) position

theorem oneStepReconstructed_occurrenceToRole_agrees
    (P : CircularPresentation)
    (occurrence : History.Occurrence (perimeterHistory P)) :
    (oneStepReconstructedInternalRealization P).occurrenceToRole occurrence =
      occurrenceToRequirement P occurrence :=
  (oneStepFaithfullyLabelledExtension P)
    |>.reconstructed_occurrenceToRole_agrees
      (oneStepAfterPerimeter_positiveContinuation P) occurrence

def oneStepWeakResidualOccurrence
    (P : CircularPresentation) :
    SegmentedResidualRole.KernelUniqueResidualOccurrence
      ((oneStepFaithfullyLabelledExtension P).toSegmentedResidualExtension
        |>.toResidualUniquenessKernel) :=
  SegmentedResidualRole.positiveKernel_hasUniqueResidualOccurrence
    ((oneStepFaithfullyLabelledExtension P).toSegmentedResidualExtension
      |>.toResidualUniquenessKernel)
    (oneStepResidualPositive P)

def oneStepPublicResidualOccurrence
    (P : CircularPresentation) :
    SegmentedResidualRole.UniqueResidualOccurrence
      (oneStepFaithfullyLabelledExtension P).toSegmentedResidualExtension :=
  SegmentedResidualRole.positiveExtension_hasUniqueResidualOccurrence
    (oneStepFaithfullyLabelledExtension P).toSegmentedResidualExtension
    (oneStepResidualPositive P)

theorem oneStepResidualOccurrence_agrees
    (P : CircularPresentation) :
    (oneStepWeakResidualOccurrence P).occurrence =
      (oneStepPublicResidualOccurrence P).occurrence :=
  rfl

theorem oneStepWeakResidualOccurrence_label_is_final
    (P : CircularPresentation) :
    let kernel :=
      (oneStepFaithfullyLabelledExtension P).toSegmentedResidualExtension
        |>.toResidualUniquenessKernel
    kernel.label
        (kernel.embedNew (oneStepWeakResidualOccurrence P).occurrence) =
      .inr FinalRequirement.distinguished :=
  (oneStepWeakResidualOccurrence P).labelIsResidual

theorem oneStepWeakResidualOccurrence_unique
    (P : CircularPresentation)
    (other : History.Occurrence
      (oneStepFaithfullyLabelledExtension P).continuation) :
    other = (oneStepWeakResidualOccurrence P).occurrence :=
  (oneStepWeakResidualOccurrence P).unique other

namespace GeneratedOccurrencePersistence

/-- The already produced residual occurrence, embedded in the full history. -/
def oneStepResidualFreeOccurrence
    (P : CircularPresentation) : ExtendedFreeOccurrence P :=
  (oneStepFaithfullyLabelledExtension P).newOccurrence
    (oneStepCoreResidualOccurrence P).occurrence

theorem canonicalAlignment_fresh_eq_residualFreeOccurrence
    (P : CircularPresentation) :
    (canonicalOneStepAlignment P).fresh =
      oneStepResidualFreeOccurrence P :=
  rfl

end GeneratedOccurrencePersistence

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.FinalRequirement
#print axioms StrongPerimetralTurning.finalRequirementContractible
#print axioms StrongPerimetralTurning.CircularRequirement
#print axioms StrongPerimetralTurning.perimeterInternalRoleRealization
#print axioms StrongPerimetralTurning.oneStepResidualDeterminationCore
#print axioms StrongPerimetralTurning.oneStepCorePositive
#print axioms StrongPerimetralTurning.oneStepCoreResidualOccurrence
#print axioms StrongPerimetralTurning.oneStepCoreSegmentedBoundary
#print axioms StrongPerimetralTurning.FaithfulPerimeterLabelling
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.continuation
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.label
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.oldOccurrence
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.newOccurrence
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.preservesNonClosingLabels
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.requirementFaithful
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.old_new_occurrences_disjoint
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.toSegmentedResidualExtension
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.segmentedResidualExtension_embedOld_injective
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.newOccurrence_cannotReuseNonClosingRequirement
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.newOccurrence_label_is_final
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.continuation_occurrences_unique
#print axioms StrongPerimetralTurning.PositiveContinuation
#print axioms StrongPerimetralTurning.PositiveContinuation.toResidualPositive
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.reconstructedInternalCompletion
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.reconstructed_roleToOccurrence_agrees
#print axioms StrongPerimetralTurning.FaithfullyLabelledPerimeterExtension.reconstructed_occurrenceToRole_agrees
#print axioms StrongPerimetralTurning.oneStepAfterPerimeter_positiveContinuation
#print axioms StrongPerimetralTurning.positiveContinuation_exactlyOne
#print axioms StrongPerimetralTurning.rootContinuation_not_positive
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence
#print axioms StrongPerimetralTurning.finalBoundaryOccurrence
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.historyOccurrence
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.locatedStep
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.source
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.target
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.step
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.step_is_generatedStep
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.continuationExactlyOne
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.uniqueContinuationOccurrence
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.source_is_perimeterEndpoint
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.target_is_historyEndpoint
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.target_is_canonicalTarget
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.source_cursor_is_boundary
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.target_cursor_is_beyond_first
#print axioms StrongPerimetralTurning.FinalBoundaryOccurrence.compatibility_is_leaveBoundary
#print axioms StrongPerimetralTurning.CoreCircularResidualContext
#print axioms StrongPerimetralTurning.coreCircularBoundaryType
#print axioms StrongPerimetralTurning.coreCircularPositiveResidualBoundary
#print axioms StrongPerimetralTurning.oneStepFaithfulLabelling
#print axioms StrongPerimetralTurning.oneStepFaithfullyLabelledExtension
#print axioms StrongPerimetralTurning.oneStepSegmentedBoundary
#print axioms StrongPerimetralTurning.oneStepResidualPositive
#print axioms StrongPerimetralTurning.oneStepResidualPositive_agrees_with_segmentedBoundary
#print axioms StrongPerimetralTurning.oneStepReconstructedInternalCompletion
#print axioms StrongPerimetralTurning.oneStepReconstructedInternalRealization
#print axioms StrongPerimetralTurning.oneStepReconstructed_roleToOccurrence_agrees
#print axioms StrongPerimetralTurning.oneStepReconstructed_occurrenceToRole_agrees
#print axioms StrongPerimetralTurning.oneStepWeakResidualOccurrence
#print axioms StrongPerimetralTurning.oneStepPublicResidualOccurrence
#print axioms StrongPerimetralTurning.oneStepResidualOccurrence_agrees
#print axioms StrongPerimetralTurning.oneStepWeakResidualOccurrence_label_is_final
#print axioms StrongPerimetralTurning.oneStepWeakResidualOccurrence_unique
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.oneStepResidualFreeOccurrence
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.canonicalAlignment_fresh_eq_residualFreeOccurrence
/- AXIOM_AUDIT_END -/
