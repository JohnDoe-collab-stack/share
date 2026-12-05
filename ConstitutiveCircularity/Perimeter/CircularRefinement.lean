import ConstitutiveCircularity.Perimeter.BilateralClosure

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

structure CircularRefinement
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  extension : PerimeterExtension P history
  labelling : FaithfulPerimeterLabelling P history extension
  realizesNonClosing :
    (occurrence : History.Occurrence history.history) →
    (position : NonClosingPosition P.perimeter) →
    labelling.label occurrence = .inl position →
      RequirementOccurrenceAgreement P history position occurrence
  realizesFinal :
    (positive : PositiveContinuation extension) →
      BilateralClosureAttemptAt
        (finalClosureInterpretation
          (finalBoundaryOccurrence
            { extension := extension, labelling := labelling }
            positive))

namespace CircularRefinement

def toLabelled
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    FaithfullyLabelledPerimeterExtension P history :=
  { extension := refinement.extension
    labelling := refinement.labelling }

def continuation
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    GeneratedHistory (perimeterEndpoint P) history.endpoint :=
  refinement.extension.continuation

def recompose
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    History.append (perimeterHistory P) refinement.continuation =
      history.history :=
  refinement.extension.recompose

def label
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    History.Occurrence history.history → CircularRequirement P :=
  refinement.labelling.label

def preservesNonClosingLabels
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history)
    (position : NonClosingPosition P.perimeter) :
    refinement.label (refinement.extension.oldOccurrence position) =
      .inl position :=
  refinement.labelling.preservesNonClosingLabels position

def requirementFaithful
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history)
    (first second : History.Occurrence history.history) :
    refinement.label first = refinement.label second → first = second :=
  refinement.labelling.requirementFaithful first second

def oldOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history)
    (position : NonClosingPosition P.perimeter) :
    History.Occurrence history.history :=
  refinement.extension.oldOccurrence position

def newOccurrence
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history)
    (occurrence : History.Occurrence refinement.continuation) :
    History.Occurrence history.history :=
  refinement.extension.newOccurrence occurrence

theorem old_new_occurrences_disjoint
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history)
    (position : NonClosingPosition P.perimeter)
    (occurrence : History.Occurrence refinement.continuation) :
    refinement.oldOccurrence position ≠
      refinement.newOccurrence occurrence := by
  exact refinement.extension.old_new_occurrences_disjoint position occurrence

theorem newOccurrence_cannotReuseNonClosingRequirement
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history)
    (newOccurrence : History.Occurrence refinement.continuation)
    (position : NonClosingPosition P.perimeter)
    (labelEquality :
      refinement.label (refinement.newOccurrence newOccurrence) =
        .inl position) : False := by
  exact refinement.toLabelled.newOccurrence_cannotReuseNonClosingRequirement
    newOccurrence position labelEquality

end CircularRefinement

def identityCircularRefinement (P : CircularPresentation) :
    CircularRefinement P (perimeterDeployment P) :=
  { extension := identityPerimeterExtension P
    labelling :=
      { label := fun occurrence =>
          .inl (occurrenceToRequirement P occurrence)
        preservesNonClosingLabels := by
          intro position
          exact congrArg Sum.inl
            (requirementToOccurrence_toRequirement P position)
        requirementFaithful := by
          intro first second labelEquality
          have positionEquality :
              occurrenceToRequirement P first =
                occurrenceToRequirement P second :=
            Sum.inl.inj labelEquality
          exact (occurrenceToRequirement_toOccurrence P first).symm.trans
            ((congrArg (requirementToOccurrence P) positionEquality).trans
              (occurrenceToRequirement_toOccurrence P second)) }
    realizesNonClosing := by
      intro occurrence position labelEquality
      have positionEquality :
          occurrenceToRequirement P occurrence = position :=
        Sum.inl.inj labelEquality
      cases positionEquality
      have roundTrip := occurrenceToRequirement_toOccurrence P occurrence
      exact RequirementOccurrenceAgreement.transportOccurrence roundTrip
        (canonicalRequirementAgreement P _)
    realizesFinal := fun positive =>
      False.elim (rootContinuation_not_positive P positive) }
def CoreCircularPositiveBranch
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (extension : PerimeterExtension P history)
    (positive : PositiveContinuation extension) : Type _ :=
    Σ core : SegmentedResidualRole.ResidualDeterminationCore
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence extension.continuation)
      (finalRequirementContractible P),
    CoreResidualClosureAttempt
        _
        (coreInterpretResidual
        (coreCircularPositiveResidualBoundary extension positive core)
        (AbstractSegmentedTurning.CorePositiveResidualBoundary.uniqueResidualOccurrence
          (coreCircularPositiveResidualBoundary extension positive core)))

structure CoreCircularRefinement
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  extension : PerimeterExtension P history
  positiveBranch :
    (positive : PositiveContinuation extension) →
      CoreCircularPositiveBranch extension positive

def identityCoreCircularRefinement (P : CircularPresentation) :
    CoreCircularRefinement P (perimeterDeployment P) :=
  { extension := identityPerimeterExtension P
    positiveBranch := fun positive =>
      False.elim (rootContinuation_not_positive P positive) }

def CircularRefinement.toCoreCircularRefinement
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    CoreCircularRefinement P history :=
  { extension := refinement.extension
    positiveBranch := fun positive =>
      let richAttempt := refinement.realizesFinal positive
      let core :=
        refinement.toLabelled.toSegmentedResidualExtension
          |>.toResidualUniquenessKernel
          |>.toDeterminationCore
      ⟨core,
        { explicitTotalization := richAttempt.explicitTotalization
          implicitTotalization := richAttempt.implicitTotalization }⟩ }

theorem coreCircularRefinement_history_eq_perimeter
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CoreCircularRefinement P history) :
    history = perimeterDeployment P := by
  cases History.appendRootOrPositive
      (perimeterHistory P) refinement.extension.continuation with
  | inl rootData =>
      rcases rootData with ⟨endpointEquality, continuationEquality⟩
      exact rootedGeneratedHistory_ext endpointEquality.down
        ((heq_of_eq refinement.extension.recompose.symm).trans
          continuationEquality.down)
  | inr positiveData =>
      rcases positiveData with ⟨positive, continuationEquality⟩
      let positiveContinuation : PositiveContinuation refinement.extension :=
        { path := positive
          historyExact := continuationEquality.down }
      rcases refinement.positiveBranch positiveContinuation with
        ⟨core, attempt⟩
      exact False.elim (rejectCoreResidualClosureAttempt attempt)

theorem circularRefinement_nonempty_iff_coreCircularRefinement_nonempty
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P} :
    Nonempty (CircularRefinement P history) ↔
      Nonempty (CoreCircularRefinement P history) := by
  constructor
  · rintro ⟨refinement⟩
    exact ⟨refinement.toCoreCircularRefinement⟩
  · rintro ⟨refinement⟩
    have historyEquality :=
      coreCircularRefinement_history_eq_perimeter refinement
    cases historyEquality
    exact ⟨identityCircularRefinement P⟩

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.CircularRefinement
#print axioms StrongPerimetralTurning.CircularRefinement.toLabelled
#print axioms StrongPerimetralTurning.CircularRefinement.continuation
#print axioms StrongPerimetralTurning.CircularRefinement.recompose
#print axioms StrongPerimetralTurning.CircularRefinement.label
#print axioms StrongPerimetralTurning.CircularRefinement.preservesNonClosingLabels
#print axioms StrongPerimetralTurning.CircularRefinement.requirementFaithful
#print axioms StrongPerimetralTurning.CircularRefinement.oldOccurrence
#print axioms StrongPerimetralTurning.CircularRefinement.newOccurrence
#print axioms StrongPerimetralTurning.CircularRefinement.old_new_occurrences_disjoint
#print axioms StrongPerimetralTurning.CircularRefinement.newOccurrence_cannotReuseNonClosingRequirement
#print axioms StrongPerimetralTurning.identityCircularRefinement
#print axioms StrongPerimetralTurning.CoreCircularPositiveBranch
#print axioms StrongPerimetralTurning.CoreCircularRefinement
#print axioms StrongPerimetralTurning.identityCoreCircularRefinement
#print axioms StrongPerimetralTurning.CircularRefinement.toCoreCircularRefinement
#print axioms StrongPerimetralTurning.coreCircularRefinement_history_eq_perimeter
#print axioms StrongPerimetralTurning.circularRefinement_nonempty_iff_coreCircularRefinement_nonempty
/- AXIOM_AUDIT_END -/
