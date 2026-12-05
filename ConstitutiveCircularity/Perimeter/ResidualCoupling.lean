import ConstitutiveCircularity.Segmented.ResidualCoupling
import ConstitutiveCircularity.Perimeter.ResidualBoundary
import ConstitutiveCircularity.Perimeter.BilateralClosure
import ConstitutiveCircularity.Perimeter.CircularRefinement

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

/- A positive circular boundary context keeps the faithful segmented
   extension and the positive free continuation in the same dependent
   object.  No totalization is present at this level. -/
structure CircularResidualBoundaryContext
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  labelled : FaithfullyLabelledPerimeterExtension P history
  positive : PositiveContinuation labelled.extension

def circularBoundaryNewOccurrence
    (P : CircularPresentation)
    {history : RootedGeneratedHistory P}
    (context : CircularResidualBoundaryContext P history) : Type _ :=
  History.Occurrence context.labelled.continuation

def circularBoundaryCombinedOccurrence
    (P : CircularPresentation)
    {history : RootedGeneratedHistory P}
    (_context : CircularResidualBoundaryContext P history) : Type _ :=
  History.Occurrence history.history

def circularPositiveResidualBoundary
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history)
    (positive : PositiveContinuation refinement.extension) :
    AbstractSegmentedTurning.PositiveResidualBoundary
      (perimetralBoundaryGenerator P)
      (CircularResidualBoundaryContext P)
      (circularBoundaryNewOccurrence P)
      (circularBoundaryCombinedOccurrence P)
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence (perimeterHistory P))
      (perimeterInternalRoleRealization P)
      (finalRequirementContractible P)
      history :=
  { context :=
      { labelled := refinement.toLabelled
        positive := positive }
    strict :=
      { continuation := positive.path
        historyExact := by
          change History.append (perimeterHistory P)
            positive.path.toHistory = history.history
          rw [← positive.historyExact]
          exact refinement.recompose }
    extension := refinement.toLabelled.toSegmentedResidualExtension
    positive :=
      { occurrence :=
          transportOccurrence positive.historyExact.symm
            positive.path.lastOccurrence } }

def analyzeCircularRefinementThroughResidual
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    PLift (history = perimeterDeployment P) ⊕
      AbstractSegmentedTurning.PositiveResidualBoundary
        (perimetralBoundaryGenerator P)
        (CircularResidualBoundaryContext P)
        (circularBoundaryNewOccurrence P)
        (circularBoundaryCombinedOccurrence P)
        (NonClosingPosition P.perimeter)
        (FinalRequirement P)
        (History.Occurrence (perimeterHistory P))
        (perimeterInternalRoleRealization P)
        (finalRequirementContractible P)
        history := by
  cases History.appendRootOrPositive
      (perimeterHistory P) refinement.continuation with
  | inl rootData =>
      rcases rootData with ⟨endpointEquality, continuationEquality⟩
      apply Sum.inl
      exact ⟨rootedGeneratedHistory_ext endpointEquality.down
        ((heq_of_eq refinement.recompose.symm).trans
          continuationEquality.down)⟩
  | inr positiveData =>
      rcases positiveData with ⟨positive, continuationEquality⟩
      let positiveContinuation : PositiveContinuation refinement.extension :=
        { path := positive
          historyExact := continuationEquality.down }
      exact .inr
        (circularPositiveResidualBoundary refinement positiveContinuation)

/- The circular interpretation retains the boundary built from the unique
   residual occurrence and relates it to the canonical final-boundary view
   on which bilateral closure is attempted.  Thus the residual occurrence
   is not discarded when closure semantics is introduced. -/
structure ResidualFinalClosureInterpretation
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  context : CircularResidualBoundaryContext P history
  segmentedExtension : SegmentedResidualRole.FaithfulExtension
    (NonClosingPosition P.perimeter)
    (FinalRequirement P)
    (History.Occurrence (perimeterHistory P))
    (History.Occurrence context.labelled.continuation)
    (History.Occurrence history.history)
    (perimeterInternalRoleRealization P)
    (finalRequirementContractible P)
  residualOccurrence : History.Occurrence context.labelled.continuation
  residualLabelIsFinal :
    segmentedExtension.label
        (segmentedExtension.embedNew residualOccurrence) =
      .inr (finalRequirementContractible P).center
  residualOccurrenceIsCanonical :
    residualOccurrence =
      transportOccurrence context.positive.historyExact.symm
        context.positive.path.lastOccurrence
  closure : FinalClosureInterpretation P history
  closureIsCanonical :
    closure =
      finalClosureInterpretation
        (finalBoundaryOccurrence context.labelled context.positive)
  residualOccurrenceIsClosureBoundary :
    context.labelled.newOccurrence residualOccurrence =
      closure.boundary.historyOccurrence

def interpretCircularResidual
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : AbstractSegmentedTurning.PositiveResidualBoundary
      (perimetralBoundaryGenerator P)
      (CircularResidualBoundaryContext P)
      (circularBoundaryNewOccurrence P)
      (circularBoundaryCombinedOccurrence P)
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence (perimeterHistory P))
      (perimeterInternalRoleRealization P)
      (finalRequirementContractible P)
      history)
    (unique : SegmentedResidualRole.UniqueResidualOccurrence
      boundary.extension) :
    ResidualFinalClosureInterpretation P history :=
  let canonicalOccurrence :=
    transportOccurrence boundary.context.positive.historyExact.symm
      boundary.context.positive.path.lastOccurrence
  let canonicalBoundary :=
    finalBoundaryOccurrence boundary.context.labelled
      boundary.context.positive
  { context := boundary.context
    segmentedExtension := boundary.extension
    residualOccurrence := unique.occurrence
    residualLabelIsFinal := unique.labelIsResidual
    residualOccurrenceIsCanonical :=
      (unique.unique canonicalOccurrence).symm
    closure := finalClosureInterpretation canonicalBoundary
    closureIsCanonical := rfl
    residualOccurrenceIsClosureBoundary := by
      change boundary.context.labelled.newOccurrence unique.occurrence =
        boundary.context.labelled.newOccurrence canonicalOccurrence
      exact congrArg boundary.context.labelled.newOccurrence
        (unique.unique canonicalOccurrence).symm }

structure ResidualBilateralClosureAttempt
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : ResidualFinalClosureInterpretation P history) where
  attempt : BilateralClosureAttemptAt interpretation.closure

theorem rejectResidualBilateralClosureAttempt
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : ResidualFinalClosureInterpretation P history)
    (attempt : ResidualBilateralClosureAttempt interpretation) : False :=
  attempt.attempt.rejectExplicit

def circularResidualBranch
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history)
    (positive : PositiveContinuation refinement.extension) :
    Σ boundary : AbstractSegmentedTurning.PositiveResidualBoundary
      (perimetralBoundaryGenerator P)
      (CircularResidualBoundaryContext P)
      (circularBoundaryNewOccurrence P)
      (circularBoundaryCombinedOccurrence P)
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence (perimeterHistory P))
      (perimeterInternalRoleRealization P)
      (finalRequirementContractible P)
      history,
      ResidualBilateralClosureAttempt
        (interpretCircularResidual boundary
          boundary.uniqueResidualOccurrence) := by
  let boundary := circularPositiveResidualBoundary refinement positive
  refine ⟨boundary, ?_⟩
  refine ⟨?_⟩
  change BilateralClosureAttemptAt
    (finalClosureInterpretation
      (finalBoundaryOccurrence refinement.toLabelled positive))
  exact refinement.realizesFinal positive

def analyzeCircularRegimeWithResidualAttempt
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    PLift (history = perimeterDeployment P) ⊕
      (Σ boundary : AbstractSegmentedTurning.PositiveResidualBoundary
        (perimetralBoundaryGenerator P)
        (CircularResidualBoundaryContext P)
        (circularBoundaryNewOccurrence P)
        (circularBoundaryCombinedOccurrence P)
        (NonClosingPosition P.perimeter)
        (FinalRequirement P)
        (History.Occurrence (perimeterHistory P))
        (perimeterInternalRoleRealization P)
        (finalRequirementContractible P)
        history,
        ResidualBilateralClosureAttempt
          (interpretCircularResidual boundary
            boundary.uniqueResidualOccurrence)) := by
  cases History.appendRootOrPositive
      (perimeterHistory P) refinement.continuation with
  | inl rootData =>
      rcases rootData with ⟨endpointEquality, continuationEquality⟩
      apply Sum.inl
      exact ⟨rootedGeneratedHistory_ext endpointEquality.down
        ((heq_of_eq refinement.recompose.symm).trans
          continuationEquality.down)⟩
  | inr positiveData =>
      rcases positiveData with ⟨positive, continuationEquality⟩
      let positiveContinuation : PositiveContinuation refinement.extension :=
        { path := positive
          historyExact := continuationEquality.down }
      exact .inr
        (circularResidualBranch refinement positiveContinuation)

/-! ## Direct core coupled circular regime

This is the production coupled path.  Its regime, interpretation, attempt,
and residual boundary are all core-level data; the historical rich regime is
not used to determine the residual occurrence. -/
def perimetralCoreCoupledRegime
    (P : CircularPresentation) :
    AbstractSegmentedTurning.CoreCoupledObstructedRegime
      (perimetralBoundaryGenerator P)
      (fun history => CoreCircularResidualContext P history)
      (fun {_history} context =>
        History.Occurrence context.extension.continuation)
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (finalRequirementContractible P) :=
  { Regime := CoreCircularRefinement P
    Interpretation := fun history => CoreResidualClosureInterpretation history
    Attempt := fun {history} interpretation =>
      CoreResidualClosureAttempt history interpretation
    canonicalRegime := identityCoreCircularRefinement P
    interpretResidual := fun boundary unique =>
      coreInterpretResidual boundary unique
    analyzeRegime := by
      intro candidate refinement
      cases History.appendRootOrPositive
          (perimeterHistory P) refinement.extension.continuation with
      | inl rootData =>
          rcases rootData with ⟨endpointEquality, continuationEquality⟩
          exact .inl ⟨rootedGeneratedHistory_ext endpointEquality.down
            ((heq_of_eq refinement.extension.recompose.symm).trans
              continuationEquality.down)⟩
      | inr positiveData =>
          rcases positiveData with ⟨positive, continuationEquality⟩
          let positiveContinuation : PositiveContinuation refinement.extension :=
            { path := positive
              historyExact := continuationEquality.down }
          rcases refinement.positiveBranch positiveContinuation with
            ⟨core, attempt⟩
          let boundary :=
            coreCircularPositiveResidualBoundary
              refinement.extension positiveContinuation core
          exact .inr ⟨boundary, attempt⟩
    rejectTotalization := by
      intro candidate interpretation attempt
      exact rejectCoreResidualClosureAttempt attempt }

theorem perimetralCoreCoupledInterpretation_occurrence
    (P : CircularPresentation)
    {history : RootedGeneratedHistory P}
    (boundary : coreCircularBoundaryType P history)
    (unique : SegmentedResidualRole.CoreUniqueResidualOccurrence
      boundary.core) :
    ((perimetralCoreCoupledRegime P).interpretResidual boundary unique).residualOccurrence =
      unique.occurrence := by
  rfl

def perimetralCoreObstructedRegime
    (P : CircularPresentation) :
    AbstractSegmentedTurning.ObstructedRegime
      (perimetralBoundaryGenerator P) :=
  (perimetralCoreCoupledRegime P).toObstructedRegime

def perimetralCoupledRegime
    (P : CircularPresentation) :
    AbstractSegmentedTurning.CoupledObstructedRegime
      (perimetralBoundaryGenerator P)
      (CircularResidualBoundaryContext P)
      (circularBoundaryNewOccurrence P)
      (circularBoundaryCombinedOccurrence P)
      (NonClosingPosition P.perimeter)
      (FinalRequirement P)
      (History.Occurrence (perimeterHistory P))
      (perimeterInternalRoleRealization P)
      (finalRequirementContractible P) :=
  { Regime := CircularRefinement P
    Interpretation := ResidualFinalClosureInterpretation P
    Attempt := ResidualBilateralClosureAttempt
    canonicalRegime := identityCircularRefinement P
    interpretResidual := interpretCircularResidual
    analyzeRegime := analyzeCircularRegimeWithResidualAttempt
    rejectTotalization := rejectResidualBilateralClosureAttempt }

/- A circular refinement has exactly the generic obstructed-regime shape:
   it is either the canonical perimeter or supplies a bilateral totalization
   attempt, and every such attempt is rejected. -/
def perimetralObstructedRegime
    (P : CircularPresentation) :
    AbstractSegmentedTurning.ObstructedRegime
      (perimetralBoundaryGenerator P) :=
  (perimetralCoupledRegime P).toObstructedRegime

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.CircularResidualBoundaryContext
#print axioms StrongPerimetralTurning.circularBoundaryNewOccurrence
#print axioms StrongPerimetralTurning.circularBoundaryCombinedOccurrence
#print axioms StrongPerimetralTurning.circularPositiveResidualBoundary
#print axioms StrongPerimetralTurning.analyzeCircularRefinementThroughResidual
#print axioms StrongPerimetralTurning.ResidualFinalClosureInterpretation
#print axioms StrongPerimetralTurning.interpretCircularResidual
#print axioms StrongPerimetralTurning.ResidualBilateralClosureAttempt
#print axioms StrongPerimetralTurning.rejectResidualBilateralClosureAttempt
#print axioms StrongPerimetralTurning.circularResidualBranch
#print axioms StrongPerimetralTurning.analyzeCircularRegimeWithResidualAttempt
#print axioms StrongPerimetralTurning.perimetralCoreCoupledRegime
#print axioms StrongPerimetralTurning.perimetralCoreCoupledInterpretation_occurrence
#print axioms StrongPerimetralTurning.perimetralCoreObstructedRegime
#print axioms StrongPerimetralTurning.perimetralCoupledRegime
#print axioms StrongPerimetralTurning.perimetralObstructedRegime
/- AXIOM_AUDIT_END -/
