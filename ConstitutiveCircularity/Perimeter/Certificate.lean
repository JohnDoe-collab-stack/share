import ConstitutiveCircularity.Perimeter.Classification
import ConstitutiveCircularity.Perimeter.FinalClosure

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

inductive PerimetrallyAdmissible
    (P : CircularPresentation) : RootedGeneratedHistory P → Type _
  | properPartial
      {history : RootedGeneratedHistory P} :
      FreePartialRealization P history → PerimetrallyAdmissible P history
  | samePerimeter
      {history : RootedGeneratedHistory P} :
      CircularRefinement P history → PerimetrallyAdmissible P history

def admissible_is_prefix_of_perimeter
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P} :
    PerimetrallyAdmissible P history →
      ConstitutivePrefix history (perimeterDeployment P)
  | .properPartial partialPath => partial_is_prefix_of_perimeter partialPath
  | .samePerimeter refinement => by
      cases noIntermediateRefinement refinement
      exact prefixReflexive _

structure StrongPerimetralTurningCertificate
    (P : CircularPresentation) where
  initialClosureObstruction : PositiveClosureObstruction P
  initialClosureObstructionIsCanonical :
    initialClosureObstruction = P.positiveClosureObstruction
  engender :
    (source : PositiveConstitution P) →
      Σ target : PositiveConstitution P, GeneratedStep source target
  obstructionTransportedByEveryStep :
    {source target : PositiveConstitution P} →
      (step : GeneratedStep source target) →
        target.2.1.1.inheritedClosureObstruction =
          source.2.1.1.inheritedClosureObstruction
  deployment : RootedGeneratedHistory P
  generatedOnly : GeneratedOnlyByFreeConstruction deployment
  terminalClosureObstructionIsInitial :
    deployment.terminalClosureObstruction = P.positiveClosureObstruction
  exactPerimeter : ExactPerimeterRealization P deployment
  absorbsPartial :
    {history : RootedGeneratedHistory P} →
      FreePartialRealization P history → ConstitutivePrefix history deployment
  noIntermediate :
    {history : RootedGeneratedHistory P} →
      CircularRefinement P history → history = deployment
  rejectsExplicitTotalization : ExplicitTotalization P → False
  rejectsImplicitTotalization : ImplicitTotalization P → False
  rejectsFinalJunction :
    {history : RootedGeneratedHistory P} →
      FinalJunctionRealization P history → False
  rejectsFinalJunctionImplicit :
    {history : RootedGeneratedHistory P} →
      FinalJunctionRealization P history → False
  finalBoundaryFromPositive :
    {history : RootedGeneratedHistory P} →
    (labelled : FaithfullyLabelledPerimeterExtension P history) →
    (positive : PositiveContinuation labelled.extension) →
      FinalBoundaryOccurrence P history
  finalInterpretationFromPositive :
    {history : RootedGeneratedHistory P} →
    (labelled : FaithfullyLabelledPerimeterExtension P history) →
    (positive : PositiveContinuation labelled.extension) →
      FinalClosureInterpretation P history
  rejectsExplicitAttemptAt :
    {history : RootedGeneratedHistory P} →
    {interpretation : FinalClosureInterpretation P history} →
      BilateralClosureAttemptAt interpretation → False
  rejectsImplicitAttemptAt :
    {history : RootedGeneratedHistory P} →
    {interpretation : FinalClosureInterpretation P history} →
      BilateralClosureAttemptAt interpretation → False
  noStrictSamePerimeter :
    (Σ history : RootedGeneratedHistory P,
      StrictConstitutivePrefix deployment history ×
        CircularRefinement P history) → False
  continuesFreelyBeyondPerimeter :
    Σ target : PositiveConstitution P,
      GeneratedStep deployment.endpoint target

def strongPerimetralTurning
    (P : CircularPresentation) : StrongPerimetralTurningCertificate P :=
  { initialClosureObstruction := P.positiveClosureObstruction
    initialClosureObstructionIsCanonical := rfl
    engender := generate
    obstructionTransportedByEveryStep :=
      GeneratedStep.inheritedClosureObstructionExact
    deployment := perimeterDeployment P
    generatedOnly := perimeterDeployment_generatedOnly P
    terminalClosureObstructionIsInitial :=
      RootedGeneratedHistory.terminalClosureObstruction_is_initial _
    exactPerimeter := perimeterRealization P
    absorbsPartial := partial_is_prefix_of_perimeter
    noIntermediate := noIntermediateRefinement
    rejectsExplicitTotalization := explicitTotalizationRejected
    rejectsImplicitTotalization := implicitTotalizationRejected
    rejectsFinalJunction := rejectFinalJunctionRealization
    rejectsFinalJunctionImplicit := rejectFinalJunctionRealizationImplicit
    finalBoundaryFromPositive := finalBoundaryOccurrence
    finalInterpretationFromPositive := fun labelled positive =>
      finalClosureInterpretation
        (finalBoundaryOccurrence labelled positive)
    rejectsExplicitAttemptAt := BilateralClosureAttemptAt.rejectExplicit
    rejectsImplicitAttemptAt := BilateralClosureAttemptAt.rejectImplicit
    noStrictSamePerimeter := noStrictSamePerimeterExtension P
    continuesFreelyBeyondPerimeter :=
      generate (perimeterDeployment P).endpoint }

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.PerimetrallyAdmissible
#print axioms StrongPerimetralTurning.admissible_is_prefix_of_perimeter
#print axioms StrongPerimetralTurning.StrongPerimetralTurningCertificate
#print axioms StrongPerimetralTurning.strongPerimetralTurning
/- AXIOM_AUDIT_END -/
