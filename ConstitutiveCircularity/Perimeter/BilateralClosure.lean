import ConstitutiveCircularity.Perimeter.Contraction
import ConstitutiveCircularity.Perimeter.ResidualBoundary

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

/- The interpretation keeps the actual free boundary step and the invoked
   circular junction in one positive witness without identifying them.  It
   also records the exact formation, provenance and transported obstruction
   carried by the actual occurrence. -/
structure FinalClosureInterpretation
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  boundary : FinalBoundaryOccurrence P history
  actualStepCompatibility :
    ReturnedCompatible P
      (implicitRead boundary.source)
      (explicitRead boundary.target)
  actualStepCompatibilityIsExact :
    actualStepCompatibility = boundary.step.compatibility
  junction : FinalJunctionCompatibility P
  junctionIsDistinguished : junction = P.finalJunction
  formationRecord : FormationRecord P boundary.target.2.1
  formationRecordIsStepExact :
    formationRecord = boundary.step.currentFormationRecord
  provenanceRecord :
    HistoricalProvenanceRecord P
      boundary.source boundary.target.2.1
  provenanceRecordIsStepExact :
    provenanceRecord = boundary.step.sourceProvenanceInscribedInTarget
  sourceObstruction : PositiveClosureObstruction P
  sourceObstructionIsExact :
    sourceObstruction =
      boundary.source.2.1.1.inheritedClosureObstruction
  targetObstruction : PositiveClosureObstruction P
  targetObstructionIsExact :
    targetObstruction =
      boundary.target.2.1.1.inheritedClosureObstruction
  targetObstructionIsInherited : targetObstruction = sourceObstruction
  targetObstructionIsInitial :
    targetObstruction = P.positiveClosureObstruction

def finalClosureInterpretation
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : FinalBoundaryOccurrence P history) :
    FinalClosureInterpretation P history :=
  { boundary := boundary
    actualStepCompatibility := boundary.step.compatibility
    actualStepCompatibilityIsExact := rfl
    junction := P.finalJunction
    junctionIsDistinguished := rfl
    formationRecord := boundary.step.currentFormationRecord
    formationRecordIsStepExact := rfl
    provenanceRecord := boundary.step.sourceProvenanceInscribedInTarget
    provenanceRecordIsStepExact := rfl
    sourceObstruction :=
      boundary.source.2.1.1.inheritedClosureObstruction
    sourceObstructionIsExact := rfl
    targetObstruction :=
      boundary.target.2.1.1.inheritedClosureObstruction
    targetObstructionIsExact := rfl
    targetObstructionIsInherited :=
      boundary.step.inheritedClosureObstructionExact
    targetObstructionIsInitial :=
      (congrArg
        (fun state : PositiveConstitution P =>
          state.2.1.1.inheritedClosureObstruction)
        boundary.target_is_historyEndpoint).trans
        (RootedGeneratedHistory.terminalClosureObstruction_is_initial history) }

namespace FinalClosureInterpretation

def actualFreeStep
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    GeneratedStep interpretation.boundary.source
      interpretation.boundary.target :=
  interpretation.boundary.step

def invokedFinalJunction
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    FinalJunctionCompatibility P :=
  interpretation.junction

theorem sourceObstructionIsInitial
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    interpretation.sourceObstruction = P.positiveClosureObstruction :=
  interpretation.targetObstructionIsInherited.symm.trans
    interpretation.targetObstructionIsInitial

theorem actualFreeStep_source_is_terminalImplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    implicitRead interpretation.boundary.source =
      .source P.perimeter.finalNode.implicit := by
  rw [interpretation.boundary.source_is_perimeterEndpoint]
  change implicitAt (perimeterEndpoint P).1 = _
  rw [perimeterEndpoint_cursor_boundary]
  rfl

theorem actualFreeStep_target_is_freeExplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    explicitRead interpretation.boundary.target =
      .formed (.beyond .first) := by
  change explicitAt interpretation.boundary.target.1 = _
  rw [interpretation.boundary.target_cursor_is_beyond_first]
  rfl

def invokedFinalJunction_source
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (_interpretation : FinalClosureInterpretation P history) : P.Implicit :=
  P.perimeter.finalNode.implicit

def invokedFinalJunction_target
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (_interpretation : FinalClosureInterpretation P history) : P.Explicit :=
  P.initialNode.explicit

theorem invokedFinalJunction_source_is_terminalImplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    interpretation.invokedFinalJunction_source =
      P.perimeter.finalNode.implicit :=
  rfl

theorem invokedFinalJunction_target_is_initialExplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    interpretation.invokedFinalJunction_target =
      P.initialNode.explicit :=
  rfl

end FinalClosureInterpretation

structure ConstitutiveClosureAttachment
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) where
  formationRecord :
    FormationRecord P interpretation.boundary.target.2.1
  formationRecordIsExact :
    formationRecord = interpretation.formationRecord
  provenanceRecord :
    HistoricalProvenanceRecord P
      interpretation.boundary.source
      interpretation.boundary.target.2.1
  provenanceRecordIsExact :
    provenanceRecord = interpretation.provenanceRecord
  obstruction : PositiveClosureObstruction P
  obstructionIsExact : obstruction = interpretation.targetObstruction

def ConstitutiveClosureAttachment.canonical
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    ConstitutiveClosureAttachment interpretation :=
  { formationRecord := interpretation.formationRecord
    formationRecordIsExact := rfl
    provenanceRecord := interpretation.provenanceRecord
    provenanceRecordIsExact := rfl
    obstruction := interpretation.targetObstruction
    obstructionIsExact := rfl }

namespace ConstitutiveClosureAttachment

theorem formationRecordIsStepExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attachment : ConstitutiveClosureAttachment interpretation) :
    attachment.formationRecord =
      interpretation.boundary.step.currentFormationRecord :=
  attachment.formationRecordIsExact.trans
    interpretation.formationRecordIsStepExact

theorem provenanceRecordIsStepExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attachment : ConstitutiveClosureAttachment interpretation) :
    attachment.provenanceRecord =
      interpretation.boundary.step.sourceProvenanceInscribedInTarget :=
  attachment.provenanceRecordIsExact.trans
    interpretation.provenanceRecordIsStepExact

theorem obstructionIsInitial
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attachment : ConstitutiveClosureAttachment interpretation) :
    attachment.obstruction = P.positiveClosureObstruction :=
  attachment.obstructionIsExact.trans
    interpretation.targetObstructionIsInitial

end ConstitutiveClosureAttachment

structure BilateralClosureAttemptAt
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) where
  attachment : ConstitutiveClosureAttachment interpretation
  explicitTotalization : ExplicitTotalization P
  implicitTotalization : ImplicitTotalization P

namespace BilateralClosureAttemptAt

def explicitContraction
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) :
    ContractedClosureDifference P :=
  { difference := P.initialNode.difference
    isInitialDifference := rfl
    provenance := attempt.attachment.obstruction.provenance
    poleContraction :=
      (explicitTotalizationContractsClosureDifference
        attempt.explicitTotalization).poleContraction }

def implicitContraction
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) :
    ContractedClosureDifference P :=
  { difference := P.initialNode.difference
    isInitialDifference := rfl
    provenance := attempt.attachment.obstruction.provenance
    poleContraction :=
      (implicitTotalizationContractsClosureDifference
        attempt.implicitTotalization).poleContraction }

structure Contractions
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) where
  explicitSide : ContractedClosureDifference P
  explicitSideIsDerived : explicitSide = attempt.explicitContraction
  implicitSide : ContractedClosureDifference P
  implicitSideIsDerived : implicitSide = attempt.implicitContraction

def contractions
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) :
    attempt.Contractions :=
  { explicitSide := attempt.explicitContraction
    explicitSideIsDerived := rfl
    implicitSide := attempt.implicitContraction
    implicitSideIsDerived := rfl }

def rejectExplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) : False :=
  attempt.attachment.obstruction.rejectsContraction
    attempt.explicitContraction.initialPoleContraction

def rejectImplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) : False :=
  attempt.attachment.obstruction.rejectsContraction
    attempt.implicitContraction.initialPoleContraction

end BilateralClosureAttemptAt
structure CoreResidualClosureInterpretation
    {P : CircularPresentation}
    (history : RootedGeneratedHistory P) where
  boundary : coreCircularBoundaryType P history
  residualOccurrence :
    History.Occurrence boundary.context.extension.continuation
  residualOccurrenceIsPositive :
    residualOccurrence = boundary.positive.occurrence
  residualLabelIsResidual :
    boundary.core.newLabel residualOccurrence =
      .inr (finalRequirementContractible P).center
  obstruction : PositiveClosureObstruction P

def coreInterpretResidual
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (boundary : coreCircularBoundaryType P history)
    (unique : SegmentedResidualRole.CoreUniqueResidualOccurrence
      boundary.core) :
    CoreResidualClosureInterpretation history :=
  { boundary := boundary
    residualOccurrence := unique.occurrence
    residualOccurrenceIsPositive :=
      (unique.unique boundary.positive.occurrence).symm
    residualLabelIsResidual := unique.labelIsResidual
    obstruction := P.positiveClosureObstruction }

structure CoreResidualClosureAttempt
    {P : CircularPresentation}
    (history : RootedGeneratedHistory P)
    (interpretation : CoreResidualClosureInterpretation history) where
  explicitTotalization : ExplicitTotalization P
  implicitTotalization : ImplicitTotalization P

def rejectCoreResidualClosureAttempt
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : CoreResidualClosureInterpretation history}
    (attempt : CoreResidualClosureAttempt history interpretation) : False :=
  interpretation.obstruction.rejectsContraction
    (explicitTotalizationContractsClosureDifference
      attempt.explicitTotalization).initialPoleContraction

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.FinalClosureInterpretation
#print axioms StrongPerimetralTurning.finalClosureInterpretation
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.actualFreeStep
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.invokedFinalJunction
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.sourceObstructionIsInitial
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.actualFreeStep_source_is_terminalImplicit
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.actualFreeStep_target_is_freeExplicit
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.invokedFinalJunction_source
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.invokedFinalJunction_target
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.invokedFinalJunction_source_is_terminalImplicit
#print axioms StrongPerimetralTurning.FinalClosureInterpretation.invokedFinalJunction_target_is_initialExplicit
#print axioms StrongPerimetralTurning.ConstitutiveClosureAttachment
#print axioms StrongPerimetralTurning.ConstitutiveClosureAttachment.canonical
#print axioms StrongPerimetralTurning.ConstitutiveClosureAttachment.formationRecordIsStepExact
#print axioms StrongPerimetralTurning.ConstitutiveClosureAttachment.provenanceRecordIsStepExact
#print axioms StrongPerimetralTurning.ConstitutiveClosureAttachment.obstructionIsInitial
#print axioms StrongPerimetralTurning.BilateralClosureAttemptAt
#print axioms StrongPerimetralTurning.BilateralClosureAttemptAt.explicitContraction
#print axioms StrongPerimetralTurning.BilateralClosureAttemptAt.implicitContraction
#print axioms StrongPerimetralTurning.BilateralClosureAttemptAt.Contractions
#print axioms StrongPerimetralTurning.BilateralClosureAttemptAt.contractions
#print axioms StrongPerimetralTurning.BilateralClosureAttemptAt.rejectExplicit
#print axioms StrongPerimetralTurning.BilateralClosureAttemptAt.rejectImplicit
#print axioms StrongPerimetralTurning.CoreResidualClosureInterpretation
#print axioms StrongPerimetralTurning.coreInterpretResidual
#print axioms StrongPerimetralTurning.CoreResidualClosureAttempt
#print axioms StrongPerimetralTurning.rejectCoreResidualClosureAttempt
/- AXIOM_AUDIT_END -/
