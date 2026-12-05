import ConstitutiveCircularity.Perimeter.BilateralClosure
import ConstitutiveCircularity.Perimeter.CircularRefinement

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

namespace ExactPerimeterRealization

def identificationCloses
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : ExactPerimeterRealization P history)
    (identification : realization.leftBoundary = realization.rightBoundary) :
    P.TotalLoop :=
  P.closeFromIdentification
    (realization.readsLeftBoundary.symm.trans
      ((congrArg realization.boundaryReadout identification).trans
        realization.readsRightBoundary))

end ExactPerimeterRealization

structure FinalJunctionRealization
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  interpretation : FinalClosureInterpretation P history
  attempt : BilateralClosureAttemptAt interpretation

namespace FinalJunctionRealization

def toBilateralContractions
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) :
    realization.attempt.Contractions :=
  realization.attempt.contractions

def toExplicitContractedClosureDifference
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) :
    ContractedClosureDifference P :=
  realization.attempt.explicitContraction

def toImplicitContractedClosureDifference
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) :
    ContractedClosureDifference P :=
  realization.attempt.implicitContraction

def toContractedClosureDifference
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) :
    ContractedClosureDifference P :=
  realization.toExplicitContractedClosureDifference

def endpointEquality
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) :
    P.leftEndpoint = P.rightEndpoint :=
  realization.toContractedClosureDifference.endpointContraction

def toTotalLoop
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) : P.TotalLoop :=
  realization.toContractedClosureDifference.toTotalLoop

end FinalJunctionRealization

structure FinalLoopRealization
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  witness : FinalJunctionRealization P history

def FinalJunctionRealization.toFinalLoopRealization
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) :
    FinalLoopRealization P history :=
  ⟨realization⟩

namespace FinalLoopRealization

def toTotalLoop
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
  (realization : FinalLoopRealization P history) : P.TotalLoop :=
  realization.witness.toTotalLoop

def toContractedClosureDifference
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalLoopRealization P history) :
    ContractedClosureDifference P :=
  realization.witness.toContractedClosureDifference

def endpointEquality
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalLoopRealization P history) :
    P.leftEndpoint = P.rightEndpoint :=
  realization.toContractedClosureDifference.endpointContraction

end FinalLoopRealization

structure FinalIdentification
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  witness : FinalLoopRealization P history

namespace FinalLoopRealization

def toFinalIdentification
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalLoopRealization P history) :
    FinalIdentification P history :=
  ⟨realization⟩

end FinalLoopRealization

namespace FinalIdentification

def toTotalLoop
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (identification : FinalIdentification P history) : P.TotalLoop :=
  identification.witness.toTotalLoop

def toContractedClosureDifference
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (identification : FinalIdentification P history) :
    ContractedClosureDifference P :=
  identification.witness.toContractedClosureDifference

def endpointEquality
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (identification : FinalIdentification P history) :
    P.leftEndpoint = P.rightEndpoint :=
  identification.witness.endpointEquality

end FinalIdentification

def refinementOutcome
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    PLift (history = perimeterDeployment P) ⊕
      FinalJunctionRealization P history := by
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
      let boundary :=
        finalBoundaryOccurrence refinement.toLabelled positiveContinuation
      let interpretation := finalClosureInterpretation boundary
      exact .inr
        { interpretation := interpretation
          attempt := refinement.realizesFinal positiveContinuation }

def rejectFinalJunctionRealization
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) : False :=
  realization.attempt.rejectExplicit

def rejectFinalJunctionRealizationImplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalJunctionRealization P history) : False :=
  realization.attempt.rejectImplicit

def rejectFinalLoopRealization
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (realization : FinalLoopRealization P history) : False :=
  rejectFinalJunctionRealization realization.witness

def rejectFinalIdentification
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (identification : FinalIdentification P history) : False :=
  rejectFinalLoopRealization identification.witness
def strictRefinementProducesFinalJunctionRealization
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (strict : StrictConstitutivePrefix (perimeterDeployment P) history)
    (refinement : CircularRefinement P history) :
    FinalJunctionRealization P history := by
  cases refinementOutcome refinement with
  | inl equality => exact False.elim (strictPrefix_ne strict equality.down)
  | inr realization => exact realization

def strictRefinementProducesFinalLoopRealization
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (strict : StrictConstitutivePrefix (perimeterDeployment P) history)
    (refinement : CircularRefinement P history) :
    FinalLoopRealization P history :=
  FinalJunctionRealization.toFinalLoopRealization
    (strictRefinementProducesFinalJunctionRealization strict refinement)

def strictRefinementProducesFinalIdentification
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (strict : StrictConstitutivePrefix (perimeterDeployment P) history)
    (refinement : CircularRefinement P history) :
    FinalIdentification P history :=
  (strictRefinementProducesFinalLoopRealization strict refinement).toFinalIdentification

def strictRefinementProducesTotalLoop
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (strict : StrictConstitutivePrefix (perimeterDeployment P) history)
    (refinement : CircularRefinement P history) : P.TotalLoop :=
  (strictRefinementProducesFinalLoopRealization strict refinement).toTotalLoop

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.ExactPerimeterRealization.identificationCloses
#print axioms StrongPerimetralTurning.FinalJunctionRealization
#print axioms StrongPerimetralTurning.FinalJunctionRealization.toBilateralContractions
#print axioms StrongPerimetralTurning.FinalJunctionRealization.toExplicitContractedClosureDifference
#print axioms StrongPerimetralTurning.FinalJunctionRealization.toImplicitContractedClosureDifference
#print axioms StrongPerimetralTurning.FinalJunctionRealization.toContractedClosureDifference
#print axioms StrongPerimetralTurning.FinalJunctionRealization.endpointEquality
#print axioms StrongPerimetralTurning.FinalJunctionRealization.toTotalLoop
#print axioms StrongPerimetralTurning.FinalLoopRealization
#print axioms StrongPerimetralTurning.FinalJunctionRealization.toFinalLoopRealization
#print axioms StrongPerimetralTurning.FinalLoopRealization.toTotalLoop
#print axioms StrongPerimetralTurning.FinalLoopRealization.toContractedClosureDifference
#print axioms StrongPerimetralTurning.FinalLoopRealization.endpointEquality
#print axioms StrongPerimetralTurning.FinalIdentification
#print axioms StrongPerimetralTurning.FinalLoopRealization.toFinalIdentification
#print axioms StrongPerimetralTurning.FinalIdentification.toTotalLoop
#print axioms StrongPerimetralTurning.FinalIdentification.toContractedClosureDifference
#print axioms StrongPerimetralTurning.FinalIdentification.endpointEquality
#print axioms StrongPerimetralTurning.refinementOutcome
#print axioms StrongPerimetralTurning.rejectFinalJunctionRealization
#print axioms StrongPerimetralTurning.rejectFinalJunctionRealizationImplicit
#print axioms StrongPerimetralTurning.rejectFinalLoopRealization
#print axioms StrongPerimetralTurning.rejectFinalIdentification
#print axioms StrongPerimetralTurning.strictRefinementProducesFinalJunctionRealization
#print axioms StrongPerimetralTurning.strictRefinementProducesFinalLoopRealization
#print axioms StrongPerimetralTurning.strictRefinementProducesFinalIdentification
#print axioms StrongPerimetralTurning.strictRefinementProducesTotalLoop
/- AXIOM_AUDIT_END -/
