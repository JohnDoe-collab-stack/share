import ConstitutiveCircularity.Perimeter.Presentation

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

/- The initial failure of contraction is retained as positive, proof-relevant
   data.  It will be stored in the root boundary code and inherited by every
   code produced from it. -/
structure PositiveClosureObstruction (P : CircularPresentation) where
  provenance : P.Provenance P.initialNode.difference
  rejectsContraction :
    P.leftPole P.initialNode.difference =
      P.rightPole P.initialNode.difference → False

def CircularPresentation.positiveClosureObstruction
    (P : CircularPresentation) : PositiveClosureObstruction P :=
  { provenance := P.initialNode.provenance
    rejectsContraction := P.rejectInitialContraction P.initialNode.provenance }
structure ExplicitTotalization (P : CircularPresentation) where
  common : P.Explicit
  commonIsCurrent : common = P.initialNode.explicit
  reconstruct : P.Explicit → P.Endpoint
  reconstructsLeft : reconstruct common = P.leftEndpoint
  reconstructsRight : reconstruct common = P.rightEndpoint

structure ImplicitTotalization (P : CircularPresentation) where
  absorb : P.Endpoint → P.Implicit
  reconstruct : P.Implicit → P.Endpoint
  absorbsLeftAsCurrent : absorb P.leftEndpoint = P.initialNode.implicit
  absorbsRightAsCurrent : absorb P.rightEndpoint = P.initialNode.implicit
  leftRoundTrip : reconstruct (absorb P.leftEndpoint) = P.leftEndpoint
  rightRoundTrip : reconstruct (absorb P.rightEndpoint) = P.rightEndpoint

/- These two kernels isolate the exact operational data used by the rejection
   proofs.  The public totalizations remain stronger semantic structures: the
   explicit one additionally identifies its common value with the current
   explicit value, while the implicit one identifies both absorbed endpoints
   with the current implicit value. -/
structure ExplicitContractionKernel (P : CircularPresentation) where
  common : P.Explicit
  reconstruct : P.Explicit → P.Endpoint
  reconstructsLeft : reconstruct common = P.leftEndpoint
  reconstructsRight : reconstruct common = P.rightEndpoint

structure ImplicitContractionKernel (P : CircularPresentation) where
  absorb : P.Endpoint → P.Implicit
  reconstruct : P.Implicit → P.Endpoint
  absorbsCoincide : absorb P.leftEndpoint = absorb P.rightEndpoint
  leftRoundTrip : reconstruct (absorb P.leftEndpoint) = P.leftEndpoint
  rightRoundTrip : reconstruct (absorb P.rightEndpoint) = P.rightEndpoint

namespace ExplicitTotalization

def toContractionKernel
    {P : CircularPresentation}
    (totalization : ExplicitTotalization P) :
    ExplicitContractionKernel P :=
  { common := totalization.common
    reconstruct := totalization.reconstruct
    reconstructsLeft := totalization.reconstructsLeft
    reconstructsRight := totalization.reconstructsRight }

end ExplicitTotalization

namespace ImplicitTotalization

def toContractionKernel
    {P : CircularPresentation}
    (totalization : ImplicitTotalization P) :
    ImplicitContractionKernel P :=
  { absorb := totalization.absorb
    reconstruct := totalization.reconstruct
    absorbsCoincide :=
      totalization.absorbsLeftAsCurrent.trans
        totalization.absorbsRightAsCurrent.symm
    leftRoundTrip := totalization.leftRoundTrip
    rightRoundTrip := totalization.rightRoundTrip }

end ImplicitTotalization

structure ContractedClosureDifference (P : CircularPresentation) where
  difference : P.Difference
  isInitialDifference : difference = P.initialNode.difference
  provenance : P.Provenance difference
  poleContraction : P.leftPole difference = P.rightPole difference

namespace ContractedClosureDifference

def initialProvenance
    {P : CircularPresentation}
    (contracted : ContractedClosureDifference P) :
    P.Provenance P.initialNode.difference :=
  cast (congrArg P.Provenance contracted.isInitialDifference)
    contracted.provenance

def initialPoleContraction
    {P : CircularPresentation}
    (contracted : ContractedClosureDifference P) :
    P.leftPole P.initialNode.difference =
      P.rightPole P.initialNode.difference :=
  (congrArg P.leftPole contracted.isInitialDifference).symm.trans
    (contracted.poleContraction.trans
      (congrArg P.rightPole contracted.isInitialDifference))

def endpointContraction
    {P : CircularPresentation}
    (contracted : ContractedClosureDifference P) :
    P.leftEndpoint = P.rightEndpoint :=
  P.initialLeftPole.symm.trans
    (contracted.initialPoleContraction.trans P.initialRightPole)

def toTotalLoop
    {P : CircularPresentation}
    (contracted : ContractedClosureDifference P) : P.TotalLoop :=
  P.closeFromIdentification contracted.endpointContraction

def reject
    {P : CircularPresentation}
    (contracted : ContractedClosureDifference P) : False :=
  P.rejectInitialContraction
    contracted.initialProvenance
    contracted.initialPoleContraction

end ContractedClosureDifference

def explicitKernelContractsClosureDifference
    {P : CircularPresentation}
    (kernel : ExplicitContractionKernel P) :
    ContractedClosureDifference P :=
  { difference := P.initialNode.difference
    isInitialDifference := rfl
    provenance := P.initialNode.provenance
    poleContraction :=
      P.initialLeftPole.trans
        ((kernel.reconstructsLeft.symm.trans
          kernel.reconstructsRight).trans
          P.initialRightPole.symm) }

def implicitKernelContractsClosureDifference
    {P : CircularPresentation}
    (kernel : ImplicitContractionKernel P) :
    ContractedClosureDifference P :=
  { difference := P.initialNode.difference
    isInitialDifference := rfl
    provenance := P.initialNode.provenance
    poleContraction :=
      P.initialLeftPole.trans
        ((kernel.leftRoundTrip.symm.trans
          ((congrArg kernel.reconstruct kernel.absorbsCoincide).trans
            kernel.rightRoundTrip)).trans
          P.initialRightPole.symm) }

def explicitContractionKernelRejected
    {P : CircularPresentation} : ExplicitContractionKernel P → False :=
  fun kernel => (explicitKernelContractsClosureDifference kernel).reject

def implicitContractionKernelRejected
    {P : CircularPresentation} : ImplicitContractionKernel P → False :=
  fun kernel => (implicitKernelContractsClosureDifference kernel).reject

def explicitTotalizationContractsClosureDifference
    {P : CircularPresentation}
    (totalization : ExplicitTotalization P) :
    ContractedClosureDifference P :=
  explicitKernelContractsClosureDifference totalization.toContractionKernel

def implicitTotalizationContractsClosureDifference
    {P : CircularPresentation}
    (totalization : ImplicitTotalization P) :
    ContractedClosureDifference P :=
  implicitKernelContractsClosureDifference totalization.toContractionKernel

def explicitTotalizationRejected
    {P : CircularPresentation} : ExplicitTotalization P → False :=
  fun totalization =>
    (explicitTotalizationContractsClosureDifference totalization).reject

def implicitTotalizationRejected
    {P : CircularPresentation} : ImplicitTotalization P → False :=
  fun totalization =>
    (implicitTotalizationContractsClosureDifference totalization).reject


end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.PositiveClosureObstruction
#print axioms StrongPerimetralTurning.CircularPresentation.positiveClosureObstruction
#print axioms StrongPerimetralTurning.ExplicitTotalization
#print axioms StrongPerimetralTurning.ImplicitTotalization
#print axioms StrongPerimetralTurning.ExplicitContractionKernel
#print axioms StrongPerimetralTurning.ImplicitContractionKernel
#print axioms StrongPerimetralTurning.ExplicitTotalization.toContractionKernel
#print axioms StrongPerimetralTurning.ImplicitTotalization.toContractionKernel
#print axioms StrongPerimetralTurning.ContractedClosureDifference
#print axioms StrongPerimetralTurning.ContractedClosureDifference.initialProvenance
#print axioms StrongPerimetralTurning.ContractedClosureDifference.initialPoleContraction
#print axioms StrongPerimetralTurning.ContractedClosureDifference.endpointContraction
#print axioms StrongPerimetralTurning.ContractedClosureDifference.toTotalLoop
#print axioms StrongPerimetralTurning.ContractedClosureDifference.reject
#print axioms StrongPerimetralTurning.explicitKernelContractsClosureDifference
#print axioms StrongPerimetralTurning.implicitKernelContractsClosureDifference
#print axioms StrongPerimetralTurning.explicitContractionKernelRejected
#print axioms StrongPerimetralTurning.implicitContractionKernelRejected
#print axioms StrongPerimetralTurning.explicitTotalizationContractsClosureDifference
#print axioms StrongPerimetralTurning.implicitTotalizationContractsClosureDifference
#print axioms StrongPerimetralTurning.explicitTotalizationRejected
#print axioms StrongPerimetralTurning.implicitTotalizationRejected
/- AXIOM_AUDIT_END -/
