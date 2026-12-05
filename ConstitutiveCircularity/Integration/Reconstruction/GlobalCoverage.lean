import ConstitutiveCircularity.Integration.Reconstruction.FoundationalCoverage
import ConstitutiveCircularity.Integration.Reconstruction.TheoryCoverage
import ConstitutiveCircularity.Integration.Reconstruction.SemanticCoverage
import ConstitutiveCircularity.Integration.Reconstruction.ReferenceCoverage
import ConstitutiveCircularity.Integration.Reconstruction.ConditionalCoverage

/-! # Global terminal certificate for the closed reconstruction families -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Integration
namespace Reconstruction

universe uLabel uMotive uCode uElement v
universe uCarrier uLayer uDecoded uShape uPosition
universe uSource uInput uMemory uEvent uObservation uAllow uControl

set_option linter.checkUnivs false in
structure GlobalReconstructionCoverage where
  foundational : FoundationalReconstructionCoverage.{uLabel, uMotive}
  structural : StructuralReconstructionFamilyCoverage
  semantic : SemanticReconstructionFamilyCoverage.{uCode, uElement, v}
  reference : IndependentReferenceFamilyCoverage
  conditional : ConditionalReconstructionInterfaces.{uCarrier, uLayer,
    uDecoded, uShape, uPosition, uSource, uInput, uMemory, uEvent,
    uObservation, uAllow, uControl}

@[noinline] def globalReconstructionCoverage :
    GlobalReconstructionCoverage.{uLabel, uMotive, uCode, uElement, v,
      uCarrier, uLayer, uDecoded, uShape, uPosition, uSource, uInput,
      uMemory, uEvent, uObservation, uAllow, uControl} where
  foundational := foundationalReconstructionCoverage
  structural := structuralReconstructionFamilyCoverage
  semantic := semanticReconstructionFamilyCoverage
  reference := independentReferenceFamilyCoverage
  conditional := conditionalReconstructionInterfaces

end Reconstruction
end Integration
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Integration.Reconstruction.GlobalReconstructionCoverage
#print axioms ConstitutiveCircularity.Integration.Reconstruction.globalReconstructionCoverage
/- AXIOM_AUDIT_END -/
