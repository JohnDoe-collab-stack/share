import ConstitutiveCircularity.Theory.Reconstruction.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Coverage

/-! # Terminal structural coverage of the four reconstructed theory families -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Integration
namespace Reconstruction

open ConstitutiveSearch.TheoryReconstruction

structure StructuralReconstructionFamilyCoverage : Type 1 where
  k1p :
    (theory : ReconstructibleTheory) →
      K1pReconstructionCoverage theory
  quotient :
    (theory : K1qTheory) →
      K1qReconstructionCoverage theory
  universeCoverage :
    (theory : K1uTheory) →
      K1uReconstructionCoverage theory
  coinductiveCoverage :
    (theory : K1InfinityTheory) →
      K1InfinityReconstructionCoverage theory

@[noinline] def structuralReconstructionFamilyCoverage :
    StructuralReconstructionFamilyCoverage where
  k1p := reconstructionCoverage
  quotient := k1qReconstructionCoverage
  universeCoverage := k1uReconstructionCoverage
  coinductiveCoverage := k1InfinityReconstructionCoverage

end Reconstruction
end Integration
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Integration.Reconstruction.StructuralReconstructionFamilyCoverage
#print axioms ConstitutiveCircularity.Integration.Reconstruction.structuralReconstructionFamilyCoverage
/- AXIOM_AUDIT_END -/
