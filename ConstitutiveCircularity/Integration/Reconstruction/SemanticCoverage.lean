import ConstitutiveCircularity.Theory.Reconstruction.Model.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.Coverage
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.Coverage

/-!
# Terminal relative semantic coverage

Every field remains quantified over the semantic algebra or interpretation
received by its underlying certificate.  This module constructs no absolute
model.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Integration
namespace Reconstruction

open ConstitutiveSearch.TheoryReconstruction

universe uCode uElement v

set_option linter.checkUnivs false in
structure SemanticReconstructionFamilyCoverage :
    Type (max (max uCode uElement) v + 1) where
  k1p :
    (theory : ReconstructibleTheory) →
      K1pReconstructionModelCoverage.{v} theory
  quotient :
    (theory : K1qTheory) →
      K1qReconstructionModelCoverage.{v} theory
  universeCoverage :
    (theory : K1uTheory) →
      K1uReconstructionModelCoverage.{uCode, uElement, v} theory
  coinductiveCoverage :
    (theory : K1InfinityTheory) →
      K1InfinityReconstructionModelCoverage.{v} theory

@[noinline] def semanticReconstructionFamilyCoverage :
    SemanticReconstructionFamilyCoverage.{uCode, uElement, v} where
  k1p := reconstructionModelCoverage
  quotient := k1qReconstructionModelCoverage
  universeCoverage := k1uReconstructionModelCoverage
  coinductiveCoverage := k1InfinityReconstructionModelCoverage

end Reconstruction
end Integration
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Integration.Reconstruction.SemanticReconstructionFamilyCoverage
#print axioms ConstitutiveCircularity.Integration.Reconstruction.semanticReconstructionFamilyCoverage
/- AXIOM_AUDIT_END -/
