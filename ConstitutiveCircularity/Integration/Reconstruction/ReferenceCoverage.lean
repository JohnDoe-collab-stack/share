import ConstitutiveCircularity.Reference.ReconstructiveDependent.Comparison
import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.Comparison

/-! # Terminal availability of the two independent reference comparisons -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Integration
namespace Reconstruction

structure IndependentReferenceFamilyCoverage : Type 1 where
  dependent :
    (signature : Reference.ReconstructiveDependent.ReferenceSignature) →
      Reference.ReconstructiveDependent.TotalReferenceComparison signature
  coinductiveReference :
    (signature :
      Reference.ReconstructiveCoinductive.ReferenceCoinductiveSignature) →
      Reference.ReconstructiveCoinductive.TotalReferenceComparison signature

@[noinline] def independentReferenceFamilyCoverage :
    IndependentReferenceFamilyCoverage where
  dependent := Reference.ReconstructiveDependent.totalReferenceComparison
  coinductiveReference :=
    Reference.ReconstructiveCoinductive.totalReferenceComparison

end Reconstruction
end Integration
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Integration.Reconstruction.IndependentReferenceFamilyCoverage
#print axioms ConstitutiveCircularity.Integration.Reconstruction.independentReferenceFamilyCoverage
/- AXIOM_AUDIT_END -/
