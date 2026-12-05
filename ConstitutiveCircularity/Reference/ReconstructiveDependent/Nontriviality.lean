import ConstitutiveCircularity.Reference.ReconstructiveDependent.Comparison
import ConstitutiveCircularity.Theory.Reconstruction.Model.RelativeNontriviality

/-!
# Relative non-triviality transported to the independent reference branch

The received semantic obstruction is applied to the satisfaction obtained from
the exact adapted derivation.  This proves underivability only at the supplied
judgment; it does not assert global consistency of either calculus.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

open ConstitutiveSearch TheoryReconstruction

def referenceUnderivableOfSemanticObstruction
    {signature : ReferenceSignature}
    (model : K1pSourceModel (adaptedTheory signature))
    {judgment : ReferenceJudgment signature}
    (obstruction :
      K1pSemanticObstruction model (adaptJudgment judgment)) :
    ReferenceDerivation signature judgment → Empty :=
  fun derivation =>
    k1pSourceUnderivableOfSemanticObstruction model obstruction
      (adaptDerivation derivation)

def constitutedReferenceUnderivableOfSemanticObstruction
    {signature : ReferenceSignature}
    (model : K1pSourceModel (adaptedTheory signature))
    {judgment : ReferenceJudgment signature}
    (obstruction :
      K1pSemanticObstruction model (adaptJudgment judgment)) :
    K1pConstitutedChecking.Derivation (adaptSignature signature)
        (constituteJudgment (adaptJudgment judgment)) → Empty :=
  k1pConstitutedUnderivableOfSourceObstruction model obstruction

def referenceRelativeNontriviality
    {signature : ReferenceSignature}
    (model : K1pSourceModel (adaptedTheory signature))
    {judgment : ReferenceJudgment signature}
    (obstruction :
      K1pSemanticObstruction model (adaptJudgment judgment)) :
    (ReferenceDerivation signature judgment → Empty) ×
    (K1pConstitutedChecking.Derivation (adaptSignature signature)
        (constituteJudgment (adaptJudgment judgment)) → Empty) :=
  (referenceUnderivableOfSemanticObstruction model obstruction,
    constitutedReferenceUnderivableOfSemanticObstruction model obstruction)

theorem referenceEmpty_ne_referenceUnit
    {signature : ReferenceSignature} {scope : Nat} :
    (ReferenceType.empty : ReferenceType signature scope) ≠
      ReferenceType.unit := by
  intro equality
  cases equality

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.referenceUnderivableOfSemanticObstruction
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.constitutedReferenceUnderivableOfSemanticObstruction
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.referenceRelativeNontriviality
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.referenceEmpty_ne_referenceUnit
/- AXIOM_AUDIT_END -/
