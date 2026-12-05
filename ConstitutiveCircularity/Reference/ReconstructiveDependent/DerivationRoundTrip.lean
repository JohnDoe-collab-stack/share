import ConstitutiveCircularity.Reference.ReconstructiveDependent.CheckerComparison

/-! # Exact round trips on checked derivations -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

open ConstitutiveSearch TheoryReconstruction

def ReferenceDerivation.transport {signature : ReferenceSignature}
    {left right : ReferenceJudgment signature} (exact : left = right) :
    ReferenceDerivation signature left → ReferenceDerivation signature right :=
  exact ▸ id

theorem encode_referenceDerivation_transport
    {signature : ReferenceSignature}
    {left right : ReferenceJudgment signature} (exact : left = right)
    (derivation : ReferenceDerivation signature left) :
    encodeDerivationCode (ReferenceDerivation.transport exact derivation) =
      encodeDerivationCode derivation := by
  cases exact
  rfl

def readbackAfterAdapt {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    ReferenceDerivation signature judgment :=
  ReferenceDerivation.transport (readback_adapt_judgment judgment)
    (readbackDerivation (adaptDerivation derivation))

def adaptAfterReadback {signature : ReferenceSignature}
    {judgment : K1pJudgment (adaptSignature signature)}
    (derivation : K1pChecking.Derivation (adaptSignature signature) judgment) :
    K1pChecking.Derivation (adaptSignature signature) judgment :=
  TheoryMorphism.transportDerivation (adapt_readback_judgment judgment)
    (adaptDerivation (readbackDerivation derivation))

theorem encode_readbackAfterAdapt
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    encodeDerivationCode (readbackAfterAdapt derivation) =
      encodeDerivationCode derivation := by
  unfold readbackAfterAdapt
  rw [encode_referenceDerivation_transport, encode_readbackDerivation,
    encode_adaptDerivation, readback_adapt_rawDerivationCode]

theorem encode_adaptAfterReadback
    {signature : ReferenceSignature}
    {judgment : K1pJudgment (adaptSignature signature)}
    (derivation : K1pChecking.Derivation (adaptSignature signature) judgment) :
    (k1pRuleSystem (adaptSignature signature)).encodeDerivationCode
        (adaptAfterReadback derivation) =
      (k1pRuleSystem (adaptSignature signature)).encodeDerivationCode
        derivation := by
  unfold adaptAfterReadback
  rw [encodeDerivationCode_transport, encode_adaptDerivation,
    encode_readbackDerivation, adapt_readback_rawDerivationCode]

theorem referenceDerivation_encode_injective
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    {left right : ReferenceDerivation signature judgment}
    (exact : encodeDerivationCode left = encodeDerivationCode right) :
    left = right := by
  have leftAccepted := checkDerivation_encode left
  have rightAccepted := checkDerivation_encode right
  rw [exact, rightAccepted] at leftAccepted
  cases leftAccepted
  rfl

theorem k1pDerivation_encode_injective
    {signature : ReferenceSignature}
    {judgment : K1pJudgment (adaptSignature signature)}
    {left right : K1pChecking.Derivation (adaptSignature signature) judgment}
    (exact :
      (k1pRuleSystem (adaptSignature signature)).encodeDerivationCode left =
        (k1pRuleSystem (adaptSignature signature)).encodeDerivationCode right) :
    left = right := by
  have leftAccepted := K1pChecking.checkDerivation_encode
    (adaptSignature signature) left
  have rightAccepted := K1pChecking.checkDerivation_encode
    (adaptSignature signature) right
  rw [exact, rightAccepted] at leftAccepted
  cases leftAccepted
  rfl

@[simp] theorem readbackAfterAdapt_exact
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    readbackAfterAdapt derivation = derivation :=
  referenceDerivation_encode_injective (encode_readbackAfterAdapt derivation)

@[simp] theorem adaptAfterReadback_exact
    {signature : ReferenceSignature}
    {judgment : K1pJudgment (adaptSignature signature)}
    (derivation : K1pChecking.Derivation (adaptSignature signature) judgment) :
    adaptAfterReadback derivation = derivation :=
  k1pDerivation_encode_injective (encode_adaptAfterReadback derivation)

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readbackAfterAdapt_exact
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptAfterReadback_exact
/- AXIOM_AUDIT_END -/
