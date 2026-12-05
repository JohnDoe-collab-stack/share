import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.CheckerComparison

/-! # Exact round trips on checked derivations -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

def ReferenceCoinductiveDerivation.transport {signature : ReferenceCoinductiveSignature}
    {left right : ReferenceCoinductiveJudgment signature} (exact : left = right) :
    ReferenceCoinductiveDerivation signature left → ReferenceCoinductiveDerivation signature right :=
  exact ▸ id

theorem encode_referenceDerivation_transport
    {signature : ReferenceCoinductiveSignature}
    {left right : ReferenceCoinductiveJudgment signature} (exact : left = right)
    (derivation : ReferenceCoinductiveDerivation signature left) :
    encodeDerivationCode (ReferenceCoinductiveDerivation.transport exact derivation) =
      encodeDerivationCode derivation := by
  cases exact
  rfl

def readbackAfterAdapt {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation : ReferenceCoinductiveDerivation signature judgment) :
    ReferenceCoinductiveDerivation signature judgment :=
  ReferenceCoinductiveDerivation.transport (readback_adapt_judgment judgment)
    (readbackDerivation (adaptDerivation derivation))

def adaptAfterReadback {signature : ReferenceCoinductiveSignature}
    {judgment : K1InfinityJudgment (adaptSignature signature)}
    (derivation : K1InfinityChecking.Derivation (adaptSignature signature) judgment) :
    K1InfinityChecking.Derivation (adaptSignature signature) judgment :=
  TheoryMorphism.transportDerivation (adapt_readback_judgment judgment)
    (adaptDerivation (readbackDerivation derivation))

theorem encode_readbackAfterAdapt
    {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation : ReferenceCoinductiveDerivation signature judgment) :
    encodeDerivationCode (readbackAfterAdapt derivation) =
      encodeDerivationCode derivation := by
  unfold readbackAfterAdapt
  rw [encode_referenceDerivation_transport, encode_readbackDerivation,
    encode_adaptDerivation, readback_adapt_rawDerivationCode]

theorem encode_adaptAfterReadback
    {signature : ReferenceCoinductiveSignature}
    {judgment : K1InfinityJudgment (adaptSignature signature)}
    (derivation : K1InfinityChecking.Derivation (adaptSignature signature) judgment) :
    (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode
        (adaptAfterReadback derivation) =
      (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode
        derivation := by
  unfold adaptAfterReadback
  rw [encodeDerivationCode_transport, encode_adaptDerivation,
    encode_readbackDerivation, adapt_readback_rawDerivationCode]

theorem referenceDerivation_encode_injective
    {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    {left right : ReferenceCoinductiveDerivation signature judgment}
    (exact : encodeDerivationCode left = encodeDerivationCode right) :
    left = right := by
  have leftAccepted := checkDerivation_encode left
  have rightAccepted := checkDerivation_encode right
  rw [exact, rightAccepted] at leftAccepted
  cases leftAccepted
  rfl

theorem k1InfinityDerivation_encode_injective
    {signature : ReferenceCoinductiveSignature}
    {judgment : K1InfinityJudgment (adaptSignature signature)}
    {left right : K1InfinityChecking.Derivation (adaptSignature signature) judgment}
    (exact :
      (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode left =
        (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode right) :
    left = right := by
  have leftAccepted := K1InfinityChecking.checkDerivation_encode
    (adaptSignature signature) left
  have rightAccepted := K1InfinityChecking.checkDerivation_encode
    (adaptSignature signature) right
  rw [exact, rightAccepted] at leftAccepted
  cases leftAccepted
  rfl

@[simp] theorem readbackAfterAdapt_exact
    {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation : ReferenceCoinductiveDerivation signature judgment) :
    readbackAfterAdapt derivation = derivation :=
  referenceDerivation_encode_injective (encode_readbackAfterAdapt derivation)

@[simp] theorem adaptAfterReadback_exact
    {signature : ReferenceCoinductiveSignature}
    {judgment : K1InfinityJudgment (adaptSignature signature)}
    (derivation : K1InfinityChecking.Derivation (adaptSignature signature) judgment) :
    adaptAfterReadback derivation = derivation :=
  k1InfinityDerivation_encode_injective (encode_adaptAfterReadback derivation)

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackAfterAdapt_exact
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptAfterReadback_exact
/- AXIOM_AUDIT_END -/
