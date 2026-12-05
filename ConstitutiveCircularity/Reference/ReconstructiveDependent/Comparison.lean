import ConstitutiveCircularity.Reference.ReconstructiveDependent.DerivationRoundTrip
import ConstitutiveCircularity.Theory.Reconstruction.Coverage

/-!
# Composition with the constituted reconstruction

This module is the first point of the reference branch that imports the
constituted target.  It reuses the canonical P10 encoding and reflection;
neither operation is reconstructed here.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

open ConstitutiveSearch TheoryReconstruction

abbrev adaptedTheory (signature : ReferenceSignature) : ReconstructibleTheory :=
  ReconstructibleTheory.ofSignature (adaptSignature signature)

def constituteReferenceDerivation {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    K1pConstitutedChecking.Derivation (adaptSignature signature)
      (constituteJudgment (adaptJudgment judgment)) :=
  constituteDerivation (theory := adaptedTheory signature)
    (adaptDerivation derivation)

def reflectReferenceDerivation {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation :
      K1pConstitutedChecking.Derivation (adaptSignature signature)
        (constituteJudgment (adaptJudgment judgment))) :
    ReferenceDerivation signature judgment :=
  ReferenceDerivation.transport (readback_adapt_judgment judgment)
    (readbackDerivation
      (reflectDerivation (theory := adaptedTheory signature) derivation))

@[simp] theorem reflect_constituteReferenceDerivation
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    reflectReferenceDerivation (constituteReferenceDerivation derivation) =
      derivation := by
  unfold reflectReferenceDerivation constituteReferenceDerivation
  have exact := reflect_constituteDerivation
    (theory := adaptedTheory signature) (adaptDerivation derivation)
  rw [exact]
  exact readbackAfterAdapt_exact derivation

def constitutedReference_preserves
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    K1pConstitutedChecking.Derivation (adaptSignature signature)
      (constituteJudgment (adaptJudgment judgment)) :=
  constituteReferenceDerivation derivation

def constitutedReference_reflects
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation :
      K1pConstitutedChecking.Derivation (adaptSignature signature)
        (constituteJudgment (adaptJudgment judgment))) :
    ReferenceDerivation signature judgment :=
  reflectReferenceDerivation derivation

def constitutedReference_conservative
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature} :
    K1pConstitutedChecking.Derivation (adaptSignature signature)
        (constituteJudgment (adaptJudgment judgment)) →
      ReferenceDerivation signature judgment :=
  reflectReferenceDerivation

structure TotalReferenceComparison (signature : ReferenceSignature) : Type 1 where
  signatureSourceReturn :
    referenceSignatureOfK1p (adaptSignature signature) = signature
  signatureTargetReturn :
    adaptSignature (referenceSignatureOfK1p (adaptSignature signature)) =
      adaptSignature signature
  contextSourceReturn :
    {scope : Nat} → (context : ReferenceContext signature scope) →
      readbackContext (adaptContext context) = context
  contextTargetReturn :
    {scope : Nat} →
      (context : K1pContext (adaptSignature signature) scope) →
      adaptContext (readbackContext context) = context
  typeSourceReturn :
    {scope : Nat} → (type : ReferenceType signature scope) →
      readbackType (adaptType type) = type
  typeTargetReturn :
    {scope : Nat} →
      (type : K1pRawType (adaptSignature signature) scope) →
      adaptType (readbackType type) = type
  termSourceReturn :
    {scope : Nat} → (term : ReferenceTerm signature scope) →
      readbackTerm (adaptTerm term) = term
  termTargetReturn :
    {scope : Nat} →
      (term : K1pRawTerm (adaptSignature signature) scope) →
      adaptTerm (readbackTerm term) = term
  relationArgumentsSourceReturn :
    {scope arity : Nat} →
      (arguments : ReferenceRelationArguments signature scope arity) →
      readbackRelationArguments (adaptRelationArguments arguments) = arguments
  relationArgumentsTargetReturn :
    {scope arity : Nat} →
      (arguments :
        K1pRelationArguments (adaptSignature signature) scope arity) →
      adaptRelationArguments (readbackRelationArguments arguments) = arguments
  polynomialSourceReturn :
    {scope : Nat} → (code : ReferencePolynomial signature scope) →
      readbackPolynomial (adaptPolynomial code) = code
  polynomialTargetReturn :
    {scope : Nat} →
      (code : K1pPolynomialCode (adaptSignature signature) scope) →
      adaptPolynomial (readbackPolynomial code) = code
  judgmentSourceReturn :
    (judgment : ReferenceJudgment signature) →
      readbackJudgment (adaptJudgment judgment) = judgment
  judgmentTargetReturn :
    (judgment : K1pJudgment (adaptSignature signature)) →
      adaptJudgment (readbackJudgment judgment) = judgment
  rulePremisesExact :
    (rule : ReferenceRuleCode signature) →
      rule.premises.map adaptJudgment = (adaptRuleCode rule).premises
  ruleConclusionExact :
    (rule : ReferenceRuleCode signature) →
      adaptJudgment rule.conclusion = (adaptRuleCode rule).conclusion
  ruleSourceReturn :
    (rule : ReferenceRuleCode signature) →
      readbackRuleCode (adaptRuleCode rule) = rule
  ruleTargetReturn :
    (rule : K1pRuleCode (adaptSignature signature)) →
      adaptRuleCode (readbackRuleCode rule) = rule
  rawCodeSourceReturn :
    (code : RawDerivationCode signature) →
      readbackRawDerivationCode (adaptRawDerivationCode code) = code
  rawCodeTargetReturn :
    (code : K1pChecking.RawDerivationCode (adaptSignature signature)) →
      adaptRawDerivationCode (readbackRawDerivationCode code) = code
  derivationSourceReturn :
    {judgment : ReferenceJudgment signature} →
      (derivation : ReferenceDerivation signature judgment) →
      readbackAfterAdapt derivation = derivation
  derivationTargetReturn :
    {judgment : K1pJudgment (adaptSignature signature)} →
      (derivation : K1pChecking.Derivation (adaptSignature signature) judgment) →
      adaptAfterReadback derivation = derivation
  checkerAcceptanceExact :
    (code : RawDerivationCode signature) →
      k1pAccepted (adaptRawDerivationCode code) = referenceAccepted code
  checkerReadbackAcceptanceExact :
    (code : K1pChecking.RawDerivationCode (adaptSignature signature)) →
      referenceAccepted (readbackRawDerivationCode code) = k1pAccepted code
  constitutedPreservation :
    {judgment : ReferenceJudgment signature} →
      ReferenceDerivation signature judgment →
      K1pConstitutedChecking.Derivation (adaptSignature signature)
        (constituteJudgment (adaptJudgment judgment))
  constitutedReflection :
    {judgment : ReferenceJudgment signature} →
      K1pConstitutedChecking.Derivation (adaptSignature signature)
          (constituteJudgment (adaptJudgment judgment)) →
        ReferenceDerivation signature judgment
  constitutedSourceReturn :
    {judgment : ReferenceJudgment signature} →
      (derivation : ReferenceDerivation signature judgment) →
      reflectReferenceDerivation (constituteReferenceDerivation derivation) =
        derivation

def totalReferenceComparison (signature : ReferenceSignature) :
    TotalReferenceComparison signature where
  signatureSourceReturn := reference_adaptSignature signature
  signatureTargetReturn := adapt_referenceSignatureOfK1p
    (adaptSignature signature)
  contextSourceReturn := readback_adapt_context
  contextTargetReturn := adapt_readback_context
  typeSourceReturn := readback_adapt_type
  typeTargetReturn := adapt_readback_type
  termSourceReturn := readback_adapt_term
  termTargetReturn := adapt_readback_term
  relationArgumentsSourceReturn := readback_adapt_relationArguments
  relationArgumentsTargetReturn := adapt_readback_relationArguments
  polynomialSourceReturn := readback_adapt_polynomial
  polynomialTargetReturn := adapt_readback_polynomial
  judgmentSourceReturn := readback_adapt_judgment
  judgmentTargetReturn := adapt_readback_judgment
  rulePremisesExact := adaptRuleCode_premises
  ruleConclusionExact := adaptRuleCode_conclusion
  ruleSourceReturn := readback_adapt_ruleCode
  ruleTargetReturn := adapt_readback_ruleCode
  rawCodeSourceReturn := readback_adapt_rawDerivationCode
  rawCodeTargetReturn := adapt_readback_rawDerivationCode
  derivationSourceReturn := readbackAfterAdapt_exact
  derivationTargetReturn := adaptAfterReadback_exact
  checkerAcceptanceExact := checkerAcceptance_commutes
  checkerReadbackAcceptanceExact := checkerAcceptance_readback_commutes
  constitutedPreservation := constituteReferenceDerivation
  constitutedReflection := reflectReferenceDerivation
  constitutedSourceReturn := reflect_constituteReferenceDerivation

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.constituteReferenceDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.reflectReferenceDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.reflect_constituteReferenceDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.TotalReferenceComparison
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.totalReferenceComparison
/- AXIOM_AUDIT_END -/
