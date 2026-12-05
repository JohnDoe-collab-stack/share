import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.DerivationRoundTrip
import ConstitutiveCircularity.Reference.ReconstructiveDependent.DerivationRoundTrip
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Coverage

/-!
# Independent comparison with the constituted `K1Infinity` target

The independent checker is first related to the common source through the
two explicit 67-branch translations.  Only then is the canonical constituted
encoding used.  No target derivation is reconstructed independently.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

def adaptedTheory (signature : ReferenceCoinductiveSignature) :
    K1InfinityTheory :=
  K1InfinityTheory.ofSignature (adaptedBaseTheory signature)
    (adaptSignature signature)

theorem adaptedSignature_coalgebraCount
    (signature : ReferenceCoinductiveSignature) :
    (adaptSignature signature).coalgebraCount = signature.coalgebraCount :=
  rfl

theorem adaptedSignature_polynomial
    (signature : ReferenceCoinductiveSignature)
    (symbol : Fin signature.coalgebraCount) :
    (adaptSignature signature).polynomial symbol =
      ReconstructiveDependent.adaptPolynomial (signature.polynomial symbol) :=
  rfl

theorem readback_adaptedSignature_polynomial
    (signature : ReferenceCoinductiveSignature)
    (symbol : Fin signature.coalgebraCount) :
    ReconstructiveDependent.readbackPolynomial
        ((adaptSignature signature).polynomial symbol) =
      signature.polynomial symbol :=
  ReconstructiveDependent.readback_adapt_polynomial
    (signature.polynomial symbol)

theorem adaptedSignature_polynomialFormed
    (signature : ReferenceCoinductiveSignature)
    (symbol : Fin signature.coalgebraCount) :
    (adaptSignature signature).polynomialFormed symbol =
      ReconstructiveDependent.adaptDerivation
        (signature.polynomialFormed symbol) :=
  rfl

theorem readback_adaptedSignature_polynomialFormed
    (signature : ReferenceCoinductiveSignature)
    (symbol : Fin signature.coalgebraCount) :
    ReconstructiveDependent.readbackAfterAdapt
        (signature.polynomialFormed symbol) =
      signature.polynomialFormed symbol :=
  ReconstructiveDependent.readbackAfterAdapt_exact
    (signature.polynomialFormed symbol)

theorem adapted_readbackSignature_polynomial
    (base : ReconstructiveDependent.ReferenceSignature)
    (signature : K1InfinitySignature
      (ReconstructibleTheory.ofSignature
        (ReconstructiveDependent.adaptSignature base)))
    (symbol : Fin signature.coalgebraCount) :
    (adaptSignature (readbackSignature base signature)).polynomial symbol =
      signature.polynomial symbol :=
  ReconstructiveDependent.adapt_readback_polynomial
    (signature.polynomial symbol)

theorem adapted_readbackSignature_polynomialFormed
    (base : ReconstructiveDependent.ReferenceSignature)
    (signature : K1InfinitySignature
      (ReconstructibleTheory.ofSignature
        (ReconstructiveDependent.adaptSignature base)))
    (symbol : Fin signature.coalgebraCount) :
    ReconstructiveDependent.adaptAfterReadback
        (signature.polynomialFormed symbol) =
      signature.polynomialFormed symbol :=
  ReconstructiveDependent.adaptAfterReadback_exact
    (signature.polynomialFormed symbol)

def constituteReferenceDerivation {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation : ReferenceCoinductiveDerivation signature judgment) :
    K1InfinityConstitutedChecking.Derivation
      (adaptedTheory signature).objectSignature
      (constituteK1InfinityJudgment (adaptJudgment judgment)) :=
  constituteK1InfinityDerivation (theory := adaptedTheory signature)
    (adaptDerivation derivation)

def reflectReferenceDerivation {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation :
      K1InfinityConstitutedChecking.Derivation
        (adaptedTheory signature).objectSignature
        (constituteK1InfinityJudgment (adaptJudgment judgment))) :
    ReferenceCoinductiveDerivation signature judgment :=
  ReferenceCoinductiveDerivation.transport (readback_adapt_judgment judgment)
    (readbackDerivation
      (reflectK1InfinityDerivation (theory := adaptedTheory signature)
        derivation))

@[simp] theorem reflect_constituteReferenceDerivation
    {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation : ReferenceCoinductiveDerivation signature judgment) :
    reflectReferenceDerivation (constituteReferenceDerivation derivation) =
      derivation := by
  unfold reflectReferenceDerivation constituteReferenceDerivation
  have exact := reflect_constituteK1InfinityDerivation
    (theory := adaptedTheory signature) (adaptDerivation derivation)
  rw [exact]
  exact readbackAfterAdapt_exact derivation

structure TotalReferenceComparison
    (signature : ReferenceCoinductiveSignature) : Type 1 where
  coalgebraCountExact :
    (adaptSignature signature).coalgebraCount = signature.coalgebraCount
  polynomialSourceReturn :
    (symbol : Fin signature.coalgebraCount) →
      ReconstructiveDependent.readbackPolynomial
          ((adaptSignature signature).polynomial symbol) =
        signature.polynomial symbol
  formationReceiptSourceReturn :
    (symbol : Fin signature.coalgebraCount) →
      ReconstructiveDependent.readbackAfterAdapt
          (signature.polynomialFormed symbol) =
        signature.polynomialFormed symbol
  signatureTargetPolynomialReturn :
    (target : K1InfinitySignature
      (ReconstructibleTheory.ofSignature
        (ReconstructiveDependent.adaptSignature signature.base))) →
    (symbol : Fin target.coalgebraCount) →
      (adaptSignature (readbackSignature signature.base target)).polynomial symbol =
        target.polynomial symbol
  signatureTargetFormationReturn :
    (target : K1InfinitySignature
      (ReconstructibleTheory.ofSignature
        (ReconstructiveDependent.adaptSignature signature.base))) →
    (symbol : Fin target.coalgebraCount) →
      ReconstructiveDependent.adaptAfterReadback
          (target.polynomialFormed symbol) =
        target.polynomialFormed symbol
  contextSourceReturn :
    {scope : Nat} → (context : ReferenceCoinductiveContext signature scope) →
      readbackContext (adaptContext context) = context
  contextTargetReturn :
    {scope : Nat} →
      (context : K1InfinityContext (adaptSignature signature) scope) →
      adaptContext (readbackContext context) = context
  typeSourceReturn :
    {scope : Nat} → (type : ReferenceCoinductiveType signature scope) →
      readbackType (adaptType type) = type
  typeTargetReturn :
    {scope : Nat} →
      (type : K1InfinityRawType (adaptSignature signature) scope) →
      adaptType (readbackType type) = type
  termSourceReturn :
    {scope : Nat} → (term : ReferenceCoinductiveTerm signature scope) →
      readbackTerm (adaptTerm term) = term
  termTargetReturn :
    {scope : Nat} →
      (term : K1InfinityRawTerm (adaptSignature signature) scope) →
      adaptTerm (readbackTerm term) = term
  polynomialObjectSourceReturn :
    {scope : Nat} →
      (code : ReferenceCoinductivePolynomial signature scope) →
      readbackPolynomial (adaptPolynomial code) = code
  polynomialObjectTargetReturn :
    {scope : Nat} →
      (code : K1InfinityPolynomialCode (adaptSignature signature) scope) →
      adaptPolynomial (readbackPolynomial code) = code
  judgmentSourceReturn :
    (judgment : ReferenceCoinductiveJudgment signature) →
      readbackJudgment (adaptJudgment judgment) = judgment
  judgmentTargetReturn :
    (judgment : K1InfinityJudgment (adaptSignature signature)) →
      adaptJudgment (readbackJudgment judgment) = judgment
  rulePremisesExact :
    (rule : ReferenceCoinductiveRuleCode signature) →
      rule.premises.map adaptJudgment = (adaptRuleCode rule).premises
  ruleConclusionExact :
    (rule : ReferenceCoinductiveRuleCode signature) →
      adaptJudgment rule.conclusion = (adaptRuleCode rule).conclusion
  ruleSourceReturn :
    (rule : ReferenceCoinductiveRuleCode signature) →
      readbackRuleCode (adaptRuleCode rule) = rule
  ruleTargetReturn :
    (rule : K1InfinityRuleCode (adaptSignature signature)) →
      adaptRuleCode (readbackRuleCode rule) = rule
  rawCodeSourceReturn :
    (code : ReferenceCoinductiveRawDerivationCode signature) →
      readbackRawDerivationCode (adaptRawDerivationCode code) = code
  rawCodeTargetReturn :
    (code : K1InfinityChecking.RawDerivationCode (adaptSignature signature)) →
      adaptRawDerivationCode (readbackRawDerivationCode code) = code
  derivationSourceReturn :
    {judgment : ReferenceCoinductiveJudgment signature} →
      (derivation : ReferenceCoinductiveDerivation signature judgment) →
      readbackAfterAdapt derivation = derivation
  derivationTargetReturn :
    {judgment : K1InfinityJudgment (adaptSignature signature)} →
      (derivation :
        K1InfinityChecking.Derivation (adaptSignature signature) judgment) →
      adaptAfterReadback derivation = derivation
  checkerAcceptanceExact :
    (code : ReferenceCoinductiveRawDerivationCode signature) →
      k1InfinityAccepted (adaptRawDerivationCode code) =
        referenceAccepted code
  checkerReadbackAcceptanceExact :
    (code : K1InfinityChecking.RawDerivationCode (adaptSignature signature)) →
      referenceAccepted (readbackRawDerivationCode code) =
        k1InfinityAccepted code
  constitutedPreservation :
    {judgment : ReferenceCoinductiveJudgment signature} →
      ReferenceCoinductiveDerivation signature judgment →
      K1InfinityConstitutedChecking.Derivation
        (adaptedTheory signature).objectSignature
        (constituteK1InfinityJudgment (adaptJudgment judgment))
  constitutedReflection :
    {judgment : ReferenceCoinductiveJudgment signature} →
      K1InfinityConstitutedChecking.Derivation
          (adaptedTheory signature).objectSignature
          (constituteK1InfinityJudgment (adaptJudgment judgment)) →
        ReferenceCoinductiveDerivation signature judgment
  constitutedSourceReturn :
    {judgment : ReferenceCoinductiveJudgment signature} →
      (derivation : ReferenceCoinductiveDerivation signature judgment) →
      reflectReferenceDerivation (constituteReferenceDerivation derivation) =
        derivation

def totalReferenceComparison (signature : ReferenceCoinductiveSignature) :
    TotalReferenceComparison signature where
  coalgebraCountExact := adaptedSignature_coalgebraCount signature
  polynomialSourceReturn := readback_adaptedSignature_polynomial signature
  formationReceiptSourceReturn :=
    readback_adaptedSignature_polynomialFormed signature
  signatureTargetPolynomialReturn :=
    adapted_readbackSignature_polynomial signature.base
  signatureTargetFormationReturn :=
    adapted_readbackSignature_polynomialFormed signature.base
  contextSourceReturn := readback_adapt_context
  contextTargetReturn := adapt_readback_context
  typeSourceReturn := readback_adapt_type
  typeTargetReturn := adapt_readback_type
  termSourceReturn := readback_adapt_term
  termTargetReturn := adapt_readback_term
  polynomialObjectSourceReturn := readback_adapt_polynomial
  polynomialObjectTargetReturn := adapt_readback_polynomial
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

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptedTheory
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptedSignature_polynomialFormed
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapted_readbackSignature_polynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapted_readbackSignature_polynomialFormed
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.constituteReferenceDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.reflectReferenceDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.reflect_constituteReferenceDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.TotalReferenceComparison
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.totalReferenceComparison
/- AXIOM_AUDIT_END -/
