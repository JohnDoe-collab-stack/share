import ConstitutiveCircularity.Reference.ReconstructiveDependent.StructuralCompatibility
import ConstitutiveCircularity.Theory.Core.TheoryMorphism

/-!
# Exact transport of reference derivations

The independent derivation carrier is first embedded in the common checked
rule interface.  The two theory morphisms then transport the exact retained
rule and every premise receipt in list order.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

open ConstitutiveSearch TheoryReconstruction

def referenceRuleSystem (signature : ReferenceSignature) :
    CheckedRuleSystem (ReferenceJudgment signature) where
  judgmentEquality := referenceJudgmentEquality
  RawRuleCode := ReferenceRuleCode signature
  ruleWellFormed := fun _ => true
  rawPremises := ReferenceRuleCode.premises
  rawConclusion := ReferenceRuleCode.conclusion

def acceptedReferenceRule {signature : ReferenceSignature}
    (code : ReferenceRuleCode signature) :
    (referenceRuleSystem signature).Rule :=
  ⟨code, rfl⟩

theorem list_cons_exact {Alpha : Type} {headLeft headRight : Alpha}
    {tailLeft tailRight : List Alpha}
    (headExact : headLeft = headRight) (tailExact : tailLeft = tailRight) :
    headLeft :: tailLeft = headRight :: tailRight := by
  cases headExact
  cases tailExact
  rfl

theorem map_readback_adapt_judgments {signature : ReferenceSignature}
    : (judgments : List (ReferenceJudgment signature)) →
    (judgments.map adaptJudgment).map readbackJudgment = judgments
  | [] => rfl
  | head :: tail =>
      list_cons_exact (readback_adapt_judgment head)
        (map_readback_adapt_judgments tail)

theorem map_adapt_readback_judgments {signature : ReferenceSignature}
    : (judgments : List (K1pJudgment (adaptSignature signature))) →
    (judgments.map readbackJudgment).map adaptJudgment = judgments
  | [] => rfl
  | head :: tail =>
      list_cons_exact (adapt_readback_judgment head)
        (map_adapt_readback_judgments tail)

theorem readbackRuleCode_premises {signature : ReferenceSignature}
    (code : K1pRuleCode (adaptSignature signature)) :
    code.premises.map readbackJudgment = (readbackRuleCode code).premises := by
  have adaptedBoundary :
      (readbackRuleCode code).premises.map adaptJudgment = code.premises :=
    (adaptRuleCode_premises (readbackRuleCode code)).trans
      (congrArg K1pRuleCode.premises (adapt_readback_ruleCode code))
  calc
    code.premises.map readbackJudgment =
        ((readbackRuleCode code).premises.map adaptJudgment).map
          readbackJudgment :=
      congrArg (List.map readbackJudgment) adaptedBoundary.symm
    _ = (readbackRuleCode code).premises :=
      map_readback_adapt_judgments _

theorem readbackRuleCode_conclusion {signature : ReferenceSignature}
    (code : K1pRuleCode (adaptSignature signature)) :
    readbackJudgment code.conclusion = (readbackRuleCode code).conclusion := by
  have adaptedBoundary :
      adaptJudgment (readbackRuleCode code).conclusion = code.conclusion :=
    (adaptRuleCode_conclusion (readbackRuleCode code)).trans
      (congrArg K1pRuleCode.conclusion (adapt_readback_ruleCode code))
  exact (congrArg readbackJudgment adaptedBoundary).symm.trans
    (readback_adapt_judgment (readbackRuleCode code).conclusion)

def referenceToK1pMorphism (signature : ReferenceSignature) :
    TheoryMorphism (referenceRuleSystem signature)
      (k1pRuleSystem (adaptSignature signature)) where
  mapJudgment := adaptJudgment
  mapRule rule := K1pChecking.acceptedRule _ (adaptRuleCode rule.1)
  premisesExact rule := adaptRuleCode_premises rule.1
  conclusionExact rule := adaptRuleCode_conclusion rule.1

def k1pToReferenceMorphism (signature : ReferenceSignature) :
    TheoryMorphism (k1pRuleSystem (adaptSignature signature))
      (referenceRuleSystem signature) where
  mapJudgment := readbackJudgment
  mapRule rule := acceptedReferenceRule (readbackRuleCode rule.1)
  premisesExact rule := readbackRuleCode_premises rule.1
  conclusionExact rule := readbackRuleCode_conclusion rule.1

mutual
  def toCheckedDerivationList {signature : ReferenceSignature} :
      {judgments : List (ReferenceJudgment signature)} →
      ReferenceDerivationList signature judgments →
        (referenceRuleSystem signature).DerivationList judgments
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (toCheckedDerivation head) (toCheckedDerivationList tail)

  def toCheckedDerivation {signature : ReferenceSignature} :
      {judgment : ReferenceJudgment signature} →
      ReferenceDerivation signature judgment →
        (referenceRuleSystem signature).Derivation judgment
    | _, .apply rule premises =>
        .apply (acceptedReferenceRule rule)
          (toCheckedDerivationList premises)
end

mutual
  def fromCheckedDerivationList {signature : ReferenceSignature} :
      {judgments : List (ReferenceJudgment signature)} →
      (referenceRuleSystem signature).DerivationList judgments →
        ReferenceDerivationList signature judgments
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (fromCheckedDerivation head) (fromCheckedDerivationList tail)

  def fromCheckedDerivation {signature : ReferenceSignature} :
      {judgment : ReferenceJudgment signature} →
      (referenceRuleSystem signature).Derivation judgment →
        ReferenceDerivation signature judgment
    | _, .apply rule premises =>
        .apply rule.1 (fromCheckedDerivationList premises)
end

def adaptDerivation {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    K1pChecking.Derivation (adaptSignature signature)
      (adaptJudgment judgment) :=
  (referenceToK1pMorphism signature).mapDerivation
    (toCheckedDerivation derivation)

def readbackDerivation {signature : ReferenceSignature}
    {judgment : K1pJudgment (adaptSignature signature)}
    (derivation : K1pChecking.Derivation (adaptSignature signature) judgment) :
    ReferenceDerivation signature (readbackJudgment judgment) :=
  fromCheckedDerivation
    ((k1pToReferenceMorphism signature).mapDerivation derivation)

mutual
  def adaptRawDerivationCode {signature : ReferenceSignature} :
      RawDerivationCode signature →
        K1pChecking.RawDerivationCode (adaptSignature signature)
    | .apply rule children =>
        .apply (adaptRuleCode rule) (adaptRawDerivationCodeList children)

  def adaptRawDerivationCodeList {signature : ReferenceSignature} :
      List (RawDerivationCode signature) →
        List (K1pChecking.RawDerivationCode (adaptSignature signature))
    | [] => []
    | head :: tail =>
        adaptRawDerivationCode head :: adaptRawDerivationCodeList tail
end

mutual
  def readbackRawDerivationCode {signature : ReferenceSignature} :
      K1pChecking.RawDerivationCode (adaptSignature signature) →
        RawDerivationCode signature
    | .apply rule children =>
        .apply (readbackRuleCode rule)
          (readbackRawDerivationCodeList children)

  def readbackRawDerivationCodeList {signature : ReferenceSignature} :
      List (K1pChecking.RawDerivationCode (adaptSignature signature)) →
        List (RawDerivationCode signature)
    | [] => []
    | head :: tail =>
        readbackRawDerivationCode head :: readbackRawDerivationCodeList tail
end

theorem readbackRawDerivationCode_apply {signature : ReferenceSignature}
    (rule : K1pRuleCode (adaptSignature signature))
    (children : List
      (K1pChecking.RawDerivationCode (adaptSignature signature))) :
    readbackRawDerivationCode
        (CheckedRuleSystem.RawDerivationCode.apply rule children) =
      RawDerivationCode.apply (readbackRuleCode rule)
        (readbackRawDerivationCodeList children) :=
  rfl

mutual
  @[simp] theorem readback_adapt_rawDerivationCode
      {signature : ReferenceSignature} :
      (code : RawDerivationCode signature) →
      readbackRawDerivationCode (adaptRawDerivationCode code) = code
    | .apply rule children => by
        rw [adaptRawDerivationCode, readbackRawDerivationCode_apply,
          readback_adapt_ruleCode,
          readback_adapt_rawDerivationCodeList children]

  theorem readback_adapt_rawDerivationCodeList
      {signature : ReferenceSignature} :
      (codes : List (RawDerivationCode signature)) →
      readbackRawDerivationCodeList (adaptRawDerivationCodeList codes) = codes
    | [] => rfl
    | head :: tail =>
        list_cons_exact (readback_adapt_rawDerivationCode head)
          (readback_adapt_rawDerivationCodeList tail)
end

mutual
  @[simp] theorem adapt_readback_rawDerivationCode
      {signature : ReferenceSignature} :
      (code : K1pChecking.RawDerivationCode (adaptSignature signature)) →
      adaptRawDerivationCode (readbackRawDerivationCode code) = code
    | .apply rule children => by
        change K1pRuleCode (adaptSignature signature) at rule
        rw [readbackRawDerivationCode_apply, adaptRawDerivationCode,
          adapt_readback_ruleCode,
          adapt_readback_rawDerivationCodeList children]

  theorem adapt_readback_rawDerivationCodeList
      {signature : ReferenceSignature} :
      (codes : List
        (K1pChecking.RawDerivationCode (adaptSignature signature))) →
      adaptRawDerivationCodeList (readbackRawDerivationCodeList codes) = codes
    | [] => rfl
    | head :: tail =>
        list_cons_exact (adapt_readback_rawDerivationCode head)
          (adapt_readback_rawDerivationCodeList tail)
end

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.referenceToK1pMorphism
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.k1pToReferenceMorphism
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readbackDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readback_adapt_rawDerivationCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adapt_readback_rawDerivationCode
/- AXIOM_AUDIT_END -/
