import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.StructuralCompatibility

/-!
# Exact transport of reference derivations

The independent derivation carrier is first embedded in the common checked
rule interface.  The two theory morphisms then transport the exact retained
rule and every premise receipt in list order.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

def referenceRuleSystem (signature : ReferenceCoinductiveSignature) :
    CheckedRuleSystem (ReferenceCoinductiveJudgment signature) where
  judgmentEquality := referenceCoinductiveJudgmentEquality
  RawRuleCode := ReferenceCoinductiveRuleCode signature
  ruleWellFormed := fun _ => true
  rawPremises := ReferenceCoinductiveRuleCode.premises
  rawConclusion := ReferenceCoinductiveRuleCode.conclusion

def acceptedReferenceRule {signature : ReferenceCoinductiveSignature}
    (code : ReferenceCoinductiveRuleCode signature) :
    (referenceRuleSystem signature).Rule :=
  ⟨code, rfl⟩

theorem list_cons_exact {Alpha : Type} {headLeft headRight : Alpha}
    {tailLeft tailRight : List Alpha}
    (headExact : headLeft = headRight) (tailExact : tailLeft = tailRight) :
    headLeft :: tailLeft = headRight :: tailRight := by
  cases headExact
  cases tailExact
  rfl

theorem map_readback_adapt_judgments {signature : ReferenceCoinductiveSignature}
    : (judgments : List (ReferenceCoinductiveJudgment signature)) →
    (judgments.map adaptJudgment).map readbackJudgment = judgments
  | [] => rfl
  | head :: tail =>
      list_cons_exact (readback_adapt_judgment head)
        (map_readback_adapt_judgments tail)

theorem map_adapt_readback_judgments {signature : ReferenceCoinductiveSignature}
    : (judgments : List (K1InfinityJudgment (adaptSignature signature))) →
    (judgments.map readbackJudgment).map adaptJudgment = judgments
  | [] => rfl
  | head :: tail =>
      list_cons_exact (adapt_readback_judgment head)
        (map_adapt_readback_judgments tail)

theorem readbackRuleCode_premises {signature : ReferenceCoinductiveSignature}
    (code : K1InfinityRuleCode (adaptSignature signature)) :
    code.premises.map readbackJudgment = (readbackRuleCode code).premises := by
  have adaptedBoundary :
      (readbackRuleCode code).premises.map adaptJudgment = code.premises :=
    (adaptRuleCode_premises (readbackRuleCode code)).trans
      (congrArg K1InfinityRuleCode.premises (adapt_readback_ruleCode code))
  calc
    code.premises.map readbackJudgment =
        ((readbackRuleCode code).premises.map adaptJudgment).map
          readbackJudgment :=
      congrArg (List.map readbackJudgment) adaptedBoundary.symm
    _ = (readbackRuleCode code).premises :=
      map_readback_adapt_judgments _

theorem readbackRuleCode_conclusion {signature : ReferenceCoinductiveSignature}
    (code : K1InfinityRuleCode (adaptSignature signature)) :
    readbackJudgment code.conclusion = (readbackRuleCode code).conclusion := by
  have adaptedBoundary :
      adaptJudgment (readbackRuleCode code).conclusion = code.conclusion :=
    (adaptRuleCode_conclusion (readbackRuleCode code)).trans
      (congrArg K1InfinityRuleCode.conclusion (adapt_readback_ruleCode code))
  exact (congrArg readbackJudgment adaptedBoundary).symm.trans
    (readback_adapt_judgment (readbackRuleCode code).conclusion)

def referenceToK1InfinityMorphism (signature : ReferenceCoinductiveSignature) :
    TheoryMorphism (referenceRuleSystem signature)
      (k1InfinityRuleSystem (adaptSignature signature)) where
  mapJudgment := adaptJudgment
  mapRule rule := K1InfinityChecking.acceptedRule _ (adaptRuleCode rule.1)
  premisesExact rule := adaptRuleCode_premises rule.1
  conclusionExact rule := adaptRuleCode_conclusion rule.1

def k1InfinityToReferenceMorphism (signature : ReferenceCoinductiveSignature) :
    TheoryMorphism (k1InfinityRuleSystem (adaptSignature signature))
      (referenceRuleSystem signature) where
  mapJudgment := readbackJudgment
  mapRule rule := acceptedReferenceRule (readbackRuleCode rule.1)
  premisesExact rule := readbackRuleCode_premises rule.1
  conclusionExact rule := readbackRuleCode_conclusion rule.1

mutual
  def toCheckedDerivationList {signature : ReferenceCoinductiveSignature} :
      {judgments : List (ReferenceCoinductiveJudgment signature)} →
      ReferenceCoinductiveDerivationList signature judgments →
        (referenceRuleSystem signature).DerivationList judgments
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (toCheckedDerivation head) (toCheckedDerivationList tail)

  def toCheckedDerivation {signature : ReferenceCoinductiveSignature} :
      {judgment : ReferenceCoinductiveJudgment signature} →
      ReferenceCoinductiveDerivation signature judgment →
        (referenceRuleSystem signature).Derivation judgment
    | _, .apply rule premises =>
        .apply (acceptedReferenceRule rule)
          (toCheckedDerivationList premises)
end

mutual
  def fromCheckedDerivationList {signature : ReferenceCoinductiveSignature} :
      {judgments : List (ReferenceCoinductiveJudgment signature)} →
      (referenceRuleSystem signature).DerivationList judgments →
        ReferenceCoinductiveDerivationList signature judgments
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (fromCheckedDerivation head) (fromCheckedDerivationList tail)

  def fromCheckedDerivation {signature : ReferenceCoinductiveSignature} :
      {judgment : ReferenceCoinductiveJudgment signature} →
      (referenceRuleSystem signature).Derivation judgment →
        ReferenceCoinductiveDerivation signature judgment
    | _, .apply rule premises =>
        .apply rule.1 (fromCheckedDerivationList premises)
end

def adaptDerivation {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation : ReferenceCoinductiveDerivation signature judgment) :
    K1InfinityChecking.Derivation (adaptSignature signature)
      (adaptJudgment judgment) :=
  (referenceToK1InfinityMorphism signature).mapDerivation
    (toCheckedDerivation derivation)

def readbackDerivation {signature : ReferenceCoinductiveSignature}
    {judgment : K1InfinityJudgment (adaptSignature signature)}
    (derivation : K1InfinityChecking.Derivation (adaptSignature signature) judgment) :
    ReferenceCoinductiveDerivation signature (readbackJudgment judgment) :=
  fromCheckedDerivation
    ((k1InfinityToReferenceMorphism signature).mapDerivation derivation)

mutual
  def adaptRawDerivationCode {signature : ReferenceCoinductiveSignature} :
      ReferenceCoinductiveRawDerivationCode signature →
        K1InfinityChecking.RawDerivationCode (adaptSignature signature)
    | .apply rule children =>
        .apply (adaptRuleCode rule) (adaptRawDerivationCodeList children)

  def adaptRawDerivationCodeList {signature : ReferenceCoinductiveSignature} :
      List (ReferenceCoinductiveRawDerivationCode signature) →
        List (K1InfinityChecking.RawDerivationCode (adaptSignature signature))
    | [] => []
    | head :: tail =>
        adaptRawDerivationCode head :: adaptRawDerivationCodeList tail
end

mutual
  def readbackRawDerivationCode {signature : ReferenceCoinductiveSignature} :
      K1InfinityChecking.RawDerivationCode (adaptSignature signature) →
        ReferenceCoinductiveRawDerivationCode signature
    | .apply rule children =>
        .apply (readbackRuleCode rule)
          (readbackRawDerivationCodeList children)

  def readbackRawDerivationCodeList {signature : ReferenceCoinductiveSignature} :
      List (K1InfinityChecking.RawDerivationCode (adaptSignature signature)) →
        List (ReferenceCoinductiveRawDerivationCode signature)
    | [] => []
    | head :: tail =>
        readbackRawDerivationCode head :: readbackRawDerivationCodeList tail
end

theorem readbackRawDerivationCode_apply {signature : ReferenceCoinductiveSignature}
    (rule : K1InfinityRuleCode (adaptSignature signature))
    (children : List
      (K1InfinityChecking.RawDerivationCode (adaptSignature signature))) :
    readbackRawDerivationCode
        (CheckedRuleSystem.RawDerivationCode.apply rule children) =
      ReferenceCoinductiveRawDerivationCode.apply (readbackRuleCode rule)
        (readbackRawDerivationCodeList children) :=
  rfl

mutual
  @[simp] theorem readback_adapt_rawDerivationCode
      {signature : ReferenceCoinductiveSignature} :
      (code : ReferenceCoinductiveRawDerivationCode signature) →
      readbackRawDerivationCode (adaptRawDerivationCode code) = code
    | .apply rule children => by
        rw [adaptRawDerivationCode, readbackRawDerivationCode_apply,
          readback_adapt_ruleCode,
          readback_adapt_rawDerivationCodeList children]

  theorem readback_adapt_rawDerivationCodeList
      {signature : ReferenceCoinductiveSignature} :
      (codes : List (ReferenceCoinductiveRawDerivationCode signature)) →
      readbackRawDerivationCodeList (adaptRawDerivationCodeList codes) = codes
    | [] => rfl
    | head :: tail =>
        list_cons_exact (readback_adapt_rawDerivationCode head)
          (readback_adapt_rawDerivationCodeList tail)
end

mutual
  @[simp] theorem adapt_readback_rawDerivationCode
      {signature : ReferenceCoinductiveSignature} :
      (code : K1InfinityChecking.RawDerivationCode (adaptSignature signature)) →
      adaptRawDerivationCode (readbackRawDerivationCode code) = code
    | .apply rule children => by
        change K1InfinityRuleCode (adaptSignature signature) at rule
        rw [readbackRawDerivationCode_apply, adaptRawDerivationCode,
          adapt_readback_ruleCode,
          adapt_readback_rawDerivationCodeList children]

  theorem adapt_readback_rawDerivationCodeList
      {signature : ReferenceCoinductiveSignature} :
      (codes : List
        (K1InfinityChecking.RawDerivationCode (adaptSignature signature))) →
      adaptRawDerivationCodeList (readbackRawDerivationCodeList codes) = codes
    | [] => rfl
    | head :: tail =>
        list_cons_exact (adapt_readback_rawDerivationCode head)
          (adapt_readback_rawDerivationCodeList tail)
end

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.referenceToK1InfinityMorphism
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.k1InfinityToReferenceMorphism
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readback_adapt_rawDerivationCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_readback_rawDerivationCode
/- AXIOM_AUDIT_END -/
