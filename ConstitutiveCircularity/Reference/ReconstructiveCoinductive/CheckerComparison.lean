import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.DerivationAdapter

/-!
# Commutation of the two executable checkers

The checkers use distinct raw-code and derivation types.  Their observable
acceptance result nevertheless agrees on every raw reference tree.  The proof
uses the code returned by each successful checker and the exact inverse on raw
trees; it does not rerun or postulate a source derivation.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

mutual
  def adaptCheckedRawDerivationCode {signature : ReferenceCoinductiveSignature} :
      (referenceRuleSystem signature).RawDerivationCode →
        K1InfinityChecking.RawDerivationCode (adaptSignature signature)
    | .apply rule children =>
        .apply (adaptRuleCode rule)
          (adaptCheckedRawDerivationCodeList children)

  def adaptCheckedRawDerivationCodeList {signature : ReferenceCoinductiveSignature} :
      List ((referenceRuleSystem signature).RawDerivationCode) →
        List (K1InfinityChecking.RawDerivationCode (adaptSignature signature))
    | [] => []
    | head :: tail =>
        adaptCheckedRawDerivationCode head ::
          adaptCheckedRawDerivationCodeList tail
end

mutual
  def readbackCheckedRawDerivationCode {signature : ReferenceCoinductiveSignature} :
      K1InfinityChecking.RawDerivationCode (adaptSignature signature) →
        (referenceRuleSystem signature).RawDerivationCode
    | .apply rule children =>
        .apply (readbackRuleCode rule)
          (readbackCheckedRawDerivationCodeList children)

  def readbackCheckedRawDerivationCodeList {signature : ReferenceCoinductiveSignature} :
      List (K1InfinityChecking.RawDerivationCode (adaptSignature signature)) →
        List ((referenceRuleSystem signature).RawDerivationCode)
    | [] => []
    | head :: tail =>
        readbackCheckedRawDerivationCode head ::
          readbackCheckedRawDerivationCodeList tail
end

mutual
  def toReferenceCheckedRawDerivationCode
      {signature : ReferenceCoinductiveSignature} :
      ReferenceCoinductiveRawDerivationCode signature →
        (referenceRuleSystem signature).RawDerivationCode
    | .apply rule children =>
        .apply rule (toReferenceCheckedRawDerivationCodeList children)

  def toReferenceCheckedRawDerivationCodeList
      {signature : ReferenceCoinductiveSignature} :
      List (ReferenceCoinductiveRawDerivationCode signature) →
        List ((referenceRuleSystem signature).RawDerivationCode)
    | [] => []
    | head :: tail =>
        toReferenceCheckedRawDerivationCode head ::
          toReferenceCheckedRawDerivationCodeList tail
end

mutual
  def fromReferenceCheckedRawDerivationCode
      {signature : ReferenceCoinductiveSignature} :
      (referenceRuleSystem signature).RawDerivationCode →
        ReferenceCoinductiveRawDerivationCode signature
    | .apply rule children =>
        .apply rule (fromReferenceCheckedRawDerivationCodeList children)

  def fromReferenceCheckedRawDerivationCodeList
      {signature : ReferenceCoinductiveSignature} :
      List ((referenceRuleSystem signature).RawDerivationCode) →
        List (ReferenceCoinductiveRawDerivationCode signature)
    | [] => []
    | head :: tail =>
        fromReferenceCheckedRawDerivationCode head ::
          fromReferenceCheckedRawDerivationCodeList tail
end

theorem encodeDerivationCode_transport
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : Judgment} (exact : left = right)
    (derivation : system.Derivation left) :
    system.encodeDerivationCode
        (TheoryMorphism.transportDerivation exact derivation) =
      system.encodeDerivationCode derivation := by
  cases exact
  rfl

mutual
  theorem encode_referenceToK1Infinity
      {signature : ReferenceCoinductiveSignature}
      {judgment : ReferenceCoinductiveJudgment signature}
      (derivation :
        (referenceRuleSystem signature).Derivation judgment) :
      (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode
          ((referenceToK1InfinityMorphism signature).mapDerivation derivation) =
        adaptCheckedRawDerivationCode
          ((referenceRuleSystem signature).encodeDerivationCode derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun _ derivations =>
        (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationListCodes
            ((referenceToK1InfinityMorphism signature).mapDerivationList derivations) =
          adaptCheckedRawDerivationCodeList
            ((referenceRuleSystem signature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode
            ((referenceToK1InfinityMorphism signature).mapDerivation oneDerivation) =
          adaptCheckedRawDerivationCode
            ((referenceRuleSystem signature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      have transportExact :=
        (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationListCodes_transport
          ((referenceToK1InfinityMorphism signature).premisesExact rule)
          ((referenceToK1InfinityMorphism signature).mapDerivationList premises)
      rcases rule with ⟨rule, accepted⟩
      change ReferenceCoinductiveRuleCode signature at rule
      simp only [TheoryMorphism.mapDerivation]
      rw [encodeDerivationCode_transport]
      unfold CheckedRuleSystem.encodeDerivationCode
      rw [transportExact]
      simp only [CheckedRuleSystem.encodeRule,
        referenceToK1InfinityMorphism, K1InfinityChecking.acceptedRule]
      unfold adaptCheckedRawDerivationCode
      congr 1

  theorem encode_k1InfinityToReference
      {signature : ReferenceCoinductiveSignature}
      {judgment : K1InfinityJudgment (adaptSignature signature)}
      (derivation : K1InfinityChecking.Derivation (adaptSignature signature) judgment) :
      (referenceRuleSystem signature).encodeDerivationCode
          ((k1InfinityToReferenceMorphism signature).mapDerivation derivation) =
        readbackCheckedRawDerivationCode
          ((k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode
            derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun _ derivations =>
        (referenceRuleSystem signature).encodeDerivationListCodes
            ((k1InfinityToReferenceMorphism signature).mapDerivationList derivations) =
          readbackCheckedRawDerivationCodeList
            ((k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        (referenceRuleSystem signature).encodeDerivationCode
            ((k1InfinityToReferenceMorphism signature).mapDerivation oneDerivation) =
          readbackCheckedRawDerivationCode
            ((k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      have transportExact :=
        (referenceRuleSystem signature).encodeDerivationListCodes_transport
          ((k1InfinityToReferenceMorphism signature).premisesExact rule)
          ((k1InfinityToReferenceMorphism signature).mapDerivationList premises)
      rcases rule with ⟨rule, accepted⟩
      change K1InfinityRuleCode (adaptSignature signature) at rule
      simp only [TheoryMorphism.mapDerivation]
      rw [encodeDerivationCode_transport]
      unfold CheckedRuleSystem.encodeDerivationCode
      rw [transportExact]
      simp only [CheckedRuleSystem.encodeRule,
        k1InfinityToReferenceMorphism, acceptedReferenceRule]
      unfold readbackCheckedRawDerivationCode
      congr 1
end

mutual
  theorem encode_toCheckedDerivation
      {signature : ReferenceCoinductiveSignature}
      {judgment : ReferenceCoinductiveJudgment signature}
      (derivation : ReferenceCoinductiveDerivation signature judgment) :
      (referenceRuleSystem signature).encodeDerivationCode
          (toCheckedDerivation derivation) =
        toReferenceCheckedRawDerivationCode
          (encodeDerivationCode derivation) := by
    refine ReferenceCoinductiveDerivation.rec
      (motive_1 := fun _ derivations =>
        (referenceRuleSystem signature).encodeDerivationListCodes
            (toCheckedDerivationList derivations) =
          toReferenceCheckedRawDerivationCodeList
            (encodeDerivationListCodes derivations))
      (motive_2 := fun _ oneDerivation =>
        (referenceRuleSystem signature).encodeDerivationCode
            (toCheckedDerivation oneDerivation) =
          toReferenceCheckedRawDerivationCode
            (encodeDerivationCode oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      unfold toCheckedDerivation
      unfold encodeDerivationCode
      unfold toReferenceCheckedRawDerivationCode
      unfold referenceRuleSystem acceptedReferenceRule
      simp only [CheckedRuleSystem.encodeDerivationCode,
        CheckedRuleSystem.encodeRule]
      change CheckedRuleSystem.RawDerivationCode.apply rule
          ((referenceRuleSystem signature).encodeDerivationListCodes
            (toCheckedDerivationList premises)) =
        CheckedRuleSystem.RawDerivationCode.apply rule
          (toReferenceCheckedRawDerivationCodeList
            (encodeDerivationListCodes premises))
      exact congrArg (CheckedRuleSystem.RawDerivationCode.apply rule)
        premisesExact

  theorem encode_fromCheckedDerivation
      {signature : ReferenceCoinductiveSignature}
      {judgment : ReferenceCoinductiveJudgment signature}
      (derivation :
        (referenceRuleSystem signature).Derivation judgment) :
      encodeDerivationCode (fromCheckedDerivation derivation) =
        fromReferenceCheckedRawDerivationCode
          ((referenceRuleSystem signature).encodeDerivationCode derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun _ derivations =>
        encodeDerivationListCodes (fromCheckedDerivationList derivations) =
          fromReferenceCheckedRawDerivationCodeList
            ((referenceRuleSystem signature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        encodeDerivationCode (fromCheckedDerivation oneDerivation) =
          fromReferenceCheckedRawDerivationCode
            ((referenceRuleSystem signature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      rcases rule with ⟨rule, accepted⟩
      change ReferenceCoinductiveRuleCode signature at rule
      unfold fromCheckedDerivation
      unfold fromReferenceCheckedRawDerivationCode
      unfold referenceRuleSystem at premises premisesExact accepted
      simp only [CheckedRuleSystem.encodeDerivationCode,
        CheckedRuleSystem.encodeRule, encodeDerivationCode]
      exact congrArg (ReferenceCoinductiveRawDerivationCode.apply rule) premisesExact
end


mutual
  theorem adaptCheckedRaw_toReferenceCheckedRaw
      {signature : ReferenceCoinductiveSignature} (code : ReferenceCoinductiveRawDerivationCode signature) :
      adaptCheckedRawDerivationCode
          (toReferenceCheckedRawDerivationCode code) =
        adaptRawDerivationCode code := by
    refine ReferenceCoinductiveRawDerivationCode.rec
      (motive_1 := fun code =>
        adaptCheckedRawDerivationCode
            (toReferenceCheckedRawDerivationCode code) =
          adaptRawDerivationCode code)
      (motive_2 := fun codes =>
        adaptCheckedRawDerivationCodeList
            (toReferenceCheckedRawDerivationCodeList codes) =
          adaptRawDerivationCodeList codes)
      ?_ ?_ ?_ code
    · intro rule children childrenExact
      unfold toReferenceCheckedRawDerivationCode
      unfold adaptCheckedRawDerivationCode adaptRawDerivationCode
      rw [childrenExact]
    · rfl
    · intro head tail headExact tailExact
      exact list_cons_exact headExact tailExact

  theorem fromReferenceCheckedRaw_readbackCheckedRaw
      {signature : ReferenceCoinductiveSignature}
      (code : K1InfinityChecking.RawDerivationCode (adaptSignature signature)) :
      fromReferenceCheckedRawDerivationCode
          (readbackCheckedRawDerivationCode code) =
        readbackRawDerivationCode code := by
    refine CheckedRuleSystem.RawDerivationCode.rec
      (motive_1 := fun code =>
        fromReferenceCheckedRawDerivationCode
            (readbackCheckedRawDerivationCode code) =
          readbackRawDerivationCode code)
      (motive_2 := fun codes =>
        fromReferenceCheckedRawDerivationCodeList
            (readbackCheckedRawDerivationCodeList codes) =
          readbackRawDerivationCodeList codes)
      ?_ ?_ ?_ code
    · intro rule children childrenExact
      unfold readbackCheckedRawDerivationCode
      unfold fromReferenceCheckedRawDerivationCode readbackRawDerivationCode
      rw [childrenExact]
    · rfl
    · intro head tail headExact tailExact
      exact list_cons_exact headExact tailExact
end

theorem encode_adaptDerivation
    {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation : ReferenceCoinductiveDerivation signature judgment) :
    (k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode
        (adaptDerivation derivation) =
      adaptRawDerivationCode (encodeDerivationCode derivation) := by
  unfold adaptDerivation
  have first := encode_referenceToK1Infinity (toCheckedDerivation derivation)
  have second := congrArg adaptCheckedRawDerivationCode
    (encode_toCheckedDerivation derivation)
  exact first.trans (second.trans (adaptCheckedRaw_toReferenceCheckedRaw _))

theorem encode_readbackDerivation
    {signature : ReferenceCoinductiveSignature}
    {judgment : K1InfinityJudgment (adaptSignature signature)}
    (derivation : K1InfinityChecking.Derivation (adaptSignature signature) judgment) :
    encodeDerivationCode (readbackDerivation derivation) =
      readbackRawDerivationCode
        ((k1InfinityRuleSystem (adaptSignature signature)).encodeDerivationCode
          derivation) := by
  unfold readbackDerivation
  have first := encode_fromCheckedDerivation
    ((k1InfinityToReferenceMorphism signature).mapDerivation derivation)
  have second := congrArg fromReferenceCheckedRawDerivationCode
    (encode_k1InfinityToReference derivation)
  exact first.trans
    (second.trans (fromReferenceCheckedRaw_readbackCheckedRaw _))

def referenceAccepted {signature : ReferenceCoinductiveSignature}
    (code : ReferenceCoinductiveRawDerivationCode signature) : Bool :=
  (checkDerivation code).isSome

def k1InfinityAccepted {signature : ReferenceCoinductiveSignature}
    (code : K1InfinityChecking.RawDerivationCode (adaptSignature signature)) : Bool :=
  (K1InfinityChecking.checkDerivation (adaptSignature signature) code).isSome

theorem checkerAcceptance_commutes {signature : ReferenceCoinductiveSignature}
    (code : ReferenceCoinductiveRawDerivationCode signature) :
    k1InfinityAccepted (adaptRawDerivationCode code) = referenceAccepted code := by
  cases sourceExact : checkDerivation code with
  | some checked =>
      have codeExact := checkDerivation_some_encode
        code checked sourceExact
      have targetExact := K1InfinityChecking.checkDerivation_encode
        (adaptSignature signature) (adaptDerivation checked.derivation)
      rw [encode_adaptDerivation, codeExact] at targetExact
      unfold k1InfinityAccepted referenceAccepted
      rw [sourceExact, targetExact]
      rfl
  | none =>
      cases targetExact : K1InfinityChecking.checkDerivation
          (adaptSignature signature) (adaptRawDerivationCode code) with
      | none =>
          unfold k1InfinityAccepted referenceAccepted
          rw [sourceExact, targetExact]
          rfl
      | some checked =>
          have targetCodeExact :=
            K1InfinityChecking.acceptedDerivation_returns_receivedCode
              (adaptSignature signature) (adaptRawDerivationCode code)
                checked targetExact
          have sourceAccepted := checkDerivation_encode
            (readbackDerivation checked.derivation)
          rw [encode_readbackDerivation, targetCodeExact,
            readback_adapt_rawDerivationCode] at sourceAccepted
          rw [sourceExact] at sourceAccepted
          contradiction

theorem checkerAcceptance_readback_commutes
    {signature : ReferenceCoinductiveSignature}
    (code : K1InfinityChecking.RawDerivationCode (adaptSignature signature)) :
    referenceAccepted (readbackRawDerivationCode code) = k1InfinityAccepted code := by
  have forward := checkerAcceptance_commutes
    (signature := signature) (readbackRawDerivationCode code)
  rw [adapt_readback_rawDerivationCode] at forward
  exact forward.symm

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeDerivationCode_transport
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encode_referenceToK1Infinity
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encode_k1InfinityToReference
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encode_toCheckedDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encode_fromCheckedDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptCheckedRaw_toReferenceCheckedRaw
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.fromReferenceCheckedRaw_readbackCheckedRaw
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encode_adaptDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encode_readbackDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.checkerAcceptance_commutes
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.checkerAcceptance_readback_commutes
/- AXIOM_AUDIT_END -/
