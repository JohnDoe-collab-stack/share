import ConstitutiveCircularity.Reference.ReconstructiveDependent.DerivationAdapter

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
namespace ReconstructiveDependent

open ConstitutiveSearch TheoryReconstruction

mutual
  def adaptCheckedRawDerivationCode {signature : ReferenceSignature} :
      (referenceRuleSystem signature).RawDerivationCode →
        K1pChecking.RawDerivationCode (adaptSignature signature)
    | .apply rule children =>
        .apply (adaptRuleCode rule)
          (adaptCheckedRawDerivationCodeList children)

  def adaptCheckedRawDerivationCodeList {signature : ReferenceSignature} :
      List ((referenceRuleSystem signature).RawDerivationCode) →
        List (K1pChecking.RawDerivationCode (adaptSignature signature))
    | [] => []
    | head :: tail =>
        adaptCheckedRawDerivationCode head ::
          adaptCheckedRawDerivationCodeList tail
end

mutual
  def readbackCheckedRawDerivationCode {signature : ReferenceSignature} :
      K1pChecking.RawDerivationCode (adaptSignature signature) →
        (referenceRuleSystem signature).RawDerivationCode
    | .apply rule children =>
        .apply (readbackRuleCode rule)
          (readbackCheckedRawDerivationCodeList children)

  def readbackCheckedRawDerivationCodeList {signature : ReferenceSignature} :
      List (K1pChecking.RawDerivationCode (adaptSignature signature)) →
        List ((referenceRuleSystem signature).RawDerivationCode)
    | [] => []
    | head :: tail =>
        readbackCheckedRawDerivationCode head ::
          readbackCheckedRawDerivationCodeList tail
end

mutual
  def toReferenceCheckedRawDerivationCode
      {signature : ReferenceSignature} :
      RawDerivationCode signature →
        (referenceRuleSystem signature).RawDerivationCode
    | .apply rule children =>
        .apply rule (toReferenceCheckedRawDerivationCodeList children)

  def toReferenceCheckedRawDerivationCodeList
      {signature : ReferenceSignature} :
      List (RawDerivationCode signature) →
        List ((referenceRuleSystem signature).RawDerivationCode)
    | [] => []
    | head :: tail =>
        toReferenceCheckedRawDerivationCode head ::
          toReferenceCheckedRawDerivationCodeList tail
end

mutual
  def fromReferenceCheckedRawDerivationCode
      {signature : ReferenceSignature} :
      (referenceRuleSystem signature).RawDerivationCode →
        RawDerivationCode signature
    | .apply rule children =>
        .apply rule (fromReferenceCheckedRawDerivationCodeList children)

  def fromReferenceCheckedRawDerivationCodeList
      {signature : ReferenceSignature} :
      List ((referenceRuleSystem signature).RawDerivationCode) →
        List (RawDerivationCode signature)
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
  theorem encode_referenceToK1p
      {signature : ReferenceSignature}
      {judgment : ReferenceJudgment signature}
      (derivation :
        (referenceRuleSystem signature).Derivation judgment) :
      (k1pRuleSystem (adaptSignature signature)).encodeDerivationCode
          ((referenceToK1pMorphism signature).mapDerivation derivation) =
        adaptCheckedRawDerivationCode
          ((referenceRuleSystem signature).encodeDerivationCode derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun _ derivations =>
        (k1pRuleSystem (adaptSignature signature)).encodeDerivationListCodes
            ((referenceToK1pMorphism signature).mapDerivationList derivations) =
          adaptCheckedRawDerivationCodeList
            ((referenceRuleSystem signature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        (k1pRuleSystem (adaptSignature signature)).encodeDerivationCode
            ((referenceToK1pMorphism signature).mapDerivation oneDerivation) =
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
        (k1pRuleSystem (adaptSignature signature)).encodeDerivationListCodes_transport
          ((referenceToK1pMorphism signature).premisesExact rule)
          ((referenceToK1pMorphism signature).mapDerivationList premises)
      rcases rule with ⟨rule, accepted⟩
      change ReferenceRuleCode signature at rule
      simp only [TheoryMorphism.mapDerivation]
      rw [encodeDerivationCode_transport]
      unfold CheckedRuleSystem.encodeDerivationCode
      rw [transportExact]
      simp only [CheckedRuleSystem.encodeRule,
        referenceToK1pMorphism, K1pChecking.acceptedRule]
      unfold adaptCheckedRawDerivationCode
      congr 1

  theorem encode_k1pToReference
      {signature : ReferenceSignature}
      {judgment : K1pJudgment (adaptSignature signature)}
      (derivation : K1pChecking.Derivation (adaptSignature signature) judgment) :
      (referenceRuleSystem signature).encodeDerivationCode
          ((k1pToReferenceMorphism signature).mapDerivation derivation) =
        readbackCheckedRawDerivationCode
          ((k1pRuleSystem (adaptSignature signature)).encodeDerivationCode
            derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun _ derivations =>
        (referenceRuleSystem signature).encodeDerivationListCodes
            ((k1pToReferenceMorphism signature).mapDerivationList derivations) =
          readbackCheckedRawDerivationCodeList
            ((k1pRuleSystem (adaptSignature signature)).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        (referenceRuleSystem signature).encodeDerivationCode
            ((k1pToReferenceMorphism signature).mapDerivation oneDerivation) =
          readbackCheckedRawDerivationCode
            ((k1pRuleSystem (adaptSignature signature)).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      have transportExact :=
        (referenceRuleSystem signature).encodeDerivationListCodes_transport
          ((k1pToReferenceMorphism signature).premisesExact rule)
          ((k1pToReferenceMorphism signature).mapDerivationList premises)
      rcases rule with ⟨rule, accepted⟩
      change K1pRuleCode (adaptSignature signature) at rule
      simp only [TheoryMorphism.mapDerivation]
      rw [encodeDerivationCode_transport]
      unfold CheckedRuleSystem.encodeDerivationCode
      rw [transportExact]
      simp only [CheckedRuleSystem.encodeRule,
        k1pToReferenceMorphism, acceptedReferenceRule]
      unfold readbackCheckedRawDerivationCode
      congr 1
end

mutual
  theorem encode_toCheckedDerivation
      {signature : ReferenceSignature}
      {judgment : ReferenceJudgment signature}
      (derivation : ReferenceDerivation signature judgment) :
      (referenceRuleSystem signature).encodeDerivationCode
          (toCheckedDerivation derivation) =
        toReferenceCheckedRawDerivationCode
          (encodeDerivationCode derivation) := by
    refine ReferenceDerivation.rec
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
      {signature : ReferenceSignature}
      {judgment : ReferenceJudgment signature}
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
      change ReferenceRuleCode signature at rule
      unfold fromCheckedDerivation
      unfold fromReferenceCheckedRawDerivationCode
      unfold referenceRuleSystem at premises premisesExact accepted
      simp only [CheckedRuleSystem.encodeDerivationCode,
        CheckedRuleSystem.encodeRule, encodeDerivationCode]
      exact congrArg (RawDerivationCode.apply rule) premisesExact
end


mutual
  theorem adaptCheckedRaw_toReferenceCheckedRaw
      {signature : ReferenceSignature} (code : RawDerivationCode signature) :
      adaptCheckedRawDerivationCode
          (toReferenceCheckedRawDerivationCode code) =
        adaptRawDerivationCode code := by
    refine RawDerivationCode.rec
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
      {signature : ReferenceSignature}
      (code : K1pChecking.RawDerivationCode (adaptSignature signature)) :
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
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    (k1pRuleSystem (adaptSignature signature)).encodeDerivationCode
        (adaptDerivation derivation) =
      adaptRawDerivationCode (encodeDerivationCode derivation) := by
  unfold adaptDerivation
  have first := encode_referenceToK1p (toCheckedDerivation derivation)
  have second := congrArg adaptCheckedRawDerivationCode
    (encode_toCheckedDerivation derivation)
  exact first.trans (second.trans (adaptCheckedRaw_toReferenceCheckedRaw _))

theorem encode_readbackDerivation
    {signature : ReferenceSignature}
    {judgment : K1pJudgment (adaptSignature signature)}
    (derivation : K1pChecking.Derivation (adaptSignature signature) judgment) :
    encodeDerivationCode (readbackDerivation derivation) =
      readbackRawDerivationCode
        ((k1pRuleSystem (adaptSignature signature)).encodeDerivationCode
          derivation) := by
  unfold readbackDerivation
  have first := encode_fromCheckedDerivation
    ((k1pToReferenceMorphism signature).mapDerivation derivation)
  have second := congrArg fromReferenceCheckedRawDerivationCode
    (encode_k1pToReference derivation)
  exact first.trans
    (second.trans (fromReferenceCheckedRaw_readbackCheckedRaw _))

def referenceAccepted {signature : ReferenceSignature}
    (code : RawDerivationCode signature) : Bool :=
  (checkDerivation code).isSome

def k1pAccepted {signature : ReferenceSignature}
    (code : K1pChecking.RawDerivationCode (adaptSignature signature)) : Bool :=
  (K1pChecking.checkDerivation (adaptSignature signature) code).isSome

theorem checkerAcceptance_commutes {signature : ReferenceSignature}
    (code : RawDerivationCode signature) :
    k1pAccepted (adaptRawDerivationCode code) = referenceAccepted code := by
  cases sourceExact : checkDerivation code with
  | some checked =>
      have codeExact := checkDerivation_some_encode
        code checked sourceExact
      have targetExact := K1pChecking.checkDerivation_encode
        (adaptSignature signature) (adaptDerivation checked.derivation)
      rw [encode_adaptDerivation, codeExact] at targetExact
      unfold k1pAccepted referenceAccepted
      rw [sourceExact, targetExact]
      rfl
  | none =>
      cases targetExact : K1pChecking.checkDerivation
          (adaptSignature signature) (adaptRawDerivationCode code) with
      | none =>
          unfold k1pAccepted referenceAccepted
          rw [sourceExact, targetExact]
          rfl
      | some checked =>
          have targetCodeExact :=
            K1pChecking.acceptedDerivation_returns_receivedCode
              (adaptSignature signature) (adaptRawDerivationCode code)
                checked targetExact
          have sourceAccepted := checkDerivation_encode
            (readbackDerivation checked.derivation)
          rw [encode_readbackDerivation, targetCodeExact,
            readback_adapt_rawDerivationCode] at sourceAccepted
          rw [sourceExact] at sourceAccepted
          contradiction

theorem checkerAcceptance_readback_commutes
    {signature : ReferenceSignature}
    (code : K1pChecking.RawDerivationCode (adaptSignature signature)) :
    referenceAccepted (readbackRawDerivationCode code) = k1pAccepted code := by
  have forward := checkerAcceptance_commutes
    (signature := signature) (readbackRawDerivationCode code)
  rw [adapt_readback_rawDerivationCode] at forward
  exact forward.symm

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeDerivationCode_transport
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encode_referenceToK1p
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encode_k1pToReference
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encode_toCheckedDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encode_fromCheckedDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptCheckedRaw_toReferenceCheckedRaw
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.fromReferenceCheckedRaw_readbackCheckedRaw
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encode_adaptDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encode_readbackDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.checkerAcceptance_commutes
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.checkerAcceptance_readback_commutes
/- AXIOM_AUDIT_END -/
