import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.RawRuleCode
import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.RawSyntax

/-!
# Independent derivations and executable checker

The checker is defined in the reference branch itself.  It checks every child,
retains their order, compares the exact conclusions with the calculated
premises, and only then constructs an indexed derivation.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

mutual
  inductive ReferenceCoinductiveDerivationList (signature : ReferenceCoinductiveSignature) :
      List (ReferenceCoinductiveJudgment signature) → Type
    | nil : ReferenceCoinductiveDerivationList signature []
    | cons {head : ReferenceCoinductiveJudgment signature}
        {tail : List (ReferenceCoinductiveJudgment signature)} :
        ReferenceCoinductiveDerivation signature head →
        ReferenceCoinductiveDerivationList signature tail →
        ReferenceCoinductiveDerivationList signature (head :: tail)

  inductive ReferenceCoinductiveDerivation (signature : ReferenceCoinductiveSignature) :
      ReferenceCoinductiveJudgment signature → Type
    | apply (rule : ReferenceCoinductiveRuleCode signature) :
        ReferenceCoinductiveDerivationList signature rule.premises →
        ReferenceCoinductiveDerivation signature rule.conclusion
end

inductive ReferenceCoinductiveRawDerivationCode (signature : ReferenceCoinductiveSignature) : Type
  | apply : ReferenceCoinductiveRuleCode signature → List (ReferenceCoinductiveRawDerivationCode signature) →
      ReferenceCoinductiveRawDerivationCode signature

structure ReferenceCoinductiveCheckedDerivation (signature : ReferenceCoinductiveSignature) : Type where
  judgment : ReferenceCoinductiveJudgment signature
  derivation : ReferenceCoinductiveDerivation signature judgment

structure ReferenceCoinductiveCheckedDerivationList (signature : ReferenceCoinductiveSignature) : Type where
  judgments : List (ReferenceCoinductiveJudgment signature)
  derivations : ReferenceCoinductiveDerivationList signature judgments

def ReferenceCoinductiveDerivationList.transport
    {signature : ReferenceCoinductiveSignature}
    {left right : List (ReferenceCoinductiveJudgment signature)}
    (exact : left = right) :
    ReferenceCoinductiveDerivationList signature left →
      ReferenceCoinductiveDerivationList signature right :=
  exact ▸ id

def judgmentListEquality {signature : ReferenceCoinductiveSignature}
    (left right : List (ReferenceCoinductiveJudgment signature)) :
    Decidable (left = right) :=
  match left, right with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun exact => by cases exact)
  | _ :: _, [] => isFalse (fun exact => by cases exact)
  | leftHead :: leftTail, rightHead :: rightTail =>
      match referenceCoinductiveJudgmentEquality leftHead rightHead with
      | isFalse different => isFalse (fun exact => by
          cases exact
          exact different rfl)
      | isTrue headExact =>
          match judgmentListEquality leftTail rightTail with
          | isFalse different => isFalse (fun exact => by
              cases exact
              exact different rfl)
          | isTrue tailExact => isTrue (by
              cases headExact
              cases tailExact
              rfl)

theorem judgmentListEquality_self {signature : ReferenceCoinductiveSignature}
    (judgments : List (ReferenceCoinductiveJudgment signature)) :
    judgmentListEquality judgments judgments = isTrue rfl := by
  induction judgments with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      unfold judgmentListEquality
      cases checked : referenceCoinductiveJudgmentEquality head head with
      | isFalse different => exact False.elim (different rfl)
      | isTrue headExact =>
          have headProofExact : headExact = rfl := Subsingleton.elim _ _
          cases headProofExact
          rw [inductionHypothesis]

mutual
  def encodeDerivationCode {signature : ReferenceCoinductiveSignature} :
      {judgment : ReferenceCoinductiveJudgment signature} →
      ReferenceCoinductiveDerivation signature judgment → ReferenceCoinductiveRawDerivationCode signature
    | _, .apply rule premises =>
        .apply rule (encodeDerivationListCodes premises)

  def encodeDerivationListCodes {signature : ReferenceCoinductiveSignature} :
      {judgments : List (ReferenceCoinductiveJudgment signature)} →
      ReferenceCoinductiveDerivationList signature judgments →
      List (ReferenceCoinductiveRawDerivationCode signature)
    | _, .nil => []
    | _, .cons head tail =>
        encodeDerivationCode head :: encodeDerivationListCodes tail
end

mutual
  def checkDerivation {signature : ReferenceCoinductiveSignature} :
      ReferenceCoinductiveRawDerivationCode signature → Option (ReferenceCoinductiveCheckedDerivation signature)
    | .apply rule children =>
        match checkDerivationList children with
        | none => none
        | some checked =>
            match judgmentListEquality checked.judgments rule.premises with
            | isFalse _ => none
            | isTrue exact =>
                some ⟨rule.conclusion,
                  .apply rule
                    (ReferenceCoinductiveDerivationList.transport exact
                      checked.derivations)⟩

  def checkDerivationList {signature : ReferenceCoinductiveSignature} :
      List (ReferenceCoinductiveRawDerivationCode signature) →
        Option (ReferenceCoinductiveCheckedDerivationList signature)
    | [] => some ⟨[], .nil⟩
    | head :: tail =>
        match checkDerivation head with
        | none => none
        | some checkedHead =>
            match checkDerivationList tail with
            | none => none
            | some checkedTail =>
                some ⟨checkedHead.judgment :: checkedTail.judgments,
                  .cons checkedHead.derivation checkedTail.derivations⟩
end

theorem encodeDerivationListCodes_transport
    {signature : ReferenceCoinductiveSignature}
    {left right : List (ReferenceCoinductiveJudgment signature)} (exact : left = right)
    (derivations : ReferenceCoinductiveDerivationList signature left) :
    encodeDerivationListCodes
        (ReferenceCoinductiveDerivationList.transport exact derivations) =
      encodeDerivationListCodes derivations := by
  cases exact
  rfl

theorem checkDerivation_encode
    {signature : ReferenceCoinductiveSignature}
    {judgment : ReferenceCoinductiveJudgment signature}
    (derivation : ReferenceCoinductiveDerivation signature judgment) :
    checkDerivation (encodeDerivationCode derivation) =
      some ⟨judgment, derivation⟩ := by
  refine ReferenceCoinductiveDerivation.rec
    (motive_1 := fun judgments derivations =>
      checkDerivationList (encodeDerivationListCodes derivations) =
        some ⟨judgments, derivations⟩)
    (motive_2 := fun oneJudgment oneDerivation =>
      checkDerivation (encodeDerivationCode oneDerivation) =
        some ⟨oneJudgment, oneDerivation⟩)
    ?_ ?_ ?_ derivation
  · rfl
  · intro _ _ head tail headExact tailExact
    simp only [encodeDerivationListCodes, checkDerivationList]
    rw [headExact, tailExact]
  · intro rule premises premisesExact
    simp only [encodeDerivationCode, checkDerivation]
    rw [premisesExact]
    simp only
    rw [judgmentListEquality_self]
    rfl

theorem checkDerivation_some_encode
    {signature : ReferenceCoinductiveSignature}
    (code : ReferenceCoinductiveRawDerivationCode signature)
    (checked : ReferenceCoinductiveCheckedDerivation signature)
    (accepted : checkDerivation code = some checked) :
    encodeDerivationCode checked.derivation = code := by
  refine ReferenceCoinductiveRawDerivationCode.rec
    (motive_1 := fun sourceCode =>
      (returned : ReferenceCoinductiveCheckedDerivation signature) →
      checkDerivation sourceCode = some returned →
        encodeDerivationCode returned.derivation = sourceCode)
    (motive_2 := fun sourceCodes =>
      (returned : ReferenceCoinductiveCheckedDerivationList signature) →
      checkDerivationList sourceCodes = some returned →
        encodeDerivationListCodes returned.derivations = sourceCodes)
    ?_ ?_ ?_ code checked accepted
  · intro rule children childrenHypothesis returned returnedExact
    simp only [checkDerivation] at returnedExact
    cases childrenAccepted : checkDerivationList children with
    | none =>
        rw [childrenAccepted] at returnedExact
        contradiction
    | some checkedChildren =>
        rw [childrenAccepted] at returnedExact
        simp only at returnedExact
        cases premisesChecked : judgmentListEquality
            checkedChildren.judgments rule.premises with
        | isFalse _ =>
            rw [premisesChecked] at returnedExact
            contradiction
        | isTrue exact =>
            rw [premisesChecked] at returnedExact
            cases returnedExact
            simp only [encodeDerivationCode]
            rw [encodeDerivationListCodes_transport]
            rw [childrenHypothesis checkedChildren childrenAccepted]
  · intro returned returnedExact
    simp only [checkDerivationList] at returnedExact
    cases returnedExact
    rfl
  · intro head tail headHypothesis tailHypothesis returned returnedExact
    simp only [checkDerivationList] at returnedExact
    cases headAccepted : checkDerivation head with
    | none =>
        rw [headAccepted] at returnedExact
        contradiction
    | some checkedHead =>
        cases tailAccepted : checkDerivationList tail with
        | none =>
            rw [headAccepted, tailAccepted] at returnedExact
            contradiction
        | some checkedTail =>
            rw [headAccepted, tailAccepted] at returnedExact
            simp only at returnedExact
            cases returnedExact
            simp only [encodeDerivationListCodes]
            rw [headHypothesis checkedHead headAccepted]
            rw [tailHypothesis checkedTail tailAccepted]

theorem premiseMismatch_rejected
    {signature : ReferenceCoinductiveSignature}
    (rule : ReferenceCoinductiveRuleCode signature)
    (children : List (ReferenceCoinductiveRawDerivationCode signature))
    (checkedChildren : ReferenceCoinductiveCheckedDerivationList signature)
    (childrenAccepted :
      checkDerivationList children = some checkedChildren)
    (different : checkedChildren.judgments ≠ rule.premises) :
    checkDerivation (.apply rule children) = none := by
  simp only [checkDerivation, childrenAccepted]
  cases judgmentListEquality checkedChildren.judgments rule.premises with
  | isFalse _ => rfl
  | isTrue exact => exact False.elim (different exact)

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveDerivationList
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRawDerivationCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveCheckedDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveCheckedDerivationList
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveDerivationList.transport
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.judgmentListEquality
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeDerivationCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeDerivationListCodes
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.checkDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.checkDerivationList
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.checkDerivation_encode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.checkDerivation_some_encode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.premiseMismatch_rejected
/- AXIOM_AUDIT_END -/
