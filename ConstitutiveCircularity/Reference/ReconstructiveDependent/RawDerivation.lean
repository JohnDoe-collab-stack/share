import ConstitutiveCircularity.Reference.ReconstructiveDependent.RawRuleCode
import ConstitutiveCircularity.Reference.ReconstructiveDependent.RawSyntax

/-!
# Independent derivations and executable checker

The checker is defined in the reference branch itself.  It checks every child,
retains their order, compares the exact conclusions with the calculated
premises, and only then constructs an indexed derivation.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

mutual
  inductive ReferenceDerivationList (signature : ReferenceSignature) :
      List (ReferenceJudgment signature) → Type
    | nil : ReferenceDerivationList signature []
    | cons {head : ReferenceJudgment signature}
        {tail : List (ReferenceJudgment signature)} :
        ReferenceDerivation signature head →
        ReferenceDerivationList signature tail →
        ReferenceDerivationList signature (head :: tail)

  inductive ReferenceDerivation (signature : ReferenceSignature) :
      ReferenceJudgment signature → Type
    | apply (rule : ReferenceRuleCode signature) :
        ReferenceDerivationList signature rule.premises →
        ReferenceDerivation signature rule.conclusion
end

inductive RawDerivationCode (signature : ReferenceSignature) : Type
  | apply : ReferenceRuleCode signature → List (RawDerivationCode signature) →
      RawDerivationCode signature

structure CheckedDerivation (signature : ReferenceSignature) : Type where
  judgment : ReferenceJudgment signature
  derivation : ReferenceDerivation signature judgment

structure CheckedDerivationList (signature : ReferenceSignature) : Type where
  judgments : List (ReferenceJudgment signature)
  derivations : ReferenceDerivationList signature judgments

def ReferenceDerivationList.transport
    {signature : ReferenceSignature}
    {left right : List (ReferenceJudgment signature)}
    (exact : left = right) :
    ReferenceDerivationList signature left →
      ReferenceDerivationList signature right :=
  exact ▸ id

def judgmentListEquality {signature : ReferenceSignature}
    (left right : List (ReferenceJudgment signature)) :
    Decidable (left = right) :=
  match left, right with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun exact => by cases exact)
  | _ :: _, [] => isFalse (fun exact => by cases exact)
  | leftHead :: leftTail, rightHead :: rightTail =>
      match referenceJudgmentEquality leftHead rightHead with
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

theorem judgmentListEquality_self {signature : ReferenceSignature}
    (judgments : List (ReferenceJudgment signature)) :
    judgmentListEquality judgments judgments = isTrue rfl := by
  induction judgments with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      unfold judgmentListEquality
      cases checked : referenceJudgmentEquality head head with
      | isFalse different => exact False.elim (different rfl)
      | isTrue headExact =>
          have headProofExact : headExact = rfl := Subsingleton.elim _ _
          cases headProofExact
          rw [inductionHypothesis]

mutual
  def encodeDerivationCode {signature : ReferenceSignature} :
      {judgment : ReferenceJudgment signature} →
      ReferenceDerivation signature judgment → RawDerivationCode signature
    | _, .apply rule premises =>
        .apply rule (encodeDerivationListCodes premises)

  def encodeDerivationListCodes {signature : ReferenceSignature} :
      {judgments : List (ReferenceJudgment signature)} →
      ReferenceDerivationList signature judgments →
      List (RawDerivationCode signature)
    | _, .nil => []
    | _, .cons head tail =>
        encodeDerivationCode head :: encodeDerivationListCodes tail
end

mutual
  def checkDerivation {signature : ReferenceSignature} :
      RawDerivationCode signature → Option (CheckedDerivation signature)
    | .apply rule children =>
        match checkDerivationList children with
        | none => none
        | some checked =>
            match judgmentListEquality checked.judgments rule.premises with
            | isFalse _ => none
            | isTrue exact =>
                some ⟨rule.conclusion,
                  .apply rule
                    (ReferenceDerivationList.transport exact
                      checked.derivations)⟩

  def checkDerivationList {signature : ReferenceSignature} :
      List (RawDerivationCode signature) →
        Option (CheckedDerivationList signature)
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
    {signature : ReferenceSignature}
    {left right : List (ReferenceJudgment signature)} (exact : left = right)
    (derivations : ReferenceDerivationList signature left) :
    encodeDerivationListCodes
        (ReferenceDerivationList.transport exact derivations) =
      encodeDerivationListCodes derivations := by
  cases exact
  rfl

theorem checkDerivation_encode
    {signature : ReferenceSignature}
    {judgment : ReferenceJudgment signature}
    (derivation : ReferenceDerivation signature judgment) :
    checkDerivation (encodeDerivationCode derivation) =
      some ⟨judgment, derivation⟩ := by
  refine ReferenceDerivation.rec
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
    {signature : ReferenceSignature}
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation code = some checked) :
    encodeDerivationCode checked.derivation = code := by
  refine RawDerivationCode.rec
    (motive_1 := fun sourceCode =>
      (returned : CheckedDerivation signature) →
      checkDerivation sourceCode = some returned →
        encodeDerivationCode returned.derivation = sourceCode)
    (motive_2 := fun sourceCodes =>
      (returned : CheckedDerivationList signature) →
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
    {signature : ReferenceSignature}
    (rule : ReferenceRuleCode signature)
    (children : List (RawDerivationCode signature))
    (checkedChildren : CheckedDerivationList signature)
    (childrenAccepted :
      checkDerivationList children = some checkedChildren)
    (different : checkedChildren.judgments ≠ rule.premises) :
    checkDerivation (.apply rule children) = none := by
  simp only [checkDerivation, childrenAccepted]
  cases judgmentListEquality checkedChildren.judgments rule.premises with
  | isFalse _ => rfl
  | isTrue exact => exact False.elim (different exact)

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceDerivationList
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.RawDerivationCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.CheckedDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.CheckedDerivationList
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceDerivationList.transport
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.judgmentListEquality
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeDerivationCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeDerivationListCodes
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.checkDerivation
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.checkDerivationList
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.checkDerivation_encode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.checkDerivation_some_encode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.premiseMismatch_rejected
/- AXIOM_AUDIT_END -/
