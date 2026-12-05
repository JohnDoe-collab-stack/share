import ConstitutiveCircularity.Theory.Core.Derivation

/-!
# Executable checking of finitary derivation codes

The checker recursively verifies every child, preserves their order, checks
the exact list of conclusions against the accepted rule premises, and only
then constructs the indexed derivation.
-/

namespace CheckedRuleSystem

variable {Judgment : Type} (system : CheckedRuleSystem Judgment)

inductive RawDerivationCode : Type
  | apply : system.RawRuleCode → List RawDerivationCode → RawDerivationCode

def judgmentListEquality (left right : List Judgment) : Decidable (left = right) :=
  match left, right with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun exact => by cases exact)
  | _ :: _, [] => isFalse (fun exact => by cases exact)
  | leftHead :: leftTail, rightHead :: rightTail =>
      match system.judgmentEquality leftHead rightHead with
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

theorem judgmentListEquality_self (judgments : List Judgment) :
    system.judgmentListEquality judgments judgments = isTrue rfl := by
  induction judgments with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      unfold judgmentListEquality
      cases checked : system.judgmentEquality head head with
      | isFalse different => exact False.elim (different rfl)
      | isTrue headExact =>
          have headProofExact : headExact = rfl := Subsingleton.elim _ _
          cases headProofExact
          rw [inductionHypothesis]

mutual
  def encodeDerivationCode :
      {judgment : Judgment} → system.Derivation judgment →
        system.RawDerivationCode
    | _, .apply rule premises =>
        .apply (system.encodeRule rule)
          (encodeDerivationListCodes premises)

  def encodeDerivationListCodes :
      {judgments : List Judgment} → system.DerivationList judgments →
        List system.RawDerivationCode
    | _, .nil => []
    | _, .cons head tail =>
        encodeDerivationCode head :: encodeDerivationListCodes tail
end

mutual
  def checkDerivation :
      system.RawDerivationCode → Option system.CheckedDerivation
    | .apply rawRule children =>
        match system.checkRule rawRule with
        | none => none
        | some rule =>
            match checkDerivationList children with
            | none => none
            | some checked =>
                match system.judgmentListEquality
                    checked.judgments (system.premises rule) with
                | isFalse _ => none
                | isTrue exact =>
                    some ⟨system.conclusion rule,
                      .apply rule
                        (DerivationList.transport
                          (system := system) exact checked.derivations)⟩

  def checkDerivationList :
      List system.RawDerivationCode → Option system.CheckedDerivationList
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
    {left right : List Judgment} (exact : left = right)
    (derivations : system.DerivationList left) :
    system.encodeDerivationListCodes
        (DerivationList.transport (system := system) exact derivations) =
      system.encodeDerivationListCodes derivations := by
  cases exact
  rfl

theorem checkDerivation_encode
    {judgment : Judgment} (derivation : system.Derivation judgment) :
    system.checkDerivation (system.encodeDerivationCode derivation) =
      some ⟨judgment, derivation⟩ := by
  refine Derivation.rec
    (motive_1 := fun judgments derivations =>
      system.checkDerivationList
          (system.encodeDerivationListCodes derivations) =
        some ⟨judgments, derivations⟩)
    (motive_2 := fun oneJudgment oneDerivation =>
      system.checkDerivation
          (system.encodeDerivationCode oneDerivation) =
        some ⟨oneJudgment, oneDerivation⟩)
    ?_ ?_ ?_ derivation
  · rfl
  · intro _ _ head tail headExact tailExact
    simp only [encodeDerivationListCodes, checkDerivationList]
    rw [headExact, tailExact]
  · intro rule premises premisesExact
    simp only [encodeDerivationCode, checkDerivation]
    rw [system.checkRule_encode]
    simp only
    rw [premisesExact]
    simp only
    rw [system.judgmentListEquality_self]
    rfl

theorem checkDerivation_some_encode
    (code : system.RawDerivationCode)
    (checked : system.CheckedDerivation)
    (accepted : system.checkDerivation code = some checked) :
    system.encodeDerivationCode checked.derivation = code := by
  refine RawDerivationCode.rec
    (motive_1 := fun sourceCode =>
      (returned : system.CheckedDerivation) →
      system.checkDerivation sourceCode = some returned →
        system.encodeDerivationCode returned.derivation = sourceCode)
    (motive_2 := fun sourceCodes =>
      (returned : system.CheckedDerivationList) →
      system.checkDerivationList sourceCodes = some returned →
        system.encodeDerivationListCodes returned.derivations = sourceCodes)
    ?_ ?_ ?_ code checked accepted
  · intro rawRule children childrenHypothesis returned returnedExact
    simp only [checkDerivation] at returnedExact
    cases ruleAccepted : system.checkRule rawRule with
    | none =>
        rw [ruleAccepted] at returnedExact
        contradiction
    | some rule =>
        cases childrenAccepted : system.checkDerivationList children with
        | none =>
            rw [ruleAccepted, childrenAccepted] at returnedExact
            contradiction
        | some checkedChildren =>
            rw [ruleAccepted, childrenAccepted] at returnedExact
            simp only at returnedExact
            cases premisesChecked : system.judgmentListEquality
                checkedChildren.judgments (system.premises rule) with
            | isFalse _ =>
                rw [premisesChecked] at returnedExact
                contradiction
            | isTrue exact =>
                rw [premisesChecked] at returnedExact
                cases returnedExact
                simp only [encodeDerivationCode]
                rw [system.checkRule_some_encode ruleAccepted]
                rw [system.encodeDerivationListCodes_transport]
                rw [childrenHypothesis checkedChildren childrenAccepted]
  · intro returned returnedExact
    simp only [checkDerivationList] at returnedExact
    cases returnedExact
    rfl
  · intro head tail headHypothesis tailHypothesis returned returnedExact
    simp only [checkDerivationList] at returnedExact
    cases headAccepted : system.checkDerivation head with
    | none =>
        rw [headAccepted] at returnedExact
        contradiction
    | some checkedHead =>
        cases tailAccepted : system.checkDerivationList tail with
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
    (rawRule : system.RawRuleCode)
    (children : List system.RawDerivationCode)
    (rule : system.Rule)
    (checkedChildren : system.CheckedDerivationList)
    (ruleAccepted : system.checkRule rawRule = some rule)
    (childrenAccepted :
      system.checkDerivationList children = some checkedChildren)
    (different : checkedChildren.judgments ≠ system.premises rule) :
    system.checkDerivation (.apply rawRule children) = none := by
  simp only [checkDerivation, ruleAccepted, childrenAccepted]
  cases system.judgmentListEquality
      checkedChildren.judgments (system.premises rule) with
  | isFalse _ => rfl
  | isTrue exact => exact False.elim (different exact)

theorem unknownRule_rejected
    (rawRule : system.RawRuleCode)
    (children : List system.RawDerivationCode)
    (rejected : system.ruleWellFormed rawRule = false) :
    system.checkDerivation (.apply rawRule children) = none := by
  unfold checkDerivation
  rw [system.checkRule_rejected rawRule rejected]

theorem wrongArity_rejected
    (rawRule : system.RawRuleCode)
    (children : List system.RawDerivationCode)
    (rule : system.Rule)
    (checkedChildren : system.CheckedDerivationList)
    (ruleAccepted : system.checkRule rawRule = some rule)
    (childrenAccepted :
      system.checkDerivationList children = some checkedChildren)
    (wrongArity :
      checkedChildren.judgments.length ≠ (system.premises rule).length) :
    system.checkDerivation (.apply rawRule children) = none := by
  apply system.premiseMismatch_rejected rawRule children rule checkedChildren
    ruleAccepted childrenAccepted
  intro exact
  exact wrongArity (congrArg List.length exact)

theorem wrongPremiseOrder_rejected
    (rawRule : system.RawRuleCode)
    (children : List system.RawDerivationCode)
    (rule : system.Rule)
    (checkedChildren : system.CheckedDerivationList)
    (ruleAccepted : system.checkRule rawRule = some rule)
    (childrenAccepted :
      system.checkDerivationList children = some checkedChildren)
    (orderDifferent : checkedChildren.judgments ≠ system.premises rule) :
    system.checkDerivation (.apply rawRule children) = none :=
  system.premiseMismatch_rejected rawRule children rule checkedChildren
    ruleAccepted childrenAccepted orderDifferent

theorem listsDifferAtSharedPrefix
    (initial : List Judgment)
    (actual expected : Judgment)
    (actualTail expectedTail : List Judgment)
    (different : actual ≠ expected) :
    initial ++ actual :: actualTail ≠ initial ++ expected :: expectedTail := by
  induction initial with
  | nil =>
      intro exact
      cases exact
      exact different rfl
  | cons head tail inductionHypothesis =>
      intro exact
      injection exact with _ tailExact
      exact inductionHypothesis tailExact

theorem wrongPremiseConclusion_rejected
    (rawRule : system.RawRuleCode)
    (children : List system.RawDerivationCode)
    (rule : system.Rule)
    (checkedChildren : system.CheckedDerivationList)
    (ruleAccepted : system.checkRule rawRule = some rule)
    (childrenAccepted :
      system.checkDerivationList children = some checkedChildren)
    (initial : List Judgment)
    (actual expected : Judgment)
    (actualTail expectedTail : List Judgment)
    (actualExact :
      checkedChildren.judgments = initial ++ actual :: actualTail)
    (expectedExact :
      system.premises rule = initial ++ expected :: expectedTail)
    (different : actual ≠ expected) :
    system.checkDerivation (.apply rawRule children) = none := by
  apply system.premiseMismatch_rejected rawRule children rule checkedChildren
    ruleAccepted childrenAccepted
  intro listsExact
  apply listsDifferAtSharedPrefix initial actual expected actualTail expectedTail
    different
  exact actualExact.symm.trans (listsExact.trans expectedExact)

end CheckedRuleSystem

/- AXIOM_AUDIT_BEGIN -/
#print axioms CheckedRuleSystem.RawDerivationCode
#print axioms CheckedRuleSystem.judgmentListEquality
#print axioms CheckedRuleSystem.judgmentListEquality_self
#print axioms CheckedRuleSystem.encodeDerivationCode
#print axioms CheckedRuleSystem.encodeDerivationListCodes
#print axioms CheckedRuleSystem.checkDerivation
#print axioms CheckedRuleSystem.checkDerivationList
#print axioms CheckedRuleSystem.encodeDerivationListCodes_transport
#print axioms CheckedRuleSystem.checkDerivation_encode
#print axioms CheckedRuleSystem.checkDerivation_some_encode
#print axioms CheckedRuleSystem.premiseMismatch_rejected
#print axioms CheckedRuleSystem.unknownRule_rejected
#print axioms CheckedRuleSystem.wrongArity_rejected
#print axioms CheckedRuleSystem.wrongPremiseOrder_rejected
#print axioms CheckedRuleSystem.listsDifferAtSharedPrefix
#print axioms CheckedRuleSystem.wrongPremiseConclusion_rejected
/- AXIOM_AUDIT_END -/
