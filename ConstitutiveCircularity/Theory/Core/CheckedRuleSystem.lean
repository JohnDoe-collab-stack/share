/-!
# Positively checked finitary rule systems

A rule is the subtype of raw rule codes accepted by the system's executable
well-formedness test.  The list of premises and the conclusion are therefore
read from the exact accepted code; no independent rule carrier is received.
-/

structure CheckedRuleSystem (Judgment : Type) where
  judgmentEquality : (left right : Judgment) → Decidable (left = right)
  RawRuleCode : Type
  ruleWellFormed : RawRuleCode → Bool
  rawPremises : RawRuleCode → List Judgment
  rawConclusion : RawRuleCode → Judgment

namespace CheckedRuleSystem

variable {Judgment : Type} (system : CheckedRuleSystem Judgment)

abbrev Rule : Type :=
  { code : system.RawRuleCode // system.ruleWellFormed code = true }

def encodeRule (rule : system.Rule) : system.RawRuleCode :=
  rule.1

def checkRule (code : system.RawRuleCode) : Option system.Rule :=
  if checked : system.ruleWellFormed code = true then
    some ⟨code, checked⟩
  else
    none

def premises (rule : system.Rule) : List Judgment :=
  system.rawPremises rule.1

def conclusion (rule : system.Rule) : Judgment :=
  system.rawConclusion rule.1

theorem checkRule_encode (rule : system.Rule) :
    system.checkRule (system.encodeRule rule) = some rule := by
  cases rule with
  | mk code checked =>
      change
        (if accepted : system.ruleWellFormed code = true then
          some (⟨code, accepted⟩ : system.Rule)
        else none) = some (⟨code, checked⟩ : system.Rule)
      rw [dif_pos checked]

theorem checkRule_some_encode
    {code : system.RawRuleCode} {rule : system.Rule}
    (accepted : system.checkRule code = some rule) :
    system.encodeRule rule = code := by
  unfold checkRule at accepted
  split at accepted
  · cases accepted
    rfl
  · contradiction

theorem checkRule_rejected
    (code : system.RawRuleCode)
    (rejected : system.ruleWellFormed code = false) :
    system.checkRule code = none := by
  unfold checkRule
  split
  · rename_i accepted
    rw [rejected] at accepted
    contradiction
  · rfl

end CheckedRuleSystem

/- AXIOM_AUDIT_BEGIN -/
#print axioms CheckedRuleSystem
#print axioms CheckedRuleSystem.Rule
#print axioms CheckedRuleSystem.encodeRule
#print axioms CheckedRuleSystem.checkRule
#print axioms CheckedRuleSystem.premises
#print axioms CheckedRuleSystem.conclusion
#print axioms CheckedRuleSystem.checkRule_encode
#print axioms CheckedRuleSystem.checkRule_some_encode
#print axioms CheckedRuleSystem.checkRule_rejected
/- AXIOM_AUDIT_END -/
