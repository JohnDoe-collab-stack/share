import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Checking
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ConstitutedRuleCode

/-!
# Executable checking of constituted canonical-Tarski rules

Acceptance is calculated from the exact projection of the constituted rule.
Consequently the target retains the source theory's bounded-level rejection
and introduces no independent acceptance predicate.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The bounded level calculated from the constituted rule data. -/
def K1uConstitutedRuleCode.checkedLevel
    {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature) : Option TowerLevel :=
  (projectK1uRuleCode code).checkedLevel

/-- Executable boundedness check of a constituted rule. -/
def k1uConstitutedRuleWellFormed
    (signature : K1uObjectSignature)
    (code : K1uConstitutedRuleCode signature) : Bool :=
  match code.checkedLevel with
  | none => true
  | some level => level.within signature.extension.towerHeight

theorem constitutedRuleWellFormed_project
    {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature) :
    k1uConstitutedRuleWellFormed signature code =
      k1uRuleWellFormed signature.extension (projectK1uRuleCode code) :=
  rfl

theorem constitutedRuleWellFormed_constitute
    {signature : K1uObjectSignature}
    (code : K1uRuleCode signature.extension) :
    k1uConstitutedRuleWellFormed signature (constituteK1uRuleCode code) =
      k1uRuleWellFormed signature.extension code := by
  rw [constitutedRuleWellFormed_project, project_constituteK1uRuleCode]

/-- Positive bounded-level receipt extracted from an accepted target rule. -/
structure K1uConstitutedCheckedLevelReceipt
    {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature) where
  level : TowerLevel
  exact : code.checkedLevel = some level
  within : TowerLevelWithin level signature.extension.towerHeight

def K1uConstitutedCheckedLevelReceipt.ofAccepted
    {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature)
    (accepted : k1uConstitutedRuleWellFormed signature code = true) :
    Option (K1uConstitutedCheckedLevelReceipt code) :=
  match exact : code.checkedLevel with
  | none => none
  | some level =>
      some ⟨level, exact, TowerLevelWithin.ofCheck (by
        unfold k1uConstitutedRuleWellFormed at accepted
        rw [exact] at accepted
        exact accepted)⟩

/-- The unique checked-rule authority of the constituted universe target. -/
def k1uConstitutedRuleSystem (signature : K1uObjectSignature) :
    CheckedRuleSystem (K1uConstitutedJudgment signature) where
  judgmentEquality := k1uConstitutedJudgmentEquality
  RawRuleCode := K1uConstitutedRuleCode signature
  ruleWellFormed := k1uConstitutedRuleWellFormed signature
  rawPremises := k1uConstitutedPremises
  rawConclusion := k1uConstitutedConclusion

namespace K1uConstitutedChecking

variable (signature : K1uObjectSignature)

abbrev Rule : Type := (k1uConstitutedRuleSystem signature).Rule

abbrev Derivation (judgment : K1uConstitutedJudgment signature) : Type :=
  (k1uConstitutedRuleSystem signature).Derivation judgment

abbrev DerivationList
    (judgments : List (K1uConstitutedJudgment signature)) : Type :=
  (k1uConstitutedRuleSystem signature).DerivationList judgments

abbrev RawDerivationCode : Type :=
  (k1uConstitutedRuleSystem signature).RawDerivationCode

abbrev CheckedDerivation : Type :=
  (k1uConstitutedRuleSystem signature).CheckedDerivation

def acceptedRule (code : K1uConstitutedRuleCode signature)
    (accepted : k1uConstitutedRuleWellFormed signature code = true) :
    Rule signature :=
  ⟨code, accepted⟩

theorem checkRule_exact (code : K1uConstitutedRuleCode signature)
    (accepted : k1uConstitutedRuleWellFormed signature code = true) :
    (k1uConstitutedRuleSystem signature).checkRule code =
      some (acceptedRule signature code accepted) :=
  (k1uConstitutedRuleSystem signature).checkRule_encode
    (acceptedRule signature code accepted)

theorem checkRule_rejected (code : K1uConstitutedRuleCode signature)
    (rejected : k1uConstitutedRuleWellFormed signature code = false) :
    (k1uConstitutedRuleSystem signature).checkRule code = none :=
  (k1uConstitutedRuleSystem signature).checkRule_rejected code rejected

def ruleLevelReceipt (rule : Rule signature) :
    Option (K1uConstitutedCheckedLevelReceipt rule.1) :=
  K1uConstitutedCheckedLevelReceipt.ofAccepted rule.1 rule.2

def acceptedLevelWithin (rule : Rule signature) {level : TowerLevel}
    (exact : rule.1.checkedLevel = some level) :
    TowerLevelWithin level signature.extension.towerHeight :=
  TowerLevelWithin.ofCheck (by
    have accepted := rule.2
    change k1uConstitutedRuleWellFormed signature rule.1 = true at accepted
    unfold k1uConstitutedRuleWellFormed at accepted
    rw [exact] at accepted
    exact accepted)

def checkDerivation (code : RawDerivationCode signature) :
    Option (CheckedDerivation signature) :=
  (k1uConstitutedRuleSystem signature).checkDerivation code

theorem checkDerivation_encode
    {judgment : K1uConstitutedJudgment signature}
    (derivation : Derivation signature judgment) :
    checkDerivation signature
        ((k1uConstitutedRuleSystem signature).encodeDerivationCode derivation) =
      some ⟨judgment, derivation⟩ :=
  (k1uConstitutedRuleSystem signature).checkDerivation_encode derivation

theorem acceptedDerivation_returns_receivedCode
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation signature code = some checked) :
    (k1uConstitutedRuleSystem signature).encodeDerivationCode
        checked.derivation = code :=
  (k1uConstitutedRuleSystem signature).checkDerivation_some_encode
    code checked accepted

end K1uConstitutedChecking
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedRuleCode.checkedLevel
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedRuleWellFormed
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedRuleWellFormed_project
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedRuleWellFormed_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedCheckedLevelReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedCheckedLevelReceipt.ofAccepted
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedRuleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.Rule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.Derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.DerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.RawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.acceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.checkRule_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.checkRule_rejected
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.ruleLevelReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.acceptedLevelWithin
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.checkDerivation_encode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedChecking.acceptedDerivation_returns_receivedCode
/- AXIOM_AUDIT_END -/
