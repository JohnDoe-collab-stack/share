import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Reconstruction.Universe.RuleCode
import ConstitutiveCircularity.Theory.Reconstruction.Universe.SyntaxEncoding

/-!
# Executable checking for the reified `K1u` rules

The raw rule carrier is the closed positive enumeration.  The checker accepts
the inherited rules and calculates boundedness for every canonical-universe
rule from the exact level stored in its code.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The unique level whose boundedness a universe rule must establish. -/
def K1uRuleCode.checkedLevel
    {base : ReconstructibleTheory} {signature : K1uSignature base} :
    K1uRuleCode signature → Option TowerLevel
  | .typeUniverse _ level | .typeEl _ level _
  | .codeEmpty _ level | .codeUnit _ level | .codeSum _ level _ _
  | .codePi _ level _ _ | .codeSigma _ level _ _
  | .codeIdentity _ level _ _ _ | .quote _ level _
  | .elEmptyCompute _ level | .elUnitCompute _ level
  | .elSumCompute _ level _ _ | .elPiCompute _ level _ _
  | .elSigmaCompute _ level _ _ | .elIdentityCompute _ level _ _ _ =>
      some level
  | .codeLift _ lower _ | .codeLowerUniverse _ lower
  | .elLiftCompute _ lower _ | .elLowerUniverseCompute _ lower =>
      some (.next lower)
  | .contextEmpty | .contextExtend _ _ | .typeEmpty _ | .typeUnit _
  | .typePi _ _ _ | .typeSigma _ _ _ | .typeSum _ _ _
  | .typeIdentity _ _ _ _ | .typeRelation _ _ _
  | .polynomialConstant _ _ | .polynomialRecursive _
  | .polynomialSum _ _ _ | .polynomialProduct _ _ _ | .typeW _ _
  | .variable _ _ | .emptyElim _ _ _ | .unitIntro _
  | .unitElim _ _ _ _
  | .abstraction _ _ _ _ | .application _ _ _ _ _
  | .sigmaPair _ _ _ _ _ | .sigmaFirst _ _ _ _
  | .sigmaSecond _ _ _ _ | .sumLeft _ _ _ _ | .sumRight _ _ _ _
  | .sumElim _ _ _ _ _ _ _ | .refl _ _ _
  | .identityElim _ _ _ _ _ _ _ | .wSup _ _ _
  | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
  | .typeReflexivity _ _ | .typeSymmetry _ _ _
  | .typeTransitivity _ _ _ _ | .termReflexivity _ _ _
  | .termSymmetry _ _ _ _ | .termTransitivity _ _ _ _ _
  | .conversion _ _ _ _ | .typeSigmaCongruence _ _ _ _
  | .sigmaPairCongruence _ _ _ _ _ _ | .typePiCongruence _ _ _ _
  | .piAbstractionCongruence _ _ _ _ _
  | .piApplicationCongruence _ _ _ _ _ _
  | .sumLeftCongruence _ _ _ _ _ | .sumRightCongruence _ _ _ _ _
  | .nondependentApplicationArgumentCongruence _ _ _ _ _ _
  | .betaUnit _ _ _
  | .betaPi _ _ _ _ _ | .betaPiTypedEndpoints _ _ _ _ _
  | .betaSigmaFirst _ _ _ _ _ | .betaSigmaSecond _ _ _ _ _
  | .betaSumLeft _ _ _ _ _ _ _ | .betaSumRight _ _ _ _ _ _ _
  | .betaIdentity _ _ _ _ _ | .betaW _ _ _ _ _
  | .betaPolynomialMapConstant _ _ _ _ _ _
  | .betaPolynomialMapRecursive _ _ _ _ _
  | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
  | .betaPolynomialMapSumRight _ _ _ _ _ _ _
  | .betaPolynomialMapProduct _ _ _ _ _ _ _ => none

/-- Executable boundedness check of an exact raw rule code. -/
def k1uRuleWellFormed
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    (code : K1uRuleCode signature) : Bool :=
  match code.checkedLevel with
  | none => true
  | some level => level.within signature.towerHeight

/-- Positive structural information extracted for a bounded universe rule. -/
structure K1uCheckedLevelReceipt
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    (code : K1uRuleCode signature) where
  level : TowerLevel
  exact : code.checkedLevel = some level
  within : TowerLevelWithin level signature.towerHeight

/-- Successful checking is converted into the structural receipt that later
inversion and interpretation consume. -/
def K1uCheckedLevelReceipt.ofAccepted
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    (code : K1uRuleCode signature)
    (accepted : k1uRuleWellFormed signature code = true) :
    Option (K1uCheckedLevelReceipt code) :=
  match exact : code.checkedLevel with
  | none => none
  | some level =>
      some ⟨level, exact, TowerLevelWithin.ofCheck (by
        unfold k1uRuleWellFormed at accepted
        rw [exact] at accepted
        exact accepted)⟩

/-- The unique checked rule authority calculated from a `K1u` signature. -/
def k1uRuleSystem {base : ReconstructibleTheory}
    (signature : K1uSignature base) :
    CheckedRuleSystem (K1uJudgment signature) where
  judgmentEquality := k1uJudgmentEquality
  RawRuleCode := K1uRuleCode signature
  ruleWellFormed := k1uRuleWellFormed signature
  rawPremises := K1uRuleCode.premises
  rawConclusion := K1uRuleCode.conclusion

namespace K1uChecking

variable {base : ReconstructibleTheory} (signature : K1uSignature base)

abbrev Rule : Type := (k1uRuleSystem signature).Rule

abbrev Derivation (judgment : K1uJudgment signature) : Type :=
  (k1uRuleSystem signature).Derivation judgment

abbrev DerivationList (judgments : List (K1uJudgment signature)) : Type :=
  (k1uRuleSystem signature).DerivationList judgments

abbrev RawDerivationCode : Type :=
  (k1uRuleSystem signature).RawDerivationCode

abbrev CheckedDerivation : Type :=
  (k1uRuleSystem signature).CheckedDerivation

/-- Package a raw code only after receiving its successful executable check. -/
def acceptedRule (code : K1uRuleCode signature)
    (accepted : k1uRuleWellFormed signature code = true) : Rule signature :=
  ⟨code, accepted⟩

theorem checkRule_exact (code : K1uRuleCode signature)
    (accepted : k1uRuleWellFormed signature code = true) :
    (k1uRuleSystem signature).checkRule code =
      some (acceptedRule signature code accepted) :=
  (k1uRuleSystem signature).checkRule_encode
    (acceptedRule signature code accepted)

theorem checkRule_rejected (code : K1uRuleCode signature)
    (rejected : k1uRuleWellFormed signature code = false) :
    (k1uRuleSystem signature).checkRule code = none :=
  (k1uRuleSystem signature).checkRule_rejected code rejected

/-- Read the exact bounded-level receipt from the accepted rule itself. -/
def ruleLevelReceipt (rule : Rule signature) :
    Option (K1uCheckedLevelReceipt rule.1) :=
  K1uCheckedLevelReceipt.ofAccepted rule.1 rule.2

/-- A caller that knows which level its constructor checks obtains the exact
structural receipt from the acceptance proof, without rechecking the path. -/
def acceptedLevelWithin (rule : Rule signature) {level : TowerLevel}
    (exact : rule.1.checkedLevel = some level) :
    TowerLevelWithin level signature.towerHeight :=
  TowerLevelWithin.ofCheck (by
    have accepted := rule.2
    change k1uRuleWellFormed signature rule.1 = true at accepted
    unfold k1uRuleWellFormed at accepted
    rw [exact] at accepted
    exact accepted)

/-- Executable derivation checking calculated by the common core checker. -/
def checkDerivation (code : RawDerivationCode signature) :
    Option (CheckedDerivation signature) :=
  (k1uRuleSystem signature).checkDerivation code

theorem checkDerivation_encode
    {judgment : K1uJudgment signature}
    (derivation : Derivation signature judgment) :
    checkDerivation signature
        ((k1uRuleSystem signature).encodeDerivationCode derivation) =
      some ⟨judgment, derivation⟩ :=
  (k1uRuleSystem signature).checkDerivation_encode derivation

theorem acceptedDerivation_returns_receivedCode
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation signature code = some checked) :
    (k1uRuleSystem signature).encodeDerivationCode checked.derivation = code :=
  (k1uRuleSystem signature).checkDerivation_some_encode code checked accepted

end K1uChecking
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uRuleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleCode.checkedLevel
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uRuleWellFormed
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uCheckedLevelReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uCheckedLevelReceipt.ofAccepted
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.Rule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.Derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.DerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.RawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.acceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.checkRule_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.checkRule_rejected
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.ruleLevelReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.acceptedLevelWithin
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.checkDerivation_encode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uChecking.acceptedDerivation_returns_receivedCode
/- AXIOM_AUDIT_END -/
