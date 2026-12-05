import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Godel

set_option autoImplicit false
set_option linter.defProp false
set_option linter.unusedVariables false
set_option linter.checkUnivs false

namespace ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression

open StrongPerimetralTurning
open ConstitutiveCircularity.Instances.Godel
open ConstitutiveCircularity.Instances.Godel.HeytingArithmetic

def named_ha_system_is_effective :
    EffectivelyPresentedSoundGodelSystem :=
  heytingArithmeticEffectiveGodelSystem

theorem ha_checker_is_the_real_checker
    (proofCode sentenceCode : Nat) :
    heytingArithmeticEffectiveGodelSystem.proofCheck proofCode sentenceCode =
      haProofCheck proofCode sentenceCode :=
  rfl

/-- The execution optimization preserves every Boolean answer of the original
arithmetic checker, including acceptance of every encoded derivation. -/
theorem ha_guard_preserves_all_checker_answers
    (proofCode sentenceCode : Nat) :
    haProofCheck proofCode sentenceCode =
      (if proofCheckBit TheoryHistory.root.quote proofCode sentenceCode = 1
        then true else false) :=
  guardedHistoryProofCheck_eq_original _ _ _

theorem ha_empty_archive_is_rejected : haProofCheck 0 0 = false := by
  unfold haProofCheck guardedHistoryProofCheck
  rfl

/-- This malformed certificate previously exhausted the interpreter stack.
Its terminal conclusion is already different from the requested sentence. -/
theorem ha_mismatched_terminal_is_rejected : haProofCheck 5 78 = false := by
  unfold haProofCheck guardedHistoryProofCheck
  decide

/-- Unlike the two earlier probes, this archive passes the terminal guard. -/
theorem ha_invalid_formula_passes_terminal_guard :
    proofArchiveTerminalGuard 5 0 = true := by
  decide

/-- Positive acceptance is retained for every typed root-history derivation.
This is a kernel theorem, not a runtime benchmark of the huge numeric encoding. -/
theorem ha_encoded_derivation_is_accepted
    (sentence : Sentence)
    (proof : Derivation LogicMode.intuitionistic TheoryHistory.root.theory
      FormulaContext.nil sentence.scopedFormula) :
    haProofCheck (encodeHistoryDerivation proof).quote sentence.quote = true :=
  (haProofCheck_eq_true_iff _ _).mpr
    (proofCheckBit_encodeHistoryDerivation TheoryHistory.root sentence proof)

/- Execution checks accompany the kernel proofs: they fail the build if the
compiled Boolean facade no longer returns the specified result. -/
/-- info: false -/
#guard_msgs in
#eval haProofCheck 0 0

/-- info: false -/
#guard_msgs in
#eval haProofCheck 5 78

/-- info: false -/
#guard_msgs in
#eval haProofCheck 5 0

theorem ha_produced_sentence_is_its_executed_diagonal :
    heytingArithmeticGodelExecution.witness.production.sentence =
      godelSentence
        heytingArithmeticEffectiveGodelSystem.toGodelSyntax
        heytingArithmeticEffectiveGodelSystem.unprovabilityFormula :=
  heytingArithmeticGodelExecution.witness.production.sentence_is_godelSentence

def ha_executed_correspondence :
    ExecutedGodelPerimetralCorrespondence
      heytingArithmeticGodelExecution :=
  heytingArithmeticGodelPerimetralCorrespondence

def ha_affirmative_whole :
    GodelAffirmativeConstitution heytingArithmeticGodelExecution :=
  heytingArithmeticAffirmativeConstitution

def ha_strict_continuation :
    StrictConstitutivePrefix
      (perimeterDeployment
        (godelPerimetralPresentation heytingArithmeticGodelExecution))
      (godelPerimetralContinuation heytingArithmeticGodelExecution) :=
  heytingArithmeticStrictContinuation

def ha_same_regime_admission_reaches_empty
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : Empty :=
  heytingArithmeticSameRegimeAdmissionToEmpty admission

theorem ha_same_regime_admission_is_rejected
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : False :=
  heytingArithmeticSameRegimeAdmissionRejected admission

end ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.named_ha_system_is_effective
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_checker_is_the_real_checker
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_guard_preserves_all_checker_answers
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_empty_archive_is_rejected
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_mismatched_terminal_is_rejected
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_invalid_formula_passes_terminal_guard
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_encoded_derivation_is_accepted
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_produced_sentence_is_its_executed_diagonal
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_executed_correspondence
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_affirmative_whole
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_strict_continuation
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_same_regime_admission_reaches_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelInstanceRegression.ha_same_regime_admission_is_rejected
/- AXIOM_AUDIT_END -/
