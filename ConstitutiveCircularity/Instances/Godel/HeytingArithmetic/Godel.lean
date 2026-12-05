import ConstitutiveCircularity.Instances.Godel.PerimetralCorrespondence
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HASoundness
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.InternalFixedPoint
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ProvabilityPredicate
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PrimitiveRecursiveDemandEvaluation

set_option autoImplicit false
set_option linter.defProp false
set_option linter.unusedVariables false
set_option linter.checkUnivs false

/-!
# Effective Gödel system for Heyting arithmetic

This module closes the named-theory obligation left open by the generic
correspondence.  Its syntax is ordinary first-order arithmetic, its proof
checker is the executable root-history HA checker, its proof predicate is the
arithmetical graph of that same checker, and its parametric fixed point is an
HA derivation built from the represented capture-avoiding substitution
program.
-/

namespace ConstitutiveCircularity.Instances.Godel
namespace HeytingArithmetic

open StrongPerimetralTurning

set_option maxRecDepth 1000000
set_option maxHeartbeats 500000

/-! ## Executable syntax decoders -/

/-- Decode a unary formula and recompute its scoping evidence. -/
def decodePredicate (code : Nat) : Option Predicate := do
  let formula <- decodeScopedFormula 1 code
  pure { raw := formula.raw, isScoped := formula.isScoped }

theorem decodePredicate_code (predicate : Predicate) :
    decodePredicate predicate.raw.code = some predicate := by
  unfold decodePredicate
  have decoded : decodeScopedFormula 1 predicate.raw.code =
      some { raw := predicate.raw, isScoped := predicate.isScoped } :=
    decodeScopedFormula_code
      { raw := predicate.raw, isScoped := predicate.isScoped }
  rw [decoded]
  rfl

/-! ## Boolean HA checker and constructive decoder -/

/-- Necessary terminal conditions, evaluated before the expensive proof fold
and syntax-recognition programs. All fields use the original numeric coding. -/
def proofArchiveTerminalGuard (proofCode sentenceCode : Nat) : Bool :=
  let lineCount := natUnpairLeft proofCode
  if lineCount = 0 then false else
    let lastLine := betaComponent
      (natUnpairLeft (natUnpairRight proofCode))
      (natUnpairRight (natUnpairRight proofCode)) lineCount.pred
    if natUnpairLeft (natUnpairRight lastLine) = 0 then
      if natUnpairLeft (natUnpairRight (natUnpairRight lastLine)) = 0 then
        if natUnpairLeft (natUnpairRight
            (natUnpairRight (natUnpairRight lastLine))) = sentenceCode then
          true
        else false
      else false
    else false

/-- Every accepted archive satisfies the guard, for every history code. -/
theorem proofArchiveTerminalGuard_of_accepted
    (historyCode proofCode sentenceCode : Nat)
    (accepted : proofCheckBit historyCode proofCode sentenceCode = 1) :
    proofArchiveTerminalGuard proofCode sentenceCode = true := by
  unfold proofCheckBit at accepted
  dsimp only at accepted
  have first := (natAndBit_eq_one_iff _ _).mp accepted
  have positive := (natPositiveBit_pos_iff _).mp first.1
  have second := (natAndBit_pos_iff _ _).mp first.2
  have third := (natAndBit_pos_iff _ _).mp second.2
  have fourth := (natAndBit_pos_iff _ _).mp third.2
  have fifth := (natAndBit_pos_iff _ _).mp fourth.2
  unfold proofArchiveTerminalGuard
  rw [if_neg (Nat.ne_of_gt positive),
    if_pos ((natEqualBit_pos_iff _ _).mp third.1),
    if_pos ((natEqualBit_pos_iff _ _).mp fourth.1),
    if_pos ((natEqualBit_pos_iff _ _).mp fifth.1)]

/-- The existing numeric conjunction, with its second computation delayed. -/
def demandAndBit (left : Nat) (right : Thunk Nat) : Nat :=
  match left with
  | 0 => 0
  | Nat.succ _ => natPositiveBit right.get

theorem demandAndBit_eq (left : Nat) (right : Thunk Nat) :
    demandAndBit left right = natAndBit left right.get := by
  cases left <;> rfl

/-- Preserve the original chronological fold and stop after a failed prefix.
Every requested line is evaluated by the original line-checking program. -/
def demandProofCheckFold : Nat → Nat → Nat → Nat → Nat
  | 0, accepted, _historyCode, _proofCode => accepted
  | Nat.succ index, accepted, historyCode, proofCode =>
      demandAndBit (demandProofCheckFold index accepted historyCode proofCode)
        ⟨fun () => PRFunction.checkProofLine.runDemand
          (proofCheckInputs historyCode proofCode index)⟩

theorem demandProofCheckFold_eq (count accepted historyCode proofCode : Nat) :
    demandProofCheckFold count accepted historyCode proofCode =
      proofCheckFold count accepted historyCode proofCode := by
  induction count with
  | zero => rfl
  | succ index ih =>
      unfold demandProofCheckFold proofCheckFold
      rw [demandAndBit_eq, ih]
      exact congrArg (natAndBit (proofCheckFold index accepted historyCode proofCode))
        (PRFunction.checkProofLine.runDemand_eq_run _)

/-- Same outer numeric checker, with every conditional argument delayed and
with demand-driven interpretation of its line and syntax programs. Keeping the
numeric outer fold avoids expanding a whole interpreter inside dependent types. -/
@[irreducible] def demandProofCheckBit (historyCode proofCode sentenceCode : Nat) : Nat :=
  let lineCount := natUnpairLeft proofCode
  let lastLine := betaComponent
    (natUnpairLeft (natUnpairRight proofCode))
    (natUnpairRight (natUnpairRight proofCode)) lineCount.pred
  demandAndBit (natPositiveBit lineCount) ⟨fun () =>
    demandAndBit (demandProofCheckFold lineCount 1 historyCode proofCode) ⟨fun () =>
      demandAndBit (natEqualBit (natUnpairLeft (natUnpairRight lastLine)) 0) ⟨fun () =>
        demandAndBit
          (natEqualBit (natUnpairLeft (natUnpairRight (natUnpairRight lastLine))) 0)
          ⟨fun () => demandAndBit
            (natEqualBit (natUnpairLeft
              (natUnpairRight (natUnpairRight (natUnpairRight lastLine)))) sentenceCode)
            ⟨fun () => demandAndBit
              (PRFunction.isScopedFormulaCode.runDemand (.cons 0 (.cons sentenceCode .nil)))
              (Thunk.pure 1)⟩⟩⟩⟩⟩

theorem demandProofCheckBit_eq_original (historyCode proofCode sentenceCode : Nat) :
    demandProofCheckBit historyCode proofCode sentenceCode =
      proofCheckBit historyCode proofCode sentenceCode := by
  unfold demandProofCheckBit proofCheckBit
  dsimp only
  rw [demandAndBit_eq]
  dsimp only [Thunk.get]
  rw [demandAndBit_eq]
  dsimp only [Thunk.get]
  rw [demandAndBit_eq]
  dsimp only [Thunk.get]
  rw [demandAndBit_eq]
  dsimp only [Thunk.get]
  rw [demandAndBit_eq]
  dsimp only [Thunk.get]
  rw [demandAndBit_eq]
  dsimp only [Thunk.get, Thunk.pure]
  rw [demandProofCheckFold_eq, PRFunction.runDemand_eq_run]

/-- Short-circuit facade. After the guard, the outer fold and tests short-circuit
and line/syntax programs use demand-driven evaluation. The guard alone never
accepts a proof.
The elaborator uses the equality theorem
below instead of unfolding numeric archive computations inside dependent types.
The definition remains executable and can be explicitly unfolded in proofs. -/
@[irreducible] def guardedHistoryProofCheck
    (historyCode proofCode sentenceCode : Nat) : Bool :=
  if proofArchiveTerminalGuard proofCode sentenceCode then
    if demandProofCheckBit historyCode proofCode sentenceCode = 1 then true else false
  else false

/-- Pointwise equality with the original Boolean facade on all input codes,
including malformed archives. No bound or change of coding is introduced. -/
theorem guardedHistoryProofCheck_eq_original
    (historyCode proofCode sentenceCode : Nat) :
    guardedHistoryProofCheck historyCode proofCode sentenceCode =
      (if proofCheckBit historyCode proofCode sentenceCode = 1 then true else false) := by
  unfold guardedHistoryProofCheck
  rw [demandProofCheckBit_eq_original]
  by_cases accepted : proofCheckBit historyCode proofCode sentenceCode = 1
  · rw [proofArchiveTerminalGuard_of_accepted _ _ _ accepted, if_pos rfl]
  · rw [if_neg accepted]
    cases proofArchiveTerminalGuard proofCode sentenceCode <;> rfl

/-- Boolean facade over the same primitive-recursive root-history HA checker,
with verified early rejection and demand-driven evaluation of the full program. -/
def haProofCheck (proofCode sentenceCode : Nat) : Bool :=
  guardedHistoryProofCheck TheoryHistory.root.quote proofCode sentenceCode

theorem haProofCheck_eq_true_iff
    (proofCode sentenceCode : Nat) :
    haProofCheck proofCode sentenceCode = true ↔
      proofCheckBit TheoryHistory.root.quote proofCode sentenceCode = 1 := by
  rw [haProofCheck, guardedHistoryProofCheck_eq_original]
  by_cases accepted :
      proofCheckBit TheoryHistory.root.quote proofCode sentenceCode = 1
  · rw [if_pos accepted]
    constructor
    · intro _equality
      exact accepted
    · intro _equality
      rfl
  · rw [if_neg accepted]
    constructor
    · intro impossible
      cases impossible
    · intro equality
      exact (accepted equality).elim

/-- Decode an accepted numeric certificate to the exact typed derivation it
contains.  No choice principle is used: the verified archive is reconstructed
line by line by the primitive-recursive soundness development. -/
def decodeAcceptedHistoryProof
    (history : TheoryHistory)
    (proofCode : Nat)
    (sentence : Sentence)
    (accepted : proofCheckBit history.quote proofCode sentence.quote = 1) :
    Derivation LogicMode.intuitionistic history.theory
      FormulaContext.nil sentence.scopedFormula := by
  unfold proofCheckBit at accepted
  dsimp only at accepted
  have first := (natAndBit_eq_one_iff _ _).mp accepted
  have lineCountPositive : 0 < natUnpairLeft proofCode :=
    (natPositiveBit_pos_iff _).mp first.1
  have second := (natAndBit_pos_iff _ _).mp first.2
  have foldPositive : 0 <
      proofCheckFold (natUnpairLeft proofCode) 1 history.quote proofCode :=
    second.1
  have third := (natAndBit_pos_iff _ _).mp second.2
  have fourth := (natAndBit_pos_iff _ _).mp third.2
  have fifth := (natAndBit_pos_iff _ _).mp fourth.2
  have terminalBound :
      numericLineBound
          (numericArchiveLine proofCode (natUnpairLeft proofCode).pred) = 0 := by
    rw [numericLineBound_eq_unpair, numericArchiveLine_eq_beta]
    exact (natEqualBit_pos_iff _ _).mp third.1
  have terminalContext :
      numericLineContext
          (numericArchiveLine proofCode (natUnpairLeft proofCode).pred) = 0 := by
    rw [numericLineContext_eq_unpair, numericArchiveLine_eq_beta]
    exact (natEqualBit_pos_iff _ _).mp fourth.1
  have terminalConclusion :
      numericLineConclusion
          (numericArchiveLine proofCode (natUnpairLeft proofCode).pred) =
        sentence.quote := by
    rw [numericLineConclusion_eq_unpair, numericArchiveLine_eq_beta]
    exact (natEqualBit_pos_iff _ _).mp fifth.1
  let acceptedPrefix := acceptedNumericPrefix_of_fold_positive history proofCode
    (natUnpairLeft proofCode) 1 foldPositive
  have lastBounded : (natUnpairLeft proofCode).pred <
      natUnpairLeft proofCode :=
    Nat.pred_lt (Nat.ne_of_gt lineCountPositive)
  let last := acceptedPrefix.at (natUnpairLeft proofCode).pred lastBounded
  have lastBound : last.bound = 0 := by
    unfold last
    rw [AcceptedNumericPrefix.at_bound, terminalBound]
  have lastContext :
      last.context.quote = (FormulaContext.nil : FormulaContext 0).quote := by
    unfold last
    rw [AcceptedNumericPrefix.at_contextCode, terminalContext]
    rfl
  have lastConclusion :
      last.conclusion.raw.code = sentence.scopedFormula.raw.code := by
    unfold last
    rw [AcceptedNumericPrefix.at_conclusionCode, terminalConclusion]
    rfl
  exact last.recoverFromCodes FormulaContext.nil sentence.scopedFormula
    lastBound lastContext lastConclusion

/-- Decode a checked root-history certificate as an HA derivation. -/
def haDerivationOfCheckedProof
    {sentence : Sentence}
    (proof : CheckedSentenceProof Sentence.quote haProofCheck sentence) :
    Derivation LogicMode.intuitionistic haTheory FormulaContext.nil
      sentence.scopedFormula := by
  rcases proof with ⟨proofCode, ⟨verification⟩⟩
  apply rootDerivationToHA
  exact decodeAcceptedHistoryProof TheoryHistory.root proofCode sentence
    ((haProofCheck_eq_true_iff proofCode sentence.quote).mp verification)

/-- Encode a typed HA derivation and certify acceptance by the same checker. -/
def haCheckedProofOfDerivation
    {sentence : Sentence}
    (proof : Derivation LogicMode.intuitionistic haTheory
      FormulaContext.nil sentence.scopedFormula) :
    CheckedSentenceProof Sentence.quote haProofCheck sentence := by
  let rootProof := haDerivationToRoot proof
  let archive := encodeHistoryDerivation rootProof
  refine ⟨archive.quote, ⟨?_⟩⟩
  apply (haProofCheck_eq_true_iff archive.quote sentence.quote).mpr
  exact proofCheckBit_encodeHistoryDerivation
    TheoryHistory.root sentence rootProof

/-! ## Object biconditionals and proof transport -/

def haBiconditional (left right : Sentence) : Sentence :=
  let formula := ScopedFormula.conj
    (ScopedFormula.impl left.scopedFormula right.scopedFormula)
    (ScopedFormula.impl right.scopedFormula left.scopedFormula)
  { raw := formula.raw, isScoped := formula.isScoped }

/-- Structural code of an object-language implication. -/
def haImplicationCode (leftCode rightCode : Nat) : Nat :=
  Nat.succ (natPair 4 (natPair leftCode rightCode))

/-- Structural code of the conjunction of both directed implications. -/
def haBiconditionalCode (leftCode rightCode : Nat) : Nat :=
  Nat.succ (natPair 2
    (natPair (haImplicationCode leftCode rightCode)
      (haImplicationCode rightCode leftCode)))

theorem haBiconditional_quote (left right : Sentence) :
    (haBiconditional left right).quote =
      haBiconditionalCode left.quote right.quote := by
  rfl

def haEquivalenceCheck
    (certificateCode leftCode rightCode : Nat) : Bool :=
  haProofCheck certificateCode
    (haBiconditionalCode leftCode rightCode)

/-- An accepted equivalence certificate is exactly a checked HA proof of the
object-language biconditional. -/
def haBiconditionalProofOfCheckedEquivalence
    {left right : Sentence}
    (equivalence : CheckedSentenceEquivalence Sentence.quote
      haEquivalenceCheck left right) :
    CheckedSentenceProof Sentence.quote haProofCheck
      (haBiconditional left right) := by
  rcases equivalence with ⟨certificateCode, ⟨verification⟩⟩
  exact ⟨certificateCode, ⟨by
    rw [haBiconditional_quote]
    exact verification⟩⟩

def haProofForward
    {left right : Sentence}
    (equivalence : CheckedSentenceEquivalence Sentence.quote
      haEquivalenceCheck left right)
    (leftProof : CheckedSentenceProof Sentence.quote haProofCheck left) :
    CheckedSentenceProof Sentence.quote haProofCheck right :=
  let biconditionalProof := haDerivationOfCheckedProof
    (haBiconditionalProofOfCheckedEquivalence equivalence)
  let implicationProof :=
    Derivation.conjunctionEliminationLeft biconditionalProof
  let argumentProof := haDerivationOfCheckedProof leftProof
  haCheckedProofOfDerivation
    (Derivation.implicationElimination implicationProof argumentProof)

def haProofBackward
    {left right : Sentence}
    (equivalence : CheckedSentenceEquivalence Sentence.quote
      haEquivalenceCheck left right)
    (rightProof : CheckedSentenceProof Sentence.quote haProofCheck right) :
    CheckedSentenceProof Sentence.quote haProofCheck left :=
  let biconditionalProof := haDerivationOfCheckedProof
    (haBiconditionalProofOfCheckedEquivalence equivalence)
  let implicationProof :=
    Derivation.conjunctionEliminationRight biconditionalProof
  let argumentProof := haDerivationOfCheckedProof rightProof
  haCheckedProofOfDerivation
    (Derivation.implicationElimination implicationProof argumentProof)

/-! ## Parametric fixed-point certificate -/

def haDiagonalize (target : Predicate) : Predicate :=
  internalFixedPointBody target

def haDiagonalLeft (target source : Predicate) : Sentence :=
  (haDiagonalize target).applyNumeral source.raw.code

def haDiagonalDerivation
    (target source : Predicate) :
    Derivation LogicMode.intuitionistic haTheory FormulaContext.nil
      (haBiconditional (haDiagonalLeft target source)
        (haDiagonalRight target source)).scopedFormula :=
  internalFixedPoint_derivable target source

def haDiagonalProofArchive
    (target source : Predicate) : ProofArchive :=
  encodeHistoryDerivation
    (haDerivationToRoot (haDiagonalDerivation target source))

theorem haDiagonalProofArchive_accepted
    (target source : Predicate) :
    haProofCheck (haDiagonalProofArchive target source).quote
        (haBiconditional (haDiagonalLeft target source)
          (haDiagonalRight target source)).quote = true := by
  apply (haProofCheck_eq_true_iff _ _).mpr
  exact proofCheckBit_encodeHistoryDerivation TheoryHistory.root
    (haBiconditional (haDiagonalLeft target source)
      (haDiagonalRight target source))
    (haDerivationToRoot (haDiagonalDerivation target source))

theorem haDiagonalEquivalence_accepted
    (target source : Predicate) :
    haEquivalenceCheck (haDiagonalProofArchive target source).quote
        (haDiagonalLeft target source).quote
        (haDiagonalRight target source).quote = true := by
  unfold haEquivalenceCheck
  rw [← haBiconditional_quote]
  exact haDiagonalProofArchive_accepted target source

def haDiagonalizeExact
    (target source : Predicate) :
    CheckedSentenceEquivalence Sentence.quote haEquivalenceCheck
      ((haDiagonalize target).applyNumeral source.raw.code)
      (target.applyNumeral
        (source.applyNumeral source.raw.code).quote) :=
  ⟨(haDiagonalProofArchive target source).quote,
    ⟨haDiagonalEquivalence_accepted target source⟩⟩

/-! ## Standard semantics and the represented HA proof predicate -/

def haTruth (sentence : Sentence) : Type := PLift sentence.models

def haProofSound
    {sentence : Sentence}
    (proof : CheckedSentenceProof Sentence.quote haProofCheck sentence) :
    haTruth sentence :=
  ⟨haDerivation_sound (haDerivationOfCheckedProof proof)
    emptyEnvironment trivial⟩

def haEquivalenceTruthForward
    {left right : Sentence}
    (equivalence : CheckedSentenceEquivalence Sentence.quote
      haEquivalenceCheck left right) :
    haTruth left → haTruth right := by
  intro leftTruth
  let biconditionalTruth := haProofSound
    (haBiconditionalProofOfCheckedEquivalence equivalence)
  rcases biconditionalTruth with ⟨biconditionalHolds⟩
  rcases leftTruth with ⟨leftHolds⟩
  exact ⟨biconditionalHolds.1 leftHolds⟩

def haEquivalenceTruthBackward
    {left right : Sentence}
    (equivalence : CheckedSentenceEquivalence Sentence.quote
      haEquivalenceCheck left right) :
    haTruth right → haTruth left := by
  intro rightTruth
  let biconditionalTruth := haProofSound
    (haBiconditionalProofOfCheckedEquivalence equivalence)
  rcases biconditionalTruth with ⟨biconditionalHolds⟩
  rcases rightTruth with ⟨rightHolds⟩
  exact ⟨biconditionalHolds.2 rightHolds⟩

/-- Object-language negation of the represented HA provability predicate. -/
def haUnprovabilityPredicate : Predicate :=
  { raw := RawFormula.neg provHA.raw
    isScoped := And.intro provHA.isScoped trivial }

theorem haUnprovabilityPredicate_spec
    (sentence : Sentence) :
    (haUnprovabilityPredicate.applyNumeral sentence.quote).models ↔
      ((provHA.applyNumeral sentence.quote).models → False) := by
  rfl

def haRepresentsUnprovabilityForward
    (sentence : Sentence) :
    haTruth (haUnprovabilityPredicate.applyNumeral sentence.quote) →
      CheckedSentenceProof Sentence.quote haProofCheck sentence → Empty := by
  intro unprovabilityTruth checkedProof
  rcases unprovabilityTruth with ⟨unprovabilityHolds⟩
  have noProvability :
      (provHA.applyNumeral sentence.quote).models → False :=
    (haUnprovabilityPredicate_spec sentence).mp unprovabilityHolds
  apply False.elim
  apply noProvability
  apply (provHA_spec sentence).mpr
  exact Nonempty.intro (haDerivationOfCheckedProof checkedProof)

def haRepresentsUnprovabilityBackward
    (sentence : Sentence) :
    (CheckedSentenceProof Sentence.quote haProofCheck sentence → Empty) →
      haTruth (haUnprovabilityPredicate.applyNumeral sentence.quote) := by
  intro noCheckedProof
  refine ⟨(haUnprovabilityPredicate_spec sentence).mpr ?_⟩
  intro provabilityTruth
  have provable : HAProvable sentence :=
    (provHA_spec sentence).mp provabilityTruth
  exact Nonempty.elim provable (fun derivation =>
    Empty.elim (noCheckedProof (haCheckedProofOfDerivation derivation)))

/-! ## Named-theory realization and correspondence -/

def heytingArithmeticEffectiveGodelSystem :
    EffectivelyPresentedSoundGodelSystem :=
  { UnaryFormula := Predicate
    Sentence := Sentence
    encodeUnary := fun predicate => predicate.raw.code
    decodeUnary := decodePredicate
    decodeUnary_encode := decodePredicate_code
    encodeSentence := Sentence.quote
    decodeSentence := decodeSentence
    decodeSentence_encode := decodeSentence_quote
    substitute := Predicate.applyNumeral
    diagonalize := haDiagonalize
    proofCheck := haProofCheck
    equivalenceCheck := haEquivalenceCheck
    diagonalizeExact := haDiagonalizeExact
    proofForward := haProofForward
    proofBackward := haProofBackward
    Truth := haTruth
    proofSound := haProofSound
    equivalenceTruthForward := haEquivalenceTruthForward
    equivalenceTruthBackward := haEquivalenceTruthBackward
    unprovabilityFormula := haUnprovabilityPredicate
    representsUnprovabilityForward := haRepresentsUnprovabilityForward
    representsUnprovabilityBackward := haRepresentsUnprovabilityBackward }

def heytingArithmeticGodelExecution :
    ExecutedGodelProduction
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax
      heytingArithmeticEffectiveGodelSystem.unprovabilityFormula
      heytingArithmeticEffectiveGodelSystem.toGodelInterpretation :=
  effectiveGodelExecution heytingArithmeticEffectiveGodelSystem

def heytingArithmeticGodelPerimetralCorrespondence :
    ExecutedGodelPerimetralCorrespondence
      heytingArithmeticGodelExecution :=
  executedGodelPerimetralCorrespondence
    heytingArithmeticGodelExecution

def heytingArithmeticAffirmativeConstitution :
    GodelAffirmativeConstitution heytingArithmeticGodelExecution :=
  heytingArithmeticGodelPerimetralCorrespondence.affirmative

def heytingArithmeticStrictContinuation :
    StrictConstitutivePrefix
      (perimeterDeployment
        (godelPerimetralPresentation heytingArithmeticGodelExecution))
      (godelPerimetralContinuation heytingArithmeticGodelExecution) :=
  heytingArithmeticGodelPerimetralCorrespondence.strictContinuation

def heytingArithmeticSameRegimeAdmissionToEmpty :
    GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution -> Empty :=
  heytingArithmeticGodelPerimetralCorrespondence.explicitAdmissionToEmpty

def heytingArithmeticSameRegimeAdmissionRejected :
    GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution -> False :=
  heytingArithmeticGodelPerimetralCorrespondence.explicitAdmissionRejected

end HeytingArithmetic
end ConstitutiveCircularity.Instances.Godel
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.decodePredicate
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.decodePredicate_code
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.proofArchiveTerminalGuard
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.proofArchiveTerminalGuard_of_accepted
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandAndBit
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandAndBit_eq
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandProofCheckFold
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandProofCheckFold_eq
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandProofCheckBit
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandProofCheckBit_eq_original
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.guardedHistoryProofCheck
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.guardedHistoryProofCheck_eq_original
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofCheck
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofCheck_eq_true_iff
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.decodeAcceptedHistoryProof
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haDerivationOfCheckedProof
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haCheckedProofOfDerivation
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haBiconditional
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haImplicationCode
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haBiconditionalCode
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haBiconditional_quote
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haEquivalenceCheck
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haBiconditionalProofOfCheckedEquivalence
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofForward
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofBackward
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haDiagonalize
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haDiagonalLeft
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haDiagonalDerivation
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haDiagonalProofArchive
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haDiagonalProofArchive_accepted
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haDiagonalEquivalence_accepted
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haDiagonalizeExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofSound
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haEquivalenceTruthForward
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haEquivalenceTruthBackward
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haUnprovabilityPredicate
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haUnprovabilityPredicate_spec
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haRepresentsUnprovabilityForward
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haRepresentsUnprovabilityBackward
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEffectiveGodelSystem
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelExecution
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelPerimetralCorrespondence
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticAffirmativeConstitution
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticStrictContinuation
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticSameRegimeAdmissionToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticSameRegimeAdmissionRejected
/- AXIOM_AUDIT_END -/
