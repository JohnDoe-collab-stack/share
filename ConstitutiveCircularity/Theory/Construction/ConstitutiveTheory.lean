import ConstitutiveCircularity.Theory.Class.FinitaryContextualTheory
import ConstitutiveCircularity.Theory.Core.TheoryMorphism

/-!
# Canonical constitutive target of a finitary contextual theory

The target reuses the source contextual syntax while making the origin of every
judgment and accepted rule explicit.  Its presentation is calculated from the
source theory; callers cannot replace either the checked rule system or the
formation authorities.
-/

inductive ConstitutiveJudgment (theory : FinitaryContextualTheory) : Type
  | encoded : RawJudgment theory.signature → ConstitutiveJudgment theory

def constitutiveJudgmentEquality (theory : FinitaryContextualTheory) :
    (left right : ConstitutiveJudgment theory) → Decidable (left = right)
  | .encoded left, .encoded right =>
      match theory.ruleSystem.judgmentEquality left right with
      | isTrue exact => isTrue (congrArg ConstitutiveJudgment.encoded exact)
      | isFalse different => isFalse (fun same => by
          cases same
          exact different rfl)

inductive ConstitutiveRawRuleCode
    (theory : FinitaryContextualTheory) : Type
  | formed : theory.ruleSystem.RawRuleCode → ConstitutiveRawRuleCode theory

def constitutiveRuleWellFormed (theory : FinitaryContextualTheory) :
    ConstitutiveRawRuleCode theory → Bool
  | .formed code => theory.ruleSystem.ruleWellFormed code

def constitutiveRawPremises (theory : FinitaryContextualTheory) :
    ConstitutiveRawRuleCode theory → List (ConstitutiveJudgment theory)
  | .formed code =>
      (theory.ruleSystem.rawPremises code).map ConstitutiveJudgment.encoded

def constitutiveRawConclusion (theory : FinitaryContextualTheory) :
    ConstitutiveRawRuleCode theory → ConstitutiveJudgment theory
  | .formed code =>
      .encoded (theory.ruleSystem.rawConclusion code)

abbrev constitutiveRuleSystem (theory : FinitaryContextualTheory) :
    CheckedRuleSystem (ConstitutiveJudgment theory) where
  judgmentEquality := constitutiveJudgmentEquality theory
  RawRuleCode := ConstitutiveRawRuleCode theory
  ruleWellFormed := constitutiveRuleWellFormed theory
  rawPremises := constitutiveRawPremises theory
  rawConclusion := constitutiveRawConclusion theory

namespace ConstitutiveRule

def sourceRule {theory : FinitaryContextualTheory}
    (rule : (constitutiveRuleSystem theory).Rule) : theory.ruleSystem.Rule := by
  rcases rule with ⟨⟨code⟩, accepted⟩
  exact ⟨code, accepted⟩

theorem codeExact {theory : FinitaryContextualTheory}
    (rule : (constitutiveRuleSystem theory).Rule) :
    (constitutiveRuleSystem theory).encodeRule rule =
      .formed (theory.ruleSystem.encodeRule (sourceRule rule)) := by
  rcases rule with ⟨⟨code⟩, accepted⟩
  rfl

end ConstitutiveRule

abbrev constitutiveEncodeMorphism (theory : FinitaryContextualTheory) :
    TheoryMorphism theory.ruleSystem (constitutiveRuleSystem theory) where
  mapJudgment := ConstitutiveJudgment.encoded
  mapRule rule :=
    ⟨.formed (theory.ruleSystem.encodeRule rule), rule.2⟩
  premisesExact _ := rfl
  conclusionExact _ := rfl

def decodeConstitutiveJudgment {theory : FinitaryContextualTheory} :
    ConstitutiveJudgment theory → RawJudgment theory.signature
  | .encoded judgment => judgment

theorem encodeDecodeConstitutiveJudgment
    {theory : FinitaryContextualTheory}
    (judgment : ConstitutiveJudgment theory) :
    ConstitutiveJudgment.encoded (decodeConstitutiveJudgment judgment) =
      judgment := by
  cases judgment
  rfl

theorem decodeEncodedConstitutiveJudgmentList
    {theory : FinitaryContextualTheory}
    (judgments : List (RawJudgment theory.signature)) :
    (judgments.map ConstitutiveJudgment.encoded).map
        decodeConstitutiveJudgment = judgments := by
  induction judgments with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg (List.cons head) inductionHypothesis

abbrev constitutiveDecodeMorphism (theory : FinitaryContextualTheory) :
    TheoryMorphism (constitutiveRuleSystem theory) theory.ruleSystem where
  mapJudgment := decodeConstitutiveJudgment
  mapRule := ConstitutiveRule.sourceRule
  premisesExact rule := by
    rcases rule with ⟨⟨code⟩, accepted⟩
    exact decodeEncodedConstitutiveJudgmentList
      (theory.ruleSystem.rawPremises code)
  conclusionExact rule := by
    rcases rule with ⟨⟨code⟩, accepted⟩
    rfl

theorem constitutiveSourceRuleRoundTrip
    {theory : FinitaryContextualTheory}
    (rule : theory.ruleSystem.Rule) :
    (constitutiveDecodeMorphism theory).mapRule
        ((constitutiveEncodeMorphism theory).mapRule rule) = rule := by
  rcases rule with ⟨code, accepted⟩
  rfl

theorem constitutiveRuleRoundTrip
    {theory : FinitaryContextualTheory}
    (rule : (constitutiveRuleSystem theory).Rule) :
    (constitutiveEncodeMorphism theory).mapRule
        ((constitutiveDecodeMorphism theory).mapRule rule) = rule := by
  rcases rule with ⟨⟨code⟩, accepted⟩
  rfl

theorem constitutiveSourceDerivationRoundTrip
    {theory : FinitaryContextualTheory}
    {judgment : RawJudgment theory.signature}
    (derivation : theory.ruleSystem.Derivation judgment) :
    (constitutiveDecodeMorphism theory).mapDerivation
        ((constitutiveEncodeMorphism theory).mapDerivation derivation) =
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (constitutiveEncodeMorphism theory) (constitutiveDecodeMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (constitutiveEncodeMorphism theory) (constitutiveDecodeMorphism theory)
    derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite (TheoryMorphism.identityMorphism theory.ruleSystem)
    (fun _ => rfl) constitutiveSourceRuleRoundTrip derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact eq_of_heq
    ((heq_of_eq sequence.symm).trans
      (compared.trans (heq_of_eq identity)))

theorem constitutiveDerivationRoundTrip
    {theory : FinitaryContextualTheory}
    {judgment : ConstitutiveJudgment theory}
    (derivation : (constitutiveRuleSystem theory).Derivation judgment) :
    TheoryMorphism.transportDerivation
        (encodeDecodeConstitutiveJudgment judgment)
        ((constitutiveEncodeMorphism theory).mapDerivation
          ((constitutiveDecodeMorphism theory).mapDerivation derivation)) =
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (constitutiveDecodeMorphism theory) (constitutiveEncodeMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (constitutiveDecodeMorphism theory) (constitutiveEncodeMorphism theory)
    derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite (TheoryMorphism.identityMorphism (constitutiveRuleSystem theory))
    encodeDecodeConstitutiveJudgment constitutiveRuleRoundTrip derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  have exactSequence : HEq
      ((constitutiveEncodeMorphism theory).mapDerivation
        ((constitutiveDecodeMorphism theory).mapDerivation derivation))
      derivation :=
    (heq_of_eq sequence.symm).trans
      (compared.trans (heq_of_eq identity))
  cases judgment with
  | encoded sourceJudgment =>
      exact eq_of_heq exactSequence

def reflectConstitutiveDerivation
    {theory : FinitaryContextualTheory}
    {judgment : RawJudgment theory.signature}
    (derivation :
      (constitutiveRuleSystem theory).Derivation (.encoded judgment)) :
    theory.ruleSystem.Derivation judgment :=
  (constitutiveDecodeMorphism theory).mapDerivation derivation

def constitutiveJudgmentSignature (theory : FinitaryContextualTheory) :
    ContextualJudgmentSignature
      (RawContextCode theory.signature)
      (RawTypeCode theory.signature)
      (RawTermCode theory.signature) where
  Judgment := ConstitutiveJudgment theory
  wellFormedContext context := .encoded (.wellFormedContext context)
  wellFormedType context type := .encoded (.wellFormedType context type)
  hasType context term type := .encoded (.hasType context term type)
  equalType context left right := .encoded (.equalType context left right)
  equalTerm context left right type :=
    .encoded (.equalTerm context left right type)

def constitutiveJudgmentClassification (theory : FinitaryContextualTheory) :
    TotalContextualJudgmentClassification
      (constitutiveJudgmentSignature theory) where
  classifyJudgment
    | .encoded (.wellFormedContext context) => .wellFormedContext context
    | .encoded (.wellFormedType context type) => .wellFormedType context type
    | .encoded (.hasType context term type) => .hasType context term type
    | .encoded (.equalType context left right) =>
        .equalType context left right
    | .encoded (.equalTerm context left right type) =>
        .equalTerm context left right type
  classifyWellFormedContextExact _ := rfl
  classifyWellFormedTypeExact _ _ := rfl
  classifyHasTypeExact _ _ _ := rfl
  classifyEqualTypeExact _ _ _ := rfl
  classifyEqualTermExact _ _ _ _ := rfl

def constitutiveSubstitutionTyping (theory : FinitaryContextualTheory) :
    ContextualSubstitutionTyping theory.contextualOperations
      (constitutiveJudgmentSignature theory) where
  expectedSubstitutionTypingPremises substitution :=
    (theory.substitutionTyping.expectedSubstitutionTypingPremises
      substitution).map ConstitutiveJudgment.encoded

theorem constitutiveListMapAppendExact
    {Source Target : Type} (map : Source → Target)
    (left right : List Source) :
    (left ++ right).map map = left.map map ++ right.map map := by
  induction left with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg (List.cons (map head)) inductionHypothesis

theorem constitutiveSubstitutionEmptyExact
    (theory : FinitaryContextualTheory)
    (source : RawContextCode theory.signature) :
    (constitutiveSubstitutionTyping theory).expectedSubstitutionTypingPremises
        (theory.contextualOperations.emptySubstitution source) = [] := by
  exact congrArg (List.map ConstitutiveJudgment.encoded)
    (theory.substitutionTypingLaws.emptyExact source)

theorem constitutiveSubstitutionExtendExact
    (theory : FinitaryContextualTheory)
    {source target : RawContextCode theory.signature}
    (initial : RawSubstitutionCode theory.signature source target)
    (type : RawTypeCode theory.signature target)
    (term : RawTermCode theory.signature source) :
    (constitutiveSubstitutionTyping theory).expectedSubstitutionTypingPremises
        (theory.contextualOperations.extendSubstitution initial type term) =
      (constitutiveSubstitutionTyping theory).expectedSubstitutionTypingPremises
          initial ++
        [(constitutiveJudgmentSignature theory).hasType source term
          (theory.contextualOperations.substituteType initial type)] := by
  rw [show
    (constitutiveSubstitutionTyping theory).expectedSubstitutionTypingPremises
        (theory.contextualOperations.extendSubstitution initial type term) =
      List.map ConstitutiveJudgment.encoded
        (theory.substitutionTyping.expectedSubstitutionTypingPremises
          (theory.contextualOperations.extendSubstitution initial type term))
    from rfl]
  rw [theory.substitutionTypingLaws.extendExact initial type term]
  exact constitutiveListMapAppendExact
    ConstitutiveJudgment.encoded
    (theory.substitutionTyping.expectedSubstitutionTypingPremises initial)
    [RawJudgment.hasType source term
      (theory.contextualOperations.substituteType initial type)]

theorem constitutiveSubstitutionTypingLaws
    (theory : FinitaryContextualTheory) :
    ContextualSubstitutionTypingLaws
      (constitutiveSubstitutionTyping theory) where
  emptyExact := constitutiveSubstitutionEmptyExact theory
  extendExact := constitutiveSubstitutionExtendExact theory

def constitutiveFormationConstruction (theory : FinitaryContextualTheory) :
    ContextualFormationConstruction theory.contextualOperations
      (constitutiveJudgmentSignature theory)
      (constitutiveRuleSystem theory) where
  emptyContextFormation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      theory.formationConstruction.emptyContextFormation
  extendContextFormation contextFormation typeFormation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationConstruction.extendContextFormation
        (reflectConstitutiveDerivation contextFormation)
        (reflectConstitutiveDerivation typeFormation))

def constitutiveFormationInversion (theory : FinitaryContextualTheory) :
    ContextualFormationInversion theory.contextualOperations
      (constitutiveJudgmentSignature theory)
      (constitutiveRuleSystem theory) where
  wellFormedContextOfType derivation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationInversion.wellFormedContextOfType
        (reflectConstitutiveDerivation derivation))
  wellFormedContextOfTyping derivation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationInversion.wellFormedContextOfTyping
        (reflectConstitutiveDerivation derivation))
  wellFormedTypeOfTyping derivation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationInversion.wellFormedTypeOfTyping
        (reflectConstitutiveDerivation derivation))
  leftTypeFormationOfEquality derivation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationInversion.leftTypeFormationOfEquality
        (reflectConstitutiveDerivation derivation))
  rightTypeFormationOfEquality derivation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationInversion.rightTypeFormationOfEquality
        (reflectConstitutiveDerivation derivation))
  leftTypingOfTermEquality derivation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationInversion.leftTypingOfTermEquality
        (reflectConstitutiveDerivation derivation))
  rightTypingOfTermEquality derivation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationInversion.rightTypingOfTermEquality
        (reflectConstitutiveDerivation derivation))
  extensionTypeFormationOfContext derivation :=
    (constitutiveEncodeMorphism theory).mapDerivation
      (theory.formationInversion.extensionTypeFormationOfContext
        (reflectConstitutiveDerivation derivation))

def constitutivePresentation (theory : FinitaryContextualTheory) :
    ContextualPresentation where
  signature := theory.signature
  ContextCode := RawContextCode theory.signature
  TypeCode := RawTypeCode theory.signature
  TermCode := RawTermCode theory.signature
  SubstitutionCode := RawSubstitutionCode theory.signature
  judgments := constitutiveJudgmentSignature theory
  judgmentClassification := constitutiveJudgmentClassification theory
  ruleSystem := constitutiveRuleSystem theory
  contextualOperations := theory.contextualOperations
  substitutionClassification := theory.substitutionClassification
  contextualOperationLaws := theory.contextualOperationLaws
  substitutionTyping := constitutiveSubstitutionTyping theory
  substitutionTypingLaws := constitutiveSubstitutionTypingLaws theory
  formationConstruction := constitutiveFormationConstruction theory
  formationInversion := constitutiveFormationInversion theory

inductive ConstitutiveTheory (theory : FinitaryContextualTheory) : Type
  | private canonical : ConstitutiveTheory theory

def constitute (theory : FinitaryContextualTheory) : ConstitutiveTheory theory :=
  .canonical

namespace ConstitutiveTheory

def presentation {theory : FinitaryContextualTheory}
    (_ : ConstitutiveTheory theory) : ContextualPresentation :=
  constitutivePresentation theory

end ConstitutiveTheory

structure EncodedConclusionReceipt
    {theory : FinitaryContextualTheory}
    (rule : (constitutiveRuleSystem theory).Rule)
    (judgment : RawJudgment theory.signature) : Type where
  sourceRule : theory.ruleSystem.Rule
  codeExact :
    (constitutiveRuleSystem theory).encodeRule rule =
      .formed (theory.ruleSystem.encodeRule sourceRule)
  conclusionExact : theory.ruleSystem.conclusion sourceRule = judgment

def encodedConclusion_inv
    {theory : FinitaryContextualTheory}
    {rule : (constitutiveRuleSystem theory).Rule}
    {judgment : RawJudgment theory.signature}
    (conclusionExact :
      (constitutiveRuleSystem theory).conclusion rule =
        ConstitutiveJudgment.encoded judgment) :
    EncodedConclusionReceipt rule judgment := by
  rcases rule with ⟨⟨code⟩, accepted⟩
  change
    ConstitutiveJudgment.encoded (theory.ruleSystem.rawConclusion code) =
      ConstitutiveJudgment.encoded judgment at conclusionExact
  cases conclusionExact
  exact ⟨⟨code, accepted⟩, rfl, rfl⟩

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveJudgment
#print axioms constitutiveJudgmentEquality
#print axioms ConstitutiveRawRuleCode
#print axioms constitutiveRuleWellFormed
#print axioms constitutiveRawPremises
#print axioms constitutiveRawConclusion
#print axioms constitutiveRuleSystem
#print axioms ConstitutiveRule.sourceRule
#print axioms ConstitutiveRule.codeExact
#print axioms constitutiveEncodeMorphism
#print axioms decodeConstitutiveJudgment
#print axioms encodeDecodeConstitutiveJudgment
#print axioms decodeEncodedConstitutiveJudgmentList
#print axioms constitutiveDecodeMorphism
#print axioms constitutiveSourceRuleRoundTrip
#print axioms constitutiveRuleRoundTrip
#print axioms constitutiveSourceDerivationRoundTrip
#print axioms constitutiveDerivationRoundTrip
#print axioms reflectConstitutiveDerivation
#print axioms constitutiveJudgmentSignature
#print axioms constitutiveJudgmentClassification
#print axioms constitutiveSubstitutionTyping
#print axioms constitutiveListMapAppendExact
#print axioms constitutiveSubstitutionEmptyExact
#print axioms constitutiveSubstitutionExtendExact
#print axioms constitutiveSubstitutionTypingLaws
#print axioms constitutiveFormationConstruction
#print axioms constitutiveFormationInversion
#print axioms constitutivePresentation
#print axioms ConstitutiveTheory
#print axioms constitute
#print axioms ConstitutiveTheory.presentation
#print axioms EncodedConclusionReceipt
#print axioms encodedConclusion_inv
/- AXIOM_AUDIT_END -/
