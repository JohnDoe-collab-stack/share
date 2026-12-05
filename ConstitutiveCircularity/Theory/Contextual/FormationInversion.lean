import ConstitutiveCircularity.Theory.Contextual.RuleCode

/-!
# Constructive inversion of contextual formation

Each field consumes the exact derivation received and returns the upstream
formation derivation required by its judgment form.
-/

structure ContextualFormationInversion
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    (operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode)
    (judgments :
      ContextualJudgmentSignature ContextCode TypeCode TermCode)
    (ruleSystem : CheckedRuleSystem judgments.Judgment) where
  wellFormedContextOfType :
    {context : ContextCode} → {type : TypeCode context} →
      ruleSystem.Derivation (judgments.wellFormedType context type) →
        ruleSystem.Derivation (judgments.wellFormedContext context)
  wellFormedContextOfTyping :
    {context : ContextCode} → {term : TermCode context} →
      {type : TypeCode context} →
      ruleSystem.Derivation (judgments.hasType context term type) →
        ruleSystem.Derivation (judgments.wellFormedContext context)
  wellFormedTypeOfTyping :
    {context : ContextCode} → {term : TermCode context} →
      {type : TypeCode context} →
      ruleSystem.Derivation (judgments.hasType context term type) →
        ruleSystem.Derivation (judgments.wellFormedType context type)
  leftTypeFormationOfEquality :
    {context : ContextCode} → {left right : TypeCode context} →
      ruleSystem.Derivation (judgments.equalType context left right) →
        ruleSystem.Derivation (judgments.wellFormedType context left)
  rightTypeFormationOfEquality :
    {context : ContextCode} → {left right : TypeCode context} →
      ruleSystem.Derivation (judgments.equalType context left right) →
        ruleSystem.Derivation (judgments.wellFormedType context right)
  leftTypingOfTermEquality :
    {context : ContextCode} → {left right : TermCode context} →
      {type : TypeCode context} →
      ruleSystem.Derivation
          (judgments.equalTerm context left right type) →
        ruleSystem.Derivation (judgments.hasType context left type)
  rightTypingOfTermEquality :
    {context : ContextCode} → {left right : TermCode context} →
      {type : TypeCode context} →
      ruleSystem.Derivation
          (judgments.equalTerm context left right type) →
        ruleSystem.Derivation (judgments.hasType context right type)
  extensionTypeFormationOfContext :
    {context : ContextCode} → {type : TypeCode context} →
      ruleSystem.Derivation
          (judgments.wellFormedContext
            (operations.extendContext context type)) →
        ruleSystem.Derivation (judgments.wellFormedType context type)

def RawContextFormationConsequence
    (signature : ContextualSignature) :
    RawContextCode signature → Type
  | ⟨_, .empty⟩ => Unit
  | ⟨_, .extend context type⟩ =>
      (rawRuleSystem signature).Derivation
        (.wellFormedType (rawContextCode context) type)

def RawFormationConsequence
    (signature : ContextualSignature) : RawJudgment signature → Type
  | .typing ⟨context, _term, type⟩ =>
      (rawRuleSystem signature).Derivation (.wellFormedContext context) ×
        (rawRuleSystem signature).Derivation
          (.wellFormedType context type)
  | .nonTyping (.wellFormedContext context) =>
      RawContextFormationConsequence signature context
  | .nonTyping (.wellFormedType context _type) =>
      (rawRuleSystem signature).Derivation (.wellFormedContext context)
  | .nonTyping (.equalType context left right) =>
      (rawRuleSystem signature).Derivation
          (.wellFormedType context left) ×
        (rawRuleSystem signature).Derivation
          (.wellFormedType context right)
  | .nonTyping (.equalTerm context left right type) =>
      (rawRuleSystem signature).Derivation
          (.hasType context left type) ×
        (rawRuleSystem signature).Derivation
          (.hasType context right type)

def firstRawDerivation
    {signature : ContextualSignature}
    {head : RawJudgment signature}
    {tail : List (RawJudgment signature)} :
    (rawRuleSystem signature).DerivationList (head :: tail) →
      (rawRuleSystem signature).Derivation head
  | .cons head _ => head

def secondRawDerivation
    {signature : ContextualSignature}
    {first second : RawJudgment signature}
    {tail : List (RawJudgment signature)} :
    (rawRuleSystem signature).DerivationList (first :: second :: tail) →
      (rawRuleSystem signature).Derivation second
  | .cons _ (.cons second _) => second

def rawFormationConsequenceOfRule
    {signature : ContextualSignature}
    (rule : (rawRuleSystem signature).Rule)
    (premises :
      (rawRuleSystem signature).DerivationList
        ((rawRuleSystem signature).premises rule)) :
    RawFormationConsequence signature
      ((rawRuleSystem signature).conclusion rule) :=
      match rule with
      | ⟨RawRuleCode.beta _payload, _accepted⟩ =>
          ⟨firstRawDerivation premises, secondRawDerivation premises⟩
      | ⟨RawRuleCode.nonBeta code, _accepted⟩ =>
          match code with
          | .emptyContextFormation => ()
          | .extendContextFormation _context _type =>
              secondRawDerivation premises
          | .baseTypeFormation _context _symbol =>
              firstRawDerivation premises
          | .familyTypeFormation _context _symbol _arguments =>
              firstRawDerivation premises
          | .piTypeFormation _context _domain _codomain =>
              firstRawDerivation premises
          | .variableTyping _context _index =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .abstractionTyping _context _domain _body _codomain =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .applicationTyping _context _function _argument _domain
              _codomain =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .substitutionTyping _source _target _substitution _term _type =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .piCongruence _context _domain _left _right =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .abstractionCongruence _context _domain _left _right
              _codomain =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .applicationCongruence _context _left _right _argument
              _domain _codomain =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .typeReflexivity _context _type =>
              ⟨firstRawDerivation premises, firstRawDerivation premises⟩
          | .termReflexivity _context _term _type =>
              ⟨firstRawDerivation premises, firstRawDerivation premises⟩
          | .typeSymmetry _context _left _right =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .termSymmetry _context _left _right _type =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .typeTransitivity _context _left _middle _right =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .termTransitivity _context _left _middle _right _type =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩
          | .conversion _context _term _sourceType _targetType =>
              ⟨firstRawDerivation premises, secondRawDerivation premises⟩

def rawFormationConsequenceOfDerivation
    {signature : ContextualSignature}
    {judgment : RawJudgment signature}
    (derivation : (rawRuleSystem signature).Derivation judgment) :
    RawFormationConsequence signature judgment :=
  match derivation with
  | .apply rule premises => rawFormationConsequenceOfRule rule premises

def rawContextualFormationInversion
    (signature : ContextualSignature) :
    ContextualFormationInversion
      (rawContextualOperations signature)
      (rawJudgmentSignature signature)
      (rawRuleSystem signature) where
  wellFormedContextOfType derivation :=
    rawFormationConsequenceOfDerivation derivation
  wellFormedContextOfTyping derivation :=
    (rawFormationConsequenceOfDerivation derivation).1
  wellFormedTypeOfTyping derivation :=
    (rawFormationConsequenceOfDerivation derivation).2
  leftTypeFormationOfEquality derivation :=
    (rawFormationConsequenceOfDerivation derivation).1
  rightTypeFormationOfEquality derivation :=
    (rawFormationConsequenceOfDerivation derivation).2
  leftTypingOfTermEquality derivation :=
    (rawFormationConsequenceOfDerivation derivation).1
  rightTypingOfTermEquality derivation :=
    (rawFormationConsequenceOfDerivation derivation).2
  extensionTypeFormationOfContext derivation :=
    rawFormationConsequenceOfDerivation derivation

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualFormationInversion
#print axioms RawContextFormationConsequence
#print axioms RawFormationConsequence
#print axioms firstRawDerivation
#print axioms secondRawDerivation
#print axioms rawFormationConsequenceOfRule
#print axioms rawFormationConsequenceOfDerivation
#print axioms rawContextualFormationInversion
/- AXIOM_AUDIT_END -/
