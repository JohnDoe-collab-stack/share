import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Contextual.SubstitutionTyping

/-!
# Closed contextual rule code

This module owns the single positive rule-code family of the first contextual
class.  Formation, typing, beta, congruence, equality closure and conversion
are constructors of this one family; their premises and conclusions are
computed before the checked rule system is formed.
-/

def instantiateTop {signature : ContextualSignature} {scope : Nat}
    (argument : RawTerm signature scope) :
    Fin (scope + 1) → RawTerm signature scope
  | ⟨0, _⟩ => argument
  | ⟨index + 1, bound⟩ =>
      .var ⟨index, Nat.lt_of_succ_lt_succ bound⟩

def familyTypingPremisesAt
    {signature : ContextualSignature} {scope length : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.typeFamilyCount)
    (arguments : RawTermVector signature scope length)
    (parameterBase : Fin length → Fin signature.baseTypeCount) :
    List (RawJudgment signature) :=
  match arguments with
  | .nil => []
  | .cons head tail =>
      .hasType (rawContextCode context) head
          (.base (parameterBase ⟨0, Nat.zero_lt_succ _⟩)) ::
        familyTypingPremisesAt context symbol tail
          (fun index =>
            parameterBase
              ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩)

def familyTypingPremises
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.typeFamilyCount)
    (arguments :
      RawTermVector signature scope (signature.typeFamilyArity symbol)) :
    List (RawJudgment signature) :=
  familyTypingPremisesAt context symbol arguments
    (signature.typeFamilyParameterBase symbol)

def betaSourceTerm {signature : ContextualSignature} {scope : Nat}
    (domain : RawType signature scope)
    (body : RawTerm signature (scope + 1))
    (argument : RawTerm signature scope) : RawTerm signature scope :=
  .application (.abstraction domain body) argument

def betaTargetTerm {signature : ContextualSignature} {scope : Nat}
    (body : RawTerm signature (scope + 1))
    (argument : RawTerm signature scope) : RawTerm signature scope :=
  substituteTerm (instantiateTop argument) body

def betaTargetType {signature : ContextualSignature} {scope : Nat}
    (codomain : RawType signature (scope + 1))
    (argument : RawTerm signature scope) : RawType signature scope :=
  substituteType (instantiateTop argument) codomain

structure RawBetaRulePayload (signature : ContextualSignature) : Type where
  scope : Nat
  context : Context signature scope
  domain : RawType signature scope
  codomain : RawType signature (scope + 1)
  body : RawTerm signature (scope + 1)
  argument : RawTerm signature scope

inductive RawNonBetaRuleCode (signature : ContextualSignature) : Type
  | emptyContextFormation
  | extendContextFormation {scope : Nat}
      (context : Context signature scope) (type : RawType signature scope)
  | baseTypeFormation {scope : Nat}
      (context : Context signature scope)
      (symbol : Fin signature.baseTypeCount)
  | familyTypeFormation {scope : Nat}
      (context : Context signature scope)
      (symbol : Fin signature.typeFamilyCount)
      (arguments :
        RawTermVector signature scope (signature.typeFamilyArity symbol))
  | piTypeFormation {scope : Nat}
      (context : Context signature scope)
      (domain : RawType signature scope)
      (codomain : RawType signature (scope + 1))
  | variableTyping {scope : Nat}
      (context : Context signature scope) (index : Fin scope)
  | abstractionTyping {scope : Nat}
      (context : Context signature scope)
      (domain : RawType signature scope)
      (body : RawTerm signature (scope + 1))
      (codomain : RawType signature (scope + 1))
  | applicationTyping {scope : Nat}
      (context : Context signature scope)
      (function argument : RawTerm signature scope)
      (domain : RawType signature scope)
      (codomain : RawType signature (scope + 1))
  | substitutionTyping
      (source target : RawContextCode signature)
      (substitution : RawSubstitutionCode signature source target)
      (term : RawTermCode signature target)
      (type : RawTypeCode signature target)
  | piCongruence {scope : Nat}
      (context : Context signature scope)
      (domain : RawType signature scope)
      (left right : RawType signature (scope + 1))
  | abstractionCongruence {scope : Nat}
      (context : Context signature scope)
      (domain : RawType signature scope)
      (left right : RawTerm signature (scope + 1))
      (codomain : RawType signature (scope + 1))
  | applicationCongruence {scope : Nat}
      (context : Context signature scope)
      (left right argument : RawTerm signature scope)
      (domain : RawType signature scope)
      (codomain : RawType signature (scope + 1))
  | typeReflexivity {scope : Nat}
      (context : Context signature scope) (type : RawType signature scope)
  | termReflexivity {scope : Nat}
      (context : Context signature scope)
      (term : RawTerm signature scope) (type : RawType signature scope)
  | typeSymmetry {scope : Nat}
      (context : Context signature scope)
      (left right : RawType signature scope)
  | termSymmetry {scope : Nat}
      (context : Context signature scope)
      (left right : RawTerm signature scope) (type : RawType signature scope)
  | typeTransitivity {scope : Nat}
      (context : Context signature scope)
      (left middle right : RawType signature scope)
  | termTransitivity {scope : Nat}
      (context : Context signature scope)
      (left middle right : RawTerm signature scope)
      (type : RawType signature scope)
  | conversion {scope : Nat}
      (context : Context signature scope)
      (term : RawTerm signature scope)
      (sourceType targetType : RawType signature scope)

inductive RawRuleCode (signature : ContextualSignature) : Type
  | beta (payload : RawBetaRulePayload signature)
  | nonBeta (payload : RawNonBetaRuleCode signature)

def RawRuleCode.betaEquality {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (domain : RawType signature scope)
    (codomain : RawType signature (scope + 1))
    (body : RawTerm signature (scope + 1))
    (argument : RawTerm signature scope) : RawRuleCode signature :=
  .beta ⟨scope, context, domain, codomain, body, argument⟩

def rawNonBetaRuleWellFormed {signature : ContextualSignature} :
    RawNonBetaRuleCode signature → Bool
  | .emptyContextFormation => signature.ruleRegime.contextFormation
  | .extendContextFormation _ _ => signature.ruleRegime.contextFormation
  | .baseTypeFormation _ _ => signature.ruleRegime.typeFormation
  | .familyTypeFormation _ _ _ => signature.ruleRegime.typeFormation
  | .piTypeFormation _ _ _ => signature.ruleRegime.typeFormation
  | .variableTyping _ _ => signature.ruleRegime.termTyping
  | .abstractionTyping _ _ _ _ => signature.ruleRegime.termTyping
  | .applicationTyping _ _ _ _ _ => signature.ruleRegime.termTyping
  | .substitutionTyping _ _ _ _ _ => signature.ruleRegime.termTyping
  | .piCongruence _ _ _ _ =>
      signature.ruleRegime.typeEquality && signature.ruleRegime.congruence
  | .abstractionCongruence _ _ _ _ _ =>
      signature.ruleRegime.termEquality && signature.ruleRegime.congruence
  | .applicationCongruence _ _ _ _ _ _ =>
      signature.ruleRegime.termEquality && signature.ruleRegime.congruence
  | .typeReflexivity _ _ =>
      signature.ruleRegime.typeEquality && signature.ruleRegime.reflexivity
  | .termReflexivity _ _ _ =>
      signature.ruleRegime.termEquality && signature.ruleRegime.reflexivity
  | .typeSymmetry _ _ _ =>
      signature.ruleRegime.typeEquality && signature.ruleRegime.symmetry
  | .termSymmetry _ _ _ _ =>
      signature.ruleRegime.termEquality && signature.ruleRegime.symmetry
  | .typeTransitivity _ _ _ _ =>
      signature.ruleRegime.typeEquality && signature.ruleRegime.transitivity
  | .termTransitivity _ _ _ _ _ =>
      signature.ruleRegime.termEquality && signature.ruleRegime.transitivity
  | .conversion _ _ _ _ =>
      signature.ruleRegime.termTyping && signature.ruleRegime.typeEquality

def rawRuleWellFormed {signature : ContextualSignature} :
    RawRuleCode signature → Bool
  | .beta _ =>
      signature.ruleRegime.termEquality && signature.ruleRegime.beta
  | .nonBeta code => rawNonBetaRuleWellFormed code

def rawNonBetaRulePremises {signature : ContextualSignature} :
    RawNonBetaRuleCode signature → List (RawJudgment signature)
  | .emptyContextFormation => []
  | .extendContextFormation context type =>
      [.wellFormedContext (rawContextCode context),
        .wellFormedType (rawContextCode context) type]
  | .baseTypeFormation context _ =>
      [.wellFormedContext (rawContextCode context)]
  | .familyTypeFormation context symbol arguments =>
      .wellFormedContext (rawContextCode context) ::
        familyTypingPremises context symbol arguments
  | .piTypeFormation context domain codomain =>
      [.wellFormedContext (rawContextCode context),
        .wellFormedType (rawContextCode context) domain,
        .wellFormedType
          (rawContextCode (.extend context domain)) codomain]
  | .variableTyping context index =>
      [.wellFormedContext (rawContextCode context),
        .wellFormedType (rawContextCode context) (context.lookupType index)]
  | .abstractionTyping context domain body codomain =>
      [.wellFormedContext (rawContextCode context),
        .wellFormedType (rawContextCode context) (.pi domain codomain),
        .wellFormedType (rawContextCode context) domain,
        .hasType (rawContextCode (.extend context domain)) body codomain]
  | .applicationTyping context function argument domain codomain =>
      [.wellFormedContext (rawContextCode context),
        .wellFormedType (rawContextCode context)
          (substituteType (instantiateTop argument) codomain),
        .hasType (rawContextCode context) function (.pi domain codomain),
        .hasType (rawContextCode context) argument domain]
  | .substitutionTyping source target substitution term type =>
      .wellFormedContext source ::
        .wellFormedType source
          (substituteType (fun index => substitution.termAt index) type) ::
        .hasType target term type ::
        substitutionTypingPremises source substitution
  | .piCongruence context domain left right =>
      [.wellFormedType (rawContextCode context) (.pi domain left),
        .wellFormedType (rawContextCode context) (.pi domain right),
        .wellFormedType (rawContextCode context) domain,
        .equalType (rawContextCode (.extend context domain)) left right]
  | .abstractionCongruence context domain left right codomain =>
      [.hasType (rawContextCode context) (.abstraction domain left)
          (.pi domain codomain),
        .hasType (rawContextCode context) (.abstraction domain right)
          (.pi domain codomain),
        .equalTerm (rawContextCode (.extend context domain))
        left right codomain]
  | .applicationCongruence context left right argument domain codomain =>
      [.hasType (rawContextCode context) (.application left argument)
          (substituteType (instantiateTop argument) codomain),
        .hasType (rawContextCode context) (.application right argument)
          (substituteType (instantiateTop argument) codomain),
        .equalTerm (rawContextCode context) left right (.pi domain codomain),
        .hasType (rawContextCode context) argument domain]
  | .typeReflexivity context type =>
      [.wellFormedType (rawContextCode context) type]
  | .termReflexivity context term type =>
      [.hasType (rawContextCode context) term type]
  | .typeSymmetry context left right =>
      [.wellFormedType (rawContextCode context) right,
        .wellFormedType (rawContextCode context) left,
        .equalType (rawContextCode context) left right]
  | .termSymmetry context left right type =>
      [.hasType (rawContextCode context) right type,
        .hasType (rawContextCode context) left type,
        .equalTerm (rawContextCode context) left right type]
  | .typeTransitivity context left middle right =>
      [.wellFormedType (rawContextCode context) left,
        .wellFormedType (rawContextCode context) right,
        .equalType (rawContextCode context) left middle,
        .equalType (rawContextCode context) middle right]
  | .termTransitivity context left middle right type =>
      [.hasType (rawContextCode context) left type,
        .hasType (rawContextCode context) right type,
        .equalTerm (rawContextCode context) left middle type,
        .equalTerm (rawContextCode context) middle right type]
  | .conversion context term sourceType targetType =>
      [.wellFormedContext (rawContextCode context),
        .wellFormedType (rawContextCode context) targetType,
        .hasType (rawContextCode context) term sourceType,
        .equalType (rawContextCode context) sourceType targetType]

def rawRulePremises {signature : ContextualSignature} :
    RawRuleCode signature → List (RawJudgment signature)
  | .beta payload =>
      [.hasType (rawContextCode payload.context)
          (betaSourceTerm payload.domain payload.body payload.argument)
          (betaTargetType payload.codomain payload.argument),
        .hasType (rawContextCode payload.context)
          (betaTargetTerm payload.body payload.argument)
          (betaTargetType payload.codomain payload.argument),
        .wellFormedContext (rawContextCode payload.context),
        .wellFormedType (rawContextCode payload.context)
          (betaTargetType payload.codomain payload.argument)]
  | .nonBeta code => rawNonBetaRulePremises code

def rawNonBetaRuleConclusion {signature : ContextualSignature} :
    RawNonBetaRuleCode signature → RawJudgment signature
  | .emptyContextFormation =>
      .wellFormedContext (rawContextCode .empty)
  | .extendContextFormation context type =>
      .wellFormedContext (rawContextCode (.extend context type))
  | .baseTypeFormation context symbol =>
      .wellFormedType (rawContextCode context) (.base symbol)
  | .familyTypeFormation context symbol arguments =>
      .wellFormedType (rawContextCode context) (.family symbol arguments)
  | .piTypeFormation context domain codomain =>
      .wellFormedType (rawContextCode context) (.pi domain codomain)
  | .variableTyping context index =>
      .hasType (rawContextCode context) (.var index)
        (context.lookupType index)
  | .abstractionTyping context domain body codomain =>
      .hasType (rawContextCode context) (.abstraction domain body)
        (.pi domain codomain)
  | .applicationTyping context function argument _domain codomain =>
      .hasType (rawContextCode context) (.application function argument)
        (substituteType (instantiateTop argument) codomain)
  | .substitutionTyping source _target substitution term type =>
      .hasType source
        (substituteTerm (fun index => substitution.termAt index) term)
        (substituteType (fun index => substitution.termAt index) type)
  | .piCongruence context domain left right =>
      .equalType (rawContextCode context) (.pi domain left) (.pi domain right)
  | .abstractionCongruence context domain left right codomain =>
      .equalTerm (rawContextCode context)
        (.abstraction domain left) (.abstraction domain right)
        (.pi domain codomain)
  | .applicationCongruence context left right argument _domain codomain =>
      .equalTerm (rawContextCode context)
        (.application left argument) (.application right argument)
        (substituteType (instantiateTop argument) codomain)
  | .typeReflexivity context type =>
      .equalType (rawContextCode context) type type
  | .termReflexivity context term type =>
      .equalTerm (rawContextCode context) term term type
  | .typeSymmetry context left right =>
      .equalType (rawContextCode context) right left
  | .termSymmetry context left right type =>
      .equalTerm (rawContextCode context) right left type
  | .typeTransitivity context left _middle right =>
      .equalType (rawContextCode context) left right
  | .termTransitivity context left _middle right type =>
      .equalTerm (rawContextCode context) left right type
  | .conversion context term _sourceType targetType =>
      .hasType (rawContextCode context) term targetType

def rawRuleConclusion {signature : ContextualSignature} :
    RawRuleCode signature → RawJudgment signature
  | .beta payload =>
      .equalTerm (rawContextCode payload.context)
        (betaSourceTerm payload.domain payload.body payload.argument)
        (betaTargetTerm payload.body payload.argument)
        (betaTargetType payload.codomain payload.argument)
  | .nonBeta code => rawNonBetaRuleConclusion code

def rawRuleSystem (signature : ContextualSignature) :
    CheckedRuleSystem (RawJudgment signature) where
  judgmentEquality := rawJudgmentEquality
  RawRuleCode := RawRuleCode signature
  ruleWellFormed := rawRuleWellFormed
  rawPremises := rawRulePremises
  rawConclusion := rawRuleConclusion

def acceptedNonBetaRule
    {signature : ContextualSignature}
    (code : RawNonBetaRuleCode signature)
    (accepted : rawNonBetaRuleWellFormed code = true) :
    (rawRuleSystem signature).Rule :=
  ⟨.nonBeta code, accepted⟩

def acceptedBetaRule
    {signature : ContextualSignature}
    (payload : RawBetaRulePayload signature)
    (accepted :
      (signature.ruleRegime.termEquality && signature.ruleRegime.beta) = true) :
    (rawRuleSystem signature).Rule :=
  ⟨.beta payload, accepted⟩

/- AXIOM_AUDIT_BEGIN -/
#print axioms instantiateTop
#print axioms familyTypingPremisesAt
#print axioms familyTypingPremises
#print axioms betaSourceTerm
#print axioms betaTargetTerm
#print axioms betaTargetType
#print axioms RawBetaRulePayload
#print axioms RawNonBetaRuleCode
#print axioms RawRuleCode
#print axioms RawRuleCode.betaEquality
#print axioms rawNonBetaRuleWellFormed
#print axioms rawRuleWellFormed
#print axioms rawNonBetaRulePremises
#print axioms rawRulePremises
#print axioms rawNonBetaRuleConclusion
#print axioms rawRuleConclusion
#print axioms rawRuleSystem
#print axioms acceptedNonBetaRule
#print axioms acceptedBetaRule
/- AXIOM_AUDIT_END -/
