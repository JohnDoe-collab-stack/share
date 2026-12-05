import ConstitutiveCircularity.Theory.Contextual.RuleCode
import ConstitutiveCircularity.Theory.Contextual.SignatureMorphism
import ConstitutiveCircularity.Theory.Core.TheoryMorphism

/-!
# Raw contextual translation induced by a signature morphism

The translation is calculated from the received signature morphism.  It maps
contexts, dependent renaming and substitution codes, judgments and every raw
rule constructor while retaining their scopes and indices.  Rule-regime
extension is consumed only to prove that an accepted source code remains
accepted by the target regime.
-/

namespace SignatureMorphism

theorem rawBoolAndTrueIff (left right : Bool) :
    (left && right) = true ↔ left = true ∧ right = true := by
  cases left <;> cases right <;> decide

theorem rawBoolAndTrueLeft {left right : Bool} :
    (left && right) = true → left = true :=
  fun exact => ((rawBoolAndTrueIff left right).mp exact).1

theorem rawBoolAndTrueRight {left right : Bool} :
    (left && right) = true → right = true :=
  fun exact => ((rawBoolAndTrueIff left right).mp exact).2

theorem rawBoolAndTrueOf {left right : Bool}
    (leftExact : left = true) (rightExact : right = true) :
    (left && right) = true :=
  (rawBoolAndTrueIff left right).mpr ⟨leftExact, rightExact⟩

def mapRawContextCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target) :
    RawContextCode source → RawContextCode target
  | ⟨scope, context⟩ => ⟨scope, morphism.mapContext context⟩

def mapRawRenamingCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source} :
    RawRenamingCode source sourceContext targetContext →
      RawRenamingCode target
        (morphism.mapRawContextCode sourceContext)
        (morphism.mapRawContextCode targetContext)
  | .empty => .empty
  | .extend initial type index =>
      .extend (morphism.mapRawRenamingCode initial)
        (morphism.mapRawType type) index

def mapRawSubstitutionCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source} :
    RawSubstitutionCode source sourceContext targetContext →
      RawSubstitutionCode target
        (morphism.mapRawContextCode sourceContext)
        (morphism.mapRawContextCode targetContext)
  | .empty => .empty
  | .extend initial type term =>
      .extend (morphism.mapRawSubstitutionCode initial)
        (morphism.mapRawType type) (morphism.mapRawTerm term)

def mapRawJudgment
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target) :
    RawJudgment source → RawJudgment target
  | .typing ⟨context, term, type⟩ =>
      .hasType (morphism.mapRawContextCode context)
        (morphism.mapRawTerm term) (morphism.mapRawType type)
  | .nonTyping (.wellFormedContext context) =>
      .wellFormedContext (morphism.mapRawContextCode context)
  | .nonTyping (.wellFormedType context type) =>
      .wellFormedType (morphism.mapRawContextCode context)
        (morphism.mapRawType type)
  | .nonTyping (.equalType context left right) =>
      .equalType (morphism.mapRawContextCode context)
        (morphism.mapRawType left) (morphism.mapRawType right)
  | .nonTyping (.equalTerm context left right type) =>
      .equalTerm (morphism.mapRawContextCode context)
        (morphism.mapRawTerm left) (morphism.mapRawTerm right)
        (morphism.mapRawType type)

def mapRawBetaRulePayload
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target) :
    RawBetaRulePayload source → RawBetaRulePayload target
  | ⟨scope, context, domain, codomain, body, argument⟩ =>
      ⟨scope, morphism.mapContext context, morphism.mapRawType domain,
        morphism.mapRawType codomain, morphism.mapRawTerm body,
        morphism.mapRawTerm argument⟩

def mapRawNonBetaRuleCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target) :
    RawNonBetaRuleCode source → RawNonBetaRuleCode target
  | .emptyContextFormation => .emptyContextFormation
  | .extendContextFormation context type =>
      .extendContextFormation (morphism.mapContext context)
        (morphism.mapRawType type)
  | .baseTypeFormation context symbol =>
      .baseTypeFormation (morphism.mapContext context)
        (morphism.mapBaseType symbol)
  | .familyTypeFormation context symbol arguments =>
      .familyTypeFormation (morphism.mapContext context)
        (morphism.mapTypeFamily symbol)
        (transportRawTermVector (morphism.arityExact symbol)
          (morphism.mapRawTermVector arguments))
  | .piTypeFormation context domain codomain =>
      .piTypeFormation (morphism.mapContext context)
        (morphism.mapRawType domain) (morphism.mapRawType codomain)
  | .variableTyping context index =>
      .variableTyping (morphism.mapContext context) index
  | .abstractionTyping context domain body codomain =>
      .abstractionTyping (morphism.mapContext context)
        (morphism.mapRawType domain) (morphism.mapRawTerm body)
        (morphism.mapRawType codomain)
  | .applicationTyping context function argument domain codomain =>
      .applicationTyping (morphism.mapContext context)
        (morphism.mapRawTerm function) (morphism.mapRawTerm argument)
        (morphism.mapRawType domain) (morphism.mapRawType codomain)
  | .substitutionTyping sourceContext targetContext substitution term type =>
      .substitutionTyping
        (morphism.mapRawContextCode sourceContext)
        (morphism.mapRawContextCode targetContext)
        (morphism.mapRawSubstitutionCode substitution)
        (morphism.mapRawTerm term) (morphism.mapRawType type)
  | .piCongruence context domain left right =>
      .piCongruence (morphism.mapContext context)
        (morphism.mapRawType domain) (morphism.mapRawType left)
        (morphism.mapRawType right)
  | .abstractionCongruence context domain left right codomain =>
      .abstractionCongruence (morphism.mapContext context)
        (morphism.mapRawType domain) (morphism.mapRawTerm left)
        (morphism.mapRawTerm right) (morphism.mapRawType codomain)
  | .applicationCongruence context left right argument domain codomain =>
      .applicationCongruence (morphism.mapContext context)
        (morphism.mapRawTerm left) (morphism.mapRawTerm right)
        (morphism.mapRawTerm argument) (morphism.mapRawType domain)
        (morphism.mapRawType codomain)
  | .typeReflexivity context type =>
      .typeReflexivity (morphism.mapContext context)
        (morphism.mapRawType type)
  | .termReflexivity context term type =>
      .termReflexivity (morphism.mapContext context)
        (morphism.mapRawTerm term) (morphism.mapRawType type)
  | .typeSymmetry context left right =>
      .typeSymmetry (morphism.mapContext context)
        (morphism.mapRawType left) (morphism.mapRawType right)
  | .termSymmetry context left right type =>
      .termSymmetry (morphism.mapContext context)
        (morphism.mapRawTerm left) (morphism.mapRawTerm right)
        (morphism.mapRawType type)
  | .typeTransitivity context left middle right =>
      .typeTransitivity (morphism.mapContext context)
        (morphism.mapRawType left) (morphism.mapRawType middle)
        (morphism.mapRawType right)
  | .termTransitivity context left middle right type =>
      .termTransitivity (morphism.mapContext context)
        (morphism.mapRawTerm left) (morphism.mapRawTerm middle)
        (morphism.mapRawTerm right) (morphism.mapRawType type)
  | .conversion context term sourceType targetType =>
      .conversion (morphism.mapContext context)
        (morphism.mapRawTerm term) (morphism.mapRawType sourceType)
        (morphism.mapRawType targetType)

def mapRawRuleCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target) :
    RawRuleCode source → RawRuleCode target
  | .beta payload => .beta (morphism.mapRawBetaRulePayload payload)
  | .nonBeta payload => .nonBeta (morphism.mapRawNonBetaRuleCode payload)

theorem mapRawJudgment_wellFormedContext
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (context : RawContextCode source) :
    morphism.mapRawJudgment (.wellFormedContext context) =
      .wellFormedContext (morphism.mapRawContextCode context) :=
  rfl

theorem mapRawJudgment_wellFormedType
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (context : RawContextCode source) (type : RawTypeCode source context) :
    morphism.mapRawJudgment (.wellFormedType context type) =
      .wellFormedType (morphism.mapRawContextCode context)
        (morphism.mapRawType type) :=
  rfl

theorem mapRawJudgment_hasType
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (context : RawContextCode source) (term : RawTermCode source context)
    (type : RawTypeCode source context) :
    morphism.mapRawJudgment (.hasType context term type) =
      .hasType (morphism.mapRawContextCode context)
        (morphism.mapRawTerm term) (morphism.mapRawType type) :=
  rfl

theorem mapRawJudgment_equalType
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (context : RawContextCode source) (left right : RawTypeCode source context) :
    morphism.mapRawJudgment (.equalType context left right) =
      .equalType (morphism.mapRawContextCode context)
        (morphism.mapRawType left) (morphism.mapRawType right) :=
  rfl

theorem mapRawJudgment_equalTerm
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (context : RawContextCode source) (left right : RawTermCode source context)
    (type : RawTypeCode source context) :
    morphism.mapRawJudgment (.equalTerm context left right type) =
      .equalTerm (morphism.mapRawContextCode context)
        (morphism.mapRawTerm left) (morphism.mapRawTerm right)
        (morphism.mapRawType type) :=
  rfl

theorem mapRawRuleCode_beta
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (payload : RawBetaRulePayload source) :
    morphism.mapRawRuleCode (.beta payload) =
      .beta (morphism.mapRawBetaRulePayload payload) :=
  rfl

theorem mapRawRuleCode_nonBeta
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (payload : RawNonBetaRuleCode source) :
    morphism.mapRawRuleCode (.nonBeta payload) =
      .nonBeta (morphism.mapRawNonBetaRuleCode payload) :=
  rfl

theorem identity_mapRawContextCode
    {signature : ContextualSignature}
    (context : RawContextCode signature) :
    (identity signature).mapRawContextCode context = context := by
  cases context with
  | mk scope entries =>
      exact congrArg (RawContextCode.mk scope)
        (identity_mapContext entries)

theorem compose_mapRawContextCode
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (context : RawContextCode first) :
    (compose left right).mapRawContextCode context =
      right.mapRawContextCode (left.mapRawContextCode context) := by
  cases context with
  | mk scope entries =>
      exact congrArg (RawContextCode.mk scope)
        (compose_mapContext left right entries)

theorem heqRawRenamingEmpty
    {signature : ContextualSignature}
    {sourceLeft sourceRight : RawContextCode signature}
    (sourceExact : sourceLeft = sourceRight) :
    HEq (RawRenamingCode.empty (source := sourceLeft))
      (RawRenamingCode.empty (source := sourceRight)) := by
  cases sourceExact
  rfl

theorem heqRawRenamingExtend
    {signature : ContextualSignature}
    {sourceLeft sourceRight : RawContextCode signature}
    {scope : Nat}
    {targetLeft targetRight : Context signature scope}
    {initialLeft :
      RawRenamingCode signature sourceLeft (rawContextCode targetLeft)}
    {initialRight :
      RawRenamingCode signature sourceRight (rawContextCode targetRight)}
    {typeLeft typeRight : RawType signature scope}
    {indexLeft : Fin sourceLeft.scope}
    {indexRight : Fin sourceRight.scope}
    (sourceExact : sourceLeft = sourceRight)
    (targetExact : targetLeft = targetRight)
    (initialExact : HEq initialLeft initialRight)
    (typeExact : typeLeft = typeRight)
    (indexExact : HEq indexLeft indexRight) :
    HEq (RawRenamingCode.extend initialLeft typeLeft indexLeft)
      (RawRenamingCode.extend initialRight typeRight indexRight) := by
  cases sourceExact
  cases targetExact
  cases initialExact
  cases typeExact
  cases indexExact
  rfl

theorem identity_mapRawRenamingCode
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (code : RawRenamingCode signature source target) :
    HEq ((identity signature).mapRawRenamingCode code) code := by
  induction code with
  | empty =>
      exact heqRawRenamingEmpty (identity_mapRawContextCode source)
  | extend initial type index ih =>
      exact heqRawRenamingExtend (identity_mapRawContextCode source)
        (identity_mapContext _) ih (identity_mapRawType type) HEq.rfl

theorem compose_mapRawRenamingCode
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    {source target : RawContextCode first}
    (code : RawRenamingCode first source target) :
    HEq ((compose left right).mapRawRenamingCode code)
      (right.mapRawRenamingCode (left.mapRawRenamingCode code)) := by
  induction code with
  | empty =>
      exact heqRawRenamingEmpty
        (compose_mapRawContextCode left right source)
  | extend initial type index ih =>
      exact heqRawRenamingExtend
        (compose_mapRawContextCode left right source)
        (compose_mapContext left right _) ih
        (compose_mapRawType left right type) HEq.rfl

theorem heqRawSubstitutionEmpty
    {signature : ContextualSignature}
    {sourceLeft sourceRight : RawContextCode signature}
    (sourceExact : sourceLeft = sourceRight) :
    HEq (RawSubstitutionCode.empty (source := sourceLeft))
      (RawSubstitutionCode.empty (source := sourceRight)) := by
  cases sourceExact
  rfl

theorem heqRawSubstitutionExtend
    {signature : ContextualSignature}
    {sourceLeft sourceRight : RawContextCode signature}
    {scope : Nat}
    {targetLeft targetRight : Context signature scope}
    {initialLeft :
      RawSubstitutionCode signature sourceLeft (rawContextCode targetLeft)}
    {initialRight :
      RawSubstitutionCode signature sourceRight (rawContextCode targetRight)}
    {typeLeft typeRight : RawType signature scope}
    {termLeft : RawTerm signature sourceLeft.scope}
    {termRight : RawTerm signature sourceRight.scope}
    (sourceExact : sourceLeft = sourceRight)
    (targetExact : targetLeft = targetRight)
    (initialExact : HEq initialLeft initialRight)
    (typeExact : typeLeft = typeRight)
    (termExact : HEq termLeft termRight) :
    HEq (RawSubstitutionCode.extend initialLeft typeLeft termLeft)
      (RawSubstitutionCode.extend initialRight typeRight termRight) := by
  cases sourceExact
  cases targetExact
  cases initialExact
  cases typeExact
  cases termExact
  rfl

theorem mapRawRenamingCode_weakenSource
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source}
    (extensionType : RawTypeCode source sourceContext)
    (code : RawRenamingCode source sourceContext targetContext) :
    HEq
      (morphism.mapRawRenamingCode
        (code.weakenSource extensionType))
      ((morphism.mapRawRenamingCode code).weakenSource
        (morphism.mapRawType extensionType)) := by
  induction code with
  | empty => exact heqRawRenamingEmpty rfl
  | extend initial type index inductionHypothesis =>
      exact heqRawRenamingExtend rfl rfl inductionHypothesis rfl .rfl

theorem rawRenamingWeakenSource_heq
    {signature : ContextualSignature}
    {sourceLeft targetLeft sourceRight targetRight : RawContextCode signature}
    (sourceExact : sourceLeft = sourceRight)
    (targetExact : targetLeft = targetRight)
    {extensionTypeLeft : RawTypeCode signature sourceLeft}
    {extensionTypeRight : RawTypeCode signature sourceRight}
    (extensionTypeExact : HEq extensionTypeLeft extensionTypeRight)
    {left : RawRenamingCode signature sourceLeft targetLeft}
    {right : RawRenamingCode signature sourceRight targetRight}
    (same : HEq left right) :
    HEq
      (left.weakenSource extensionTypeLeft)
      (right.weakenSource extensionTypeRight) := by
  cases sourceExact
  cases targetExact
  cases extensionTypeExact
  exact heq_of_eq
    (congrArg (RawRenamingCode.weakenSource extensionTypeLeft)
      (eq_of_heq same))

theorem mapRawRenamingCode_identityForContext
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope) :
    HEq
      (morphism.mapRawRenamingCode
        (RawRenamingCode.identityForContext context))
      (RawRenamingCode.identityForContext (morphism.mapContext context)) := by
  induction context with
  | empty => exact heqRawRenamingEmpty rfl
  | extend initial type inductionHypothesis =>
      have weakened := mapRawRenamingCode_weakenSource morphism type
        (RawRenamingCode.identityForContext initial)
      have aligned := rawRenamingWeakenSource_heq rfl rfl
        (extensionTypeLeft := morphism.mapRawType type)
        (extensionTypeRight := morphism.mapRawType type)
        .rfl inductionHypothesis
      exact heqRawRenamingExtend rfl rfl (weakened.trans aligned) rfl .rfl

theorem rawRenamingToSubstitution_heq
    {signature : ContextualSignature}
    {sourceLeft targetLeft sourceRight targetRight : RawContextCode signature}
    (sourceExact : sourceLeft = sourceRight)
    (targetExact : targetLeft = targetRight)
    {left : RawRenamingCode signature sourceLeft targetLeft}
    {right : RawRenamingCode signature sourceRight targetRight}
    (same : HEq left right) :
    HEq left.toSubstitution right.toSubstitution := by
  cases sourceExact
  cases targetExact
  exact heq_of_eq
    (congrArg RawRenamingCode.toSubstitution (eq_of_heq same))

theorem mapRawSubstitutionCode_toSubstitution
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source}
    (code : RawRenamingCode source sourceContext targetContext) :
    HEq
      (morphism.mapRawSubstitutionCode code.toSubstitution)
      (morphism.mapRawRenamingCode code).toSubstitution := by
  induction code with
  | empty => exact heqRawSubstitutionEmpty rfl
  | extend initial type index inductionHypothesis =>
      exact heqRawSubstitutionExtend rfl rfl inductionHypothesis rfl .rfl

theorem mapRawSubstitutionCode_identity
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (context : RawContextCode source) :
    HEq
      (morphism.mapRawSubstitutionCode
        (RawSubstitutionCode.identity context))
      (RawSubstitutionCode.identity (morphism.mapRawContextCode context)) := by
  cases context with
  | mk scope entries =>
      exact
        (mapRawSubstitutionCode_toSubstitution morphism
          (RawRenamingCode.identityForContext entries)).trans
        (rawRenamingToSubstitution_heq rfl rfl
          (mapRawRenamingCode_identityForContext morphism entries))

theorem identity_mapRawSubstitutionCode
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (code : RawSubstitutionCode signature source target) :
    HEq ((identity signature).mapRawSubstitutionCode code) code := by
  induction code with
  | empty =>
      exact heqRawSubstitutionEmpty (identity_mapRawContextCode source)
  | extend initial type term ih =>
      exact heqRawSubstitutionExtend (identity_mapRawContextCode source)
        (identity_mapContext _) ih (identity_mapRawType type)
        (heq_of_eq (identity_mapRawTerm term))

theorem compose_mapRawSubstitutionCode
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    {source target : RawContextCode first}
    (code : RawSubstitutionCode first source target) :
    HEq ((compose left right).mapRawSubstitutionCode code)
      (right.mapRawSubstitutionCode (left.mapRawSubstitutionCode code)) := by
  induction code with
  | empty =>
      exact heqRawSubstitutionEmpty
        (compose_mapRawContextCode left right source)
  | extend initial type term ih =>
      exact heqRawSubstitutionExtend
        (compose_mapRawContextCode left right source)
        (compose_mapContext left right _) ih
        (compose_mapRawType left right type)
        (heq_of_eq (compose_mapRawTerm left right term))

theorem identity_mapRawBetaRulePayload
    {signature : ContextualSignature}
    (payload : RawBetaRulePayload signature) :
    (identity signature).mapRawBetaRulePayload payload = payload := by
  rcases payload with ⟨scope, context, domain, codomain, body, argument⟩
  simp only [mapRawBetaRulePayload]
  rw [identity_mapContext, identity_mapRawType, identity_mapRawType,
    identity_mapRawTerm, identity_mapRawTerm]

theorem compose_mapRawBetaRulePayload
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (payload : RawBetaRulePayload first) :
    (compose left right).mapRawBetaRulePayload payload =
      right.mapRawBetaRulePayload (left.mapRawBetaRulePayload payload) := by
  rcases payload with ⟨scope, context, domain, codomain, body, argument⟩
  simp only [mapRawBetaRulePayload]
  rw [compose_mapContext, compose_mapRawType, compose_mapRawType,
    compose_mapRawTerm, compose_mapRawTerm]

theorem rawNonBetaSubstitutionTyping_congr
    {signature : ContextualSignature}
    {sourceLeft sourceRight targetLeft targetRight : RawContextCode signature}
    {substitutionLeft :
      RawSubstitutionCode signature sourceLeft targetLeft}
    {substitutionRight :
      RawSubstitutionCode signature sourceRight targetRight}
    {termLeft : RawTermCode signature targetLeft}
    {termRight : RawTermCode signature targetRight}
    {typeLeft : RawTypeCode signature targetLeft}
    {typeRight : RawTypeCode signature targetRight}
    (sourceExact : sourceLeft = sourceRight)
    (targetExact : targetLeft = targetRight)
    (substitutionExact : HEq substitutionLeft substitutionRight)
    (termExact : HEq termLeft termRight)
    (typeExact : HEq typeLeft typeRight) :
    RawNonBetaRuleCode.substitutionTyping sourceLeft targetLeft
        substitutionLeft termLeft typeLeft =
      RawNonBetaRuleCode.substitutionTyping sourceRight targetRight
        substitutionRight termRight typeRight := by
  cases sourceExact
  cases targetExact
  cases substitutionExact
  cases termExact
  cases typeExact
  rfl

theorem identity_mapRawNonBetaRuleCode
    {signature : ContextualSignature}
    (code : RawNonBetaRuleCode signature) :
    (identity signature).mapRawNonBetaRuleCode code = code := by
  cases code with
  | emptyContextFormation => rfl
  | extendContextFormation context type =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawType]
  | baseTypeFormation context symbol =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapBaseType]
  | familyTypeFormation context symbol arguments =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawTermVector]
      rfl
  | piTypeFormation context domain codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawType, identity_mapRawType]
  | variableTyping context index =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext]
  | abstractionTyping context domain body codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawType, identity_mapRawTerm,
        identity_mapRawType]
  | applicationTyping context function argument domain codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawTerm, identity_mapRawTerm,
        identity_mapRawType, identity_mapRawType]
  | substitutionTyping source target substitution term type =>
      exact rawNonBetaSubstitutionTyping_congr
        (identity_mapRawContextCode source)
        (identity_mapRawContextCode target)
        (identity_mapRawSubstitutionCode substitution)
        (heq_of_eq (identity_mapRawTerm term))
        (heq_of_eq (identity_mapRawType type))
  | piCongruence context domain left right =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawType, identity_mapRawType,
        identity_mapRawType]
  | abstractionCongruence context domain left right codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawType, identity_mapRawTerm,
        identity_mapRawTerm, identity_mapRawType]
  | applicationCongruence context left right argument domain codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawTerm, identity_mapRawTerm,
        identity_mapRawTerm, identity_mapRawType, identity_mapRawType]
  | typeReflexivity context type =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawType]
  | termReflexivity context term type =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawTerm, identity_mapRawType]
  | typeSymmetry context left right =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawType, identity_mapRawType]
  | termSymmetry context left right type =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawTerm, identity_mapRawTerm,
        identity_mapRawType]
  | typeTransitivity context left middle right =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawType, identity_mapRawType,
        identity_mapRawType]
  | termTransitivity context left middle right type =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawTerm, identity_mapRawTerm,
        identity_mapRawTerm, identity_mapRawType]
  | conversion context term sourceType targetType =>
      simp only [mapRawNonBetaRuleCode]
      rw [identity_mapContext, identity_mapRawTerm, identity_mapRawType,
        identity_mapRawType]

theorem compose_mapRawNonBetaRuleCode
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (code : RawNonBetaRuleCode first) :
    (compose left right).mapRawNonBetaRuleCode code =
      right.mapRawNonBetaRuleCode (left.mapRawNonBetaRuleCode code) := by
  cases code with
  | emptyContextFormation => rfl
  | extendContextFormation context type =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawType]
  | baseTypeFormation context symbol =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapBaseType]
  | familyTypeFormation context symbol arguments =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext]
      rw [mapRawTermVector_transport]
      rw [compose_mapRawTermVector left right arguments]
      rw [transportRawTermVector_trans]
      rfl
  | piTypeFormation context domain codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawType, compose_mapRawType]
  | variableTyping context index =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext]
  | abstractionTyping context domain body codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawType, compose_mapRawTerm,
        compose_mapRawType]
  | applicationTyping context function argument domain codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawTerm, compose_mapRawTerm,
        compose_mapRawType, compose_mapRawType]
  | substitutionTyping source target substitution term type =>
      exact rawNonBetaSubstitutionTyping_congr
        (compose_mapRawContextCode left right source)
        (compose_mapRawContextCode left right target)
        (compose_mapRawSubstitutionCode left right substitution)
        (heq_of_eq (compose_mapRawTerm left right term))
        (heq_of_eq (compose_mapRawType left right type))
  | piCongruence context domain firstType secondType =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawType, compose_mapRawType,
        compose_mapRawType]
  | abstractionCongruence context domain firstTerm secondTerm codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawType, compose_mapRawTerm,
        compose_mapRawTerm, compose_mapRawType]
  | applicationCongruence context firstTerm secondTerm argument domain codomain =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawTerm, compose_mapRawTerm,
        compose_mapRawTerm, compose_mapRawType, compose_mapRawType]
  | typeReflexivity context type =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawType]
  | termReflexivity context term type =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawTerm, compose_mapRawType]
  | typeSymmetry context firstType secondType =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawType, compose_mapRawType]
  | termSymmetry context firstTerm secondTerm type =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawTerm, compose_mapRawTerm,
        compose_mapRawType]
  | typeTransitivity context firstType middleType secondType =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawType, compose_mapRawType,
        compose_mapRawType]
  | termTransitivity context firstTerm middleTerm secondTerm type =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawTerm, compose_mapRawTerm,
        compose_mapRawTerm, compose_mapRawType]
  | conversion context term sourceType targetType =>
      simp only [mapRawNonBetaRuleCode]
      rw [compose_mapContext, compose_mapRawTerm, compose_mapRawType,
        compose_mapRawType]

theorem identity_mapRawRuleCode
    {signature : ContextualSignature}
    (code : RawRuleCode signature) :
    (identity signature).mapRawRuleCode code = code := by
  cases code with
  | beta payload =>
      exact congrArg RawRuleCode.beta
        (identity_mapRawBetaRulePayload payload)
  | nonBeta payload =>
      exact congrArg RawRuleCode.nonBeta
        (identity_mapRawNonBetaRuleCode payload)

theorem compose_mapRawRuleCode
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (code : RawRuleCode first) :
    (compose left right).mapRawRuleCode code =
      right.mapRawRuleCode (left.mapRawRuleCode code) := by
  cases code with
  | beta payload =>
      exact congrArg RawRuleCode.beta
        (compose_mapRawBetaRulePayload left right payload)
  | nonBeta payload =>
      exact congrArg RawRuleCode.nonBeta
        (compose_mapRawNonBetaRuleCode left right payload)

theorem identity_mapRawJudgment
    {signature : ContextualSignature}
    (judgment : RawJudgment signature) :
    (identity signature).mapRawJudgment judgment = judgment := by
  cases judgment with
  | typing payload =>
      cases payload with
      | mk context term type =>
          cases context with
          | mk scope entries =>
              simp only [RawJudgment.hasType, mapRawJudgment]
              simp only [mapRawContextCode]
              rw [identity_mapContext]
              rw [identity_mapRawTerm, identity_mapRawType]
  | nonTyping payload =>
      cases payload with
      | wellFormedContext context =>
          simp only [RawJudgment.wellFormedContext, mapRawJudgment]
          simp only [mapRawContextCode]
          rw [identity_mapContext]
      | wellFormedType context type =>
          cases context with
          | mk scope entries =>
              simp only [RawJudgment.wellFormedType, mapRawJudgment]
              simp only [mapRawContextCode]
              rw [identity_mapContext]
              rw [identity_mapRawType]
      | equalType context left right =>
          cases context with
          | mk scope entries =>
              simp only [RawJudgment.equalType, mapRawJudgment]
              simp only [mapRawContextCode]
              rw [identity_mapContext]
              rw [identity_mapRawType, identity_mapRawType]
      | equalTerm context left right type =>
          cases context with
          | mk scope entries =>
              simp only [RawJudgment.equalTerm, mapRawJudgment]
              simp only [mapRawContextCode]
              rw [identity_mapContext]
              rw [identity_mapRawTerm, identity_mapRawTerm,
                identity_mapRawType]

theorem compose_mapRawJudgment
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (judgment : RawJudgment first) :
    (compose left right).mapRawJudgment judgment =
      right.mapRawJudgment (left.mapRawJudgment judgment) := by
  cases judgment with
  | typing payload =>
      cases payload with
      | mk context term type =>
          cases context with
          | mk scope entries =>
              simp only [RawJudgment.hasType, mapRawJudgment]
              simp only [mapRawContextCode]
              rw [compose_mapContext]
              rw [compose_mapRawTerm, compose_mapRawType]
  | nonTyping payload =>
      cases payload with
      | wellFormedContext context =>
          simp only [RawJudgment.wellFormedContext, mapRawJudgment]
          simp only [mapRawContextCode]
          rw [compose_mapContext]
      | wellFormedType context type =>
          cases context with
          | mk scope entries =>
              simp only [RawJudgment.wellFormedType, mapRawJudgment]
              simp only [mapRawContextCode]
              rw [compose_mapContext]
              rw [compose_mapRawType]
      | equalType context firstType secondType =>
          cases context with
          | mk scope entries =>
              simp only [RawJudgment.equalType, mapRawJudgment]
              simp only [mapRawContextCode]
              rw [compose_mapContext]
              rw [compose_mapRawType, compose_mapRawType]
      | equalTerm context firstTerm secondTerm type =>
          cases context with
          | mk scope entries =>
              simp only [RawJudgment.equalTerm, mapRawJudgment]
              simp only [mapRawContextCode]
              rw [compose_mapContext]
              rw [compose_mapRawTerm, compose_mapRawTerm, compose_mapRawType]

theorem renameTermVector_transport
    {signature : ContextualSignature}
    {sourceScope targetScope left right : Nat}
    (mapIndex : Fin sourceScope → Fin targetScope)
    (exact : left = right)
    (arguments : RawTermVector signature sourceScope left) :
    renameTermVector mapIndex (transportRawTermVector exact arguments) =
      transportRawTermVector exact (renameTermVector mapIndex arguments) := by
  cases exact
  rfl

theorem substituteTermVector_transport
    {signature : ContextualSignature}
    {sourceScope targetScope left right : Nat}
    (substitution : RawSubstitution signature sourceScope targetScope)
    (exact : left = right)
    (arguments : RawTermVector signature sourceScope left) :
    substituteTermVector substitution
        (transportRawTermVector exact arguments) =
      transportRawTermVector exact
        (substituteTermVector substitution arguments) := by
  cases exact
  rfl

set_option linter.defProp false in
mutual
  def mapRawType_rename
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {sourceScope targetScope : Nat}
      (mapIndex : Fin sourceScope → Fin targetScope)
      (type : RawType source sourceScope) :
      morphism.mapRawType (renameType mapIndex type) =
        renameType mapIndex (morphism.mapRawType type) :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family (morphism.mapTypeFamily symbol))
          ((congrArg (transportRawTermVector (morphism.arityExact symbol))
              (mapRawTermVector_rename morphism mapIndex arguments)).trans
            (renameTermVector_transport mapIndex
              (morphism.arityExact symbol)
              (morphism.mapRawTermVector arguments)).symm)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (mapRawType_rename morphism mapIndex domain)
          (mapRawType_rename morphism (liftRenaming mapIndex) codomain)

  def mapRawTerm_rename
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {sourceScope targetScope : Nat}
      (mapIndex : Fin sourceScope → Fin targetScope)
      (term : RawTerm source sourceScope) :
      morphism.mapRawTerm (renameTerm mapIndex term) =
        renameTerm mapIndex (morphism.mapRawTerm term) :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (mapRawType_rename morphism mapIndex domain)
          (mapRawTerm_rename morphism (liftRenaming mapIndex) body)
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (mapRawTerm_rename morphism mapIndex function)
          (mapRawTerm_rename morphism mapIndex argument)

  def mapRawTermVector_rename
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {sourceScope targetScope length : Nat}
      (mapIndex : Fin sourceScope → Fin targetScope)
      (arguments : RawTermVector source sourceScope length) :
      morphism.mapRawTermVector (renameTermVector mapIndex arguments) =
        renameTermVector mapIndex (morphism.mapRawTermVector arguments) :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (mapRawTerm_rename morphism mapIndex head)
          (mapRawTermVector_rename morphism mapIndex tail)
end

theorem mapRawTerm_liftSubstitution
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceScope targetScope : Nat}
    (substitution : RawSubstitution source sourceScope targetScope)
    (index : Fin (sourceScope + 1)) :
    morphism.mapRawTerm (liftSubstitution substitution index) =
      liftSubstitution
        (fun position => morphism.mapRawTerm (substitution position)) index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ prior =>
      exact mapRawTerm_rename morphism weakenRenaming
        (substitution ⟨prior, Nat.lt_of_succ_lt_succ bound⟩)

set_option linter.defProp false in
mutual
  def mapRawType_substitute
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {sourceScope targetScope : Nat}
      (substitution : RawSubstitution source sourceScope targetScope)
      (type : RawType source sourceScope) :
      morphism.mapRawType (substituteType substitution type) =
        substituteType
          (fun index => morphism.mapRawTerm (substitution index))
          (morphism.mapRawType type) :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family (morphism.mapTypeFamily symbol))
          ((congrArg (transportRawTermVector (morphism.arityExact symbol))
              (mapRawTermVector_substitute
                morphism substitution arguments)).trans
            (substituteTermVector_transport
              (fun index => morphism.mapRawTerm (substitution index))
              (morphism.arityExact symbol)
              (morphism.mapRawTermVector arguments)).symm)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (mapRawType_substitute morphism substitution domain)
          ((mapRawType_substitute morphism
              (liftSubstitution substitution) codomain).trans
            (substituteType_congr
              (fun index =>
                morphism.mapRawTerm (liftSubstitution substitution index))
              (liftSubstitution
                (fun index => morphism.mapRawTerm (substitution index)))
              (mapRawTerm_liftSubstitution morphism substitution) _))

  def mapRawTerm_substitute
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {sourceScope targetScope : Nat}
      (substitution : RawSubstitution source sourceScope targetScope)
      (term : RawTerm source sourceScope) :
      morphism.mapRawTerm (substituteTerm substitution term) =
        substituteTerm
          (fun index => morphism.mapRawTerm (substitution index))
          (morphism.mapRawTerm term) :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (mapRawType_substitute morphism substitution domain)
          ((mapRawTerm_substitute morphism
              (liftSubstitution substitution) body).trans
            (substituteTerm_congr
              (fun index =>
                morphism.mapRawTerm (liftSubstitution substitution index))
              (liftSubstitution
                (fun index => morphism.mapRawTerm (substitution index)))
              (mapRawTerm_liftSubstitution morphism substitution) _))
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (mapRawTerm_substitute morphism substitution function)
          (mapRawTerm_substitute morphism substitution argument)

  def mapRawTermVector_substitute
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {sourceScope targetScope length : Nat}
      (substitution : RawSubstitution source sourceScope targetScope)
      (arguments : RawTermVector source sourceScope length) :
      morphism.mapRawTermVector
          (substituteTermVector substitution arguments) =
        substituteTermVector
          (fun index => morphism.mapRawTerm (substitution index))
          (morphism.mapRawTermVector arguments) :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (mapRawTerm_substitute morphism substitution head)
          (mapRawTermVector_substitute morphism substitution tail)
end

theorem mapRawRenamingCode_termAt
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source}
    (code : RawRenamingCode source sourceContext targetContext)
    (index : Fin targetContext.scope) :
    (morphism.mapRawRenamingCode code).termAt index = code.termAt index := by
  induction code with
  | empty => exact Fin.elim0 index
  | extend initial type latest inductionHypothesis =>
      cases index with
      | mk position bound =>
          cases position with
          | zero => rfl
          | succ prior =>
              exact inductionHypothesis
                ⟨prior, Nat.lt_of_succ_lt_succ bound⟩

theorem mapRawSubstitutionCode_termAt
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source}
    (code : RawSubstitutionCode source sourceContext targetContext)
    (index : Fin targetContext.scope) :
    (morphism.mapRawSubstitutionCode code).termAt index =
      morphism.mapRawTerm (code.termAt index) := by
  induction code with
  | empty => exact Fin.elim0 index
  | extend initial type latest inductionHypothesis =>
      cases index with
      | mk position bound =>
          cases position with
          | zero => rfl
          | succ prior =>
              exact inductionHypothesis
                ⟨prior, Nat.lt_of_succ_lt_succ bound⟩

theorem mapContext_lookupType
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope) (index : Fin scope) :
    morphism.mapRawType (context.lookupType index) =
      (morphism.mapContext context).lookupType index := by
  induction context with
  | empty => exact Fin.elim0 index
  | @extend scope initial latest inductionHypothesis =>
      cases index with
      | mk position bound =>
          cases position with
          | zero => exact mapRawType_rename morphism weakenRenaming latest
          | succ prior =>
              exact
                (mapRawType_rename morphism weakenRenaming
                  (initial.lookupType
                    ⟨prior, Nat.lt_of_succ_lt_succ bound⟩)).trans
                  (congrArg (renameType weakenRenaming)
                    (inductionHypothesis
                      ⟨prior, Nat.lt_of_succ_lt_succ bound⟩))

theorem mapContext_wellFormedContext
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope) :
    morphism.mapRawJudgment
        (.wellFormedContext (rawContextCode context)) =
      .wellFormedContext (rawContextCode (morphism.mapContext context)) :=
  rfl

theorem mapContext_wellFormedType
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope)
    (type : RawType source scope) :
    morphism.mapRawJudgment
        (.wellFormedType (rawContextCode context) type) =
      .wellFormedType (rawContextCode (morphism.mapContext context))
        (morphism.mapRawType type) :=
  rfl

theorem mapContext_hasType
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope)
    (term : RawTerm source scope) (type : RawType source scope) :
    morphism.mapRawJudgment
        (.hasType (rawContextCode context) term type) =
      .hasType (rawContextCode (morphism.mapContext context))
        (morphism.mapRawTerm term) (morphism.mapRawType type) :=
  rfl

theorem mapContext_equalType
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope)
    (left right : RawType source scope) :
    morphism.mapRawJudgment
        (.equalType (rawContextCode context) left right) =
      .equalType (rawContextCode (morphism.mapContext context))
        (morphism.mapRawType left) (morphism.mapRawType right) :=
  rfl

theorem mapContext_equalTerm
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope)
    (left right : RawTerm source scope) (type : RawType source scope) :
    morphism.mapRawJudgment
        (.equalTerm (rawContextCode context) left right type) =
      .equalTerm (rawContextCode (morphism.mapContext context))
        (morphism.mapRawTerm left) (morphism.mapRawTerm right)
        (morphism.mapRawType type) :=
  rfl

theorem mapRawTerm_instantiateTop
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (argument : RawTerm source scope)
    (index : Fin (scope + 1)) :
    morphism.mapRawTerm (instantiateTop argument index) =
      instantiateTop (morphism.mapRawTerm argument) index := by
  rcases index with ⟨value, bound⟩
  cases value <;> rfl

theorem mapRawType_betaTarget
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (codomain : RawType source (scope + 1))
    (argument : RawTerm source scope) :
    morphism.mapRawType (betaTargetType codomain argument) =
      betaTargetType (morphism.mapRawType codomain)
        (morphism.mapRawTerm argument) :=
  (mapRawType_substitute morphism (instantiateTop argument) codomain).trans
    (substituteType_congr
      (fun index =>
        morphism.mapRawTerm (instantiateTop argument index))
      (instantiateTop (morphism.mapRawTerm argument))
      (mapRawTerm_instantiateTop morphism argument)
      (morphism.mapRawType codomain))

theorem mapRawType_instantiateTopSubstitute
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (codomain : RawType source (scope + 1))
    (argument : RawTerm source scope) :
    morphism.mapRawType
        (substituteType (instantiateTop argument) codomain) =
      substituteType (instantiateTop (morphism.mapRawTerm argument))
        (morphism.mapRawType codomain) :=
  mapRawType_betaTarget morphism codomain argument

theorem mapRawTerm_betaTarget
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (body : RawTerm source (scope + 1))
    (argument : RawTerm source scope) :
    morphism.mapRawTerm (betaTargetTerm body argument) =
      betaTargetTerm (morphism.mapRawTerm body)
        (morphism.mapRawTerm argument) :=
  (mapRawTerm_substitute morphism (instantiateTop argument) body).trans
    (substituteTerm_congr
      (fun index =>
        morphism.mapRawTerm (instantiateTop argument index))
      (instantiateTop (morphism.mapRawTerm argument))
      (mapRawTerm_instantiateTop morphism argument)
      (morphism.mapRawTerm body))

theorem mapRawTerm_instantiateTopSubstitute
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (body : RawTerm source (scope + 1))
    (argument : RawTerm source scope) :
    morphism.mapRawTerm
        (substituteTerm (instantiateTop argument) body) =
      substituteTerm (instantiateTop (morphism.mapRawTerm argument))
        (morphism.mapRawTerm body) :=
  mapRawTerm_betaTarget morphism body argument

theorem mapRawTerm_betaSource
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (domain : RawType source scope)
    (body : RawTerm source (scope + 1))
    (argument : RawTerm source scope) :
    morphism.mapRawTerm (betaSourceTerm domain body argument) =
      betaSourceTerm (morphism.mapRawType domain)
        (morphism.mapRawTerm body) (morphism.mapRawTerm argument) :=
  rfl

theorem mapRawType_substitutionCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source}
    (substitution :
      RawSubstitutionCode source sourceContext targetContext)
    (type : RawTypeCode source targetContext) :
    morphism.mapRawType
        (substituteType (fun index => substitution.termAt index) type) =
      substituteType
        (fun index =>
          (morphism.mapRawSubstitutionCode substitution).termAt index)
        (morphism.mapRawType type) :=
  (mapRawType_substitute morphism
      (fun index => substitution.termAt index) type).trans
    (substituteType_congr
      (fun index => morphism.mapRawTerm (substitution.termAt index))
      (fun index =>
        (morphism.mapRawSubstitutionCode substitution).termAt index)
      (fun index =>
        (mapRawSubstitutionCode_termAt morphism substitution index).symm)
      (morphism.mapRawType type))

theorem mapRawType_renamingCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source}
    (renamingCode :
      RawRenamingCode source sourceContext targetContext)
    (type : RawTypeCode source targetContext) :
    morphism.mapRawType
        (renameType (fun index => renamingCode.termAt index) type) =
      renameType
        (fun index =>
          (morphism.mapRawRenamingCode renamingCode).termAt index)
        (morphism.mapRawType type) :=
  (mapRawType_rename morphism
      (fun index => renamingCode.termAt index) type).trans
    (renameType_congr
      (fun index => renamingCode.termAt index)
      (fun index =>
        (morphism.mapRawRenamingCode renamingCode).termAt index)
      (fun index =>
        (mapRawRenamingCode_termAt morphism renamingCode index).symm)
      (morphism.mapRawType type))

theorem mapRawTerm_renamingCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source}
    (renamingCode :
      RawRenamingCode source sourceContext targetContext)
    (term : RawTermCode source targetContext) :
    morphism.mapRawTerm
        (renameTerm (fun index => renamingCode.termAt index) term) =
      renameTerm
        (fun index =>
          (morphism.mapRawRenamingCode renamingCode).termAt index)
        (morphism.mapRawTerm term) :=
  (mapRawTerm_rename morphism
      (fun index => renamingCode.termAt index) term).trans
    (renameTerm_congr
      (fun index => renamingCode.termAt index)
      (fun index =>
        (morphism.mapRawRenamingCode renamingCode).termAt index)
      (fun index =>
        (mapRawRenamingCode_termAt morphism renamingCode index).symm)
      (morphism.mapRawTerm term))

theorem mapRawTerm_substitutionCode
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext targetContext : RawContextCode source}
    (substitution :
      RawSubstitutionCode source sourceContext targetContext)
    (term : RawTermCode source targetContext) :
    morphism.mapRawTerm
        (substituteTerm (fun index => substitution.termAt index) term) =
      substituteTerm
        (fun index =>
          (morphism.mapRawSubstitutionCode substitution).termAt index)
        (morphism.mapRawTerm term) :=
  (mapRawTerm_substitute morphism
      (fun index => substitution.termAt index) term).trans
    (substituteTerm_congr
      (fun index => morphism.mapRawTerm (substitution.termAt index))
      (fun index =>
        (morphism.mapRawSubstitutionCode substitution).termAt index)
      (fun index =>
        (mapRawSubstitutionCode_termAt morphism substitution index).symm)
      (morphism.mapRawTerm term))

theorem mapRawSubstitutionCode_compose
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {sourceContext middleContext targetContext : RawContextCode source}
    (first : RawSubstitutionCode source sourceContext middleContext)
    (second : RawSubstitutionCode source middleContext targetContext) :
    HEq
      (morphism.mapRawSubstitutionCode
        (RawSubstitutionCode.compose first second))
      (RawSubstitutionCode.compose
        (morphism.mapRawSubstitutionCode first)
        (morphism.mapRawSubstitutionCode second)) := by
  induction second with
  | empty => exact heqRawSubstitutionEmpty rfl
  | extend initial type term inductionHypothesis =>
      exact heqRawSubstitutionExtend rfl rfl inductionHypothesis rfl
        (heq_of_eq (mapRawTerm_substitutionCode morphism first term))

set_option linter.defProp false in
def rawListMapAppend
    {alpha beta : Type}
    (mapValue : alpha → beta) :
    (left right : List alpha) →
      List.map mapValue (left ++ right) =
        List.map mapValue left ++ List.map mapValue right
  | [], _ => rfl
  | head :: tail, right =>
      congrArg (List.cons (mapValue head))
        (rawListMapAppend mapValue tail right)

set_option linter.defProp false in
def mapFamilyTypingPremisesAt
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat}
    (context : Context source scope)
    (sourceSymbol : Fin source.typeFamilyCount)
    (targetSymbol : Fin target.typeFamilyCount) :
    {length : Nat} →
    (arguments : RawTermVector source scope length) →
    (sourceBase : Fin length → Fin source.baseTypeCount) →
    (targetBase : Fin length → Fin target.baseTypeCount) →
    ((parameter : Fin length) →
      morphism.mapBaseType (sourceBase parameter) = targetBase parameter) →
      List.map morphism.mapRawJudgment
          (familyTypingPremisesAt
            context sourceSymbol arguments sourceBase) =
        familyTypingPremisesAt
          (morphism.mapContext context) targetSymbol
          (morphism.mapRawTermVector arguments) targetBase
  | _, .nil, _, _, _ => rfl
  | _, .cons head tail, sourceBase, targetBase, baseExact =>
      twoArgumentCongruence List.cons
        (congrArg
          (RawJudgment.hasType
            (rawContextCode (morphism.mapContext context))
            (morphism.mapRawTerm head))
          (congrArg RawType.base
            (baseExact ⟨0, Nat.zero_lt_succ _⟩)))
        (mapFamilyTypingPremisesAt morphism context
          sourceSymbol targetSymbol tail
          (fun index =>
            sourceBase ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩)
          (fun index =>
            targetBase ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩)
          (fun index =>
            baseExact ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩))

set_option linter.defProp false in
def familyTypingPremisesAt_baseExact
    {signature : ContextualSignature}
    {scope : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.typeFamilyCount) :
    {length : Nat} →
    (arguments : RawTermVector signature scope length) →
    (left right : Fin length → Fin signature.baseTypeCount) →
    ((parameter : Fin length) → left parameter = right parameter) →
      familyTypingPremisesAt context symbol arguments left =
        familyTypingPremisesAt context symbol arguments right
  | _, .nil, _, _, _ => rfl
  | _, .cons head tail, left, right, baseExact =>
      twoArgumentCongruence List.cons
        (congrArg
          (RawJudgment.hasType (rawContextCode context) head)
          (congrArg RawType.base
            (baseExact ⟨0, Nat.zero_lt_succ _⟩)))
        (familyTypingPremisesAt_baseExact context symbol tail
          (fun index =>
            left ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩)
          (fun index =>
            right ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩)
          (fun index =>
            baseExact ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩))

theorem familyTypingPremisesAt_transport
    {signature : ContextualSignature}
    {scope leftLength rightLength : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.typeFamilyCount)
    (arguments : RawTermVector signature scope leftLength)
    (exact : leftLength = rightLength)
    (leftBase : Fin leftLength → Fin signature.baseTypeCount)
    (rightBase : Fin rightLength → Fin signature.baseTypeCount)
    (baseExact :
      (parameter : Fin leftLength) →
        leftBase parameter = rightBase (transportFin exact parameter)) :
    familyTypingPremisesAt context symbol arguments leftBase =
      familyTypingPremisesAt context symbol
        (transportRawTermVector exact arguments) rightBase := by
  cases exact
  exact familyTypingPremisesAt_baseExact context symbol arguments
    leftBase rightBase baseExact

theorem mapFamilyTypingPremises
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope)
    (symbol : Fin source.typeFamilyCount)
    (arguments :
      RawTermVector source scope (source.typeFamilyArity symbol)) :
    List.map morphism.mapRawJudgment
        (familyTypingPremises context symbol arguments) =
      familyTypingPremises (morphism.mapContext context)
        (morphism.mapTypeFamily symbol)
        (transportRawTermVector (morphism.arityExact symbol)
          (morphism.mapRawTermVector arguments)) :=
  (mapFamilyTypingPremisesAt morphism context symbol
      (morphism.mapTypeFamily symbol) arguments
      (source.typeFamilyParameterBase symbol)
      (fun parameter =>
        target.typeFamilyParameterBase (morphism.mapTypeFamily symbol)
          (transportFin (morphism.arityExact symbol) parameter))
      (fun parameter => morphism.parameterBaseExact symbol parameter)).trans
    (familyTypingPremisesAt_transport
      (morphism.mapContext context) (morphism.mapTypeFamily symbol)
      (morphism.mapRawTermVector arguments) (morphism.arityExact symbol)
      (fun parameter =>
        target.typeFamilyParameterBase (morphism.mapTypeFamily symbol)
          (transportFin (morphism.arityExact symbol) parameter))
      (target.typeFamilyParameterBase (morphism.mapTypeFamily symbol))
      (fun _ => rfl))

set_option linter.defProp false in
def mapSubstitutionTypingPremises
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (sourceContext : RawContextCode source) :
    {targetContext : RawContextCode source} →
    (substitution :
      RawSubstitutionCode source sourceContext targetContext) →
      List.map morphism.mapRawJudgment
          (substitutionTypingPremises sourceContext substitution) =
        substitutionTypingPremises
          (morphism.mapRawContextCode sourceContext)
          (morphism.mapRawSubstitutionCode substitution)
  | _, .empty => rfl
  | _, .extend initial type term =>
      (rawListMapAppend morphism.mapRawJudgment
          (substitutionTypingPremises sourceContext initial)
          [.hasType sourceContext term
            (substituteType
              (fun current => initial.termAt current) type)]).trans
        (twoArgumentCongruence List.append
          (mapSubstitutionTypingPremises morphism sourceContext initial)
          (congrArg (fun value => [value])
            (congrArg
              (RawJudgment.hasType
                (morphism.mapRawContextCode sourceContext)
                (morphism.mapRawTerm term))
              (mapRawType_substitutionCode morphism initial type))))

theorem mapRawNonBetaRulePremises
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (code : RawNonBetaRuleCode source) :
    List.map morphism.mapRawJudgment (rawNonBetaRulePremises code) =
      rawNonBetaRulePremises (morphism.mapRawNonBetaRuleCode code) := by
  cases code with
  | emptyContextFormation => rfl
  | extendContextFormation context type => rfl
  | baseTypeFormation context symbol => rfl
  | familyTypeFormation context symbol arguments =>
      exact congrArg
        (List.cons
          (.wellFormedContext
            (morphism.mapRawContextCode (rawContextCode context))))
        (mapFamilyTypingPremises morphism context symbol arguments)
  | piTypeFormation context domain codomain => rfl
  | variableTyping context index =>
      change
        [RawJudgment.wellFormedContext
            ⟨_, morphism.mapContext context⟩,
          RawJudgment.wellFormedType
            ⟨_, morphism.mapContext context⟩
            (morphism.mapRawType (context.lookupType index))] =
        [RawJudgment.wellFormedContext
            ⟨_, morphism.mapContext context⟩,
          RawJudgment.wellFormedType
            ⟨_, morphism.mapContext context⟩
            ((morphism.mapContext context).lookupType index)]
      rw [mapContext_lookupType morphism context index]
  | abstractionTyping context domain body codomain => rfl
  | applicationTyping context function argument domain codomain =>
      change
        [RawJudgment.wellFormedContext
            ⟨_, morphism.mapContext context⟩,
          RawJudgment.wellFormedType
            ⟨_, morphism.mapContext context⟩
            (morphism.mapRawType (betaTargetType codomain argument)),
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (morphism.mapRawTerm function)
            (.pi (morphism.mapRawType domain) (morphism.mapRawType codomain)),
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (morphism.mapRawTerm argument) (morphism.mapRawType domain)] =
        [RawJudgment.wellFormedContext
            ⟨_, morphism.mapContext context⟩,
          RawJudgment.wellFormedType
            ⟨_, morphism.mapContext context⟩
            (betaTargetType (morphism.mapRawType codomain)
              (morphism.mapRawTerm argument)),
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (morphism.mapRawTerm function)
            (.pi (morphism.mapRawType domain) (morphism.mapRawType codomain)),
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (morphism.mapRawTerm argument) (morphism.mapRawType domain)]
      rw [mapRawType_betaTarget morphism codomain argument]
  | substitutionTyping sourceContext targetContext substitution term type =>
      cases sourceContext with
      | mk sourceScope sourceEntries =>
          cases targetContext with
          | mk targetScope targetEntries =>
              change
                RawJudgment.wellFormedContext
                    ⟨sourceScope, morphism.mapContext sourceEntries⟩ ::
                  RawJudgment.wellFormedType
                    ⟨sourceScope, morphism.mapContext sourceEntries⟩
                    (morphism.mapRawType
                      (substituteType
                        (fun index => substitution.termAt index) type)) ::
                  RawJudgment.hasType
                    ⟨targetScope, morphism.mapContext targetEntries⟩
                    (morphism.mapRawTerm term) (morphism.mapRawType type) ::
                  List.map morphism.mapRawJudgment
                    (substitutionTypingPremises
                      ⟨sourceScope, sourceEntries⟩ substitution) =
                RawJudgment.wellFormedContext
                    ⟨sourceScope, morphism.mapContext sourceEntries⟩ ::
                  RawJudgment.wellFormedType
                    ⟨sourceScope, morphism.mapContext sourceEntries⟩
                    (substituteType
                      (fun index =>
                        (morphism.mapRawSubstitutionCode substitution).termAt
                          index)
                      (morphism.mapRawType type)) ::
                  RawJudgment.hasType
                    ⟨targetScope, morphism.mapContext targetEntries⟩
                    (morphism.mapRawTerm term) (morphism.mapRawType type) ::
                  substitutionTypingPremises
                    ⟨sourceScope, morphism.mapContext sourceEntries⟩
                    (morphism.mapRawSubstitutionCode substitution)
              rw [mapRawType_substitutionCode morphism substitution type]
              rw [mapSubstitutionTypingPremises morphism
                ⟨sourceScope, sourceEntries⟩ substitution]
              rfl
  | piCongruence context domain left right => rfl
  | abstractionCongruence context domain left right codomain => rfl
  | applicationCongruence context left right argument domain codomain =>
      change
        [RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (.application (morphism.mapRawTerm left)
              (morphism.mapRawTerm argument))
            (morphism.mapRawType (betaTargetType codomain argument)),
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (.application (morphism.mapRawTerm right)
              (morphism.mapRawTerm argument))
            (morphism.mapRawType (betaTargetType codomain argument)),
          RawJudgment.equalTerm ⟨_, morphism.mapContext context⟩
            (morphism.mapRawTerm left) (morphism.mapRawTerm right)
            (.pi (morphism.mapRawType domain) (morphism.mapRawType codomain)),
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (morphism.mapRawTerm argument) (morphism.mapRawType domain)] =
        [RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (.application (morphism.mapRawTerm left)
              (morphism.mapRawTerm argument))
            (betaTargetType (morphism.mapRawType codomain)
              (morphism.mapRawTerm argument)),
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (.application (morphism.mapRawTerm right)
              (morphism.mapRawTerm argument))
            (betaTargetType (morphism.mapRawType codomain)
              (morphism.mapRawTerm argument)),
          RawJudgment.equalTerm ⟨_, morphism.mapContext context⟩
            (morphism.mapRawTerm left) (morphism.mapRawTerm right)
            (.pi (morphism.mapRawType domain) (morphism.mapRawType codomain)),
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (morphism.mapRawTerm argument) (morphism.mapRawType domain)]
      rw [mapRawType_betaTarget morphism codomain argument]
  | typeReflexivity context type => rfl
  | termReflexivity context term type => rfl
  | typeSymmetry context left right => rfl
  | termSymmetry context left right type => rfl
  | typeTransitivity context left middle right => rfl
  | termTransitivity context left middle right type => rfl
  | conversion context term sourceType targetType => rfl

theorem mapRawRulePremises
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (code : RawRuleCode source) :
    List.map morphism.mapRawJudgment (rawRulePremises code) =
      rawRulePremises (morphism.mapRawRuleCode code) := by
  cases code with
  | beta payload =>
      cases payload with
      | mk scope context domain codomain body argument =>
          change
            [RawJudgment.hasType ⟨scope, morphism.mapContext context⟩
                (morphism.mapRawTerm
                  (betaSourceTerm domain body argument))
                (morphism.mapRawType (betaTargetType codomain argument)),
              RawJudgment.hasType ⟨scope, morphism.mapContext context⟩
                (morphism.mapRawTerm (betaTargetTerm body argument))
                (morphism.mapRawType (betaTargetType codomain argument)),
              RawJudgment.wellFormedContext
                ⟨scope, morphism.mapContext context⟩,
              RawJudgment.wellFormedType
                ⟨scope, morphism.mapContext context⟩
                (morphism.mapRawType (betaTargetType codomain argument))] =
            [RawJudgment.hasType ⟨scope, morphism.mapContext context⟩
                (betaSourceTerm (morphism.mapRawType domain)
                  (morphism.mapRawTerm body) (morphism.mapRawTerm argument))
                (betaTargetType (morphism.mapRawType codomain)
                  (morphism.mapRawTerm argument)),
              RawJudgment.hasType ⟨scope, morphism.mapContext context⟩
                (betaTargetTerm (morphism.mapRawTerm body)
                  (morphism.mapRawTerm argument))
                (betaTargetType (morphism.mapRawType codomain)
                  (morphism.mapRawTerm argument)),
              RawJudgment.wellFormedContext
                ⟨scope, morphism.mapContext context⟩,
              RawJudgment.wellFormedType
                ⟨scope, morphism.mapContext context⟩
                (betaTargetType (morphism.mapRawType codomain)
                  (morphism.mapRawTerm argument))]
          rw [mapRawTerm_betaSource morphism domain body argument]
          rw [mapRawType_betaTarget morphism codomain argument]
          rw [mapRawTerm_betaTarget morphism body argument]
  | nonBeta code => exact mapRawNonBetaRulePremises morphism code

theorem mapRawNonBetaRuleConclusion
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (code : RawNonBetaRuleCode source) :
    morphism.mapRawJudgment (rawNonBetaRuleConclusion code) =
      rawNonBetaRuleConclusion (morphism.mapRawNonBetaRuleCode code) := by
  cases code with
  | emptyContextFormation => rfl
  | extendContextFormation context type => rfl
  | baseTypeFormation context symbol => rfl
  | familyTypeFormation context symbol arguments => rfl
  | piTypeFormation context domain codomain => rfl
  | variableTyping context index =>
      change
        RawJudgment.hasType ⟨_, morphism.mapContext context⟩ (.var index)
            (morphism.mapRawType (context.lookupType index)) =
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩ (.var index)
            ((morphism.mapContext context).lookupType index)
      rw [mapContext_lookupType morphism context index]
  | abstractionTyping context domain body codomain => rfl
  | applicationTyping context function argument domain codomain =>
      change
        RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (.application (morphism.mapRawTerm function)
              (morphism.mapRawTerm argument))
            (morphism.mapRawType (betaTargetType codomain argument)) =
          RawJudgment.hasType ⟨_, morphism.mapContext context⟩
            (.application (morphism.mapRawTerm function)
              (morphism.mapRawTerm argument))
            (betaTargetType (morphism.mapRawType codomain)
              (morphism.mapRawTerm argument))
      rw [mapRawType_betaTarget morphism codomain argument]
  | substitutionTyping sourceContext targetContext substitution term type =>
      cases sourceContext with
      | mk sourceScope sourceEntries =>
          cases targetContext with
          | mk targetScope targetEntries =>
              simp only [rawNonBetaRuleConclusion,
                mapRawNonBetaRuleCode, mapRawJudgment_hasType,
                mapRawContextCode]
              rw [mapRawTerm_substitutionCode morphism substitution term]
              rw [mapRawType_substitutionCode morphism substitution type]
              rfl
  | piCongruence context domain left right => rfl
  | abstractionCongruence context domain left right codomain => rfl
  | applicationCongruence context left right argument domain codomain =>
      change
        RawJudgment.equalTerm ⟨_, morphism.mapContext context⟩
            (.application (morphism.mapRawTerm left)
              (morphism.mapRawTerm argument))
            (.application (morphism.mapRawTerm right)
              (morphism.mapRawTerm argument))
            (morphism.mapRawType (betaTargetType codomain argument)) =
          RawJudgment.equalTerm ⟨_, morphism.mapContext context⟩
            (.application (morphism.mapRawTerm left)
              (morphism.mapRawTerm argument))
            (.application (morphism.mapRawTerm right)
              (morphism.mapRawTerm argument))
            (betaTargetType (morphism.mapRawType codomain)
              (morphism.mapRawTerm argument))
      rw [mapRawType_betaTarget morphism codomain argument]
  | typeReflexivity context type => rfl
  | termReflexivity context term type => rfl
  | typeSymmetry context left right => rfl
  | termSymmetry context left right type => rfl
  | typeTransitivity context left middle right => rfl
  | termTransitivity context left middle right type => rfl
  | conversion context term sourceType targetType => rfl

theorem mapRawRuleConclusion
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (code : RawRuleCode source) :
    morphism.mapRawJudgment (rawRuleConclusion code) =
      rawRuleConclusion (morphism.mapRawRuleCode code) := by
  cases code with
  | beta payload =>
      cases payload with
      | mk scope context domain codomain body argument =>
          change
            RawJudgment.equalTerm ⟨scope, morphism.mapContext context⟩
                (morphism.mapRawTerm (betaSourceTerm domain body argument))
                (morphism.mapRawTerm (betaTargetTerm body argument))
                (morphism.mapRawType (betaTargetType codomain argument)) =
              RawJudgment.equalTerm ⟨scope, morphism.mapContext context⟩
                (betaSourceTerm (morphism.mapRawType domain)
                  (morphism.mapRawTerm body) (morphism.mapRawTerm argument))
                (betaTargetTerm (morphism.mapRawTerm body)
                  (morphism.mapRawTerm argument))
                (betaTargetType (morphism.mapRawType codomain)
                  (morphism.mapRawTerm argument))
          rw [mapRawTerm_betaSource morphism domain body argument]
          rw [mapRawTerm_betaTarget morphism body argument]
          rw [mapRawType_betaTarget morphism codomain argument]
  | nonBeta code => exact mapRawNonBetaRuleConclusion morphism code

theorem rawNonBetaRuleWellFormed_preserved
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (regime : RuleRegimeExtension source.ruleRegime target.ruleRegime)
    (code : RawNonBetaRuleCode source)
    (accepted : rawNonBetaRuleWellFormed code = true) :
    rawNonBetaRuleWellFormed (morphism.mapRawNonBetaRuleCode code) = true := by
  cases code <;>
    simp only [rawNonBetaRuleWellFormed] at accepted ⊢
  case emptyContextFormation => exact regime.contextFormation accepted
  case extendContextFormation => exact regime.contextFormation accepted
  case baseTypeFormation => exact regime.typeFormation accepted
  case familyTypeFormation => exact regime.typeFormation accepted
  case piTypeFormation => exact regime.typeFormation accepted
  case variableTyping => exact regime.termTyping accepted
  case abstractionTyping => exact regime.termTyping accepted
  case applicationTyping => exact regime.termTyping accepted
  case substitutionTyping => exact regime.termTyping accepted
  case piCongruence =>
    exact rawBoolAndTrueOf
      (regime.typeEquality (rawBoolAndTrueLeft accepted))
      (regime.congruence (rawBoolAndTrueRight accepted))
  case abstractionCongruence =>
    exact rawBoolAndTrueOf
      (regime.termEquality (rawBoolAndTrueLeft accepted))
      (regime.congruence (rawBoolAndTrueRight accepted))
  case applicationCongruence =>
    exact rawBoolAndTrueOf
      (regime.termEquality (rawBoolAndTrueLeft accepted))
      (regime.congruence (rawBoolAndTrueRight accepted))
  case typeReflexivity =>
    exact rawBoolAndTrueOf
      (regime.typeEquality (rawBoolAndTrueLeft accepted))
      (regime.reflexivity (rawBoolAndTrueRight accepted))
  case termReflexivity =>
    exact rawBoolAndTrueOf
      (regime.termEquality (rawBoolAndTrueLeft accepted))
      (regime.reflexivity (rawBoolAndTrueRight accepted))
  case typeSymmetry =>
    exact rawBoolAndTrueOf
      (regime.typeEquality (rawBoolAndTrueLeft accepted))
      (regime.symmetry (rawBoolAndTrueRight accepted))
  case termSymmetry =>
    exact rawBoolAndTrueOf
      (regime.termEquality (rawBoolAndTrueLeft accepted))
      (regime.symmetry (rawBoolAndTrueRight accepted))
  case typeTransitivity =>
    exact rawBoolAndTrueOf
      (regime.typeEquality (rawBoolAndTrueLeft accepted))
      (regime.transitivity (rawBoolAndTrueRight accepted))
  case termTransitivity =>
    exact rawBoolAndTrueOf
      (regime.termEquality (rawBoolAndTrueLeft accepted))
      (regime.transitivity (rawBoolAndTrueRight accepted))
  case conversion =>
    exact rawBoolAndTrueOf
      (regime.termTyping (rawBoolAndTrueLeft accepted))
      (regime.typeEquality (rawBoolAndTrueRight accepted))

theorem rawRuleWellFormed_preserved
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (regime : RuleRegimeExtension source.ruleRegime target.ruleRegime)
    (code : RawRuleCode source)
    (accepted : rawRuleWellFormed code = true) :
    rawRuleWellFormed (morphism.mapRawRuleCode code) = true := by
  cases code with
  | beta payload =>
      exact rawBoolAndTrueOf
        (regime.termEquality (rawBoolAndTrueLeft accepted))
        (regime.beta (rawBoolAndTrueRight accepted))
  | nonBeta payload =>
      exact morphism.rawNonBetaRuleWellFormed_preserved regime payload accepted

def mapAcceptedRule
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (regime : RuleRegimeExtension source.ruleRegime target.ruleRegime) :
    (rawRuleSystem source).Rule → (rawRuleSystem target).Rule
  | ⟨code, accepted⟩ =>
      ⟨morphism.mapRawRuleCode code,
        morphism.rawRuleWellFormed_preserved regime code accepted⟩

theorem identity_mapAcceptedRule
    {signature : ContextualSignature}
    (rule : (rawRuleSystem signature).Rule) :
    (identity signature).mapAcceptedRule
        (RuleRegimeExtension.identity signature.ruleRegime) rule = rule := by
  apply Subtype.ext
  exact identity_mapRawRuleCode rule.1

theorem compose_mapAcceptedRule
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (leftRegime : RuleRegimeExtension first.ruleRegime second.ruleRegime)
    (rightRegime : RuleRegimeExtension second.ruleRegime third.ruleRegime)
    (rule : (rawRuleSystem first).Rule) :
    (compose left right).mapAcceptedRule
        (RuleRegimeExtension.compose leftRegime rightRegime) rule =
      right.mapAcceptedRule rightRegime
        (left.mapAcceptedRule leftRegime rule) := by
  apply Subtype.ext
  exact compose_mapRawRuleCode left right rule.1

theorem mapAcceptedRule_codeExact
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (regime : RuleRegimeExtension source.ruleRegime target.ruleRegime)
    (rule : (rawRuleSystem source).Rule) :
    (rawRuleSystem target).encodeRule
        (morphism.mapAcceptedRule regime rule) =
      morphism.mapRawRuleCode ((rawRuleSystem source).encodeRule rule) :=
  rfl

theorem mapAcceptedRule_checked
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (regime : RuleRegimeExtension source.ruleRegime target.ruleRegime)
    (rule : (rawRuleSystem source).Rule) :
    (rawRuleSystem target).checkRule
        (morphism.mapRawRuleCode
          ((rawRuleSystem source).encodeRule rule)) =
      some (morphism.mapAcceptedRule regime rule) :=
  (congrArg (rawRuleSystem target).checkRule
      (morphism.mapAcceptedRule_codeExact regime rule).symm).trans
    ((rawRuleSystem target).checkRule_encode
      (morphism.mapAcceptedRule regime rule))

structure RawRuleTranslation
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (regime : RuleRegimeExtension source.ruleRegime target.ruleRegime) where
  premisesExact :
    (rule : (rawRuleSystem source).Rule) →
      List.map morphism.mapRawJudgment
          ((rawRuleSystem source).premises rule) =
        (rawRuleSystem target).premises
          (morphism.mapAcceptedRule regime rule)
  conclusionExact :
    (rule : (rawRuleSystem source).Rule) →
      morphism.mapRawJudgment ((rawRuleSystem source).conclusion rule) =
        (rawRuleSystem target).conclusion
          (morphism.mapAcceptedRule regime rule)

theorem rawRuleTranslation
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (regime : RuleRegimeExtension source.ruleRegime target.ruleRegime) :
    RawRuleTranslation morphism regime where
  premisesExact := fun rule => by
    rcases rule with ⟨code, accepted⟩
    exact mapRawRulePremises morphism code
  conclusionExact := fun rule => by
    rcases rule with ⟨code, accepted⟩
    exact mapRawRuleConclusion morphism code

def RawRuleTranslation.toTheoryMorphism
    {source target : ContextualSignature}
    {morphism : SignatureMorphism source target}
    {regime : RuleRegimeExtension source.ruleRegime target.ruleRegime}
    (translation : RawRuleTranslation morphism regime) :
    TheoryMorphism (rawRuleSystem source) (rawRuleSystem target) where
  mapJudgment := morphism.mapRawJudgment
  mapRule := morphism.mapAcceptedRule regime
  premisesExact := translation.premisesExact
  conclusionExact := translation.conclusionExact

theorem RawRuleTranslation.toTheoryMorphism_mapJudgment
    {source target : ContextualSignature}
    {morphism : SignatureMorphism source target}
    {regime : RuleRegimeExtension source.ruleRegime target.ruleRegime}
    (translation : RawRuleTranslation morphism regime)
    (judgment : RawJudgment source) :
    translation.toTheoryMorphism.mapJudgment judgment =
      morphism.mapRawJudgment judgment :=
  rfl

theorem RawRuleTranslation.toTheoryMorphism_mapRule
    {source target : ContextualSignature}
    {morphism : SignatureMorphism source target}
    {regime : RuleRegimeExtension source.ruleRegime target.ruleRegime}
    (translation : RawRuleTranslation morphism regime)
    (rule : (rawRuleSystem source).Rule) :
    translation.toTheoryMorphism.mapRule rule =
      morphism.mapAcceptedRule regime rule :=
  rfl

theorem identity_rawRuleTranslation_mapJudgment
    {signature : ContextualSignature}
    (judgment : RawJudgment signature) :
    ((rawRuleTranslation (identity signature)
        (RuleRegimeExtension.identity signature.ruleRegime)).toTheoryMorphism
          ).mapJudgment judgment = judgment :=
  identity_mapRawJudgment judgment

theorem identity_rawRuleTranslation_mapRule
    {signature : ContextualSignature}
    (rule : (rawRuleSystem signature).Rule) :
    ((rawRuleTranslation (identity signature)
        (RuleRegimeExtension.identity signature.ruleRegime)).toTheoryMorphism
          ).mapRule rule = rule :=
  identity_mapAcceptedRule rule

theorem compose_rawRuleTranslation_mapJudgment
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (leftRegime : RuleRegimeExtension first.ruleRegime second.ruleRegime)
    (rightRegime : RuleRegimeExtension second.ruleRegime third.ruleRegime)
    (judgment : RawJudgment first) :
    ((rawRuleTranslation (compose left right)
        (RuleRegimeExtension.compose leftRegime rightRegime)).toTheoryMorphism
          ).mapJudgment judgment =
      (rawRuleTranslation right rightRegime).toTheoryMorphism.mapJudgment
        ((rawRuleTranslation left leftRegime).toTheoryMorphism.mapJudgment
          judgment) :=
  compose_mapRawJudgment left right judgment

theorem compose_rawRuleTranslation_mapRule
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (leftRegime : RuleRegimeExtension first.ruleRegime second.ruleRegime)
    (rightRegime : RuleRegimeExtension second.ruleRegime third.ruleRegime)
    (rule : (rawRuleSystem first).Rule) :
    ((rawRuleTranslation (compose left right)
        (RuleRegimeExtension.compose leftRegime rightRegime)).toTheoryMorphism
          ).mapRule rule =
      (rawRuleTranslation right rightRegime).toTheoryMorphism.mapRule
        ((rawRuleTranslation left leftRegime).toTheoryMorphism.mapRule rule) :=
  compose_mapAcceptedRule left right leftRegime rightRegime rule

theorem identity_rawRuleTranslation_mapDerivation
    {signature : ContextualSignature}
    {judgment : RawJudgment signature}
    (derivation : (rawRuleSystem signature).Derivation judgment) :
    HEq
      (((rawRuleTranslation (identity signature)
        (RuleRegimeExtension.identity signature.ruleRegime)).toTheoryMorphism
          ).mapDerivation derivation)
      derivation := by
  let rawIdentity :=
    (rawRuleTranslation (identity signature)
      (RuleRegimeExtension.identity signature.ruleRegime)).toTheoryMorphism
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    rawIdentity (TheoryMorphism.identityMorphism (rawRuleSystem signature))
    identity_rawRuleTranslation_mapJudgment
    identity_rawRuleTranslation_mapRule derivation
  exact HEq.trans compared
    (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem compose_rawRuleTranslation_mapDerivation
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (leftRegime : RuleRegimeExtension first.ruleRegime second.ruleRegime)
    (rightRegime : RuleRegimeExtension second.ruleRegime third.ruleRegime)
    {judgment : RawJudgment first}
    (derivation : (rawRuleSystem first).Derivation judgment) :
    HEq
      (((rawRuleTranslation (compose left right)
        (RuleRegimeExtension.compose leftRegime rightRegime)).toTheoryMorphism
          ).mapDerivation derivation)
      ((rawRuleTranslation right rightRegime).toTheoryMorphism.mapDerivation
        ((rawRuleTranslation left leftRegime).toTheoryMorphism.mapDerivation
          derivation)) := by
  let rawComposite :=
    (rawRuleTranslation (compose left right)
      (RuleRegimeExtension.compose leftRegime rightRegime)).toTheoryMorphism
  let rawLeft := (rawRuleTranslation left leftRegime).toTheoryMorphism
  let rawRight := (rawRuleTranslation right rightRegime).toTheoryMorphism
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    rawComposite (TheoryMorphism.composeMorphism rawLeft rawRight)
    (compose_rawRuleTranslation_mapJudgment
      left right leftRegime rightRegime)
    (compose_rawRuleTranslation_mapRule
      left right leftRegime rightRegime) derivation
  exact HEq.trans compared
    (heq_of_eq (TheoryMorphism.mapDerivation_compose
      rawLeft rawRight derivation))

theorem identity_rawRuleTranslation_mapCheckedDerivation
    {signature : ContextualSignature}
    (checked : (rawRuleSystem signature).CheckedDerivation) :
    ((rawRuleTranslation (identity signature)
        (RuleRegimeExtension.identity signature.ruleRegime)).toTheoryMorphism
          ).mapCheckedDerivation checked = checked := by
  let rawIdentity :=
    (rawRuleTranslation (identity signature)
      (RuleRegimeExtension.identity signature.ruleRegime)).toTheoryMorphism
  exact (TheoryMorphism.mapCheckedDerivation_eq_of_pointwise
    rawIdentity (TheoryMorphism.identityMorphism (rawRuleSystem signature))
    identity_rawRuleTranslation_mapJudgment
    identity_rawRuleTranslation_mapRule checked).trans
      (TheoryMorphism.mapCheckedDerivation_identity checked)

theorem compose_rawRuleTranslation_mapCheckedDerivation
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (leftRegime : RuleRegimeExtension first.ruleRegime second.ruleRegime)
    (rightRegime : RuleRegimeExtension second.ruleRegime third.ruleRegime)
    (checked : (rawRuleSystem first).CheckedDerivation) :
    ((rawRuleTranslation (compose left right)
        (RuleRegimeExtension.compose leftRegime rightRegime)).toTheoryMorphism
          ).mapCheckedDerivation checked =
      ((rawRuleTranslation right rightRegime).toTheoryMorphism
        ).mapCheckedDerivation
          (((rawRuleTranslation left leftRegime).toTheoryMorphism
            ).mapCheckedDerivation checked) := by
  let rawComposite :=
    (rawRuleTranslation (compose left right)
      (RuleRegimeExtension.compose leftRegime rightRegime)).toTheoryMorphism
  let rawLeft := (rawRuleTranslation left leftRegime).toTheoryMorphism
  let rawRight := (rawRuleTranslation right rightRegime).toTheoryMorphism
  exact (TheoryMorphism.mapCheckedDerivation_eq_of_pointwise
    rawComposite (TheoryMorphism.composeMorphism rawLeft rawRight)
    (compose_rawRuleTranslation_mapJudgment
      left right leftRegime rightRegime)
    (compose_rawRuleTranslation_mapRule
      left right leftRegime rightRegime) checked).trans
      (TheoryMorphism.mapCheckedDerivation_compose rawLeft rawRight checked)

end SignatureMorphism

/- AXIOM_AUDIT_BEGIN -/
#print axioms SignatureMorphism.rawBoolAndTrueIff
#print axioms SignatureMorphism.rawBoolAndTrueLeft
#print axioms SignatureMorphism.rawBoolAndTrueRight
#print axioms SignatureMorphism.rawBoolAndTrueOf
#print axioms SignatureMorphism.mapRawContextCode
#print axioms SignatureMorphism.mapRawRenamingCode
#print axioms SignatureMorphism.mapRawSubstitutionCode
#print axioms SignatureMorphism.mapRawJudgment
#print axioms SignatureMorphism.mapRawBetaRulePayload
#print axioms SignatureMorphism.mapRawNonBetaRuleCode
#print axioms SignatureMorphism.mapRawRuleCode
#print axioms SignatureMorphism.mapRawJudgment_wellFormedContext
#print axioms SignatureMorphism.mapRawJudgment_wellFormedType
#print axioms SignatureMorphism.mapRawJudgment_hasType
#print axioms SignatureMorphism.mapRawJudgment_equalType
#print axioms SignatureMorphism.mapRawJudgment_equalTerm
#print axioms SignatureMorphism.mapRawRuleCode_beta
#print axioms SignatureMorphism.mapRawRuleCode_nonBeta
#print axioms SignatureMorphism.identity_mapRawContextCode
#print axioms SignatureMorphism.compose_mapRawContextCode
#print axioms SignatureMorphism.heqRawRenamingEmpty
#print axioms SignatureMorphism.heqRawRenamingExtend
#print axioms SignatureMorphism.identity_mapRawRenamingCode
#print axioms SignatureMorphism.compose_mapRawRenamingCode
#print axioms SignatureMorphism.heqRawSubstitutionEmpty
#print axioms SignatureMorphism.heqRawSubstitutionExtend
#print axioms SignatureMorphism.mapRawRenamingCode_weakenSource
#print axioms SignatureMorphism.rawRenamingWeakenSource_heq
#print axioms SignatureMorphism.mapRawRenamingCode_identityForContext
#print axioms SignatureMorphism.rawRenamingToSubstitution_heq
#print axioms SignatureMorphism.mapRawSubstitutionCode_toSubstitution
#print axioms SignatureMorphism.mapRawSubstitutionCode_identity
#print axioms SignatureMorphism.identity_mapRawSubstitutionCode
#print axioms SignatureMorphism.compose_mapRawSubstitutionCode
#print axioms SignatureMorphism.identity_mapRawBetaRulePayload
#print axioms SignatureMorphism.compose_mapRawBetaRulePayload
#print axioms SignatureMorphism.rawNonBetaSubstitutionTyping_congr
#print axioms SignatureMorphism.identity_mapRawNonBetaRuleCode
#print axioms SignatureMorphism.compose_mapRawNonBetaRuleCode
#print axioms SignatureMorphism.identity_mapRawRuleCode
#print axioms SignatureMorphism.compose_mapRawRuleCode
#print axioms SignatureMorphism.identity_mapRawJudgment
#print axioms SignatureMorphism.compose_mapRawJudgment
#print axioms SignatureMorphism.renameTermVector_transport
#print axioms SignatureMorphism.substituteTermVector_transport
#print axioms SignatureMorphism.mapRawType_rename
#print axioms SignatureMorphism.mapRawTerm_rename
#print axioms SignatureMorphism.mapRawTermVector_rename
#print axioms SignatureMorphism.mapRawTerm_liftSubstitution
#print axioms SignatureMorphism.mapRawType_substitute
#print axioms SignatureMorphism.mapRawTerm_substitute
#print axioms SignatureMorphism.mapRawTermVector_substitute
#print axioms SignatureMorphism.mapRawRenamingCode_termAt
#print axioms SignatureMorphism.mapRawSubstitutionCode_termAt
#print axioms SignatureMorphism.mapContext_lookupType
#print axioms SignatureMorphism.mapContext_wellFormedContext
#print axioms SignatureMorphism.mapContext_wellFormedType
#print axioms SignatureMorphism.mapContext_hasType
#print axioms SignatureMorphism.mapContext_equalType
#print axioms SignatureMorphism.mapContext_equalTerm
#print axioms SignatureMorphism.mapRawTerm_instantiateTop
#print axioms SignatureMorphism.mapRawType_betaTarget
#print axioms SignatureMorphism.mapRawType_instantiateTopSubstitute
#print axioms SignatureMorphism.mapRawTerm_betaTarget
#print axioms SignatureMorphism.mapRawTerm_instantiateTopSubstitute
#print axioms SignatureMorphism.mapRawTerm_betaSource
#print axioms SignatureMorphism.mapRawType_substitutionCode
#print axioms SignatureMorphism.mapRawType_renamingCode
#print axioms SignatureMorphism.mapRawTerm_renamingCode
#print axioms SignatureMorphism.mapRawTerm_substitutionCode
#print axioms SignatureMorphism.mapRawSubstitutionCode_compose
#print axioms SignatureMorphism.rawListMapAppend
#print axioms SignatureMorphism.mapFamilyTypingPremisesAt
#print axioms SignatureMorphism.familyTypingPremisesAt_baseExact
#print axioms SignatureMorphism.familyTypingPremisesAt_transport
#print axioms SignatureMorphism.mapFamilyTypingPremises
#print axioms SignatureMorphism.mapSubstitutionTypingPremises
#print axioms SignatureMorphism.mapRawNonBetaRulePremises
#print axioms SignatureMorphism.mapRawRulePremises
#print axioms SignatureMorphism.mapRawNonBetaRuleConclusion
#print axioms SignatureMorphism.mapRawRuleConclusion
#print axioms SignatureMorphism.rawNonBetaRuleWellFormed_preserved
#print axioms SignatureMorphism.rawRuleWellFormed_preserved
#print axioms SignatureMorphism.mapAcceptedRule
#print axioms SignatureMorphism.identity_mapAcceptedRule
#print axioms SignatureMorphism.compose_mapAcceptedRule
#print axioms SignatureMorphism.mapAcceptedRule_codeExact
#print axioms SignatureMorphism.mapAcceptedRule_checked
#print axioms SignatureMorphism.RawRuleTranslation
#print axioms SignatureMorphism.rawRuleTranslation
#print axioms SignatureMorphism.RawRuleTranslation.toTheoryMorphism
#print axioms SignatureMorphism.RawRuleTranslation.toTheoryMorphism_mapJudgment
#print axioms SignatureMorphism.RawRuleTranslation.toTheoryMorphism_mapRule
#print axioms SignatureMorphism.identity_rawRuleTranslation_mapJudgment
#print axioms SignatureMorphism.identity_rawRuleTranslation_mapRule
#print axioms SignatureMorphism.compose_rawRuleTranslation_mapJudgment
#print axioms SignatureMorphism.compose_rawRuleTranslation_mapRule
#print axioms SignatureMorphism.identity_rawRuleTranslation_mapDerivation
#print axioms SignatureMorphism.compose_rawRuleTranslation_mapDerivation
#print axioms SignatureMorphism.identity_rawRuleTranslation_mapCheckedDerivation
#print axioms SignatureMorphism.compose_rawRuleTranslation_mapCheckedDerivation
/- AXIOM_AUDIT_END -/
