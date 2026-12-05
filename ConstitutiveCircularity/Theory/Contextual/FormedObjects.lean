import ConstitutiveCircularity.Theory.Contextual.ContextualPresentation

/-!
# Formed contextual objects

These objects package exact derivations from one contextual presentation.  The
recursive substitution spine consumes the presentation's positive
classification and its calculated length; it never reconstructs a foreign
substitution or a second typing authority.
-/

namespace TheoryMorphism

/-- Transport a derivation list along the exact list of judgments. -/
def transportDerivationList
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : List Judgment} (exact : left = right) :
    system.DerivationList left → system.DerivationList right :=
  CheckedRuleSystem.DerivationList.transport (system := system) exact

end TheoryMorphism

structure FormedContext (presentation : ContextualPresentation) where
  code : presentation.ContextCode
  formation :
    presentation.Derivation
      (presentation.judgments.wellFormedContext code)

structure FormedType (presentation : ContextualPresentation) where
  context : FormedContext presentation
  code : presentation.TypeCode context.code
  formation :
    presentation.Derivation
      (presentation.judgments.wellFormedType context.code code)

structure TypedTerm (presentation : ContextualPresentation) where
  context : FormedContext presentation
  typeCode : presentation.TypeCode context.code
  typeFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType context.code typeCode)
  termCode : presentation.TermCode context.code
  typing :
    presentation.Derivation
      (presentation.judgments.hasType context.code termCode typeCode)

namespace TypedTerm

def type {presentation : ContextualPresentation}
    (term : TypedTerm presentation) : FormedType presentation :=
  ⟨term.context, term.typeCode, term.typeFormation⟩

end TypedTerm

def emptyFormedContext (presentation : ContextualPresentation) :
    FormedContext presentation :=
  ⟨presentation.contextualOperations.emptyContext,
    presentation.formationConstruction.emptyContextFormation⟩

def extendFormedContext {presentation : ContextualPresentation}
    (context : FormedContext presentation)
    (type : presentation.TypeCode context.code)
    (formation :
      presentation.Derivation
        (presentation.judgments.wellFormedType context.code type)) :
    FormedContext presentation :=
  ⟨presentation.contextualOperations.extendContext context.code type,
    presentation.formationConstruction.extendContextFormation
      context.formation formation⟩

def typedTerm {presentation : ContextualPresentation}
    {context : presentation.ContextCode}
    {term : presentation.TermCode context}
    {type : presentation.TypeCode context}
    (typing :
      presentation.Derivation
        (presentation.judgments.hasType context term type)) :
    TypedTerm presentation :=
  let formedContext : FormedContext presentation :=
    ⟨context,
      presentation.formationInversion.wellFormedContextOfTyping typing⟩
  ⟨formedContext, type,
    presentation.formationInversion.wellFormedTypeOfTyping typing,
    term, typing⟩

def typedTermAtContext {presentation : ContextualPresentation}
    (formedContext : FormedContext presentation)
    {context : presentation.ContextCode}
    (contextExact : formedContext.code = context)
    (typeCode : presentation.TypeCode context)
    (typeFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedType context typeCode))
    (termCode : presentation.TermCode context)
    (typing :
      presentation.Derivation
        (presentation.judgments.hasType context termCode typeCode)) :
    TypedTerm presentation := by
  cases contextExact
  exact ⟨formedContext, typeCode, typeFormation, termCode, typing⟩

inductive TypedSubstitutionSpine
    (presentation : ContextualPresentation)
    (source : FormedContext presentation) :
    (targetCode : presentation.ContextCode) →
    presentation.SubstitutionCode source.code targetCode → Type
  | empty :
      TypedSubstitutionSpine presentation source
        presentation.contextualOperations.emptyContext
        (presentation.contextualOperations.emptySubstitution source.code)
  | extend {targetCode : presentation.ContextCode}
      {initialCode :
        presentation.SubstitutionCode source.code targetCode}
      (initial :
        TypedSubstitutionSpine presentation source targetCode initialCode)
      (typeCode : presentation.TypeCode targetCode)
      (typeFormation :
        presentation.Derivation
          (presentation.judgments.wellFormedType targetCode typeCode))
      (termCode : presentation.TermCode source.code)
      (termTyping :
        presentation.Derivation
          (presentation.judgments.hasType source.code termCode
            (presentation.contextualOperations.substituteType
              initialCode typeCode))) :
      TypedSubstitutionSpine presentation source
        (presentation.contextualOperations.extendContext targetCode typeCode)
        (presentation.contextualOperations.extendSubstitution
          initialCode typeCode termCode)

namespace CheckedRuleSystem

theorem DerivationList.transport_nil_heq
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    {judgments : List Judgment}
    (exact : [] = judgments) :
    HEq
      (TheoryMorphism.transportDerivationList exact
        (DerivationList.nil : system.DerivationList []))
      (DerivationList.nil : system.DerivationList []) := by
  cases exact
  rfl

theorem DerivationList.transport_symm_transport
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    {left right : List Judgment}
    (exact : left = right)
    (derivations : system.DerivationList left) :
    TheoryMorphism.transportDerivationList exact.symm
        (TheoryMorphism.transportDerivationList exact derivations) =
      derivations := by
  cases exact
  rfl

structure DerivationList.AppendSingletonReceipt
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    (initialJudgments : List Judgment)
    (last : Judgment)
    (derivations :
      system.DerivationList (initialJudgments ++ [last])) : Type where
  prefixDerivations : system.DerivationList initialJudgments
  lastDerivation : system.Derivation last
  reconstructionExact :
    DerivationList.append (system := system) prefixDerivations
        (.cons lastDerivation .nil) =
      derivations

def DerivationList.splitLast
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment} :
    {initialJudgments : List Judgment} →
    {last : Judgment} →
    (derivations :
      system.DerivationList (initialJudgments ++ [last])) →
      DerivationList.AppendSingletonReceipt initialJudgments last derivations
  | [], _, .cons lastDerivation .nil =>
      ⟨.nil, lastDerivation, rfl⟩
  | _ :: remainingJudgments, last, .cons headDerivation tailDerivations =>
      let tailReceipt := DerivationList.splitLast tailDerivations
      ⟨.cons headDerivation tailReceipt.prefixDerivations,
        tailReceipt.lastDerivation,
        congrArg
          (fun remaining =>
            DerivationList.cons headDerivation remaining)
          tailReceipt.reconstructionExact⟩

end CheckedRuleSystem

namespace TypedSubstitutionSpine

def targetContext
    {presentation : ContextualPresentation}
    {source : FormedContext presentation}
    {targetCode : presentation.ContextCode}
    {code : presentation.SubstitutionCode source.code targetCode} :
    TypedSubstitutionSpine presentation source targetCode code →
      FormedContext presentation
  | .empty => emptyFormedContext presentation
  | .extend _ typeCode typeFormation _ _ =>
      let targetFormation :=
        presentation.formationInversion.wellFormedContextOfType typeFormation
      extendFormedContext
        ⟨_, targetFormation⟩ typeCode typeFormation

theorem targetContextCodeExact
    {presentation : ContextualPresentation}
    {source : FormedContext presentation}
    {targetCode : presentation.ContextCode}
    {code : presentation.SubstitutionCode source.code targetCode}
    (spine : TypedSubstitutionSpine presentation source targetCode code) :
    spine.targetContext.code = targetCode := by
  cases spine <;> rfl

def componentTyping
    {presentation : ContextualPresentation}
    {source : FormedContext presentation}
    {targetCode : presentation.ContextCode}
    {code : presentation.SubstitutionCode source.code targetCode} :
    (spine : TypedSubstitutionSpine presentation source targetCode code) →
      presentation.DerivationList
        (presentation.substitutionTypingPremises code)
  | .empty =>
      TheoryMorphism.transportDerivationList
        (presentation.substitutionTypingLaws.emptyExact source.code).symm
        .nil
  | .extend initial typeCode _ termCode termTyping =>
      TheoryMorphism.transportDerivationList
        (presentation.substitutionTypingLaws.extendExact
          _ typeCode termCode).symm
        (CheckedRuleSystem.DerivationList.append
          (system := presentation.ruleSystem)
          (componentTyping initial)
          (.cons termTyping .nil))

end TypedSubstitutionSpine

structure TypedSubstitution (presentation : ContextualPresentation) where
  sourceContext : FormedContext presentation
  targetCode : presentation.ContextCode
  code : presentation.SubstitutionCode sourceContext.code targetCode
  spine :
    TypedSubstitutionSpine presentation sourceContext targetCode code

namespace TypedSubstitutionSpine

def toTyped
    {presentation : ContextualPresentation}
    {source : FormedContext presentation}
    {targetCode : presentation.ContextCode}
    {code : presentation.SubstitutionCode source.code targetCode}
    (spine : TypedSubstitutionSpine presentation source targetCode code) :
    TypedSubstitution presentation :=
  ⟨source, targetCode, code, spine⟩

end TypedSubstitutionSpine

namespace TypedSubstitution

def targetContext {presentation : ContextualPresentation}
    (substitution : TypedSubstitution presentation) :
    FormedContext presentation :=
  substitution.spine.targetContext

def componentTyping {presentation : ContextualPresentation}
    (substitution : TypedSubstitution presentation) :
    presentation.DerivationList
      (presentation.substitutionTypingPremises substitution.code) :=
  substitution.spine.componentTyping

end TypedSubstitution

def emptyTypedSubstitution {presentation : ContextualPresentation}
    (source : FormedContext presentation) : TypedSubstitution presentation :=
  ⟨source, presentation.contextualOperations.emptyContext,
    presentation.contextualOperations.emptySubstitution source.code,
    .empty⟩

def extendTypedSubstitution {presentation : ContextualPresentation}
    (initial : TypedSubstitution presentation)
    (typeCode : presentation.TypeCode initial.targetCode)
    (typeFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedType
          initial.targetCode typeCode))
    (termCode : presentation.TermCode initial.sourceContext.code)
    (termTyping :
      presentation.Derivation
        (presentation.judgments.hasType initial.sourceContext.code termCode
          (presentation.contextualOperations.substituteType
            initial.code typeCode))) :
    TypedSubstitution presentation :=
  ⟨initial.sourceContext,
    presentation.contextualOperations.extendContext
      initial.targetCode typeCode,
    presentation.contextualOperations.extendSubstitution
      initial.code typeCode termCode,
    .extend initial.spine typeCode typeFormation termCode termTyping⟩

def typedSubstitutionComponent {presentation : ContextualPresentation}
    (initial : TypedSubstitution presentation)
    (typeCode : presentation.TypeCode initial.targetCode)
    (termCode : presentation.TermCode initial.sourceContext.code)
    (termTyping :
      presentation.Derivation
        (presentation.judgments.hasType initial.sourceContext.code termCode
          (presentation.contextualOperations.substituteType
            initial.code typeCode))) :
    TypedTerm presentation :=
  typedTermAtContext initial.sourceContext rfl
    (presentation.contextualOperations.substituteType initial.code typeCode)
    (presentation.formationInversion.wellFormedTypeOfTyping termTyping)
    termCode termTyping

theorem typedSubstitutionComponent_contextExact
    {presentation : ContextualPresentation}
    (initial : TypedSubstitution presentation)
    (typeCode : presentation.TypeCode initial.targetCode)
    (termCode : presentation.TermCode initial.sourceContext.code)
    (termTyping :
      presentation.Derivation
        (presentation.judgments.hasType initial.sourceContext.code termCode
          (presentation.contextualOperations.substituteType
            initial.code typeCode))) :
    (typedSubstitutionComponent initial typeCode termCode termTyping).context =
      initial.sourceContext :=
  rfl

structure SameFormedContext {presentation : ContextualPresentation}
    (left right : FormedContext presentation) : Type where
  contextCodeExact : left.code = right.code

def sameFormedContextSymmetric
    {presentation : ContextualPresentation}
    {left right : FormedContext presentation} :
    SameFormedContext left right → SameFormedContext right left
  | ⟨exact⟩ => ⟨exact.symm⟩

def sameFormedContextTransitive
    {presentation : ContextualPresentation}
    {first second third : FormedContext presentation} :
    SameFormedContext first second →
      SameFormedContext second third → SameFormedContext first third
  | ⟨firstSecond⟩, ⟨secondThird⟩ =>
      ⟨firstSecond.trans secondThird⟩

structure SameFormedType {presentation : ContextualPresentation}
    (left right : FormedType presentation) : Type where
  contextExact : SameFormedContext left.context right.context
  typeCodeExact : HEq left.code right.code

def sameFormedTypeSymmetric
    {presentation : ContextualPresentation}
    {left right : FormedType presentation} :
    SameFormedType left right → SameFormedType right left
  | ⟨contextExact, typeCodeExact⟩ =>
      ⟨sameFormedContextSymmetric contextExact, typeCodeExact.symm⟩

def sameFormedTypeTransitive
    {presentation : ContextualPresentation}
    {first second third : FormedType presentation} :
    SameFormedType first second →
      SameFormedType second third → SameFormedType first third
  | ⟨firstSecondContext, firstSecondType⟩,
      ⟨secondThirdContext, secondThirdType⟩ =>
      ⟨sameFormedContextTransitive firstSecondContext secondThirdContext,
        firstSecondType.trans secondThirdType⟩

structure SameTypedTerm {presentation : ContextualPresentation}
    (left right : TypedTerm presentation) : Type where
  contextExact : SameFormedContext left.context right.context
  typeCodeExact : HEq left.typeCode right.typeCode
  termCodeExact : HEq left.termCode right.termCode

def sameTypedTermSymmetric
    {presentation : ContextualPresentation}
    {left right : TypedTerm presentation} :
    SameTypedTerm left right → SameTypedTerm right left
  | ⟨contextExact, typeCodeExact, termCodeExact⟩ =>
      ⟨sameFormedContextSymmetric contextExact,
        typeCodeExact.symm, termCodeExact.symm⟩

def sameTypedTermTransitive
    {presentation : ContextualPresentation}
    {first second third : TypedTerm presentation} :
    SameTypedTerm first second →
      SameTypedTerm second third → SameTypedTerm first third
  | ⟨firstSecondContext, firstSecondType, firstSecondTerm⟩,
      ⟨secondThirdContext, secondThirdType, secondThirdTerm⟩ =>
      ⟨sameFormedContextTransitive firstSecondContext secondThirdContext,
        firstSecondType.trans secondThirdType,
        firstSecondTerm.trans secondThirdTerm⟩

def typedTermCanonicalSame
    {presentation : ContextualPresentation}
    (typed : TypedTerm presentation) :
    SameTypedTerm (typedTerm typed.typing) typed :=
  ⟨⟨rfl⟩, .rfl, .rfl⟩

structure SameTypedSubstitution {presentation : ContextualPresentation}
    (left right : TypedSubstitution presentation) : Type where
  sourceExact :
    SameFormedContext left.sourceContext right.sourceContext
  targetExact :
    SameFormedContext left.targetContext right.targetContext
  substitutionCodeExact : HEq left.code right.code

def sameTypedSubstitutionSymmetric
    {presentation : ContextualPresentation}
    {left right : TypedSubstitution presentation} :
    SameTypedSubstitution left right → SameTypedSubstitution right left
  | ⟨sourceExact, targetExact, codeExact⟩ =>
      ⟨sameFormedContextSymmetric sourceExact,
        sameFormedContextSymmetric targetExact, codeExact.symm⟩

def sameTypedSubstitutionTransitive
    {presentation : ContextualPresentation}
    {first second third : TypedSubstitution presentation} :
    SameTypedSubstitution first second →
      SameTypedSubstitution second third →
        SameTypedSubstitution first third
  | ⟨firstSecondSource, firstSecondTarget, firstSecondCode⟩,
      ⟨secondThirdSource, secondThirdTarget, secondThirdCode⟩ =>
      ⟨sameFormedContextTransitive firstSecondSource secondThirdSource,
        sameFormedContextTransitive firstSecondTarget secondThirdTarget,
        firstSecondCode.trans secondThirdCode⟩

structure TypedSubstitutionReceipt
    {presentation : ContextualPresentation}
    (source target : FormedContext presentation)
    (code : presentation.SubstitutionCode source.code target.code)
    (components :
      presentation.DerivationList
        (presentation.substitutionTypingPremises code)) : Type where
  private mk ::
  typed : TypedSubstitution presentation
  sourceExact : typed.sourceContext = source
  receivedTarget : FormedContext presentation
  receivedTargetExact : receivedTarget = target
  spineTargetCodeExact :
    SameFormedContext typed.targetContext receivedTarget
  codeExact : HEq typed.code code
  componentTypingExact : HEq typed.componentTyping components

structure TypedSubstitutionSpineReceipt
    {presentation : ContextualPresentation}
    {sourceCode targetCode : presentation.ContextCode}
    (sourceFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedContext sourceCode))
    (code : presentation.SubstitutionCode sourceCode targetCode)
    (components :
      presentation.DerivationList
        (presentation.substitutionTypingPremises code)) : Type where
  spine :
    TypedSubstitutionSpine presentation
      ⟨sourceCode, sourceFormation⟩ targetCode code
  componentTypingExact : HEq spine.componentTyping components

def typedSubstitutionSpineWithFuel
    (fuel : Nat)
    {presentation : ContextualPresentation}
    {sourceCode targetCode : presentation.ContextCode}
    (sourceFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedContext sourceCode))
    (targetFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedContext targetCode))
    (code : presentation.SubstitutionCode sourceCode targetCode)
    (components :
      presentation.DerivationList
        (presentation.substitutionTypingPremises code))
    (lengthBound :
      presentation.contextualOperations.substitutionLength code < fuel) :
    TypedSubstitutionSpineReceipt sourceFormation code components := by
  have fuelNonzero : fuel ≠ 0 := by
    intro fuelZero
    subst fuel
    exact Nat.not_lt_zero _ lengthBound
  let classified :=
    contextualSubstitutionDescriptionOfView
      (presentation.substitutionClassification.classifySubstitution code)
  cases classified with
  | mk description sourceExact targetExact codeExact lengthExact =>
      cases sourceExact
      cases targetExact
      cases codeExact
      cases description with
      | empty sourceCode =>
          let spine :
              TypedSubstitutionSpine presentation
                ⟨sourceCode, sourceFormation⟩
                presentation.contextualOperations.emptyContext
                (presentation.contextualOperations.emptySubstitution
                  sourceCode) :=
            .empty
          have componentExact : HEq spine.componentTyping components := by
            apply heq_of_eq
            change
              (TheoryMorphism.transportDerivationList
                (presentation.substitutionTypingLaws.emptyExact
                  sourceCode).symm
                (CheckedRuleSystem.DerivationList.nil :
                  presentation.DerivationList [])) =
                components
            have componentsNil :
                TheoryMorphism.transportDerivationList
                    (presentation.substitutionTypingLaws.emptyExact sourceCode)
                    components =
                  (CheckedRuleSystem.DerivationList.nil :
                    presentation.DerivationList []) := by
              cases TheoryMorphism.transportDerivationList
                (presentation.substitutionTypingLaws.emptyExact sourceCode)
                components
              rfl
            have roundTrip :=
              CheckedRuleSystem.DerivationList.transport_symm_transport
                (presentation.substitutionTypingLaws.emptyExact sourceCode)
                components
            exact
              (congrArg
                (TheoryMorphism.transportDerivationList
                  (presentation.substitutionTypingLaws.emptyExact
                    sourceCode).symm)
                componentsNil.symm).trans roundTrip
          exact ⟨spine, componentExact⟩
      | extend initial typeCode termCode =>
          let premiseExact :=
            presentation.substitutionTypingLaws.extendExact
              initial typeCode termCode
          let expandedComponents :=
            TheoryMorphism.transportDerivationList premiseExact components
          let splitReceipt :=
            CheckedRuleSystem.DerivationList.splitLast expandedComponents
          let typeFormation :=
            presentation.formationInversion.extensionTypeFormationOfContext
              targetFormation
          let prefixFormation :=
            presentation.formationInversion.wellFormedContextOfType
              typeFormation
          have initialLengthBelowCode :
              presentation.contextualOperations.substitutionLength initial <
                presentation.contextualOperations.substitutionLength
                  (presentation.contextualOperations.extendSubstitution
                    initial typeCode termCode) := by
            rw [presentation.contextualOperationLaws.extendSubstitutionLength]
            exact Nat.lt_succ_self _
          have initialLengthBound :
              presentation.contextualOperations.substitutionLength initial <
                Nat.pred fuel :=
            Nat.lt_of_lt_of_le initialLengthBelowCode
              (Nat.le_pred_of_lt lengthBound)
          let prefixReceipt :=
            typedSubstitutionSpineWithFuel (Nat.pred fuel)
              sourceFormation prefixFormation initial
              splitReceipt.prefixDerivations initialLengthBound
          let spine :
              TypedSubstitutionSpine presentation
                ⟨_, sourceFormation⟩
                (presentation.contextualOperations.extendContext
                  _ typeCode)
                (presentation.contextualOperations.extendSubstitution
                  initial typeCode termCode) :=
            .extend prefixReceipt.spine typeCode typeFormation
              termCode splitReceipt.lastDerivation
          have prefixExact :
              prefixReceipt.spine.componentTyping =
                splitReceipt.prefixDerivations :=
            eq_of_heq prefixReceipt.componentTypingExact
          have appendedExact :
              CheckedRuleSystem.DerivationList.append
                  (system := presentation.ruleSystem)
                  prefixReceipt.spine.componentTyping
                  (.cons splitReceipt.lastDerivation .nil) =
                expandedComponents := by
            rw [prefixExact]
            exact splitReceipt.reconstructionExact
          have componentExact : spine.componentTyping = components := by
            change TheoryMorphism.transportDerivationList premiseExact.symm
                (CheckedRuleSystem.DerivationList.append
                  (system := presentation.ruleSystem)
                  prefixReceipt.spine.componentTyping
                  (.cons splitReceipt.lastDerivation .nil)) =
              components
            exact
              (congrArg
                (TheoryMorphism.transportDerivationList premiseExact.symm)
                appendedExact).trans
                (CheckedRuleSystem.DerivationList.transport_symm_transport
                  premiseExact components)
          exact ⟨spine, heq_of_eq componentExact⟩
termination_by fuel
decreasing_by
  exact Nat.pred_lt fuelNonzero

def typedSubstitutionSpine
    {presentation : ContextualPresentation}
    {sourceCode targetCode : presentation.ContextCode}
    (sourceFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedContext sourceCode))
    (targetFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedContext targetCode))
    (code : presentation.SubstitutionCode sourceCode targetCode)
    (components :
      presentation.DerivationList
        (presentation.substitutionTypingPremises code)) :
    TypedSubstitutionSpineReceipt sourceFormation code components :=
  typedSubstitutionSpineWithFuel
    (presentation.contextualOperations.substitutionLength code + 1)
    sourceFormation targetFormation code components (Nat.lt_succ_self _)

def typedSubstitution
    {presentation : ContextualPresentation}
    (source target : FormedContext presentation)
    (code : presentation.SubstitutionCode source.code target.code)
    (components :
      presentation.DerivationList
        (presentation.substitutionTypingPremises code)) :
    TypedSubstitutionReceipt source target code components := by
  let receipt :=
    typedSubstitutionSpine source.formation target.formation code components
  exact ⟨receipt.spine.toTyped, rfl, target, rfl,
    ⟨receipt.spine.targetContextCodeExact⟩, .rfl,
    receipt.componentTypingExact⟩

def formedTypeAtContext {presentation : ContextualPresentation}
    (context : FormedContext presentation)
    {contextCode : presentation.ContextCode}
    (contextExact : context.code = contextCode)
    (typeCode : presentation.TypeCode contextCode)
    (formation :
      presentation.Derivation
        (presentation.judgments.wellFormedType contextCode typeCode)) :
    FormedType presentation := by
  cases contextExact
  exact ⟨context, typeCode, formation⟩

theorem formedTypeAtContext_contextExact
    {presentation : ContextualPresentation}
    (context : FormedContext presentation)
    {contextCode : presentation.ContextCode}
    (contextExact : context.code = contextCode)
    (typeCode : presentation.TypeCode contextCode)
    (formation :
      presentation.Derivation
        (presentation.judgments.wellFormedType contextCode typeCode)) :
    (formedTypeAtContext context contextExact typeCode formation).context.code =
      context.code := by
  cases contextExact
  rfl

theorem formedTypeAtContext_typeCodeExact
    {presentation : ContextualPresentation}
    (context : FormedContext presentation)
    {contextCode : presentation.ContextCode}
    (contextExact : context.code = contextCode)
    (typeCode : presentation.TypeCode contextCode)
    (formation :
      presentation.Derivation
        (presentation.judgments.wellFormedType contextCode typeCode)) :
    HEq (formedTypeAtContext context contextExact typeCode formation).code
      typeCode := by
  cases contextExact
  rfl

theorem typedTermAtContext_contextExact
    {presentation : ContextualPresentation}
    (context : FormedContext presentation)
    {contextCode : presentation.ContextCode}
    (contextExact : context.code = contextCode)
    (typeCode : presentation.TypeCode contextCode)
    (typeFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedType contextCode typeCode))
    (termCode : presentation.TermCode contextCode)
    (typing :
      presentation.Derivation
        (presentation.judgments.hasType contextCode termCode typeCode)) :
    (typedTermAtContext context contextExact typeCode typeFormation
      termCode typing).context.code = context.code := by
  cases contextExact
  rfl

theorem typedTermAtContext_typeCodeExact
    {presentation : ContextualPresentation}
    (context : FormedContext presentation)
    {contextCode : presentation.ContextCode}
    (contextExact : context.code = contextCode)
    (typeCode : presentation.TypeCode contextCode)
    (typeFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedType contextCode typeCode))
    (termCode : presentation.TermCode contextCode)
    (typing :
      presentation.Derivation
        (presentation.judgments.hasType contextCode termCode typeCode)) :
    HEq
      (typedTermAtContext context contextExact typeCode typeFormation
        termCode typing).typeCode
      typeCode := by
  cases contextExact
  rfl

theorem typedTermAtContext_termCodeExact
    {presentation : ContextualPresentation}
    (context : FormedContext presentation)
    {contextCode : presentation.ContextCode}
    (contextExact : context.code = contextCode)
    (typeCode : presentation.TypeCode contextCode)
    (typeFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedType contextCode typeCode))
    (termCode : presentation.TermCode contextCode)
    (typing :
      presentation.Derivation
        (presentation.judgments.hasType contextCode termCode typeCode)) :
    HEq
      (typedTermAtContext context contextExact typeCode typeFormation
        termCode typing).termCode
      termCode := by
  cases contextExact
  rfl

structure TypedRenamingData (presentation : ContextualPresentation) where
  substitution : TypedSubstitution presentation
  code :
    presentation.contextualOperations.RenamingCode
      substitution.sourceContext.code substitution.targetCode
  substitutionCodeExact :
    substitution.code =
      presentation.contextualOperations.renamingAsSubstitution code

structure SameTypedRenamingData
    {presentation : ContextualPresentation}
    (left right : TypedRenamingData presentation) : Type where
  substitutionExact :
    SameTypedSubstitution left.substitution right.substitution
  renamingCodeExact : HEq left.code right.code

structure RenamedFormedTypeData
    {presentation : ContextualPresentation}
    (typedRename : TypedRenamingData presentation) where
  targetCode : presentation.TypeCode typedRename.substitution.targetCode
  targetFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType
        typedRename.substitution.targetCode targetCode)
  resultFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType
        typedRename.substitution.sourceContext.code
        (presentation.contextualOperations.renameType
          typedRename.code targetCode))

namespace RenamedFormedTypeData

def target {presentation : ContextualPresentation}
    {typedRename : TypedRenamingData presentation}
    (data : RenamedFormedTypeData typedRename) : FormedType presentation :=
  formedTypeAtContext typedRename.substitution.targetContext
    typedRename.substitution.spine.targetContextCodeExact
    data.targetCode data.targetFormation

def result {presentation : ContextualPresentation}
    {typedRename : TypedRenamingData presentation}
    (data : RenamedFormedTypeData typedRename) : FormedType presentation :=
  ⟨typedRename.substitution.sourceContext,
    presentation.contextualOperations.renameType
      typedRename.code data.targetCode,
    data.resultFormation⟩

def targetContextExact {presentation : ContextualPresentation}
    {typedRename : TypedRenamingData presentation}
    (data : RenamedFormedTypeData typedRename) :
    SameFormedContext typedRename.substitution.targetContext data.target.context :=
  ⟨(formedTypeAtContext_contextExact
    typedRename.substitution.targetContext
    typedRename.substitution.spine.targetContextCodeExact
    data.targetCode data.targetFormation).symm⟩

end RenamedFormedTypeData

structure SameRenamedFormedTypeData
    {presentation : ContextualPresentation}
    {leftRename rightRename : TypedRenamingData presentation}
    (left : RenamedFormedTypeData leftRename)
    (right : RenamedFormedTypeData rightRename) : Type where
  targetExact : SameFormedType left.target right.target
  resultExact : SameFormedType left.result right.result

structure RenamedTypedTermData
    {presentation : ContextualPresentation}
    (typedRename : TypedRenamingData presentation) where
  targetTypeCode : presentation.TypeCode typedRename.substitution.targetCode
  targetTypeFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType
        typedRename.substitution.targetCode targetTypeCode)
  targetTermCode : presentation.TermCode typedRename.substitution.targetCode
  targetTyping :
    presentation.Derivation
      (presentation.judgments.hasType typedRename.substitution.targetCode
        targetTermCode targetTypeCode)
  resultTypeFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType
        typedRename.substitution.sourceContext.code
        (presentation.contextualOperations.renameType
          typedRename.code targetTypeCode))
  resultTyping :
    presentation.Derivation
      (presentation.judgments.hasType
        typedRename.substitution.sourceContext.code
        (presentation.contextualOperations.renameTerm
          typedRename.code targetTermCode)
        (presentation.contextualOperations.renameType
          typedRename.code targetTypeCode))

namespace RenamedTypedTermData

def target {presentation : ContextualPresentation}
    {typedRename : TypedRenamingData presentation}
    (data : RenamedTypedTermData typedRename) : TypedTerm presentation :=
  typedTermAtContext typedRename.substitution.targetContext
    typedRename.substitution.spine.targetContextCodeExact
    data.targetTypeCode data.targetTypeFormation
    data.targetTermCode data.targetTyping

def result {presentation : ContextualPresentation}
    {typedRename : TypedRenamingData presentation}
    (data : RenamedTypedTermData typedRename) : TypedTerm presentation :=
  ⟨typedRename.substitution.sourceContext,
    presentation.contextualOperations.renameType
      typedRename.code data.targetTypeCode,
    data.resultTypeFormation,
    presentation.contextualOperations.renameTerm
      typedRename.code data.targetTermCode,
    data.resultTyping⟩

def typeData {presentation : ContextualPresentation}
    {typedRename : TypedRenamingData presentation}
    (data : RenamedTypedTermData typedRename) :
    RenamedFormedTypeData typedRename :=
  ⟨data.targetTypeCode, data.targetTypeFormation,
    data.resultTypeFormation⟩

def targetContextExact {presentation : ContextualPresentation}
    {typedRename : TypedRenamingData presentation}
    (data : RenamedTypedTermData typedRename) :
    SameFormedContext typedRename.substitution.targetContext data.target.context :=
  ⟨(typedTermAtContext_contextExact
    typedRename.substitution.targetContext
    typedRename.substitution.spine.targetContextCodeExact
    data.targetTypeCode data.targetTypeFormation
    data.targetTermCode data.targetTyping).symm⟩

end RenamedTypedTermData

structure SameRenamedTypedTermData
    {presentation : ContextualPresentation}
    {leftRename rightRename : TypedRenamingData presentation}
    (left : RenamedTypedTermData leftRename)
    (right : RenamedTypedTermData rightRename) : Type where
  targetExact : SameTypedTerm left.target right.target
  resultExact : SameTypedTerm left.result right.result

structure SubstitutedFormedTypeData
    {presentation : ContextualPresentation}
    (substitution : TypedSubstitution presentation) where
  targetCode : presentation.TypeCode substitution.targetCode
  targetFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType
        substitution.targetCode targetCode)
  resultFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType
        substitution.sourceContext.code
        (presentation.contextualOperations.substituteType
          substitution.code targetCode))

namespace SubstitutedFormedTypeData

def target {presentation : ContextualPresentation}
    {substitution : TypedSubstitution presentation}
    (data : SubstitutedFormedTypeData substitution) :
    FormedType presentation :=
  formedTypeAtContext substitution.targetContext
    substitution.spine.targetContextCodeExact
    data.targetCode data.targetFormation

def result {presentation : ContextualPresentation}
    {substitution : TypedSubstitution presentation}
    (data : SubstitutedFormedTypeData substitution) :
    FormedType presentation :=
  ⟨substitution.sourceContext,
    presentation.contextualOperations.substituteType
      substitution.code data.targetCode,
    data.resultFormation⟩

def targetContextExact {presentation : ContextualPresentation}
    {substitution : TypedSubstitution presentation}
    (data : SubstitutedFormedTypeData substitution) :
    SameFormedContext substitution.targetContext data.target.context :=
  ⟨(formedTypeAtContext_contextExact substitution.targetContext
    substitution.spine.targetContextCodeExact
    data.targetCode data.targetFormation).symm⟩

end SubstitutedFormedTypeData

structure SameSubstitutedFormedTypeData
    {presentation : ContextualPresentation}
    {leftSubstitution rightSubstitution : TypedSubstitution presentation}
    (left : SubstitutedFormedTypeData leftSubstitution)
    (right : SubstitutedFormedTypeData rightSubstitution) : Type where
  targetExact : SameFormedType left.target right.target
  resultExact : SameFormedType left.result right.result

structure SubstitutedTypedTermData
    {presentation : ContextualPresentation}
    (substitution : TypedSubstitution presentation) where
  targetTypeCode : presentation.TypeCode substitution.targetCode
  targetTypeFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType
        substitution.targetCode targetTypeCode)
  targetTermCode : presentation.TermCode substitution.targetCode
  targetTyping :
    presentation.Derivation
      (presentation.judgments.hasType substitution.targetCode
        targetTermCode targetTypeCode)
  resultTypeFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType
        substitution.sourceContext.code
        (presentation.contextualOperations.substituteType
          substitution.code targetTypeCode))
  resultTyping :
    presentation.Derivation
      (presentation.judgments.hasType substitution.sourceContext.code
        (presentation.contextualOperations.substituteTerm
          substitution.code targetTermCode)
        (presentation.contextualOperations.substituteType
          substitution.code targetTypeCode))

namespace SubstitutedTypedTermData

def target {presentation : ContextualPresentation}
    {substitution : TypedSubstitution presentation}
    (data : SubstitutedTypedTermData substitution) :
    TypedTerm presentation :=
  typedTermAtContext substitution.targetContext
    substitution.spine.targetContextCodeExact
    data.targetTypeCode data.targetTypeFormation
    data.targetTermCode data.targetTyping

def result {presentation : ContextualPresentation}
    {substitution : TypedSubstitution presentation}
    (data : SubstitutedTypedTermData substitution) :
    TypedTerm presentation :=
  ⟨substitution.sourceContext,
    presentation.contextualOperations.substituteType
      substitution.code data.targetTypeCode,
    data.resultTypeFormation,
    presentation.contextualOperations.substituteTerm
      substitution.code data.targetTermCode,
    data.resultTyping⟩

def typeData {presentation : ContextualPresentation}
    {substitution : TypedSubstitution presentation}
    (data : SubstitutedTypedTermData substitution) :
    SubstitutedFormedTypeData substitution :=
  ⟨data.targetTypeCode, data.targetTypeFormation,
    data.resultTypeFormation⟩

def targetContextExact {presentation : ContextualPresentation}
    {substitution : TypedSubstitution presentation}
    (data : SubstitutedTypedTermData substitution) :
    SameFormedContext substitution.targetContext data.target.context :=
  ⟨(typedTermAtContext_contextExact substitution.targetContext
    substitution.spine.targetContextCodeExact
    data.targetTypeCode data.targetTypeFormation
    data.targetTermCode data.targetTyping).symm⟩

end SubstitutedTypedTermData

structure SameSubstitutedTypedTermData
    {presentation : ContextualPresentation}
    {leftSubstitution rightSubstitution : TypedSubstitution presentation}
    (left : SubstitutedTypedTermData leftSubstitution)
    (right : SubstitutedTypedTermData rightSubstitution) : Type where
  targetExact : SameTypedTerm left.target right.target
  resultExact : SameTypedTerm left.result right.result

def transportSubstitutionSource
    {presentation : ContextualPresentation}
    {left right target : presentation.ContextCode}
    (sourceExact : left = right) :
    presentation.SubstitutionCode right target →
      presentation.SubstitutionCode left target := by
  cases sourceExact
  exact id

structure ComposedTypedSubstitutionData
    (presentation : ContextualPresentation) where
  first : TypedSubstitution presentation
  second : TypedSubstitution presentation
  composed : TypedSubstitution presentation
  middleExact :
    SameFormedContext first.targetContext second.sourceContext
  sourceExact :
    SameFormedContext first.sourceContext composed.sourceContext
  targetExact :
    SameFormedContext composed.targetContext second.targetContext
  codeExact :
    HEq composed.code
      (presentation.contextualOperations.composeSubstitution
        first.code
        (transportSubstitutionSource
          (first.spine.targetContextCodeExact.symm.trans
            middleExact.contextCodeExact)
          second.code))

def formedContext
    {presentation : ContextualPresentation}
    {context : presentation.ContextCode}
    (derivation :
      presentation.Derivation
        (presentation.judgments.wellFormedContext context)) :
    FormedContext presentation :=
  ⟨context, derivation⟩

def formedType
    {presentation : ContextualPresentation}
    {context : presentation.ContextCode}
    {type : presentation.TypeCode context}
    (derivation :
      presentation.Derivation
        (presentation.judgments.wellFormedType context type)) :
    FormedType presentation :=
  ⟨⟨context,
      presentation.formationInversion.wellFormedContextOfType derivation⟩,
    type, derivation⟩

structure EqualTypesData
    {presentation : ContextualPresentation}
    {rawContext : presentation.ContextCode}
    {left right : presentation.TypeCode rawContext}
    (derivation :
      presentation.Derivation
        (presentation.judgments.equalType rawContext left right)) : Type where
  private mk ::
  context : FormedContext presentation
  leftCode : presentation.TypeCode context.code
  rightCode : presentation.TypeCode context.code
  leftCodeExact : HEq leftCode left
  rightCodeExact : HEq rightCode right
  leftFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType context.code leftCode)
  rightFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType context.code rightCode)

structure EqualTermsData
    {presentation : ContextualPresentation}
    {rawContext : presentation.ContextCode}
    {left right : presentation.TermCode rawContext}
    {type : presentation.TypeCode rawContext}
    (derivation :
      presentation.Derivation
        (presentation.judgments.equalTerm rawContext left right type)) : Type where
  private mk ::
  context : FormedContext presentation
  typeCode : presentation.TypeCode context.code
  leftCode : presentation.TermCode context.code
  rightCode : presentation.TermCode context.code
  typeCodeExact : HEq typeCode type
  leftCodeExact : HEq leftCode left
  rightCodeExact : HEq rightCode right
  typeFormation :
    presentation.Derivation
      (presentation.judgments.wellFormedType context.code typeCode)
  leftTyping :
    presentation.Derivation
      (presentation.judgments.hasType context.code leftCode typeCode)
  rightTyping :
    presentation.Derivation
      (presentation.judgments.hasType context.code rightCode typeCode)

def equalTypes
    {presentation : ContextualPresentation}
    {context : presentation.ContextCode}
    {left right : presentation.TypeCode context}
    (derivation :
      presentation.Derivation
        (presentation.judgments.equalType context left right)) :
    EqualTypesData derivation :=
  let leftFormation :=
    presentation.formationInversion.leftTypeFormationOfEquality derivation
  let rightFormation :=
    presentation.formationInversion.rightTypeFormationOfEquality derivation
  ⟨⟨context,
      presentation.formationInversion.wellFormedContextOfType leftFormation⟩,
    left, right, .rfl, .rfl, leftFormation, rightFormation⟩

def equalTerms
    {presentation : ContextualPresentation}
    {context : presentation.ContextCode}
    {left right : presentation.TermCode context}
    {type : presentation.TypeCode context}
    (derivation :
      presentation.Derivation
        (presentation.judgments.equalTerm context left right type)) :
    EqualTermsData derivation :=
  let leftTyping :=
    presentation.formationInversion.leftTypingOfTermEquality derivation
  let rightTyping :=
    presentation.formationInversion.rightTypingOfTermEquality derivation
  let typeFormation :=
    presentation.formationInversion.wellFormedTypeOfTyping leftTyping
  ⟨⟨context,
      presentation.formationInversion.wellFormedContextOfTyping leftTyping⟩,
    type, left, right, .rfl, .rfl, .rfl,
    typeFormation, leftTyping, rightTyping⟩

namespace EqualTypesData

def left
    {presentation : ContextualPresentation}
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation) : FormedType presentation :=
  ⟨data.context, data.leftCode, data.leftFormation⟩

def right
    {presentation : ContextualPresentation}
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation) : FormedType presentation :=
  ⟨data.context, data.rightCode, data.rightFormation⟩

end EqualTypesData

namespace EqualTermsData

def type
    {presentation : ContextualPresentation}
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TermCode rawContext}
    {typeCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalTerm
          rawContext leftCode rightCode typeCode)}
    (data : EqualTermsData derivation) : FormedType presentation :=
  ⟨data.context, data.typeCode, data.typeFormation⟩

def left
    {presentation : ContextualPresentation}
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TermCode rawContext}
    {typeCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalTerm
          rawContext leftCode rightCode typeCode)}
    (data : EqualTermsData derivation) : TypedTerm presentation :=
  ⟨data.context, data.typeCode, data.typeFormation,
    data.leftCode, data.leftTyping⟩

def right
    {presentation : ContextualPresentation}
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TermCode rawContext}
    {typeCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalTerm
          rawContext leftCode rightCode typeCode)}
    (data : EqualTermsData derivation) : TypedTerm presentation :=
  ⟨data.context, data.typeCode, data.typeFormation,
    data.rightCode, data.rightTyping⟩

end EqualTermsData


universe v

/- AXIOM_AUDIT_BEGIN -/
#print axioms TheoryMorphism.transportDerivationList
#print axioms FormedContext
#print axioms FormedType
#print axioms TypedTerm
#print axioms TypedTerm.type
#print axioms emptyFormedContext
#print axioms extendFormedContext
#print axioms typedTerm
#print axioms typedTermAtContext
#print axioms TypedSubstitutionSpine
#print axioms CheckedRuleSystem.DerivationList.transport_nil_heq
#print axioms CheckedRuleSystem.DerivationList.transport_symm_transport
#print axioms CheckedRuleSystem.DerivationList.AppendSingletonReceipt
#print axioms CheckedRuleSystem.DerivationList.splitLast
#print axioms TypedSubstitutionSpine.targetContext
#print axioms TypedSubstitutionSpine.targetContextCodeExact
#print axioms TypedSubstitutionSpine.componentTyping
#print axioms TypedSubstitution
#print axioms TypedSubstitutionSpine.toTyped
#print axioms TypedSubstitution.targetContext
#print axioms TypedSubstitution.componentTyping
#print axioms emptyTypedSubstitution
#print axioms extendTypedSubstitution
#print axioms typedSubstitutionComponent
#print axioms typedSubstitutionComponent_contextExact
#print axioms SameFormedContext
#print axioms sameFormedContextSymmetric
#print axioms sameFormedContextTransitive
#print axioms SameFormedType
#print axioms sameFormedTypeSymmetric
#print axioms sameFormedTypeTransitive
#print axioms SameTypedTerm
#print axioms sameTypedTermSymmetric
#print axioms sameTypedTermTransitive
#print axioms typedTermCanonicalSame
#print axioms SameTypedSubstitution
#print axioms sameTypedSubstitutionSymmetric
#print axioms sameTypedSubstitutionTransitive
#print axioms TypedSubstitutionReceipt
#print axioms TypedSubstitutionSpineReceipt
#print axioms typedSubstitutionSpineWithFuel
#print axioms typedSubstitutionSpine
#print axioms typedSubstitution
#print axioms formedTypeAtContext
#print axioms formedTypeAtContext_contextExact
#print axioms formedTypeAtContext_typeCodeExact
#print axioms typedTermAtContext_contextExact
#print axioms typedTermAtContext_typeCodeExact
#print axioms typedTermAtContext_termCodeExact
#print axioms TypedRenamingData
#print axioms SameTypedRenamingData
#print axioms RenamedFormedTypeData
#print axioms SameRenamedFormedTypeData
#print axioms RenamedFormedTypeData.target
#print axioms RenamedFormedTypeData.result
#print axioms RenamedFormedTypeData.targetContextExact
#print axioms RenamedTypedTermData
#print axioms SameRenamedTypedTermData
#print axioms RenamedTypedTermData.target
#print axioms RenamedTypedTermData.result
#print axioms RenamedTypedTermData.typeData
#print axioms RenamedTypedTermData.targetContextExact
#print axioms SubstitutedFormedTypeData
#print axioms SameSubstitutedFormedTypeData
#print axioms SubstitutedFormedTypeData.target
#print axioms SubstitutedFormedTypeData.result
#print axioms SubstitutedFormedTypeData.targetContextExact
#print axioms SubstitutedTypedTermData
#print axioms SameSubstitutedTypedTermData
#print axioms SubstitutedTypedTermData.target
#print axioms SubstitutedTypedTermData.result
#print axioms SubstitutedTypedTermData.typeData
#print axioms SubstitutedTypedTermData.targetContextExact
#print axioms transportSubstitutionSource
#print axioms ComposedTypedSubstitutionData
#print axioms formedContext
#print axioms formedType
#print axioms EqualTypesData
#print axioms EqualTermsData
#print axioms equalTypes
#print axioms equalTerms
#print axioms EqualTypesData.left
#print axioms EqualTypesData.right
#print axioms EqualTermsData.type
#print axioms EqualTermsData.left
#print axioms EqualTermsData.right
/- AXIOM_AUDIT_END -/
