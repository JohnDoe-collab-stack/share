import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Theory.Contextual.ContextualPresentation

/-!
# Morphisms of contextual theories

A contextual morphism transports the contextual syntax and the single
checked-rule authority of a presentation.  Its laws state pointwise that the
transported operations and judgments are the operations and judgments of the
target presentation.  Translation of raw syntax induced by a signature
morphism is a distinct, specialized authority.  Reflection additionally
compares the actual rule and derivation checkers on every raw code.
-/

structure ContextualMorphismLaws
    (source target : ContextualPresentation)
    (mapContext : source.ContextCode → target.ContextCode)
    (mapType :
      {context : source.ContextCode} →
        source.TypeCode context → target.TypeCode (mapContext context))
    (mapTerm :
      {context : source.ContextCode} →
        source.TermCode context → target.TermCode (mapContext context))
    (mapRenaming :
      {sourceContext targetContext : source.ContextCode} →
        source.contextualOperations.RenamingCode sourceContext targetContext →
          target.contextualOperations.RenamingCode
            (mapContext sourceContext) (mapContext targetContext))
    (mapSubstitution :
      {sourceContext targetContext : source.ContextCode} →
        source.SubstitutionCode sourceContext targetContext →
          target.SubstitutionCode
            (mapContext sourceContext) (mapContext targetContext))
    (mapJudgment : source.Judgment → target.Judgment)
    (mapDerivation :
      {judgment : source.Judgment} → source.Derivation judgment →
        target.Derivation (mapJudgment judgment)) where
  emptyContextExact :
    mapContext source.contextualOperations.emptyContext =
      target.contextualOperations.emptyContext
  extendContextExact :
    (context : source.ContextCode) →
    (type : source.TypeCode context) →
      mapContext (source.contextualOperations.extendContext context type) =
        target.contextualOperations.extendContext
          (mapContext context) (mapType type)
  renamingAsSubstitutionExact :
    {sourceContext targetContext : source.ContextCode} →
    (renamingCode :
      source.contextualOperations.RenamingCode sourceContext targetContext) →
      mapSubstitution
          (source.contextualOperations.renamingAsSubstitution renamingCode) =
        target.contextualOperations.renamingAsSubstitution
          (mapRenaming renamingCode)
  emptySubstitutionExact :
    (sourceContext : source.ContextCode) →
      HEq
        (mapSubstitution
          (source.contextualOperations.emptySubstitution sourceContext))
        (target.contextualOperations.emptySubstitution
          (mapContext sourceContext))
  identitySubstitutionExact :
    (context : source.ContextCode) →
      mapSubstitution
          (source.contextualOperations.identitySubstitution context) =
        target.contextualOperations.identitySubstitution (mapContext context)
  composeSubstitutionExact :
    {sourceContext middleContext targetContext : source.ContextCode} →
    (first : source.SubstitutionCode sourceContext middleContext) →
    (second : source.SubstitutionCode middleContext targetContext) →
      mapSubstitution
          (source.contextualOperations.composeSubstitution first second) =
        target.contextualOperations.composeSubstitution
          (mapSubstitution first) (mapSubstitution second)
  extendSubstitutionExact :
    {sourceContext targetContext : source.ContextCode} →
    (initial : source.SubstitutionCode sourceContext targetContext) →
    (type : source.TypeCode targetContext) →
    (term : source.TermCode sourceContext) →
      HEq
        (mapSubstitution
          (source.contextualOperations.extendSubstitution initial type term))
        (target.contextualOperations.extendSubstitution
          (mapSubstitution initial) (mapType type) (mapTerm term))
  renameTypeExact :
    {sourceContext targetContext : source.ContextCode} →
    (renamingCode :
      source.contextualOperations.RenamingCode sourceContext targetContext) →
    (type : source.TypeCode targetContext) →
      HEq
        (mapType (source.contextualOperations.renameType renamingCode type))
        (target.contextualOperations.renameType
          (mapRenaming renamingCode) (mapType type))
  renameTermExact :
    {sourceContext targetContext : source.ContextCode} →
    (renamingCode :
      source.contextualOperations.RenamingCode sourceContext targetContext) →
    (term : source.TermCode targetContext) →
      HEq
        (mapTerm (source.contextualOperations.renameTerm renamingCode term))
        (target.contextualOperations.renameTerm
          (mapRenaming renamingCode) (mapTerm term))
  substituteTypeExact :
    {sourceContext targetContext : source.ContextCode} →
    (substitution : source.SubstitutionCode sourceContext targetContext) →
    (type : source.TypeCode targetContext) →
      HEq
        (mapType (source.contextualOperations.substituteType substitution type))
        (target.contextualOperations.substituteType
          (mapSubstitution substitution) (mapType type))
  substituteTermExact :
    {sourceContext targetContext : source.ContextCode} →
    (substitution : source.SubstitutionCode sourceContext targetContext) →
    (term : source.TermCode targetContext) →
      HEq
        (mapTerm (source.contextualOperations.substituteTerm substitution term))
        (target.contextualOperations.substituteTerm
          (mapSubstitution substitution) (mapTerm term))
  substitutionViewNatural :
    {sourceContext targetContext : source.ContextCode} →
    (substitution : source.SubstitutionCode sourceContext targetContext) →
      ContextualSubstitutionView source.contextualOperations substitution →
        ContextualSubstitutionView target.contextualOperations
          (mapSubstitution substitution)
  substitutionTypingNatural :
    {sourceContext targetContext : source.ContextCode} →
    (substitution :
      source.SubstitutionCode sourceContext targetContext) →
      List.map mapJudgment
          (source.substitutionTyping.expectedSubstitutionTypingPremises
            substitution) =
        target.substitutionTyping.expectedSubstitutionTypingPremises
          (mapSubstitution substitution)
  judgmentViewNatural :
    (judgment : source.Judgment) →
      ContextualJudgmentView source.judgments judgment →
        ContextualJudgmentView target.judgments (mapJudgment judgment)
  wellFormedContextExact :
    (context : source.ContextCode) →
      mapJudgment (source.judgments.wellFormedContext context) =
        target.judgments.wellFormedContext (mapContext context)
  wellFormedTypeExact :
    (context : source.ContextCode) →
    (type : source.TypeCode context) →
      mapJudgment (source.judgments.wellFormedType context type) =
        target.judgments.wellFormedType (mapContext context) (mapType type)
  typingPreserved :
    (context : source.ContextCode) →
    (term : source.TermCode context) →
    (type : source.TypeCode context) →
      mapJudgment (source.judgments.hasType context term type) =
        target.judgments.hasType
          (mapContext context) (mapTerm term) (mapType type)
  typeEqualityPreserved :
    (context : source.ContextCode) →
    (left right : source.TypeCode context) →
      mapJudgment (source.judgments.equalType context left right) =
        target.judgments.equalType
          (mapContext context) (mapType left) (mapType right)
  termEqualityPreserved :
    (context : source.ContextCode) →
    (left right : source.TermCode context) →
    (type : source.TypeCode context) →
      mapJudgment (source.judgments.equalTerm context left right type) =
        target.judgments.equalTerm
          (mapContext context) (mapTerm left) (mapTerm right) (mapType type)
  wellFormedContextOfTypeNatural :
    {context : source.ContextCode} →
    {type : source.TypeCode context} →
    (derivation :
      source.Derivation (source.judgments.wellFormedType context type)) →
      TheoryMorphism.transportDerivation
          (wellFormedContextExact context)
          (mapDerivation
            (source.formationInversion.wellFormedContextOfType derivation)) =
        (target.formationInversion.wellFormedContextOfType
          (TheoryMorphism.transportDerivation
            (wellFormedTypeExact context type)
            (mapDerivation derivation)))
  wellFormedContextOfTypingNatural :
    {context : source.ContextCode} →
    {term : source.TermCode context} →
    {type : source.TypeCode context} →
    (derivation :
      source.Derivation (source.judgments.hasType context term type)) →
      TheoryMorphism.transportDerivation
          (wellFormedContextExact context)
          (mapDerivation
            (source.formationInversion.wellFormedContextOfTyping derivation)) =
        (target.formationInversion.wellFormedContextOfTyping
          (TheoryMorphism.transportDerivation
            (typingPreserved context term type)
            (mapDerivation derivation)))
  wellFormedTypeOfTypingNatural :
    {context : source.ContextCode} →
    {term : source.TermCode context} →
    {type : source.TypeCode context} →
    (derivation :
      source.Derivation (source.judgments.hasType context term type)) →
      TheoryMorphism.transportDerivation
          (wellFormedTypeExact context type)
          (mapDerivation
            (source.formationInversion.wellFormedTypeOfTyping derivation)) =
        (target.formationInversion.wellFormedTypeOfTyping
          (TheoryMorphism.transportDerivation
            (typingPreserved context term type)
            (mapDerivation derivation)))
  leftTypeFormationOfEqualityNatural :
    {context : source.ContextCode} →
    {left right : source.TypeCode context} →
    (derivation :
      source.Derivation
        (source.judgments.equalType context left right)) →
      TheoryMorphism.transportDerivation
          (wellFormedTypeExact context left)
          (mapDerivation
            (source.formationInversion.leftTypeFormationOfEquality
              derivation)) =
        (target.formationInversion.leftTypeFormationOfEquality
          (TheoryMorphism.transportDerivation
            (typeEqualityPreserved context left right)
            (mapDerivation derivation)))
  rightTypeFormationOfEqualityNatural :
    {context : source.ContextCode} →
    {left right : source.TypeCode context} →
    (derivation :
      source.Derivation
        (source.judgments.equalType context left right)) →
      TheoryMorphism.transportDerivation
          (wellFormedTypeExact context right)
          (mapDerivation
            (source.formationInversion.rightTypeFormationOfEquality
              derivation)) =
        (target.formationInversion.rightTypeFormationOfEquality
          (TheoryMorphism.transportDerivation
            (typeEqualityPreserved context left right)
            (mapDerivation derivation)))
  leftTypingOfTermEqualityNatural :
    {context : source.ContextCode} →
    {left right : source.TermCode context} →
    {type : source.TypeCode context} →
    (derivation :
      source.Derivation
        (source.judgments.equalTerm context left right type)) →
      TheoryMorphism.transportDerivation
          (typingPreserved context left type)
          (mapDerivation
            (source.formationInversion.leftTypingOfTermEquality derivation)) =
        (target.formationInversion.leftTypingOfTermEquality
          (TheoryMorphism.transportDerivation
            (termEqualityPreserved context left right type)
            (mapDerivation derivation)))
  rightTypingOfTermEqualityNatural :
    {context : source.ContextCode} →
    {left right : source.TermCode context} →
    {type : source.TypeCode context} →
    (derivation :
      source.Derivation
        (source.judgments.equalTerm context left right type)) →
      TheoryMorphism.transportDerivation
          (typingPreserved context right type)
          (mapDerivation
            (source.formationInversion.rightTypingOfTermEquality derivation)) =
        (target.formationInversion.rightTypingOfTermEquality
          (TheoryMorphism.transportDerivation
            (termEqualityPreserved context left right type)
            (mapDerivation derivation)))
  extensionTypeFormationOfContextNatural :
    {context : source.ContextCode} →
    {type : source.TypeCode context} →
    (derivation :
      source.Derivation
        (source.judgments.wellFormedContext
          (source.contextualOperations.extendContext context type))) →
      TheoryMorphism.transportDerivation
          (wellFormedTypeExact context type)
          (mapDerivation
            (source.formationInversion.extensionTypeFormationOfContext
              derivation)) =
        (target.formationInversion.extensionTypeFormationOfContext
          (TheoryMorphism.transportDerivation
            ((wellFormedContextExact
              (source.contextualOperations.extendContext context type)).trans
              (congrArg target.judgments.wellFormedContext
                (extendContextExact context type)))
            (mapDerivation derivation)))

structure ContextualTheoryMorphism
    (source target : ContextualPresentation) where
  mapContext : source.ContextCode → target.ContextCode
  mapType :
    {context : source.ContextCode} →
      source.TypeCode context → target.TypeCode (mapContext context)
  mapTerm :
    {context : source.ContextCode} →
      source.TermCode context → target.TermCode (mapContext context)
  mapRenaming :
    {sourceContext targetContext : source.ContextCode} →
      source.contextualOperations.RenamingCode sourceContext targetContext →
        target.contextualOperations.RenamingCode
          (mapContext sourceContext) (mapContext targetContext)
  mapSubstitution :
    {sourceContext targetContext : source.ContextCode} →
      source.SubstitutionCode sourceContext targetContext →
        target.SubstitutionCode
          (mapContext sourceContext) (mapContext targetContext)
  mapRawRuleCode :
    source.ruleSystem.RawRuleCode → target.ruleSystem.RawRuleCode
  toTheoryMorphism : TheoryMorphism source.ruleSystem target.ruleSystem
  acceptedRuleCodeExact :
    (rule : source.Rule) →
      mapRawRuleCode (source.ruleSystem.encodeRule rule) =
        target.ruleSystem.encodeRule (toTheoryMorphism.mapRule rule)
  contextualLaws :
    ContextualMorphismLaws source target
      mapContext mapType mapTerm mapRenaming mapSubstitution
      toTheoryMorphism.mapJudgment toTheoryMorphism.mapDerivation

structure ReflectingContextualTheoryMorphism
    (source target : ContextualPresentation)
    extends ContextualTheoryMorphism source target where
  mapJudgmentInjective :
    {left right : source.Judgment} →
      toTheoryMorphism.mapJudgment left =
        toTheoryMorphism.mapJudgment right → left = right
  checkRuleReflecting :
    (code : source.ruleSystem.RawRuleCode) →
      target.ruleSystem.checkRule (mapRawRuleCode code) =
        Option.map toTheoryMorphism.mapRule
          (source.ruleSystem.checkRule code)
  mapRawDerivationCode :
    source.ruleSystem.RawDerivationCode →
      target.ruleSystem.RawDerivationCode
  mapRawDerivationCodeApply :
    (rule : source.ruleSystem.RawRuleCode) →
    (children : List source.ruleSystem.RawDerivationCode) →
      mapRawDerivationCode (.apply rule children) =
        .apply (mapRawRuleCode rule) (children.map mapRawDerivationCode)
  checkDerivationReflecting :
    (code : source.ruleSystem.RawDerivationCode) →
      target.ruleSystem.checkDerivation (mapRawDerivationCode code) =
        Option.map toTheoryMorphism.mapCheckedDerivation
          (source.ruleSystem.checkDerivation code)

namespace ContextualTheoryMorphism

theorem composeJudgmentExact
    {SourceJudgment MiddleJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Middle : CheckedRuleSystem MiddleJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (left : TheoryMorphism Source Middle)
    (right : TheoryMorphism Middle Target)
    {sourceJudgment : SourceJudgment}
    {middleJudgment : MiddleJudgment}
    {targetJudgment : TargetJudgment}
    (leftExact : left.mapJudgment sourceJudgment = middleJudgment)
    (rightExact : right.mapJudgment middleJudgment = targetJudgment) :
    (TheoryMorphism.composeMorphism left right).mapJudgment sourceJudgment =
      targetJudgment :=
  (congrArg right.mapJudgment leftExact).trans rightExact

theorem identityInversionNatural
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    {input output : Judgment}
    (inputExact :
      (TheoryMorphism.identityMorphism system).mapJudgment input = input)
    (outputExact :
      (TheoryMorphism.identityMorphism system).mapJudgment output = output)
    (inversion : system.Derivation input → system.Derivation output)
    (derivation : system.Derivation input) :
    TheoryMorphism.transportDerivation outputExact
        ((TheoryMorphism.identityMorphism system).mapDerivation
          (inversion derivation)) =
      inversion
        (TheoryMorphism.transportDerivation inputExact
          ((TheoryMorphism.identityMorphism system).mapDerivation
            derivation)) := by
  calc
    _ = TheoryMorphism.transportDerivation outputExact
        (inversion derivation) :=
      congrArg (TheoryMorphism.transportDerivation outputExact)
        (TheoryMorphism.mapDerivation_identity (inversion derivation))
    _ = inversion derivation :=
      TheoryMorphism.transportDerivation_proof_irrel outputExact rfl _
    _ = inversion (TheoryMorphism.transportDerivation inputExact derivation) :=
      congrArg inversion
        (TheoryMorphism.transportDerivation_proof_irrel
          inputExact rfl derivation).symm
    _ = inversion
        (TheoryMorphism.transportDerivation inputExact
          ((TheoryMorphism.identityMorphism system).mapDerivation
            derivation)) :=
      congrArg inversion
        (congrArg (TheoryMorphism.transportDerivation inputExact)
          (TheoryMorphism.mapDerivation_identity derivation).symm)

theorem composeInversionNatural
    {SourceJudgment MiddleJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Middle : CheckedRuleSystem MiddleJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (left : TheoryMorphism Source Middle)
    (right : TheoryMorphism Middle Target)
    {sourceInput sourceOutput : SourceJudgment}
    {middleInput middleOutput : MiddleJudgment}
    {targetInput targetOutput : TargetJudgment}
    (leftInputExact : left.mapJudgment sourceInput = middleInput)
    (leftOutputExact : left.mapJudgment sourceOutput = middleOutput)
    (rightInputExact : right.mapJudgment middleInput = targetInput)
    (rightOutputExact : right.mapJudgment middleOutput = targetOutput)
    (composedInputExact :
      (TheoryMorphism.composeMorphism left right).mapJudgment sourceInput =
        targetInput)
    (composedOutputExact :
      (TheoryMorphism.composeMorphism left right).mapJudgment sourceOutput =
        targetOutput)
    (sourceInversion : Source.Derivation sourceInput →
      Source.Derivation sourceOutput)
    (middleInversion : Middle.Derivation middleInput →
      Middle.Derivation middleOutput)
    (targetInversion : Target.Derivation targetInput →
      Target.Derivation targetOutput)
    (leftNatural :
      (derivation : Source.Derivation sourceInput) →
        TheoryMorphism.transportDerivation leftOutputExact
            (left.mapDerivation (sourceInversion derivation)) =
          middleInversion
            (TheoryMorphism.transportDerivation leftInputExact
              (left.mapDerivation derivation)))
    (rightNatural :
      (derivation : Middle.Derivation middleInput) →
        TheoryMorphism.transportDerivation rightOutputExact
            (right.mapDerivation (middleInversion derivation)) =
          targetInversion
            (TheoryMorphism.transportDerivation rightInputExact
              (right.mapDerivation derivation)))
    (derivation : Source.Derivation sourceInput) :
    TheoryMorphism.transportDerivation composedOutputExact
        ((TheoryMorphism.composeMorphism left right).mapDerivation
          (sourceInversion derivation)) =
      targetInversion
        (TheoryMorphism.transportDerivation composedInputExact
          ((TheoryMorphism.composeMorphism left right).mapDerivation
            derivation)) := by
  let outputExact :=
    (congrArg right.mapJudgment leftOutputExact).trans rightOutputExact
  let inputExact :=
    (congrArg right.mapJudgment leftInputExact).trans rightInputExact
  calc
    _ = TheoryMorphism.transportDerivation composedOutputExact
        (right.mapDerivation
          (left.mapDerivation (sourceInversion derivation))) :=
      congrArg (TheoryMorphism.transportDerivation composedOutputExact)
        (TheoryMorphism.mapDerivation_compose left right
          (sourceInversion derivation))
    _ = TheoryMorphism.transportDerivation outputExact
        (right.mapDerivation
          (left.mapDerivation (sourceInversion derivation))) :=
      TheoryMorphism.transportDerivation_proof_irrel
        composedOutputExact outputExact _
    _ = TheoryMorphism.transportDerivation rightOutputExact
        (TheoryMorphism.transportDerivation
          (congrArg right.mapJudgment leftOutputExact)
          (right.mapDerivation
            (left.mapDerivation (sourceInversion derivation)))) :=
      (TheoryMorphism.transportDerivation_trans
        (congrArg right.mapJudgment leftOutputExact)
        rightOutputExact _).symm
    _ = TheoryMorphism.transportDerivation rightOutputExact
        (right.mapDerivation
          (TheoryMorphism.transportDerivation leftOutputExact
            (left.mapDerivation (sourceInversion derivation)))) :=
      congrArg (TheoryMorphism.transportDerivation rightOutputExact)
        (TheoryMorphism.mapDerivation_transport right leftOutputExact
          (left.mapDerivation (sourceInversion derivation))).symm
    _ = TheoryMorphism.transportDerivation rightOutputExact
        (right.mapDerivation
          (middleInversion
            (TheoryMorphism.transportDerivation leftInputExact
              (left.mapDerivation derivation)))) :=
      congrArg
        (fun derived =>
          TheoryMorphism.transportDerivation rightOutputExact
            (right.mapDerivation derived))
        (leftNatural derivation)
    _ = targetInversion
        (TheoryMorphism.transportDerivation rightInputExact
          (right.mapDerivation
            (TheoryMorphism.transportDerivation leftInputExact
              (left.mapDerivation derivation)))) :=
      rightNatural
        (TheoryMorphism.transportDerivation leftInputExact
          (left.mapDerivation derivation))
    _ = targetInversion
        (TheoryMorphism.transportDerivation rightInputExact
          (TheoryMorphism.transportDerivation
            (congrArg right.mapJudgment leftInputExact)
            (right.mapDerivation (left.mapDerivation derivation)))) :=
      congrArg
        (fun derived =>
          targetInversion
            (TheoryMorphism.transportDerivation rightInputExact derived))
        (TheoryMorphism.mapDerivation_transport right leftInputExact
          (left.mapDerivation derivation))
    _ = targetInversion
        (TheoryMorphism.transportDerivation inputExact
          (right.mapDerivation (left.mapDerivation derivation))) :=
      congrArg targetInversion
        (TheoryMorphism.transportDerivation_trans
          (congrArg right.mapJudgment leftInputExact)
          rightInputExact _)
    _ = targetInversion
        (TheoryMorphism.transportDerivation composedInputExact
          (right.mapDerivation (left.mapDerivation derivation))) :=
      congrArg targetInversion
        (TheoryMorphism.transportDerivation_proof_irrel
          inputExact composedInputExact _)
    _ = targetInversion
        (TheoryMorphism.transportDerivation composedInputExact
          ((TheoryMorphism.composeMorphism left right).mapDerivation
            derivation)) :=
      congrArg
        (fun derived =>
          targetInversion
            (TheoryMorphism.transportDerivation composedInputExact derived))
        (TheoryMorphism.mapDerivation_compose left right derivation).symm

theorem mapSubstitutionHEq
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {leftSource leftTarget rightSource rightTarget : source.ContextCode}
    (sourceExact : leftSource = rightSource)
    (targetExact : leftTarget = rightTarget)
    {left : source.SubstitutionCode leftSource leftTarget}
    {right : source.SubstitutionCode rightSource rightTarget}
    (same : HEq left right) :
    HEq (morphism.mapSubstitution left) (morphism.mapSubstitution right) := by
  cases sourceExact
  cases targetExact
  exact heq_of_eq (congrArg morphism.mapSubstitution (eq_of_heq same))

theorem mapRenamingHEq
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {leftSource leftTarget rightSource rightTarget : source.ContextCode}
    (sourceExact : leftSource = rightSource)
    (targetExact : leftTarget = rightTarget)
    {left :
      source.contextualOperations.RenamingCode leftSource leftTarget}
    {right :
      source.contextualOperations.RenamingCode rightSource rightTarget}
    (same : HEq left right) :
    HEq (morphism.mapRenaming left) (morphism.mapRenaming right) := by
  cases sourceExact
  cases targetExact
  exact heq_of_eq (congrArg morphism.mapRenaming (eq_of_heq same))

def identity (presentation : ContextualPresentation) :
    ContextualTheoryMorphism presentation presentation where
  mapContext := id
  mapType := id
  mapTerm := id
  mapRenaming := id
  mapSubstitution := id
  mapRawRuleCode := id
  toTheoryMorphism := TheoryMorphism.identityMorphism presentation.ruleSystem
  acceptedRuleCodeExact := fun _ => rfl
  contextualLaws := {
    emptyContextExact := rfl
    extendContextExact := fun _ _ => rfl
    renamingAsSubstitutionExact := fun _ => rfl
    emptySubstitutionExact := fun _ => .rfl
    identitySubstitutionExact := fun _ => rfl
    composeSubstitutionExact := fun _ _ => rfl
    extendSubstitutionExact := fun _ _ _ => .rfl
    renameTypeExact := fun _ _ => heq_of_eq rfl
    renameTermExact := fun _ _ => heq_of_eq rfl
    substituteTypeExact := fun _ _ => heq_of_eq rfl
    substituteTermExact := fun _ _ => heq_of_eq rfl
    substitutionViewNatural := fun _ view => view
    substitutionTypingNatural := fun substitution =>
      TheoryMorphism.mapIdentityList
        (presentation.substitutionTyping.expectedSubstitutionTypingPremises
          substitution)
    judgmentViewNatural := fun _ view => view
    wellFormedContextExact := fun _ => rfl
    wellFormedTypeExact := fun _ _ => rfl
    typingPreserved := fun _ _ _ => rfl
    typeEqualityPreserved := fun _ _ _ => rfl
    termEqualityPreserved := fun _ _ _ _ => rfl
    wellFormedContextOfTypeNatural := fun derivation =>
      identityInversionNatural rfl rfl
        presentation.formationInversion.wellFormedContextOfType derivation
    wellFormedContextOfTypingNatural := fun derivation =>
      identityInversionNatural rfl rfl
        presentation.formationInversion.wellFormedContextOfTyping derivation
    wellFormedTypeOfTypingNatural := fun derivation =>
      identityInversionNatural rfl rfl
        presentation.formationInversion.wellFormedTypeOfTyping derivation
    leftTypeFormationOfEqualityNatural := fun derivation =>
      identityInversionNatural rfl rfl
        presentation.formationInversion.leftTypeFormationOfEquality derivation
    rightTypeFormationOfEqualityNatural := fun derivation =>
      identityInversionNatural rfl rfl
        presentation.formationInversion.rightTypeFormationOfEquality derivation
    leftTypingOfTermEqualityNatural := fun derivation =>
      identityInversionNatural rfl rfl
        presentation.formationInversion.leftTypingOfTermEquality derivation
    rightTypingOfTermEqualityNatural := fun derivation =>
      identityInversionNatural rfl rfl
        presentation.formationInversion.rightTypingOfTermEquality derivation
    extensionTypeFormationOfContextNatural := fun derivation =>
      identityInversionNatural rfl rfl
        presentation.formationInversion.extensionTypeFormationOfContext
        derivation
  }

def compose
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryMorphism first middle)
    (right : ContextualTheoryMorphism middle last) :
    ContextualTheoryMorphism first last where
  mapContext := fun context => right.mapContext (left.mapContext context)
  mapType := fun type => right.mapType (left.mapType type)
  mapTerm := fun term => right.mapTerm (left.mapTerm term)
  mapRenaming := fun code => right.mapRenaming (left.mapRenaming code)
  mapSubstitution := fun substitution =>
    right.mapSubstitution (left.mapSubstitution substitution)
  mapRawRuleCode := fun code => right.mapRawRuleCode (left.mapRawRuleCode code)
  toTheoryMorphism :=
    TheoryMorphism.composeMorphism left.toTheoryMorphism right.toTheoryMorphism
  acceptedRuleCodeExact := fun rule => by
    rw [left.acceptedRuleCodeExact rule]
    exact right.acceptedRuleCodeExact (left.toTheoryMorphism.mapRule rule)
  contextualLaws := {
    emptyContextExact := by
      rw [left.contextualLaws.emptyContextExact]
      exact right.contextualLaws.emptyContextExact
    extendContextExact := fun context type => by
      rw [left.contextualLaws.extendContextExact context type]
      exact right.contextualLaws.extendContextExact
        (left.mapContext context) (left.mapType type)
    renamingAsSubstitutionExact := fun renamingCode => by
      rw [left.contextualLaws.renamingAsSubstitutionExact renamingCode]
      exact right.contextualLaws.renamingAsSubstitutionExact
        (left.mapRenaming renamingCode)
    emptySubstitutionExact := fun context => by
      have first := left.contextualLaws.emptySubstitutionExact context
      have mapped := mapSubstitutionHEq right rfl
        left.contextualLaws.emptyContextExact first
      exact mapped.trans
        (right.contextualLaws.emptySubstitutionExact
          (left.mapContext context))
    identitySubstitutionExact := fun context => by
      rw [left.contextualLaws.identitySubstitutionExact context]
      exact right.contextualLaws.identitySubstitutionExact
        (left.mapContext context)
    composeSubstitutionExact := fun first second => by
      rw [left.contextualLaws.composeSubstitutionExact first second]
      exact right.contextualLaws.composeSubstitutionExact
        (left.mapSubstitution first) (left.mapSubstitution second)
    extendSubstitutionExact := fun initial type term => by
      have first :=
        left.contextualLaws.extendSubstitutionExact initial type term
      have mapped := mapSubstitutionHEq right rfl
        (left.contextualLaws.extendContextExact _ type) first
      exact mapped.trans
        (right.contextualLaws.extendSubstitutionExact
          (left.mapSubstitution initial) (left.mapType type)
          (left.mapTerm term))
    renameTypeExact := fun code type =>
      (heq_of_eq (congrArg right.mapType
        (eq_of_heq (left.contextualLaws.renameTypeExact code type)))).trans
        (right.contextualLaws.renameTypeExact
          (left.mapRenaming code) (left.mapType type))
    renameTermExact := fun code term =>
      (heq_of_eq (congrArg right.mapTerm
        (eq_of_heq (left.contextualLaws.renameTermExact code term)))).trans
        (right.contextualLaws.renameTermExact
          (left.mapRenaming code) (left.mapTerm term))
    substituteTypeExact := fun substitution type =>
      (heq_of_eq (congrArg right.mapType
        (eq_of_heq
          (left.contextualLaws.substituteTypeExact substitution type)))).trans
        (right.contextualLaws.substituteTypeExact
          (left.mapSubstitution substitution) (left.mapType type))
    substituteTermExact := fun substitution term =>
      (heq_of_eq (congrArg right.mapTerm
        (eq_of_heq
          (left.contextualLaws.substituteTermExact substitution term)))).trans
        (right.contextualLaws.substituteTermExact
          (left.mapSubstitution substitution) (left.mapTerm term))
    substitutionViewNatural := fun substitution view =>
      right.contextualLaws.substitutionViewNatural
        (left.mapSubstitution substitution)
        (left.contextualLaws.substitutionViewNatural substitution view)
    substitutionTypingNatural := fun substitution => by
      change
        List.map
            (fun judgment =>
              right.toTheoryMorphism.mapJudgment
                (left.toTheoryMorphism.mapJudgment judgment))
            (first.substitutionTyping.expectedSubstitutionTypingPremises
              substitution) = _
      rw [TheoryMorphism.mapCompositionList]
      rw [left.contextualLaws.substitutionTypingNatural substitution]
      exact right.contextualLaws.substitutionTypingNatural
        (left.mapSubstitution substitution)
    judgmentViewNatural := fun judgment view =>
      right.contextualLaws.judgmentViewNatural
        (left.toTheoryMorphism.mapJudgment judgment)
        (left.contextualLaws.judgmentViewNatural judgment view)
    wellFormedContextExact := fun context => by
      change right.toTheoryMorphism.mapJudgment
          (left.toTheoryMorphism.mapJudgment
            (first.judgments.wellFormedContext context)) = _
      rw [left.contextualLaws.wellFormedContextExact context]
      exact right.contextualLaws.wellFormedContextExact
        (left.mapContext context)
    wellFormedTypeExact := fun context type => by
      change right.toTheoryMorphism.mapJudgment
          (left.toTheoryMorphism.mapJudgment
            (first.judgments.wellFormedType context type)) = _
      rw [left.contextualLaws.wellFormedTypeExact context type]
      exact right.contextualLaws.wellFormedTypeExact
        (left.mapContext context) (left.mapType type)
    typingPreserved := fun context term type => by
      change right.toTheoryMorphism.mapJudgment
          (left.toTheoryMorphism.mapJudgment
            (first.judgments.hasType context term type)) = _
      rw [left.contextualLaws.typingPreserved context term type]
      exact right.contextualLaws.typingPreserved
        (left.mapContext context) (left.mapTerm term) (left.mapType type)
    typeEqualityPreserved := fun context one two => by
      change right.toTheoryMorphism.mapJudgment
          (left.toTheoryMorphism.mapJudgment
            (first.judgments.equalType context one two)) = _
      rw [left.contextualLaws.typeEqualityPreserved context one two]
      exact right.contextualLaws.typeEqualityPreserved
        (left.mapContext context) (left.mapType one) (left.mapType two)
    termEqualityPreserved := fun context one two type => by
      change right.toTheoryMorphism.mapJudgment
          (left.toTheoryMorphism.mapJudgment
            (first.judgments.equalTerm context one two type)) = _
      rw [left.contextualLaws.termEqualityPreserved context one two type]
      exact right.contextualLaws.termEqualityPreserved
        (left.mapContext context) (left.mapTerm one) (left.mapTerm two)
        (left.mapType type)
    wellFormedContextOfTypeNatural := fun {context} {type} derivation =>
      composeInversionNatural left.toTheoryMorphism right.toTheoryMorphism
        (left.contextualLaws.wellFormedTypeExact context type)
        (left.contextualLaws.wellFormedContextExact context)
        (right.contextualLaws.wellFormedTypeExact
          (left.mapContext context) (left.mapType type))
        (right.contextualLaws.wellFormedContextExact
          (left.mapContext context))
        (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.wellFormedTypeExact context type)
          (right.contextualLaws.wellFormedTypeExact
            (left.mapContext context) (left.mapType type)))
        (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.wellFormedContextExact context)
          (right.contextualLaws.wellFormedContextExact
            (left.mapContext context)))
        first.formationInversion.wellFormedContextOfType
        middle.formationInversion.wellFormedContextOfType
        last.formationInversion.wellFormedContextOfType
        left.contextualLaws.wellFormedContextOfTypeNatural
        right.contextualLaws.wellFormedContextOfTypeNatural
        derivation
    wellFormedContextOfTypingNatural := fun {context} {term} {type} derivation =>
      composeInversionNatural left.toTheoryMorphism right.toTheoryMorphism
        (left.contextualLaws.typingPreserved context term type)
        (left.contextualLaws.wellFormedContextExact context)
        (right.contextualLaws.typingPreserved
          (left.mapContext context) (left.mapTerm term) (left.mapType type))
        (right.contextualLaws.wellFormedContextExact
          (left.mapContext context))
        (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.typingPreserved context term type)
          (right.contextualLaws.typingPreserved
            (left.mapContext context) (left.mapTerm term) (left.mapType type)))
        (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.wellFormedContextExact context)
          (right.contextualLaws.wellFormedContextExact
            (left.mapContext context)))
        first.formationInversion.wellFormedContextOfTyping
        middle.formationInversion.wellFormedContextOfTyping
        last.formationInversion.wellFormedContextOfTyping
        left.contextualLaws.wellFormedContextOfTypingNatural
        right.contextualLaws.wellFormedContextOfTypingNatural
        derivation
    wellFormedTypeOfTypingNatural := fun {context} {term} {type} derivation =>
      composeInversionNatural left.toTheoryMorphism right.toTheoryMorphism
        (left.contextualLaws.typingPreserved context term type)
        (left.contextualLaws.wellFormedTypeExact context type)
        (right.contextualLaws.typingPreserved
          (left.mapContext context) (left.mapTerm term) (left.mapType type))
        (right.contextualLaws.wellFormedTypeExact
          (left.mapContext context) (left.mapType type))
        (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.typingPreserved context term type)
          (right.contextualLaws.typingPreserved
            (left.mapContext context) (left.mapTerm term) (left.mapType type)))
        (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.wellFormedTypeExact context type)
          (right.contextualLaws.wellFormedTypeExact
            (left.mapContext context) (left.mapType type)))
        first.formationInversion.wellFormedTypeOfTyping
        middle.formationInversion.wellFormedTypeOfTyping
        last.formationInversion.wellFormedTypeOfTyping
        left.contextualLaws.wellFormedTypeOfTypingNatural
        right.contextualLaws.wellFormedTypeOfTypingNatural
        derivation
    leftTypeFormationOfEqualityNatural :=
      fun {context} {one} {two} derivation =>
        composeInversionNatural left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.typeEqualityPreserved context one two)
          (left.contextualLaws.wellFormedTypeExact context one)
          (right.contextualLaws.typeEqualityPreserved
            (left.mapContext context) (left.mapType one) (left.mapType two))
          (right.contextualLaws.wellFormedTypeExact
            (left.mapContext context) (left.mapType one))
          (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
            (left.contextualLaws.typeEqualityPreserved context one two)
            (right.contextualLaws.typeEqualityPreserved
              (left.mapContext context) (left.mapType one) (left.mapType two)))
          (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
            (left.contextualLaws.wellFormedTypeExact context one)
            (right.contextualLaws.wellFormedTypeExact
              (left.mapContext context) (left.mapType one)))
          first.formationInversion.leftTypeFormationOfEquality
          middle.formationInversion.leftTypeFormationOfEquality
          last.formationInversion.leftTypeFormationOfEquality
          left.contextualLaws.leftTypeFormationOfEqualityNatural
          right.contextualLaws.leftTypeFormationOfEqualityNatural
          derivation
    rightTypeFormationOfEqualityNatural :=
      fun {context} {one} {two} derivation =>
        composeInversionNatural left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.typeEqualityPreserved context one two)
          (left.contextualLaws.wellFormedTypeExact context two)
          (right.contextualLaws.typeEqualityPreserved
            (left.mapContext context) (left.mapType one) (left.mapType two))
          (right.contextualLaws.wellFormedTypeExact
            (left.mapContext context) (left.mapType two))
          (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
            (left.contextualLaws.typeEqualityPreserved context one two)
            (right.contextualLaws.typeEqualityPreserved
              (left.mapContext context) (left.mapType one) (left.mapType two)))
          (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
            (left.contextualLaws.wellFormedTypeExact context two)
            (right.contextualLaws.wellFormedTypeExact
              (left.mapContext context) (left.mapType two)))
          first.formationInversion.rightTypeFormationOfEquality
          middle.formationInversion.rightTypeFormationOfEquality
          last.formationInversion.rightTypeFormationOfEquality
          left.contextualLaws.rightTypeFormationOfEqualityNatural
          right.contextualLaws.rightTypeFormationOfEqualityNatural
          derivation
    leftTypingOfTermEqualityNatural :=
      fun {context} {one} {two} {type} derivation =>
        composeInversionNatural left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.termEqualityPreserved context one two type)
          (left.contextualLaws.typingPreserved context one type)
          (right.contextualLaws.termEqualityPreserved
            (left.mapContext context) (left.mapTerm one) (left.mapTerm two)
            (left.mapType type))
          (right.contextualLaws.typingPreserved
            (left.mapContext context) (left.mapTerm one) (left.mapType type))
          (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
            (left.contextualLaws.termEqualityPreserved context one two type)
            (right.contextualLaws.termEqualityPreserved
              (left.mapContext context) (left.mapTerm one) (left.mapTerm two)
              (left.mapType type)))
          (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
            (left.contextualLaws.typingPreserved context one type)
            (right.contextualLaws.typingPreserved
              (left.mapContext context) (left.mapTerm one) (left.mapType type)))
          first.formationInversion.leftTypingOfTermEquality
          middle.formationInversion.leftTypingOfTermEquality
          last.formationInversion.leftTypingOfTermEquality
          left.contextualLaws.leftTypingOfTermEqualityNatural
          right.contextualLaws.leftTypingOfTermEqualityNatural
          derivation
    rightTypingOfTermEqualityNatural :=
      fun {context} {one} {two} {type} derivation =>
        composeInversionNatural left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.termEqualityPreserved context one two type)
          (left.contextualLaws.typingPreserved context two type)
          (right.contextualLaws.termEqualityPreserved
            (left.mapContext context) (left.mapTerm one) (left.mapTerm two)
            (left.mapType type))
          (right.contextualLaws.typingPreserved
            (left.mapContext context) (left.mapTerm two) (left.mapType type))
          (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
            (left.contextualLaws.termEqualityPreserved context one two type)
            (right.contextualLaws.termEqualityPreserved
              (left.mapContext context) (left.mapTerm one) (left.mapTerm two)
              (left.mapType type)))
          (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
            (left.contextualLaws.typingPreserved context two type)
            (right.contextualLaws.typingPreserved
              (left.mapContext context) (left.mapTerm two) (left.mapType type)))
          first.formationInversion.rightTypingOfTermEquality
          middle.formationInversion.rightTypingOfTermEquality
          last.formationInversion.rightTypingOfTermEquality
          left.contextualLaws.rightTypingOfTermEqualityNatural
          right.contextualLaws.rightTypingOfTermEqualityNatural
          derivation
    extensionTypeFormationOfContextNatural := fun {context} {type} derivation =>
      composeInversionNatural left.toTheoryMorphism right.toTheoryMorphism
        ((left.contextualLaws.wellFormedContextExact
          (first.contextualOperations.extendContext context type)).trans
          (congrArg middle.judgments.wellFormedContext
            (left.contextualLaws.extendContextExact context type)))
        (left.contextualLaws.wellFormedTypeExact context type)
        ((right.contextualLaws.wellFormedContextExact
          (middle.contextualOperations.extendContext
            (left.mapContext context) (left.mapType type))).trans
          (congrArg last.judgments.wellFormedContext
            (right.contextualLaws.extendContextExact
              (left.mapContext context) (left.mapType type))))
        (right.contextualLaws.wellFormedTypeExact
          (left.mapContext context) (left.mapType type))
        (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
          ((left.contextualLaws.wellFormedContextExact
            (first.contextualOperations.extendContext context type)).trans
            (congrArg middle.judgments.wellFormedContext
              (left.contextualLaws.extendContextExact context type)))
          ((right.contextualLaws.wellFormedContextExact
            (middle.contextualOperations.extendContext
              (left.mapContext context) (left.mapType type))).trans
            (congrArg last.judgments.wellFormedContext
              (right.contextualLaws.extendContextExact
                (left.mapContext context) (left.mapType type)))))
        (composeJudgmentExact left.toTheoryMorphism right.toTheoryMorphism
          (left.contextualLaws.wellFormedTypeExact context type)
          (right.contextualLaws.wellFormedTypeExact
            (left.mapContext context) (left.mapType type)))
        first.formationInversion.extensionTypeFormationOfContext
        middle.formationInversion.extensionTypeFormationOfContext
        last.formationInversion.extensionTypeFormationOfContext
        left.contextualLaws.extensionTypeFormationOfContextNatural
        right.contextualLaws.extensionTypeFormationOfContextNatural
        derivation
  }

theorem acceptedRuleCodeChecked
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (rule : source.Rule) :
    target.ruleSystem.checkRule
        (morphism.mapRawRuleCode
          (source.ruleSystem.encodeRule rule)) =
      some (morphism.toTheoryMorphism.mapRule rule) :=
  (congrArg target.ruleSystem.checkRule
    (morphism.acceptedRuleCodeExact rule)).trans
      (target.ruleSystem.checkRule_encode
        (morphism.toTheoryMorphism.mapRule rule))

theorem identity_mapContext
    (presentation : ContextualPresentation)
    (context : presentation.ContextCode) :
    (identity presentation).mapContext context = context := rfl

theorem identity_mapType
    (presentation : ContextualPresentation)
    {context : presentation.ContextCode}
    (type : presentation.TypeCode context) :
    (identity presentation).mapType type = type := rfl

theorem identity_mapTerm
    (presentation : ContextualPresentation)
    {context : presentation.ContextCode}
    (term : presentation.TermCode context) :
    (identity presentation).mapTerm term = term := rfl

theorem identity_mapRenaming
    (presentation : ContextualPresentation)
    {sourceContext targetContext : presentation.ContextCode}
    (renamingCode :
      presentation.contextualOperations.RenamingCode
        sourceContext targetContext) :
    (identity presentation).mapRenaming renamingCode = renamingCode := rfl

theorem identity_mapSubstitution
    (presentation : ContextualPresentation)
    {sourceContext targetContext : presentation.ContextCode}
    (substitution :
      presentation.SubstitutionCode sourceContext targetContext) :
    (identity presentation).mapSubstitution substitution = substitution := rfl

theorem identity_mapJudgment
    (presentation : ContextualPresentation)
    (judgment : presentation.Judgment) :
    (identity presentation).toTheoryMorphism.mapJudgment judgment = judgment :=
  rfl

theorem compose_mapContext
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryMorphism first middle)
    (right : ContextualTheoryMorphism middle last)
    (context : first.ContextCode) :
    (compose left right).mapContext context =
      right.mapContext (left.mapContext context) := rfl

theorem compose_mapType
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryMorphism first middle)
    (right : ContextualTheoryMorphism middle last)
    {context : first.ContextCode}
    (type : first.TypeCode context) :
    (compose left right).mapType type = right.mapType (left.mapType type) := rfl

theorem compose_mapTerm
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryMorphism first middle)
    (right : ContextualTheoryMorphism middle last)
    {context : first.ContextCode}
    (term : first.TermCode context) :
    (compose left right).mapTerm term = right.mapTerm (left.mapTerm term) := rfl

theorem compose_mapRenaming
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryMorphism first middle)
    (right : ContextualTheoryMorphism middle last)
    {sourceContext targetContext : first.ContextCode}
    (renamingCode :
      first.contextualOperations.RenamingCode sourceContext targetContext) :
    (compose left right).mapRenaming renamingCode =
      right.mapRenaming (left.mapRenaming renamingCode) := rfl

theorem compose_mapSubstitution
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryMorphism first middle)
    (right : ContextualTheoryMorphism middle last)
    {sourceContext targetContext : first.ContextCode}
    (substitution : first.SubstitutionCode sourceContext targetContext) :
    (compose left right).mapSubstitution substitution =
      right.mapSubstitution (left.mapSubstitution substitution) := rfl

theorem compose_mapJudgment
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryMorphism first middle)
    (right : ContextualTheoryMorphism middle last)
    (judgment : first.Judgment) :
    (compose left right).toTheoryMorphism.mapJudgment judgment =
      right.toTheoryMorphism.mapJudgment
        (left.toTheoryMorphism.mapJudgment judgment) := rfl

end ContextualTheoryMorphism

namespace ReflectingContextualTheoryMorphism

def identity (presentation : ContextualPresentation) :
    ReflectingContextualTheoryMorphism presentation presentation where
  toContextualTheoryMorphism := ContextualTheoryMorphism.identity presentation
  mapJudgmentInjective := fun {_ _} same => same
  checkRuleReflecting := fun code => by
    change presentation.ruleSystem.checkRule code =
      Option.map (TheoryMorphism.identityMorphism presentation.ruleSystem).mapRule
        (presentation.ruleSystem.checkRule code)
    cases presentation.ruleSystem.checkRule code <;> rfl
  mapRawDerivationCode := id
  mapRawDerivationCodeApply := fun rule children =>
    congrArg (CheckedRuleSystem.RawDerivationCode.apply rule)
      (TheoryMorphism.mapIdentityList children).symm
  checkDerivationReflecting := fun code => by
    change presentation.ruleSystem.checkDerivation code =
      Option.map
        (TheoryMorphism.identityMorphism
          presentation.ruleSystem).mapCheckedDerivation
        (presentation.ruleSystem.checkDerivation code)
    cases presentation.ruleSystem.checkDerivation code with
    | none => rfl
    | some checked =>
        exact congrArg Option.some
          (TheoryMorphism.mapCheckedDerivation_identity checked).symm

def compose
    {first middle last : ContextualPresentation}
    (left : ReflectingContextualTheoryMorphism first middle)
    (right : ReflectingContextualTheoryMorphism middle last) :
    ReflectingContextualTheoryMorphism first last where
  toContextualTheoryMorphism :=
    ContextualTheoryMorphism.compose
      left.toContextualTheoryMorphism right.toContextualTheoryMorphism
  mapJudgmentInjective := fun {_ _} same =>
    left.mapJudgmentInjective (right.mapJudgmentInjective same)
  checkRuleReflecting := fun code => by
    change
      last.ruleSystem.checkRule
          (right.mapRawRuleCode (left.mapRawRuleCode code)) =
        Option.map
          (TheoryMorphism.composeMorphism
            left.toTheoryMorphism right.toTheoryMorphism).mapRule
          (first.ruleSystem.checkRule code)
    rw [right.checkRuleReflecting (left.mapRawRuleCode code)]
    rw [left.checkRuleReflecting code]
    cases first.ruleSystem.checkRule code <;> rfl
  mapRawDerivationCode := fun code =>
    right.mapRawDerivationCode (left.mapRawDerivationCode code)
  mapRawDerivationCodeApply := fun rule children => by
    rw [left.mapRawDerivationCodeApply rule children]
    rw [right.mapRawDerivationCodeApply
      (left.mapRawRuleCode rule) (children.map left.mapRawDerivationCode)]
    exact congrArg
      (CheckedRuleSystem.RawDerivationCode.apply
        (right.mapRawRuleCode (left.mapRawRuleCode rule)))
      (TheoryMorphism.mapCompositionList
        left.mapRawDerivationCode right.mapRawDerivationCode children).symm
  checkDerivationReflecting := fun code => by
    rw [right.checkDerivationReflecting (left.mapRawDerivationCode code)]
    rw [left.checkDerivationReflecting code]
    cases first.ruleSystem.checkDerivation code with
    | none => rfl
    | some checked =>
        exact congrArg Option.some
          (TheoryMorphism.mapCheckedDerivation_compose
            left.toTheoryMorphism right.toTheoryMorphism checked).symm

theorem identity_mapRawRuleCode
    (presentation : ContextualPresentation)
    (code : presentation.ruleSystem.RawRuleCode) :
    (identity presentation).mapRawRuleCode code = code := rfl

theorem compose_mapRawRuleCode
    {first middle last : ContextualPresentation}
    (left : ReflectingContextualTheoryMorphism first middle)
    (right : ReflectingContextualTheoryMorphism middle last)
    (code : first.ruleSystem.RawRuleCode) :
    (compose left right).mapRawRuleCode code =
      right.mapRawRuleCode (left.mapRawRuleCode code) := rfl

theorem identity_mapRawDerivationCode
    (presentation : ContextualPresentation)
    (code : presentation.ruleSystem.RawDerivationCode) :
    (identity presentation).mapRawDerivationCode code = code := rfl

theorem compose_mapRawDerivationCode
    {first middle last : ContextualPresentation}
    (left : ReflectingContextualTheoryMorphism first middle)
    (right : ReflectingContextualTheoryMorphism middle last)
    (code : first.ruleSystem.RawDerivationCode) :
    (compose left right).mapRawDerivationCode code =
      right.mapRawDerivationCode (left.mapRawDerivationCode code) := rfl

end ReflectingContextualTheoryMorphism

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualMorphismLaws
#print axioms ContextualTheoryMorphism
#print axioms ReflectingContextualTheoryMorphism
#print axioms ContextualTheoryMorphism.composeJudgmentExact
#print axioms ContextualTheoryMorphism.identityInversionNatural
#print axioms ContextualTheoryMorphism.composeInversionNatural
#print axioms ContextualTheoryMorphism.mapSubstitutionHEq
#print axioms ContextualTheoryMorphism.mapRenamingHEq
#print axioms ContextualTheoryMorphism.identity
#print axioms ContextualTheoryMorphism.compose
#print axioms ContextualTheoryMorphism.acceptedRuleCodeExact
#print axioms ContextualTheoryMorphism.acceptedRuleCodeChecked
#print axioms ContextualTheoryMorphism.identity_mapContext
#print axioms ContextualTheoryMorphism.identity_mapType
#print axioms ContextualTheoryMorphism.identity_mapTerm
#print axioms ContextualTheoryMorphism.identity_mapRenaming
#print axioms ContextualTheoryMorphism.identity_mapSubstitution
#print axioms ContextualTheoryMorphism.identity_mapJudgment
#print axioms ContextualTheoryMorphism.compose_mapContext
#print axioms ContextualTheoryMorphism.compose_mapType
#print axioms ContextualTheoryMorphism.compose_mapTerm
#print axioms ContextualTheoryMorphism.compose_mapRenaming
#print axioms ContextualTheoryMorphism.compose_mapSubstitution
#print axioms ContextualTheoryMorphism.compose_mapJudgment
#print axioms ReflectingContextualTheoryMorphism.identity
#print axioms ReflectingContextualTheoryMorphism.compose
#print axioms ReflectingContextualTheoryMorphism.identity_mapRawRuleCode
#print axioms ReflectingContextualTheoryMorphism.compose_mapRawRuleCode
#print axioms ReflectingContextualTheoryMorphism.identity_mapRawDerivationCode
#print axioms ReflectingContextualTheoryMorphism.compose_mapRawDerivationCode
/- AXIOM_AUDIT_END -/
