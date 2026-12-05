import ConstitutiveCircularity.Theory.Contextual.ContextualTheoryMorphism
import ConstitutiveCircularity.Theory.Contextual.FormedObjects
import ConstitutiveCircularity.Theory.Class.FinitaryContextualTheory
import ConstitutiveCircularity.Theory.Model.ModelTransport

/-!
# Contravariant reduct of contextual models

The reduct starts by transporting every formed or typed source object through
the received contextual morphism.  These functions consume the morphism's
derivation map and its exact contextual laws; no target formation proof is
reconstructed independently.
-/

universe v

namespace ContextualTheoryMorphism

def mapFormedContext
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (formed : FormedContext source) :
    FormedContext target :=
  ⟨morphism.mapContext formed.code,
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.wellFormedContextExact formed.code)
      (morphism.toTheoryMorphism.mapDerivation formed.formation)⟩

def mapWellFormedContextDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    (derivation :
      source.Derivation (source.judgments.wellFormedContext context)) :
    target.Derivation
      (target.judgments.wellFormedContext (morphism.mapContext context)) :=
  TheoryMorphism.transportDerivation
    (morphism.contextualLaws.wellFormedContextExact context)
    (morphism.toTheoryMorphism.mapDerivation derivation)

def mapWellFormedTypeDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {type : source.TypeCode context}
    (derivation :
      source.Derivation (source.judgments.wellFormedType context type)) :
    target.Derivation
      (target.judgments.wellFormedType
        (morphism.mapContext context) (morphism.mapType type)) :=
  TheoryMorphism.transportDerivation
    (morphism.contextualLaws.wellFormedTypeExact context type)
    (morphism.toTheoryMorphism.mapDerivation derivation)

def mapTypingDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {term : source.TermCode context}
    {type : source.TypeCode context}
    (derivation :
      source.Derivation (source.judgments.hasType context term type)) :
    target.Derivation
      (target.judgments.hasType (morphism.mapContext context)
        (morphism.mapTerm term) (morphism.mapType type)) :=
  TheoryMorphism.transportDerivation
    (morphism.contextualLaws.typingPreserved context term type)
    (morphism.toTheoryMorphism.mapDerivation derivation)

def mapTypeEqualityDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TypeCode context}
    (derivation :
      source.Derivation (source.judgments.equalType context left right)) :
    target.Derivation
      (target.judgments.equalType (morphism.mapContext context)
        (morphism.mapType left) (morphism.mapType right)) :=
  TheoryMorphism.transportDerivation
    (morphism.contextualLaws.typeEqualityPreserved context left right)
    (morphism.toTheoryMorphism.mapDerivation derivation)

def mapTermEqualityDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TermCode context}
    {type : source.TypeCode context}
    (derivation :
      source.Derivation
        (source.judgments.equalTerm context left right type)) :
    target.Derivation
      (target.judgments.equalTerm (morphism.mapContext context)
        (morphism.mapTerm left) (morphism.mapTerm right)
        (morphism.mapType type)) :=
  TheoryMorphism.transportDerivation
    (morphism.contextualLaws.termEqualityPreserved context left right type)
    (morphism.toTheoryMorphism.mapDerivation derivation)

def mapFormedType
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (formed : FormedType source) :
    FormedType target :=
  ⟨morphism.mapFormedContext formed.context,
    morphism.mapType formed.code,
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.wellFormedTypeExact
        formed.context.code formed.code)
      (morphism.toTheoryMorphism.mapDerivation formed.formation)⟩

def mapTypedTerm
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (typed : TypedTerm source) :
    TypedTerm target :=
  ⟨morphism.mapFormedContext typed.context,
    morphism.mapType typed.typeCode,
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.wellFormedTypeExact
        typed.context.code typed.typeCode)
      (morphism.toTheoryMorphism.mapDerivation typed.typeFormation),
    morphism.mapTerm typed.termCode,
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.typingPreserved
        typed.context.code typed.termCode typed.typeCode)
      (morphism.toTheoryMorphism.mapDerivation typed.typing)⟩

theorem mapFormedTypeOfDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {type : source.TypeCode context}
    (derivation :
      source.Derivation (source.judgments.wellFormedType context type)) :
    formedType (morphism.mapWellFormedTypeDerivation derivation) =
      morphism.mapFormedType (formedType derivation) := by
  unfold formedType mapFormedType mapFormedContext
    mapWellFormedTypeDerivation
  rw [← morphism.contextualLaws.wellFormedContextOfTypeNatural derivation]

theorem mapEqualTypesLeftOfDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TypeCode context}
    (derivation :
      source.Derivation (source.judgments.equalType context left right)) :
    (equalTypes (morphism.mapTypeEqualityDerivation derivation)).left =
      morphism.mapFormedType (equalTypes derivation).left := by
  unfold EqualTypesData.left equalTypes mapFormedType mapFormedContext
    mapTypeEqualityDerivation
  rw [← morphism.contextualLaws.leftTypeFormationOfEqualityNatural derivation]
  dsimp
  rw [← morphism.contextualLaws.wellFormedContextOfTypeNatural
    (source.formationInversion.leftTypeFormationOfEquality derivation)]

theorem mapEqualTypesContextOfDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TypeCode context}
    (derivation :
      source.Derivation (source.judgments.equalType context left right)) :
    (equalTypes (morphism.mapTypeEqualityDerivation derivation)).context =
      morphism.mapFormedContext (equalTypes derivation).context := by
  unfold equalTypes mapFormedContext mapTypeEqualityDerivation
  rw [← morphism.contextualLaws.leftTypeFormationOfEqualityNatural derivation]
  dsimp
  rw [← morphism.contextualLaws.wellFormedContextOfTypeNatural
    (source.formationInversion.leftTypeFormationOfEquality derivation)]

theorem mapEqualTypesRightOfDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TypeCode context}
    (derivation :
      source.Derivation (source.judgments.equalType context left right)) :
    (equalTypes (morphism.mapTypeEqualityDerivation derivation)).right =
      morphism.mapFormedType (equalTypes derivation).right := by
  unfold EqualTypesData.right equalTypes mapFormedType mapFormedContext
    mapTypeEqualityDerivation
  rw [← morphism.contextualLaws.rightTypeFormationOfEqualityNatural derivation]
  rw [← morphism.contextualLaws.leftTypeFormationOfEqualityNatural derivation]
  dsimp
  rw [← morphism.contextualLaws.wellFormedContextOfTypeNatural
    (source.formationInversion.leftTypeFormationOfEquality derivation)]

theorem mapEqualTermsTypeOfDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TermCode context}
    {type : source.TypeCode context}
    (derivation :
      source.Derivation
        (source.judgments.equalTerm context left right type)) :
    (equalTerms (morphism.mapTermEqualityDerivation derivation)).type =
      morphism.mapFormedType (equalTerms derivation).type := by
  unfold EqualTermsData.type equalTerms mapFormedType mapFormedContext
    mapTermEqualityDerivation
  rw [← morphism.contextualLaws.leftTypingOfTermEqualityNatural derivation]
  dsimp
  rw [← morphism.contextualLaws.wellFormedTypeOfTypingNatural
    (source.formationInversion.leftTypingOfTermEquality derivation)]
  rw [← morphism.contextualLaws.wellFormedContextOfTypingNatural
    (source.formationInversion.leftTypingOfTermEquality derivation)]

theorem mapEqualTermsContextOfDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TermCode context}
    {type : source.TypeCode context}
    (derivation :
      source.Derivation
        (source.judgments.equalTerm context left right type)) :
    (equalTerms (morphism.mapTermEqualityDerivation derivation)).context =
      morphism.mapFormedContext (equalTerms derivation).context := by
  unfold equalTerms mapFormedContext mapTermEqualityDerivation
  rw [← morphism.contextualLaws.leftTypingOfTermEqualityNatural derivation]
  dsimp
  rw [← morphism.contextualLaws.wellFormedContextOfTypingNatural
    (source.formationInversion.leftTypingOfTermEquality derivation)]

theorem mapEqualTermsLeftOfDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TermCode context}
    {type : source.TypeCode context}
    (derivation :
      source.Derivation
        (source.judgments.equalTerm context left right type)) :
    (equalTerms (morphism.mapTermEqualityDerivation derivation)).left =
      morphism.mapTypedTerm (equalTerms derivation).left := by
  unfold EqualTermsData.left equalTerms mapTypedTerm mapFormedContext
    mapTermEqualityDerivation
  rw [← morphism.contextualLaws.leftTypingOfTermEqualityNatural derivation]
  dsimp
  rw [← morphism.contextualLaws.wellFormedTypeOfTypingNatural
    (source.formationInversion.leftTypingOfTermEquality derivation)]
  rw [← morphism.contextualLaws.wellFormedContextOfTypingNatural
    (source.formationInversion.leftTypingOfTermEquality derivation)]

theorem mapEqualTermsRightOfDerivation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {context : source.ContextCode}
    {left right : source.TermCode context}
    {type : source.TypeCode context}
    (derivation :
      source.Derivation
        (source.judgments.equalTerm context left right type)) :
    (equalTerms (morphism.mapTermEqualityDerivation derivation)).right =
      morphism.mapTypedTerm (equalTerms derivation).right := by
  unfold EqualTermsData.right equalTerms mapTypedTerm mapFormedContext
    mapTermEqualityDerivation
  rw [← morphism.contextualLaws.rightTypingOfTermEqualityNatural derivation]
  rw [← morphism.contextualLaws.leftTypingOfTermEqualityNatural derivation]
  dsimp
  rw [← morphism.contextualLaws.wellFormedTypeOfTypingNatural
    (source.formationInversion.leftTypingOfTermEquality derivation)]
  rw [← morphism.contextualLaws.wellFormedContextOfTypingNatural
    (source.formationInversion.leftTypingOfTermEquality derivation)]

theorem mapTypeHEq
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {leftContext rightContext : source.ContextCode}
    (contextExact : leftContext = rightContext)
    {left : source.TypeCode leftContext}
    {right : source.TypeCode rightContext}
    (same : HEq left right) :
    HEq (morphism.mapType left) (morphism.mapType right) := by
  cases contextExact
  exact heq_of_eq (congrArg morphism.mapType (eq_of_heq same))

theorem mapTermHEq
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {leftContext rightContext : source.ContextCode}
    (contextExact : leftContext = rightContext)
    {left : source.TermCode leftContext}
    {right : source.TermCode rightContext}
    (same : HEq left right) :
    HEq (morphism.mapTerm left) (morphism.mapTerm right) := by
  cases contextExact
  exact heq_of_eq (congrArg morphism.mapTerm (eq_of_heq same))

def mapSameFormedContext
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {left right : FormedContext source}
    (same : SameFormedContext left right) :
    SameFormedContext
      (morphism.mapFormedContext left)
      (morphism.mapFormedContext right) :=
  ⟨congrArg morphism.mapContext same.contextCodeExact⟩

def mapSameFormedType
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {left right : FormedType source}
    (same : SameFormedType left right) :
    SameFormedType
      (morphism.mapFormedType left)
      (morphism.mapFormedType right) :=
  ⟨morphism.mapSameFormedContext same.contextExact,
    morphism.mapTypeHEq same.contextExact.contextCodeExact
      same.typeCodeExact⟩

def mapSameTypedTerm
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {left right : TypedTerm source}
    (same : SameTypedTerm left right) :
    SameTypedTerm
      (morphism.mapTypedTerm left)
      (morphism.mapTypedTerm right) :=
  ⟨morphism.mapSameFormedContext same.contextExact,
    morphism.mapTypeHEq same.contextExact.contextCodeExact
      same.typeCodeExact,
    morphism.mapTermHEq same.contextExact.contextCodeExact
      same.termCodeExact⟩

def mappedSubstitutionTarget
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (typed : TypedSubstitution source) :
    FormedContext target :=
  let mapped := morphism.mapFormedContext typed.targetContext
  let codeExact :
      mapped.code = morphism.mapContext typed.targetCode :=
    congrArg morphism.mapContext typed.spine.targetContextCodeExact
  ⟨morphism.mapContext typed.targetCode,
    TheoryMorphism.transportDerivation
      (congrArg target.judgments.wellFormedContext codeExact)
      mapped.formation⟩

def mapTypedSubstitutionReceipt
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (typed : TypedSubstitution source) :
    TypedSubstitutionReceipt
      (morphism.mapFormedContext typed.sourceContext)
      (morphism.mappedSubstitutionTarget typed)
      (morphism.mapSubstitution typed.code)
      (TheoryMorphism.transportDerivationList
        (morphism.contextualLaws.substitutionTypingNatural typed.code)
        (morphism.toTheoryMorphism.mapDerivationList
          typed.componentTyping)) :=
  typedSubstitution
    (morphism.mapFormedContext typed.sourceContext)
    (morphism.mappedSubstitutionTarget typed)
    (morphism.mapSubstitution typed.code)
    (TheoryMorphism.transportDerivationList
      (morphism.contextualLaws.substitutionTypingNatural typed.code)
      (morphism.toTheoryMorphism.mapDerivationList
        typed.componentTyping))

def mapTypedSubstitution
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (typed : TypedSubstitution source) :
    TypedSubstitution target :=
  let mappedSource := morphism.mapFormedContext typed.sourceContext
  let mappedTarget := morphism.mappedSubstitutionTarget typed
  let mappedComponents :=
    TheoryMorphism.transportDerivationList
      (morphism.contextualLaws.substitutionTypingNatural typed.code)
      (morphism.toTheoryMorphism.mapDerivationList typed.componentTyping)
  let spine :=
    typedSubstitutionSpine mappedSource.formation mappedTarget.formation
      (morphism.mapSubstitution typed.code) mappedComponents
  ⟨mappedSource, morphism.mapContext typed.targetCode,
    morphism.mapSubstitution typed.code, spine.spine⟩

def mapTypedSubstitutionTargetExact
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (typed : TypedSubstitution source) :
    SameFormedContext
      (morphism.mapTypedSubstitution typed).targetContext
      (morphism.mappedSubstitutionTarget typed) :=
  ⟨(morphism.mapTypedSubstitution typed).spine.targetContextCodeExact.trans rfl⟩

def mapTypedSubstitutionTargetContextExact
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (typed : TypedSubstitution source) :
    SameFormedContext
      (morphism.mapTypedSubstitution typed).targetContext
      (morphism.mapFormedContext typed.targetContext) :=
  ⟨(morphism.mapTypedSubstitution typed).spine.targetContextCodeExact.trans
    (congrArg morphism.mapContext
      typed.spine.targetContextCodeExact.symm)⟩

def mapSameTypedSubstitution
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {left right : TypedSubstitution source}
    (same : SameTypedSubstitution left right) :
    SameTypedSubstitution
      (morphism.mapTypedSubstitution left)
      (morphism.mapTypedSubstitution right) := by
  let sourceExact := morphism.mapSameFormedContext same.sourceExact
  let targetCodeExact : left.targetCode = right.targetCode :=
    left.spine.targetContextCodeExact.symm.trans
      (same.targetExact.contextCodeExact.trans
        right.spine.targetContextCodeExact)
  let mappedTargetCodeExact := congrArg morphism.mapContext targetCodeExact
  let leftTarget := morphism.mapTypedSubstitutionTargetExact left
  let rightTarget := morphism.mapTypedSubstitutionTargetExact right
  let targetExact :
      SameFormedContext
        (morphism.mapTypedSubstitution left).targetContext
        (morphism.mapTypedSubstitution right).targetContext :=
    ⟨leftTarget.contextCodeExact.trans
      (mappedTargetCodeExact.trans rightTarget.contextCodeExact.symm)⟩
  let codeExact :=
    morphism.mapSubstitutionHEq
      same.sourceExact.contextCodeExact targetCodeExact
      same.substitutionCodeExact
  exact ⟨sourceExact, targetExact, codeExact⟩

def mapTypedRenamingData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (typed : TypedRenamingData source) :
    TypedRenamingData target :=
  ⟨morphism.mapTypedSubstitution typed.substitution,
    morphism.mapRenaming typed.code,
    (congrArg morphism.mapSubstitution typed.substitutionCodeExact).trans
      (morphism.contextualLaws.renamingAsSubstitutionExact typed.code)⟩

def mapSameTypedRenamingData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {left right : TypedRenamingData source}
    (same : SameTypedRenamingData left right) :
    SameTypedRenamingData
      (morphism.mapTypedRenamingData left)
      (morphism.mapTypedRenamingData right) :=
  ⟨morphism.mapSameTypedSubstitution same.substitutionExact,
    morphism.mapRenamingHEq
      same.substitutionExact.sourceExact.contextCodeExact
      (left.substitution.spine.targetContextCodeExact.symm.trans
        (same.substitutionExact.targetExact.contextCodeExact.trans
          right.substitution.spine.targetContextCodeExact))
      same.renamingCodeExact⟩

def mapRenamedFormedTypeData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedRenamingData source}
    (data : RenamedFormedTypeData typed) :
    RenamedFormedTypeData (morphism.mapTypedRenamingData typed) where
  targetCode := morphism.mapType data.targetCode
  targetFormation :=
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.wellFormedTypeExact
        typed.substitution.targetCode data.targetCode)
      (morphism.toTheoryMorphism.mapDerivation data.targetFormation)
  resultFormation :=
    TheoryMorphism.transportDerivation
      ((morphism.contextualLaws.wellFormedTypeExact
        typed.substitution.sourceContext.code
        (source.contextualOperations.renameType
          typed.code data.targetCode)).trans
        (congrArg
          (target.judgments.wellFormedType
            (morphism.mapContext typed.substitution.sourceContext.code))
          (eq_of_heq
            (morphism.contextualLaws.renameTypeExact
              typed.code data.targetCode))))
      (morphism.toTheoryMorphism.mapDerivation data.resultFormation)

def mapRenamedTypedTermData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedRenamingData source}
    (data : RenamedTypedTermData typed) :
    RenamedTypedTermData (morphism.mapTypedRenamingData typed) where
  targetTypeCode := morphism.mapType data.targetTypeCode
  targetTypeFormation :=
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.wellFormedTypeExact
        typed.substitution.targetCode data.targetTypeCode)
      (morphism.toTheoryMorphism.mapDerivation data.targetTypeFormation)
  targetTermCode := morphism.mapTerm data.targetTermCode
  targetTyping :=
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.typingPreserved
        typed.substitution.targetCode data.targetTermCode
        data.targetTypeCode)
      (morphism.toTheoryMorphism.mapDerivation data.targetTyping)
  resultTypeFormation :=
    TheoryMorphism.transportDerivation
      ((morphism.contextualLaws.wellFormedTypeExact
        typed.substitution.sourceContext.code
        (source.contextualOperations.renameType
          typed.code data.targetTypeCode)).trans
        (congrArg
          (target.judgments.wellFormedType
            (morphism.mapContext typed.substitution.sourceContext.code))
          (eq_of_heq
            (morphism.contextualLaws.renameTypeExact
              typed.code data.targetTypeCode))))
      (morphism.toTheoryMorphism.mapDerivation data.resultTypeFormation)
  resultTyping :=
    TheoryMorphism.transportDerivation
      ((morphism.contextualLaws.typingPreserved
        typed.substitution.sourceContext.code
        (source.contextualOperations.renameTerm
          typed.code data.targetTermCode)
        (source.contextualOperations.renameType
          typed.code data.targetTypeCode)).trans
        (by
          rw [eq_of_heq
            (morphism.contextualLaws.renameTermExact
              typed.code data.targetTermCode)]
          rw [eq_of_heq
            (morphism.contextualLaws.renameTypeExact
              typed.code data.targetTypeCode)]
          rfl))
      (morphism.toTheoryMorphism.mapDerivation data.resultTyping)

def mapSubstitutedFormedTypeData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedSubstitution source}
    (data : SubstitutedFormedTypeData typed) :
    SubstitutedFormedTypeData (morphism.mapTypedSubstitution typed) where
  targetCode := morphism.mapType data.targetCode
  targetFormation :=
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.wellFormedTypeExact
        typed.targetCode data.targetCode)
      (morphism.toTheoryMorphism.mapDerivation data.targetFormation)
  resultFormation :=
    TheoryMorphism.transportDerivation
      ((morphism.contextualLaws.wellFormedTypeExact
        typed.sourceContext.code
        (source.contextualOperations.substituteType
          typed.code data.targetCode)).trans
        (congrArg
          (target.judgments.wellFormedType
            (morphism.mapContext typed.sourceContext.code))
          (eq_of_heq
            (morphism.contextualLaws.substituteTypeExact
              typed.code data.targetCode))))
      (morphism.toTheoryMorphism.mapDerivation data.resultFormation)

def mapSubstitutedTypedTermData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedSubstitution source}
    (data : SubstitutedTypedTermData typed) :
    SubstitutedTypedTermData (morphism.mapTypedSubstitution typed) where
  targetTypeCode := morphism.mapType data.targetTypeCode
  targetTypeFormation :=
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.wellFormedTypeExact
        typed.targetCode data.targetTypeCode)
      (morphism.toTheoryMorphism.mapDerivation data.targetTypeFormation)
  targetTermCode := morphism.mapTerm data.targetTermCode
  targetTyping :=
    TheoryMorphism.transportDerivation
      (morphism.contextualLaws.typingPreserved
        typed.targetCode data.targetTermCode data.targetTypeCode)
      (morphism.toTheoryMorphism.mapDerivation data.targetTyping)
  resultTypeFormation :=
    TheoryMorphism.transportDerivation
      ((morphism.contextualLaws.wellFormedTypeExact
        typed.sourceContext.code
        (source.contextualOperations.substituteType
          typed.code data.targetTypeCode)).trans
        (congrArg
          (target.judgments.wellFormedType
            (morphism.mapContext typed.sourceContext.code))
          (eq_of_heq
            (morphism.contextualLaws.substituteTypeExact
              typed.code data.targetTypeCode))))
      (morphism.toTheoryMorphism.mapDerivation data.resultTypeFormation)
  resultTyping :=
    TheoryMorphism.transportDerivation
      ((morphism.contextualLaws.typingPreserved
        typed.sourceContext.code
        (source.contextualOperations.substituteTerm
          typed.code data.targetTermCode)
        (source.contextualOperations.substituteType
          typed.code data.targetTypeCode)).trans
        (by
          rw [eq_of_heq
            (morphism.contextualLaws.substituteTermExact
              typed.code data.targetTermCode)]
          rw [eq_of_heq
            (morphism.contextualLaws.substituteTypeExact
              typed.code data.targetTypeCode)]
          rfl))
      (morphism.toTheoryMorphism.mapDerivation data.resultTyping)

def mapRenamedFormedTypeTargetSame
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedRenamingData source}
    (data : RenamedFormedTypeData typed) :
    SameFormedType
      (morphism.mapRenamedFormedTypeData data).target
      (morphism.mapFormedType data.target) := by
  let mappedTyped := morphism.mapTypedRenamingData typed
  let mappedData := morphism.mapRenamedFormedTypeData data
  let mappedTargetContextExact :=
    formedTypeAtContext_contextExact mappedTyped.substitution.targetContext
      mappedTyped.substitution.spine.targetContextCodeExact
      mappedData.targetCode mappedData.targetFormation
  let sourceTargetContextExact :=
    typed.substitution.spine.targetContextCodeExact.symm.trans
      data.targetContextExact.contextCodeExact
  let mappedSourceTargetContextExact :=
    congrArg morphism.mapContext sourceTargetContextExact
  let leftTypeExact :=
    formedTypeAtContext_typeCodeExact mappedTyped.substitution.targetContext
      mappedTyped.substitution.spine.targetContextCodeExact
      mappedData.targetCode mappedData.targetFormation
  let sourceTypeExact :=
    formedTypeAtContext_typeCodeExact typed.substitution.targetContext
      typed.substitution.spine.targetContextCodeExact
      data.targetCode data.targetFormation
  let mappedSourceTypeExact :=
    morphism.mapTypeHEq
      (leftContext := data.target.context.code)
      (rightContext := typed.substitution.targetCode)
      (left := data.target.code) (right := data.targetCode)
      sourceTargetContextExact.symm sourceTypeExact
  exact
    ⟨⟨mappedTargetContextExact.trans
        (mappedTyped.substitution.spine.targetContextCodeExact.trans
          mappedSourceTargetContextExact)⟩,
      leftTypeExact.trans mappedSourceTypeExact.symm⟩

def mapRenamedFormedTypeResultSame
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedRenamingData source}
    (data : RenamedFormedTypeData typed) :
    SameFormedType
      (morphism.mapRenamedFormedTypeData data).result
      (morphism.mapFormedType data.result) :=
  ⟨⟨rfl⟩,
    (morphism.contextualLaws.renameTypeExact
      typed.code data.targetCode).symm⟩

def mapRenamedTypedTermTargetSame
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedRenamingData source}
    (data : RenamedTypedTermData typed) :
    SameTypedTerm
      (morphism.mapRenamedTypedTermData data).target
      (morphism.mapTypedTerm data.target) := by
  let mappedTyped := morphism.mapTypedRenamingData typed
  let mappedData := morphism.mapRenamedTypedTermData data
  let mappedTargetContextExact :=
    typedTermAtContext_contextExact mappedTyped.substitution.targetContext
      mappedTyped.substitution.spine.targetContextCodeExact
      mappedData.targetTypeCode mappedData.targetTypeFormation
      mappedData.targetTermCode mappedData.targetTyping
  let sourceTargetContextExact :=
    typed.substitution.spine.targetContextCodeExact.symm.trans
      data.targetContextExact.contextCodeExact
  let mappedSourceTargetContextExact :=
    congrArg morphism.mapContext sourceTargetContextExact
  let leftTypeExact :=
    typedTermAtContext_typeCodeExact mappedTyped.substitution.targetContext
      mappedTyped.substitution.spine.targetContextCodeExact
      mappedData.targetTypeCode mappedData.targetTypeFormation
      mappedData.targetTermCode mappedData.targetTyping
  let sourceTypeExact :=
    typedTermAtContext_typeCodeExact typed.substitution.targetContext
      typed.substitution.spine.targetContextCodeExact
      data.targetTypeCode data.targetTypeFormation
      data.targetTermCode data.targetTyping
  let mappedSourceTypeExact :=
    morphism.mapTypeHEq
      (leftContext := data.target.context.code)
      (rightContext := typed.substitution.targetCode)
      (left := data.target.typeCode) (right := data.targetTypeCode)
      sourceTargetContextExact.symm sourceTypeExact
  let leftTermExact :=
    typedTermAtContext_termCodeExact mappedTyped.substitution.targetContext
      mappedTyped.substitution.spine.targetContextCodeExact
      mappedData.targetTypeCode mappedData.targetTypeFormation
      mappedData.targetTermCode mappedData.targetTyping
  let sourceTermExact :=
    typedTermAtContext_termCodeExact typed.substitution.targetContext
      typed.substitution.spine.targetContextCodeExact
      data.targetTypeCode data.targetTypeFormation
      data.targetTermCode data.targetTyping
  let mappedSourceTermExact :=
    morphism.mapTermHEq
      (leftContext := data.target.context.code)
      (rightContext := typed.substitution.targetCode)
      (left := data.target.termCode) (right := data.targetTermCode)
      sourceTargetContextExact.symm sourceTermExact
  exact
    ⟨⟨mappedTargetContextExact.trans
        (mappedTyped.substitution.spine.targetContextCodeExact.trans
          mappedSourceTargetContextExact)⟩,
      leftTypeExact.trans mappedSourceTypeExact.symm,
      leftTermExact.trans mappedSourceTermExact.symm⟩

def mapRenamedTypedTermResultSame
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedRenamingData source}
    (data : RenamedTypedTermData typed) :
    SameTypedTerm
      (morphism.mapRenamedTypedTermData data).result
      (morphism.mapTypedTerm data.result) :=
  ⟨⟨rfl⟩,
    (morphism.contextualLaws.renameTypeExact
      typed.code data.targetTypeCode).symm,
    (morphism.contextualLaws.renameTermExact
      typed.code data.targetTermCode).symm⟩

def mapSubstitutedFormedTypeTargetSame
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedSubstitution source}
    (data : SubstitutedFormedTypeData typed) :
    SameFormedType
      (morphism.mapSubstitutedFormedTypeData data).target
      (morphism.mapFormedType data.target) := by
  let mappedTyped := morphism.mapTypedSubstitution typed
  let mappedData := morphism.mapSubstitutedFormedTypeData data
  let mappedTargetContextExact :=
    formedTypeAtContext_contextExact mappedTyped.targetContext
      mappedTyped.spine.targetContextCodeExact
      mappedData.targetCode mappedData.targetFormation
  let sourceTargetContextExact :=
    typed.spine.targetContextCodeExact.symm.trans
      data.targetContextExact.contextCodeExact
  let mappedSourceTargetContextExact :=
    congrArg morphism.mapContext sourceTargetContextExact
  let leftTypeExact :=
    formedTypeAtContext_typeCodeExact mappedTyped.targetContext
      mappedTyped.spine.targetContextCodeExact
      mappedData.targetCode mappedData.targetFormation
  let sourceTypeExact :=
    formedTypeAtContext_typeCodeExact typed.targetContext
      typed.spine.targetContextCodeExact
      data.targetCode data.targetFormation
  let mappedSourceTypeExact :=
    morphism.mapTypeHEq
      (leftContext := data.target.context.code)
      (rightContext := typed.targetCode)
      (left := data.target.code) (right := data.targetCode)
      sourceTargetContextExact.symm sourceTypeExact
  exact
    ⟨⟨mappedTargetContextExact.trans
        (mappedTyped.spine.targetContextCodeExact.trans
          mappedSourceTargetContextExact)⟩,
      leftTypeExact.trans mappedSourceTypeExact.symm⟩

def mapSubstitutedFormedTypeResultSame
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedSubstitution source}
    (data : SubstitutedFormedTypeData typed) :
    SameFormedType
      (morphism.mapSubstitutedFormedTypeData data).result
      (morphism.mapFormedType data.result) :=
  ⟨⟨rfl⟩,
    (morphism.contextualLaws.substituteTypeExact
      typed.code data.targetCode).symm⟩

def mapSubstitutedTypedTermTargetSame
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedSubstitution source}
    (data : SubstitutedTypedTermData typed) :
    SameTypedTerm
      (morphism.mapSubstitutedTypedTermData data).target
      (morphism.mapTypedTerm data.target) := by
  let mappedTyped := morphism.mapTypedSubstitution typed
  let mappedData := morphism.mapSubstitutedTypedTermData data
  let mappedTargetContextExact :=
    typedTermAtContext_contextExact mappedTyped.targetContext
      mappedTyped.spine.targetContextCodeExact
      mappedData.targetTypeCode mappedData.targetTypeFormation
      mappedData.targetTermCode mappedData.targetTyping
  let sourceTargetContextExact :=
    typed.spine.targetContextCodeExact.symm.trans
      data.targetContextExact.contextCodeExact
  let mappedSourceTargetContextExact :=
    congrArg morphism.mapContext sourceTargetContextExact
  let leftTypeExact :=
    typedTermAtContext_typeCodeExact mappedTyped.targetContext
      mappedTyped.spine.targetContextCodeExact
      mappedData.targetTypeCode mappedData.targetTypeFormation
      mappedData.targetTermCode mappedData.targetTyping
  let sourceTypeExact :=
    typedTermAtContext_typeCodeExact typed.targetContext
      typed.spine.targetContextCodeExact
      data.targetTypeCode data.targetTypeFormation
      data.targetTermCode data.targetTyping
  let mappedSourceTypeExact :=
    morphism.mapTypeHEq
      (leftContext := data.target.context.code)
      (rightContext := typed.targetCode)
      (left := data.target.typeCode) (right := data.targetTypeCode)
      sourceTargetContextExact.symm sourceTypeExact
  let leftTermExact :=
    typedTermAtContext_termCodeExact mappedTyped.targetContext
      mappedTyped.spine.targetContextCodeExact
      mappedData.targetTypeCode mappedData.targetTypeFormation
      mappedData.targetTermCode mappedData.targetTyping
  let sourceTermExact :=
    typedTermAtContext_termCodeExact typed.targetContext
      typed.spine.targetContextCodeExact
      data.targetTypeCode data.targetTypeFormation
      data.targetTermCode data.targetTyping
  let mappedSourceTermExact :=
    morphism.mapTermHEq
      (leftContext := data.target.context.code)
      (rightContext := typed.targetCode)
      (left := data.target.termCode) (right := data.targetTermCode)
      sourceTargetContextExact.symm sourceTermExact
  exact
    ⟨⟨mappedTargetContextExact.trans
        (mappedTyped.spine.targetContextCodeExact.trans
          mappedSourceTargetContextExact)⟩,
      leftTypeExact.trans mappedSourceTypeExact.symm,
      leftTermExact.trans mappedSourceTermExact.symm⟩

def mapSubstitutedTypedTermResultSame
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {typed : TypedSubstitution source}
    (data : SubstitutedTypedTermData typed) :
    SameTypedTerm
      (morphism.mapSubstitutedTypedTermData data).result
      (morphism.mapTypedTerm data.result) :=
  ⟨⟨rfl⟩,
    (morphism.contextualLaws.substituteTypeExact
      typed.code data.targetTypeCode).symm,
    (morphism.contextualLaws.substituteTermExact
      typed.code data.targetTermCode).symm⟩

theorem mapTransportSubstitutionSourceHEq
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {left right targetContext : source.ContextCode}
    (sourceExact : left = right)
    (code : source.SubstitutionCode right targetContext) :
    HEq
      (morphism.mapSubstitution
        (transportSubstitutionSource sourceExact code))
      (transportSubstitutionSource
        (congrArg morphism.mapContext sourceExact)
        (morphism.mapSubstitution code)) := by
  cases sourceExact
  rfl

theorem transportSubstitutionSourceParallel
    {presentation : ContextualPresentation}
    {left right target : presentation.ContextCode}
    (first second : left = right)
    (code : presentation.SubstitutionCode right target) :
    HEq (transportSubstitutionSource first code)
      (transportSubstitutionSource second code) := by
  cases first
  rfl

def mapSameRenamedFormedTypeData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {leftRename rightRename : TypedRenamingData source}
    {left : RenamedFormedTypeData leftRename}
    {right : RenamedFormedTypeData rightRename}
    (same : SameRenamedFormedTypeData left right) :
    SameRenamedFormedTypeData
      (morphism.mapRenamedFormedTypeData left)
      (morphism.mapRenamedFormedTypeData right) :=
  ⟨sameFormedTypeTransitive
      (morphism.mapRenamedFormedTypeTargetSame left)
      (sameFormedTypeTransitive
        (morphism.mapSameFormedType same.targetExact)
        (sameFormedTypeSymmetric
          (morphism.mapRenamedFormedTypeTargetSame right))),
    sameFormedTypeTransitive
      (morphism.mapRenamedFormedTypeResultSame left)
      (sameFormedTypeTransitive
        (morphism.mapSameFormedType same.resultExact)
        (sameFormedTypeSymmetric
          (morphism.mapRenamedFormedTypeResultSame right)))⟩

def mapSameRenamedTypedTermData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {leftRename rightRename : TypedRenamingData source}
    {left : RenamedTypedTermData leftRename}
    {right : RenamedTypedTermData rightRename}
    (same : SameRenamedTypedTermData left right) :
    SameRenamedTypedTermData
      (morphism.mapRenamedTypedTermData left)
      (morphism.mapRenamedTypedTermData right) :=
  ⟨sameTypedTermTransitive
      (morphism.mapRenamedTypedTermTargetSame left)
      (sameTypedTermTransitive
        (morphism.mapSameTypedTerm same.targetExact)
        (sameTypedTermSymmetric
          (morphism.mapRenamedTypedTermTargetSame right))),
    sameTypedTermTransitive
      (morphism.mapRenamedTypedTermResultSame left)
      (sameTypedTermTransitive
        (morphism.mapSameTypedTerm same.resultExact)
        (sameTypedTermSymmetric
          (morphism.mapRenamedTypedTermResultSame right)))⟩

def mapSameSubstitutedFormedTypeData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {leftSubstitution rightSubstitution : TypedSubstitution source}
    {left : SubstitutedFormedTypeData leftSubstitution}
    {right : SubstitutedFormedTypeData rightSubstitution}
    (same : SameSubstitutedFormedTypeData left right) :
    SameSubstitutedFormedTypeData
      (morphism.mapSubstitutedFormedTypeData left)
      (morphism.mapSubstitutedFormedTypeData right) :=
  ⟨sameFormedTypeTransitive
      (morphism.mapSubstitutedFormedTypeTargetSame left)
      (sameFormedTypeTransitive
        (morphism.mapSameFormedType same.targetExact)
        (sameFormedTypeSymmetric
          (morphism.mapSubstitutedFormedTypeTargetSame right))),
    sameFormedTypeTransitive
      (morphism.mapSubstitutedFormedTypeResultSame left)
      (sameFormedTypeTransitive
        (morphism.mapSameFormedType same.resultExact)
        (sameFormedTypeSymmetric
          (morphism.mapSubstitutedFormedTypeResultSame right)))⟩

def mapSameSubstitutedTypedTermData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    {leftSubstitution rightSubstitution : TypedSubstitution source}
    {left : SubstitutedTypedTermData leftSubstitution}
    {right : SubstitutedTypedTermData rightSubstitution}
    (same : SameSubstitutedTypedTermData left right) :
    SameSubstitutedTypedTermData
      (morphism.mapSubstitutedTypedTermData left)
      (morphism.mapSubstitutedTypedTermData right) :=
  ⟨sameTypedTermTransitive
      (morphism.mapSubstitutedTypedTermTargetSame left)
      (sameTypedTermTransitive
        (morphism.mapSameTypedTerm same.targetExact)
        (sameTypedTermSymmetric
          (morphism.mapSubstitutedTypedTermTargetSame right))),
    sameTypedTermTransitive
      (morphism.mapSubstitutedTypedTermResultSame left)
      (sameTypedTermTransitive
        (morphism.mapSameTypedTerm same.resultExact)
        (sameTypedTermSymmetric
          (morphism.mapSubstitutedTypedTermResultSame right)))⟩

def mapComposedTypedSubstitutionData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (data : ComposedTypedSubstitutionData source) :
    ComposedTypedSubstitutionData target := by
  let mappedFirst := morphism.mapTypedSubstitution data.first
  let mappedSecond := morphism.mapTypedSubstitution data.second
  let mappedComposed := morphism.mapTypedSubstitution data.composed
  let mappedMiddleBase := morphism.mapSameFormedContext data.middleExact
  let mappedFirstTargetExact :=
    morphism.mapTypedSubstitutionTargetContextExact data.first
  let mappedSecondTargetExact :=
    morphism.mapTypedSubstitutionTargetContextExact data.second
  let mappedComposedTargetExact :=
    morphism.mapTypedSubstitutionTargetContextExact data.composed
  let mappedMiddle :
      SameFormedContext mappedFirst.targetContext mappedSecond.sourceContext :=
    ⟨mappedFirstTargetExact.contextCodeExact.trans
      mappedMiddleBase.contextCodeExact⟩
  let mappedSource := morphism.mapSameFormedContext data.sourceExact
  let mappedTargetBase := morphism.mapSameFormedContext data.targetExact
  let mappedTarget :
      SameFormedContext mappedComposed.targetContext mappedSecond.targetContext :=
    ⟨mappedComposedTargetExact.contextCodeExact.trans
      (mappedTargetBase.contextCodeExact.trans
        mappedSecondTargetExact.contextCodeExact.symm)⟩
  let sourceMiddleCodeExact :=
    data.first.spine.targetContextCodeExact.symm.trans
      data.middleExact.contextCodeExact
  let mappedSourceMiddleCodeExact :=
    congrArg morphism.mapContext sourceMiddleCodeExact
  let targetMiddleCodeExact :=
    mappedFirst.spine.targetContextCodeExact.symm.trans
      mappedMiddle.contextCodeExact
  let originalMapped :=
    morphism.mapSubstitutionHEq
      (leftSource := data.composed.sourceContext.code)
      (rightSource := data.first.sourceContext.code)
      (leftTarget := data.composed.targetCode)
      (rightTarget := data.second.targetCode)
      data.sourceExact.contextCodeExact.symm
      (data.composed.spine.targetContextCodeExact.symm.trans
        (data.targetExact.contextCodeExact.trans
          data.second.spine.targetContextCodeExact))
      data.codeExact
  let mappedTransport :=
    mapTransportSubstitutionSourceHEq morphism
      sourceMiddleCodeExact data.second.code
  let parallelTransport :=
    transportSubstitutionSourceParallel
      mappedSourceMiddleCodeExact targetMiddleCodeExact
      (morphism.mapSubstitution data.second.code)
  let operationExact :=
    morphism.contextualLaws.composeSubstitutionExact data.first.code
      (transportSubstitutionSource sourceMiddleCodeExact data.second.code)
  let mappedCompositionExact :=
    congrArg
      (target.contextualOperations.composeSubstitution
        (morphism.mapSubstitution data.first.code))
      (eq_of_heq mappedTransport)
  let parallelCompositionExact :=
    congrArg
      (target.contextualOperations.composeSubstitution
        (morphism.mapSubstitution data.first.code))
      (eq_of_heq parallelTransport)
  let codeExact :=
    originalMapped.trans
      ((heq_of_eq operationExact).trans
        ((heq_of_eq mappedCompositionExact).trans
          (heq_of_eq parallelCompositionExact)))
  exact
    ⟨mappedFirst, mappedSecond, mappedComposed,
      mappedMiddle, mappedSource, mappedTarget, codeExact⟩

end ContextualTheoryMorphism

def contextCoherencePathAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {first second third fourth : FormedContext presentation}
    (firstSecond : SameFormedContext first second)
    (secondFourth : SameFormedContext second fourth)
    (firstThird : SameFormedContext first third)
    (thirdFourth : SameFormedContext third fourth)
    (environment :
      (interpretation.ContextEnvironment first).Carrier) :
    (interpretation.ContextEnvironment fourth).Agreement
      ((interpretation.contextCoherence second fourth secondFourth).forward
        ((interpretation.contextCoherence first second firstSecond).forward
          environment))
      ((interpretation.contextCoherence third fourth thirdFourth).forward
        ((interpretation.contextCoherence first third firstThird).forward
          environment)) := by
  let leftDirect : SameFormedContext first fourth :=
    ⟨firstSecond.contextCodeExact.trans secondFourth.contextCodeExact⟩
  let rightDirect : SameFormedContext first fourth :=
    ⟨firstThird.contextCodeExact.trans thirdFourth.contextCodeExact⟩
  exact
    (interpretation.ContextEnvironment fourth).transitive
      (interpretation.contextCoherenceTrans firstSecond secondFourth environment)
      ((interpretation.ContextEnvironment fourth).transitive
        (interpretation.contextCoherenceParallel
          leftDirect rightDirect environment)
        ((interpretation.ContextEnvironment fourth).symmetric
          (interpretation.contextCoherenceTrans
            firstThird thirdFourth environment)))

def contextPathToReceivedEnvironmentAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {first second third fourth : FormedContext presentation}
    (firstSecond : SameFormedContext first second)
    (secondFourth : SameFormedContext second fourth)
    (firstThird : SameFormedContext first third)
    (thirdFourth : SameFormedContext third fourth)
    (firstEnvironment :
      (interpretation.ContextEnvironment first).Carrier)
    (secondEnvironment :
      (interpretation.ContextEnvironment second).Carrier)
    (secondExact :
      (interpretation.ContextEnvironment second).Agreement
        ((interpretation.contextCoherence first second firstSecond).forward
          firstEnvironment)
        secondEnvironment) :
    (interpretation.ContextEnvironment fourth).Agreement
      ((interpretation.contextCoherence third fourth thirdFourth).forward
        ((interpretation.contextCoherence first third firstThird).forward
          firstEnvironment))
      ((interpretation.contextCoherence second fourth secondFourth).forward
        secondEnvironment) :=
  (interpretation.ContextEnvironment fourth).transitive
    ((interpretation.ContextEnvironment fourth).symmetric
      (contextCoherencePathAgreement interpretation
        firstSecond secondFourth firstThird thirdFourth firstEnvironment))
    ((interpretation.contextCoherence second fourth
      secondFourth).forwardRespects secondExact)

def contextCoherenceReverseReceivedAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : FormedContext presentation}
    (same : SameFormedContext left right)
    (leftEnvironment :
      (interpretation.ContextEnvironment left).Carrier)
    (rightEnvironment :
      (interpretation.ContextEnvironment right).Carrier)
    (receivedExact :
      (interpretation.ContextEnvironment right).Agreement
        ((interpretation.contextCoherence left right same).forward
          leftEnvironment)
        rightEnvironment) :
    (interpretation.ContextEnvironment left).Agreement
      ((interpretation.contextCoherence right left
        (sameFormedContextSymmetric same)).forward rightEnvironment)
      leftEnvironment := by
  let reverseReceipt := sameFormedContextSymmetric same
  let reversedReceived :=
    (interpretation.contextCoherence right left
      reverseReceipt).forwardRespects
      ((interpretation.ContextEnvironment right).symmetric receivedExact)
  let composed :=
    interpretation.contextCoherenceTrans same reverseReceipt leftEnvironment
  let parallel :=
    interpretation.contextCoherenceParallel
      (⟨same.contextCodeExact.trans reverseReceipt.contextCodeExact⟩ :
        SameFormedContext left left)
      ⟨rfl⟩ leftEnvironment
  exact
    (interpretation.ContextEnvironment left).transitive reversedReceived
      ((interpretation.ContextEnvironment left).transitive composed
        ((interpretation.ContextEnvironment left).transitive parallel
          (interpretation.contextCoherenceRefl left leftEnvironment)))

def typeCoherenceAtEnvironment
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : FormedType presentation}
    (same : SameFormedType left right)
    (leftEnvironment :
      (interpretation.ContextEnvironment left.context).Carrier)
    (rightEnvironment :
      (interpretation.ContextEnvironment right.context).Carrier)
    (environmentExact :
      (interpretation.ContextEnvironment right.context).Agreement
        ((interpretation.contextCoherence left.context right.context
          same.contextExact).forward leftEnvironment)
        rightEnvironment) :
    ExactSemanticTransport
      (interpretation.TypeMeaning left leftEnvironment)
      (interpretation.TypeMeaning right rightEnvironment) :=
  ExactSemanticTransport.compose
    (interpretation.typeCoherence left right same leftEnvironment)
    ((interpretation.TypeMeaningFamily right).transport environmentExact)

def termRealizationReindexAtEnvironment
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : TypedTerm presentation}
    (same : SameTypedTerm left right)
    (leftEnvironment :
      (interpretation.ContextEnvironment left.context).Carrier)
    (rightEnvironment :
      (interpretation.ContextEnvironment right.context).Carrier)
    (environmentExact :
      (interpretation.ContextEnvironment right.context).Agreement
        ((interpretation.contextCoherence left.context right.context
          same.contextExact).forward leftEnvironment)
        rightEnvironment)
    {leftValue :
      (interpretation.TypeMeaning left.type leftEnvironment).Carrier}
    (leftRealization :
      interpretation.TermRealization left leftEnvironment leftValue) :
    Σ typeTransport :
        ExactSemanticTransport
          (interpretation.TypeMeaning left.type leftEnvironment)
          (interpretation.TypeMeaning right.type rightEnvironment),
      Σ rightValue :
          (interpretation.TypeMeaning right.type rightEnvironment).Carrier,
        interpretation.TermRealization right rightEnvironment rightValue ×
        (interpretation.TypeMeaning right.type rightEnvironment).Agreement
          (typeTransport.forward leftValue) rightValue := by
  let reindexed :=
    interpretation.termRealizationReindex left right same
      leftEnvironment leftRealization
  let respected :=
    interpretation.termRealizationRespectsEnvironment right
      environmentExact reindexed.2.1
  let typeTransport :=
    typeCoherenceAtEnvironment interpretation
      (⟨same.contextExact, same.typeCodeExact⟩ :
        SameFormedType left.type right.type)
      leftEnvironment rightEnvironment environmentExact
  exact
    ⟨typeTransport, respected.1, respected.2.1,
      (interpretation.TypeMeaning right.type rightEnvironment).transitive
        ((interpretation.TypeMeaningFamily right.type).transport
          environmentExact |>.forwardRespects reindexed.2.2)
        respected.2.2⟩

def ReductSubstitutionRealization
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (interpretation : Interpretation.{v} target)
    (typed : TypedSubstitution source)
    (sourceEnvironment :
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext typed.sourceContext)).Carrier)
    (targetEnvironment :
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext typed.targetContext)).Carrier) : Type v :=
  let mapped := morphism.mapTypedSubstitution typed
  let targetExact :=
    morphism.mapTypedSubstitutionTargetContextExact typed
  Σ rawTarget :
      (interpretation.ContextEnvironment mapped.targetContext).Carrier,
    interpretation.SubstitutionRealization mapped
        sourceEnvironment rawTarget ×
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext typed.targetContext)).Agreement
        ((interpretation.contextCoherence mapped.targetContext
          (morphism.mapFormedContext typed.targetContext)
          targetExact).forward rawTarget)
        targetEnvironment

def reductRawTargetAgreementOfExposed
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (interpretation : Interpretation.{v} target)
    (left right : TypedSubstitution source)
    (same : SameTypedSubstitution left right)
    (leftRaw :
      (interpretation.ContextEnvironment
        (morphism.mapTypedSubstitution left).targetContext).Carrier)
    (rightRaw :
      (interpretation.ContextEnvironment
        (morphism.mapTypedSubstitution right).targetContext).Carrier)
    (leftExposed :
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext left.targetContext)).Carrier)
    (rightExposed :
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext right.targetContext)).Carrier)
    (leftExact :
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext left.targetContext)).Agreement
        ((interpretation.contextCoherence
          (morphism.mapTypedSubstitution left).targetContext
          (morphism.mapFormedContext left.targetContext)
          (morphism.mapTypedSubstitutionTargetContextExact left)).forward
          leftRaw)
        leftExposed)
    (rightExact :
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext right.targetContext)).Agreement
        ((interpretation.contextCoherence
          (morphism.mapTypedSubstitution right).targetContext
          (morphism.mapFormedContext right.targetContext)
          (morphism.mapTypedSubstitutionTargetContextExact right)).forward
          rightRaw)
        rightExposed)
    (exposedExact :
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext right.targetContext)).Agreement
        ((interpretation.contextCoherence
          (morphism.mapFormedContext left.targetContext)
          (morphism.mapFormedContext right.targetContext)
          (morphism.mapSameFormedContext same.targetExact)).forward
          leftExposed)
        rightExposed) :
    (interpretation.ContextEnvironment
      (morphism.mapTypedSubstitution right).targetContext).Agreement
      ((interpretation.contextCoherence
        (morphism.mapTypedSubstitution left).targetContext
        (morphism.mapTypedSubstitution right).targetContext
        (morphism.mapSameTypedSubstitution same).targetExact).forward leftRaw)
      rightRaw := by
  let leftAlign := morphism.mapTypedSubstitutionTargetContextExact left
  let rightAlign := morphism.mapTypedSubstitutionTargetContextExact right
  let exposedSame := morphism.mapSameFormedContext same.targetExact
  let mappedSame := morphism.mapSameTypedSubstitution same
  let pathToExposed :=
    contextPathToReceivedEnvironmentAgreement interpretation
      leftAlign exposedSame mappedSame.targetExact rightAlign
      leftRaw leftExposed leftExact
  let directToExposed :
      (interpretation.ContextEnvironment
        (morphism.mapFormedContext right.targetContext)).Agreement
        ((interpretation.contextCoherence
          (morphism.mapTypedSubstitution right).targetContext
          (morphism.mapFormedContext right.targetContext) rightAlign).forward
          ((interpretation.contextCoherence
            (morphism.mapTypedSubstitution left).targetContext
            (morphism.mapTypedSubstitution right).targetContext
            mappedSame.targetExact).forward leftRaw))
        rightExposed :=
    (interpretation.ContextEnvironment
      (morphism.mapFormedContext right.targetContext)).transitive
      pathToExposed exposedExact
  let reverseDirect :=
    contextCoherenceReverseReceivedAgreement interpretation rightAlign
      ((interpretation.contextCoherence
        (morphism.mapTypedSubstitution left).targetContext
        (morphism.mapTypedSubstitution right).targetContext
        mappedSame.targetExact).forward leftRaw)
      rightExposed directToExposed
  let reverseRight :=
    contextCoherenceReverseReceivedAgreement interpretation rightAlign
      rightRaw rightExposed rightExact
  exact
    (interpretation.ContextEnvironment
      (morphism.mapTypedSubstitution right).targetContext).transitive
      ((interpretation.ContextEnvironment
        (morphism.mapTypedSubstitution right).targetContext).symmetric
        reverseDirect)
      reverseRight

def reductInterpretationData
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target) :
    InterpretationData.{v} source where
  ContextEnvironment := fun formed =>
    model.interpretation.ContextEnvironment
      (morphism.mapFormedContext formed)
  ContextFormation := fun formed =>
    model.interpretation.ContextFormation
      (morphism.mapFormedContext formed)
  TypeMeaningFamily := fun formed =>
    model.interpretation.TypeMeaningFamily
      (morphism.mapFormedType formed)
  TypeFormation := fun formed =>
    model.interpretation.TypeFormation
      (morphism.mapFormedType formed)
  TermRealization := fun typed =>
    model.interpretation.TermRealization
      (morphism.mapTypedTerm typed)
  SubstitutionRealization := fun typed =>
    ReductSubstitutionRealization morphism model.interpretation typed
  contextCoherence := fun left right same =>
    model.interpretation.contextCoherence
      (morphism.mapFormedContext left)
      (morphism.mapFormedContext right)
      (morphism.mapSameFormedContext same)
  contextCoherenceRefl := fun formed environment =>
    model.interpretation.contextCoherenceRefl
      (morphism.mapFormedContext formed) environment
  contextCoherenceTrans := fun leftMiddle middleRight environment =>
    model.interpretation.contextCoherenceTrans
      (morphism.mapSameFormedContext leftMiddle)
      (morphism.mapSameFormedContext middleRight) environment
  contextCoherenceParallel := fun first second environment =>
    model.interpretation.contextCoherenceParallel
      (morphism.mapSameFormedContext first)
      (morphism.mapSameFormedContext second) environment
  emptySubstitutionRealization := fun sourceContext environment => by
    let sourceTyped := emptyTypedSubstitution sourceContext
    let mapped := morphism.mapTypedSubstitution sourceTyped
    let satisfaction := substitutionSatisfaction model mapped environment
    let targetExact :=
      morphism.mapTypedSubstitutionTargetContextExact sourceTyped
    let coherence :=
      model.interpretation.contextCoherence mapped.targetContext
        (morphism.mapFormedContext sourceTyped.targetContext) targetExact
    let exposed := coherence.forward satisfaction.1
    exact
      ⟨exposed, satisfaction.1, satisfaction.2,
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedContext sourceTyped.targetContext)).reflexive
          exposed⟩
  extendSubstitutionRealization :=
    fun initial typeCode typeFormation termCode termTyping
        environment _ _ _ _ => by
      let extended :=
        extendTypedSubstitution initial typeCode typeFormation termCode termTyping
      let mapped := morphism.mapTypedSubstitution extended
      let satisfaction := substitutionSatisfaction model mapped environment
      let targetExact :=
        morphism.mapTypedSubstitutionTargetContextExact extended
      let coherence :=
        model.interpretation.contextCoherence mapped.targetContext
          (morphism.mapFormedContext extended.targetContext) targetExact
      let exposed := coherence.forward satisfaction.1
      exact
        ⟨exposed, satisfaction.1, satisfaction.2,
          (model.interpretation.ContextEnvironment
            (morphism.mapFormedContext extended.targetContext)).reflexive
            exposed⟩
  substitutionRealizationFunctional :=
    fun typed environment _ _ leftRealization rightRealization => by
      rcases leftRealization with ⟨leftRaw, leftRealizes, leftExact⟩
      rcases rightRealization with ⟨rightRaw, rightRealizes, rightExact⟩
      let rawAgreement :=
        model.interpretation.substitutionRealizationFunctional
          (morphism.mapTypedSubstitution typed) environment
          leftRealizes rightRealizes
      let targetExact :=
        morphism.mapTypedSubstitutionTargetContextExact typed
      let coherence :=
        model.interpretation.contextCoherence
          (morphism.mapTypedSubstitution typed).targetContext
          (morphism.mapFormedContext typed.targetContext) targetExact
      exact
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedContext typed.targetContext)).transitive
          ((model.interpretation.ContextEnvironment
            (morphism.mapFormedContext typed.targetContext)).symmetric
            leftExact)
          ((model.interpretation.ContextEnvironment
            (morphism.mapFormedContext typed.targetContext)).transitive
            (coherence.forwardRespects rawAgreement) rightExact)
  typeCoherence := fun left right same environment =>
    model.interpretation.typeCoherence
      (morphism.mapFormedType left)
      (morphism.mapFormedType right)
      (morphism.mapSameFormedType same) environment
  typeCoherenceRefl := fun formed environment value =>
    model.interpretation.typeCoherenceRefl
      (morphism.mapFormedType formed) environment value
  typeCoherenceSquare :=
    fun firstSecond secondFourth firstThird thirdFourth environment value =>
      model.interpretation.typeCoherenceSquare
        (morphism.mapSameFormedType firstSecond)
        (morphism.mapSameFormedType secondFourth)
        (morphism.mapSameFormedType firstThird)
        (morphism.mapSameFormedType thirdFourth)
        environment value
  typeCoherenceEnvironmentNatural :=
    fun left right same _ _ environmentExact value =>
      model.interpretation.typeCoherenceEnvironmentNatural
        (morphism.mapFormedType left) (morphism.mapFormedType right)
        (morphism.mapSameFormedType same) environmentExact value
  typeCoherenceInverse := fun left right same environment value =>
    model.interpretation.typeCoherenceInverse
      (morphism.mapFormedType left) (morphism.mapFormedType right)
      (morphism.mapSameFormedType same) environment value
  termRealizationFunctional := fun typed environment _ _ left right =>
    model.interpretation.termRealizationFunctional
      (morphism.mapTypedTerm typed) environment left right
  termRealizationReindex :=
    fun left right same environment _ leftRealization =>
      model.interpretation.termRealizationReindex
        (morphism.mapTypedTerm left)
        (morphism.mapTypedTerm right)
        (morphism.mapSameTypedTerm same) environment leftRealization
  substitutionCoherence :=
    fun left right same environment _ _ leftRealization rightRealization => by
      rcases leftRealization with ⟨leftRaw, leftRealizes, leftExact⟩
      rcases rightRealization with ⟨rightRaw, rightRealizes, rightExact⟩
      let mappedSame := morphism.mapSameTypedSubstitution same
      let rawAgreement :=
        model.interpretation.substitutionCoherence
          (morphism.mapTypedSubstitution left)
          (morphism.mapTypedSubstitution right)
          mappedSame environment leftRealizes rightRealizes
      let leftTargetExact :=
        morphism.mapTypedSubstitutionTargetContextExact left
      let rightTargetExact :=
        morphism.mapTypedSubstitutionTargetContextExact right
      let sourceTargetExact :=
        morphism.mapSameFormedContext same.targetExact
      let leftExposedTransport :=
        model.interpretation.contextCoherence
          (morphism.mapFormedContext left.targetContext)
          (morphism.mapFormedContext right.targetContext)
          sourceTargetExact
      let rightAlignTransport :=
        model.interpretation.contextCoherence
          (morphism.mapTypedSubstitution right).targetContext
          (morphism.mapFormedContext right.targetContext)
          rightTargetExact
      let pathAgreement :=
        contextCoherencePathAgreement model.interpretation
          leftTargetExact sourceTargetExact mappedSame.targetExact
          rightTargetExact leftRaw
      let leftAgreement := leftExposedTransport.forwardRespects leftExact
      let rawAtRight := rightAlignTransport.forwardRespects rawAgreement
      exact
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedContext right.targetContext)).transitive
          ((model.interpretation.ContextEnvironment
            (morphism.mapFormedContext right.targetContext)).symmetric
            leftAgreement)
          ((model.interpretation.ContextEnvironment
            (morphism.mapFormedContext right.targetContext)).transitive
            pathAgreement
            ((model.interpretation.ContextEnvironment
              (morphism.mapFormedContext right.targetContext)).transitive
              rawAtRight rightExact))
  substitutionRealizationReindex :=
    fun left right same environment _ leftRealization => by
      rcases leftRealization with ⟨leftRaw, leftRealizes, leftExact⟩
      let mappedSame := morphism.mapSameTypedSubstitution same
      let reindexed :=
        model.interpretation.substitutionRealizationReindex
          (morphism.mapTypedSubstitution left)
          (morphism.mapTypedSubstitution right)
          mappedSame environment leftRealizes
      let leftTargetExact :=
        morphism.mapTypedSubstitutionTargetContextExact left
      let rightTargetExact :=
        morphism.mapTypedSubstitutionTargetContextExact right
      let sourceTargetExact :=
        morphism.mapSameFormedContext same.targetExact
      let leftExposedTransport :=
        model.interpretation.contextCoherence
          (morphism.mapFormedContext left.targetContext)
          (morphism.mapFormedContext right.targetContext)
          sourceTargetExact
      let rightAlignTransport :=
        model.interpretation.contextCoherence
          (morphism.mapTypedSubstitution right).targetContext
          (morphism.mapFormedContext right.targetContext)
          rightTargetExact
      let exposed := rightAlignTransport.forward reindexed.1
      let pathAgreement :=
        contextCoherencePathAgreement model.interpretation
          leftTargetExact sourceTargetExact mappedSame.targetExact
          rightTargetExact leftRaw
      let leftAgreement := leftExposedTransport.forwardRespects leftExact
      let rawAtRight :=
        rightAlignTransport.forwardRespects reindexed.2.2
      let finalAgreement :=
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedContext right.targetContext)).transitive
          ((model.interpretation.ContextEnvironment
            (morphism.mapFormedContext right.targetContext)).symmetric
            leftAgreement)
          ((model.interpretation.ContextEnvironment
            (morphism.mapFormedContext right.targetContext)).transitive
            pathAgreement rawAtRight)
      exact
        ⟨exposed,
          ⟨reindexed.1, reindexed.2.1,
            (model.interpretation.ContextEnvironment
              (morphism.mapFormedContext right.targetContext)).reflexive
              exposed⟩,
          finalAgreement⟩
  termRealizationRespectsEnvironment :=
    fun typed _ _ same _ realization =>
      model.interpretation.termRealizationRespectsEnvironment
        (morphism.mapTypedTerm typed) same realization
  termRealizationRespectsValue :=
    fun typed environment leftValue rightValue same realization =>
      model.interpretation.termRealizationRespectsValue
        (morphism.mapTypedTerm typed) environment same realization
  substitutionRealizationRespectsEnvironment :=
    fun typed _ _ same targetEnvironment realization => by
      rcases realization with ⟨rawTarget, rawRealizes, targetExact⟩
      let respected :=
        model.interpretation.substitutionRealizationRespectsEnvironment
          (morphism.mapTypedSubstitution typed) same rawRealizes
      let targetContextExact :=
        morphism.mapTypedSubstitutionTargetContextExact typed
      let coherence :=
        model.interpretation.contextCoherence
          (morphism.mapTypedSubstitution typed).targetContext
          (morphism.mapFormedContext typed.targetContext) targetContextExact
      let exposed := coherence.forward respected.1
      let finalAgreement :=
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedContext typed.targetContext)).transitive
          ((model.interpretation.ContextEnvironment
            (morphism.mapFormedContext typed.targetContext)).symmetric
            targetExact)
          (coherence.forwardRespects respected.2.2)
      exact
        ⟨exposed,
          ⟨respected.1, respected.2.1,
            (model.interpretation.ContextEnvironment
              (morphism.mapFormedContext typed.targetContext)).reflexive
              exposed⟩,
          finalAgreement⟩
  substitutionRealizationRespectsTarget :=
    fun typed environment leftTarget rightTarget same realization => by
      rcases realization with ⟨rawTarget, rawRealizes, targetExact⟩
      exact
        ⟨rawTarget, rawRealizes,
          (model.interpretation.ContextEnvironment
            (morphism.mapFormedContext typed.targetContext)).transitive
            targetExact same⟩

def reductRenameTypeExact
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    (typedRename : TypedRenamingData source)
    (data : RenamedFormedTypeData typedRename)
    (sourceEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext
          typedRename.substitution.sourceContext)).Carrier)
    (targetEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext
          typedRename.substitution.targetContext)).Carrier)
    (realizesSubstitution :
      ReductSubstitutionRealization morphism model.interpretation
        typedRename.substitution sourceEnvironment targetEnvironment) :
    let targetEnvironmentAtData :=
      (model.interpretation.contextCoherence
        (morphism.mapFormedContext typedRename.substitution.targetContext)
        (morphism.mapFormedContext data.target.context)
        (morphism.mapSameFormedContext data.targetContextExact)).forward
        targetEnvironment
    ExactSemanticTransport
      (model.interpretation.TypeMeaning
        (morphism.mapFormedType data.target) targetEnvironmentAtData)
      (model.interpretation.TypeMeaning
        (morphism.mapFormedType data.result) sourceEnvironment) := by
  rcases realizesSubstitution with ⟨rawTarget, rawRealizes, receivedExact⟩
  let mappedTyped := morphism.mapTypedRenamingData typedRename
  let mappedData := morphism.mapRenamedFormedTypeData data
  let targetSame := morphism.mapRenamedFormedTypeTargetSame data
  let resultSame := morphism.mapRenamedFormedTypeResultSame data
  let targetActionEnvironment :=
    (model.interpretation.contextCoherence
      mappedTyped.substitution.targetContext mappedData.target.context
      mappedData.targetContextExact).forward rawTarget
  let sourceActionEnvironment :=
    (model.interpretation.contextCoherence
      (morphism.mapFormedContext typedRename.substitution.targetContext)
      (morphism.mapFormedContext data.target.context)
      (morphism.mapSameFormedContext data.targetContextExact)).forward
      targetEnvironment
  let targetEnvironmentExact :=
    contextPathToReceivedEnvironmentAgreement model.interpretation
      (morphism.mapTypedSubstitutionTargetContextExact
        typedRename.substitution)
      (morphism.mapSameFormedContext data.targetContextExact)
      mappedData.targetContextExact targetSame.contextExact
      rawTarget targetEnvironment receivedExact
  let reverseTargetEnvironmentExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      targetSame.contextExact targetActionEnvironment
      sourceActionEnvironment targetEnvironmentExact
  let preTransport :=
    model.interpretation.typeCoherenceAtEnvironment
      (sameFormedTypeSymmetric targetSame)
      sourceActionEnvironment targetActionEnvironment
      reverseTargetEnvironmentExact
  let actionTransport :=
    model.interpretation.structuralLaws.renameTypeExact
      mappedTyped mappedData sourceEnvironment rawTarget rawRealizes
  let resultEnvironmentExact :=
    (model.interpretation.ContextEnvironment
      (morphism.mapFormedType data.result).context).transitive
      (model.interpretation.contextCoherenceParallel
        resultSame.contextExact ⟨rfl⟩ sourceEnvironment)
      (model.interpretation.contextCoherenceRefl
        (morphism.mapFormedType data.result).context sourceEnvironment)
  let postTransport :=
    ExactSemanticTransport.compose
      (model.interpretation.typeCoherence mappedData.result
        (morphism.mapFormedType data.result) resultSame sourceEnvironment)
      ((model.interpretation.TypeMeaningFamily
        (morphism.mapFormedType data.result)).transport
        resultEnvironmentExact)
  exact ExactSemanticTransport.compose
    (ExactSemanticTransport.compose preTransport actionTransport)
    postTransport

def reductSubstituteTypeExact
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    (substitution : TypedSubstitution source)
    (data : SubstitutedFormedTypeData substitution)
    (sourceEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext substitution.sourceContext)).Carrier)
    (targetEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext substitution.targetContext)).Carrier)
    (realizesSubstitution :
      ReductSubstitutionRealization morphism model.interpretation
        substitution sourceEnvironment targetEnvironment) :
    let targetEnvironmentAtData :=
      (model.interpretation.contextCoherence
        (morphism.mapFormedContext substitution.targetContext)
        (morphism.mapFormedContext data.target.context)
        (morphism.mapSameFormedContext data.targetContextExact)).forward
        targetEnvironment
    ExactSemanticTransport
      (model.interpretation.TypeMeaning
        (morphism.mapFormedType data.target) targetEnvironmentAtData)
      (model.interpretation.TypeMeaning
        (morphism.mapFormedType data.result) sourceEnvironment) := by
  rcases realizesSubstitution with ⟨rawTarget, rawRealizes, receivedExact⟩
  let mapped := morphism.mapTypedSubstitution substitution
  let mappedData := morphism.mapSubstitutedFormedTypeData data
  let targetSame := morphism.mapSubstitutedFormedTypeTargetSame data
  let resultSame := morphism.mapSubstitutedFormedTypeResultSame data
  let targetActionEnvironment :=
    (model.interpretation.contextCoherence mapped.targetContext
      mappedData.target.context mappedData.targetContextExact).forward rawTarget
  let targetEnvironmentExact :=
    contextPathToReceivedEnvironmentAgreement model.interpretation
      (morphism.mapTypedSubstitutionTargetContextExact substitution)
      (morphism.mapSameFormedContext data.targetContextExact)
      mappedData.targetContextExact targetSame.contextExact
      rawTarget targetEnvironment receivedExact
  let sourceActionEnvironment :=
    (model.interpretation.contextCoherence
      (morphism.mapFormedContext substitution.targetContext)
      (morphism.mapFormedContext data.target.context)
      (morphism.mapSameFormedContext data.targetContextExact)).forward
      targetEnvironment
  let reverseTargetEnvironmentExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      targetSame.contextExact targetActionEnvironment
      sourceActionEnvironment targetEnvironmentExact
  let preTransport :=
    model.interpretation.typeCoherenceAtEnvironment
      (sameFormedTypeSymmetric targetSame)
      sourceActionEnvironment targetActionEnvironment
      reverseTargetEnvironmentExact
  let actionTransport :=
    model.interpretation.structuralLaws.substituteTypeExact
      mapped mappedData sourceEnvironment rawTarget rawRealizes
  let resultEnvironmentExact :=
    (model.interpretation.ContextEnvironment
      (morphism.mapFormedType data.result).context).transitive
      (model.interpretation.contextCoherenceParallel
        resultSame.contextExact ⟨rfl⟩ sourceEnvironment)
      (model.interpretation.contextCoherenceRefl
        (morphism.mapFormedType data.result).context sourceEnvironment)
  let postTransport :=
    ExactSemanticTransport.compose
      (model.interpretation.typeCoherence mappedData.result
        (morphism.mapFormedType data.result) resultSame sourceEnvironment)
      ((model.interpretation.TypeMeaningFamily
        (morphism.mapFormedType data.result)).transport
        resultEnvironmentExact)
  exact ExactSemanticTransport.compose
    (ExactSemanticTransport.compose preTransport actionTransport)
    postTransport

def reductRenameTermExact
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    (typedRename : TypedRenamingData source)
    (data : RenamedTypedTermData typedRename)
    (sourceEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext
          typedRename.substitution.sourceContext)).Carrier)
    (targetEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext
          typedRename.substitution.targetContext)).Carrier)
    (realizesSubstitution :
      ReductSubstitutionRealization morphism model.interpretation
        typedRename.substitution sourceEnvironment targetEnvironment)
    {targetValue :
      (model.interpretation.TypeMeaning
        (morphism.mapFormedType data.target.type)
        ((model.interpretation.contextCoherence
          (morphism.mapFormedContext typedRename.substitution.targetContext)
          (morphism.mapFormedContext data.target.context)
          (morphism.mapSameFormedContext data.targetContextExact)).forward
          targetEnvironment)).Carrier}
    (targetRealization :
      model.interpretation.TermRealization
        (morphism.mapTypedTerm data.target)
        ((model.interpretation.contextCoherence
          (morphism.mapFormedContext typedRename.substitution.targetContext)
          (morphism.mapFormedContext data.target.context)
          (morphism.mapSameFormedContext data.targetContextExact)).forward
          targetEnvironment)
        targetValue) :
    Σ typeTransport :
        ExactSemanticTransport
          (model.interpretation.TypeMeaning
            (morphism.mapFormedType data.target.type)
            ((model.interpretation.contextCoherence
              (morphism.mapFormedContext
                typedRename.substitution.targetContext)
              (morphism.mapFormedContext data.target.context)
              (morphism.mapSameFormedContext
                data.targetContextExact)).forward targetEnvironment))
          (model.interpretation.TypeMeaning
            (morphism.mapFormedType data.result.type) sourceEnvironment),
      Σ resultValue :
          (model.interpretation.TypeMeaning
            (morphism.mapFormedType data.result.type)
            sourceEnvironment).Carrier,
        model.interpretation.TermRealization
          (morphism.mapTypedTerm data.result) sourceEnvironment resultValue ×
        (model.interpretation.TypeMeaning
          (morphism.mapFormedType data.result.type)
          sourceEnvironment).Agreement
          (typeTransport.forward targetValue) resultValue := by
  rcases realizesSubstitution with ⟨rawTarget, rawRealizes, receivedExact⟩
  let mappedTyped := morphism.mapTypedRenamingData typedRename
  let mappedData := morphism.mapRenamedTypedTermData data
  let targetSame := morphism.mapRenamedTypedTermTargetSame data
  let resultSame := morphism.mapRenamedTypedTermResultSame data
  let targetActionEnvironment :=
    (model.interpretation.contextCoherence
      mappedTyped.substitution.targetContext mappedData.target.context
      mappedData.targetContextExact).forward rawTarget
  let sourceActionEnvironment :=
    (model.interpretation.contextCoherence
      (morphism.mapFormedContext typedRename.substitution.targetContext)
      (morphism.mapFormedContext data.target.context)
      (morphism.mapSameFormedContext data.targetContextExact)).forward
      targetEnvironment
  let targetEnvironmentExact :=
    contextPathToReceivedEnvironmentAgreement model.interpretation
      (morphism.mapTypedSubstitutionTargetContextExact
        typedRename.substitution)
      (morphism.mapSameFormedContext data.targetContextExact)
      mappedData.targetContextExact targetSame.contextExact
      rawTarget targetEnvironment receivedExact
  let reverseTargetEnvironmentExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      targetSame.contextExact targetActionEnvironment
      sourceActionEnvironment targetEnvironmentExact
  let pre :=
    termRealizationReindexAtEnvironment model.interpretation
      (sameTypedTermSymmetric targetSame)
      sourceActionEnvironment targetActionEnvironment
      reverseTargetEnvironmentExact targetRealization
  let action :=
    model.interpretation.structuralLaws.renameTermExact
      mappedTyped mappedData sourceEnvironment rawTarget rawRealizes
      pre.2.2.1
  let resultEnvironmentExact :=
    (model.interpretation.ContextEnvironment
      (morphism.mapTypedTerm data.result).context).transitive
      (model.interpretation.contextCoherenceParallel
        resultSame.contextExact ⟨rfl⟩ sourceEnvironment)
      (model.interpretation.contextCoherenceRefl
        (morphism.mapTypedTerm data.result).context sourceEnvironment)
  let post :=
    termRealizationReindexAtEnvironment model.interpretation resultSame
      sourceEnvironment sourceEnvironment resultEnvironmentExact
      action.2.2.1
  let totalTransport :=
    ExactSemanticTransport.compose
      (ExactSemanticTransport.compose pre.1 action.1) post.1
  let actionAgreement :=
    (model.interpretation.TypeMeaning mappedData.result.type
      sourceEnvironment).transitive
      (action.1.forwardRespects pre.2.2.2)
      action.2.2.2
  let finalAgreement :=
    (model.interpretation.TypeMeaning
      (morphism.mapTypedTerm data.result).type sourceEnvironment).transitive
      (post.1.forwardRespects actionAgreement)
      post.2.2.2
  exact ⟨totalTransport, post.2.1, post.2.2.1, finalAgreement⟩

def reductSubstituteTermExact
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    (substitution : TypedSubstitution source)
    (data : SubstitutedTypedTermData substitution)
    (sourceEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext substitution.sourceContext)).Carrier)
    (targetEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext substitution.targetContext)).Carrier)
    (realizesSubstitution :
      ReductSubstitutionRealization morphism model.interpretation
        substitution sourceEnvironment targetEnvironment)
    {targetValue :
      (model.interpretation.TypeMeaning
        (morphism.mapFormedType data.target.type)
        ((model.interpretation.contextCoherence
          (morphism.mapFormedContext substitution.targetContext)
          (morphism.mapFormedContext data.target.context)
          (morphism.mapSameFormedContext data.targetContextExact)).forward
          targetEnvironment)).Carrier}
    (targetRealization :
      model.interpretation.TermRealization
        (morphism.mapTypedTerm data.target)
        ((model.interpretation.contextCoherence
          (morphism.mapFormedContext substitution.targetContext)
          (morphism.mapFormedContext data.target.context)
          (morphism.mapSameFormedContext data.targetContextExact)).forward
          targetEnvironment)
        targetValue) :
    Σ typeTransport :
        ExactSemanticTransport
          (model.interpretation.TypeMeaning
            (morphism.mapFormedType data.target.type)
            ((model.interpretation.contextCoherence
              (morphism.mapFormedContext substitution.targetContext)
              (morphism.mapFormedContext data.target.context)
              (morphism.mapSameFormedContext
                data.targetContextExact)).forward targetEnvironment))
          (model.interpretation.TypeMeaning
            (morphism.mapFormedType data.result.type) sourceEnvironment),
      Σ resultValue :
          (model.interpretation.TypeMeaning
            (morphism.mapFormedType data.result.type)
            sourceEnvironment).Carrier,
        model.interpretation.TermRealization
          (morphism.mapTypedTerm data.result) sourceEnvironment resultValue ×
        (model.interpretation.TypeMeaning
          (morphism.mapFormedType data.result.type)
          sourceEnvironment).Agreement
          (typeTransport.forward targetValue) resultValue := by
  rcases realizesSubstitution with ⟨rawTarget, rawRealizes, receivedExact⟩
  let mapped := morphism.mapTypedSubstitution substitution
  let mappedData := morphism.mapSubstitutedTypedTermData data
  let targetSame := morphism.mapSubstitutedTypedTermTargetSame data
  let resultSame := morphism.mapSubstitutedTypedTermResultSame data
  let targetActionEnvironment :=
    (model.interpretation.contextCoherence mapped.targetContext
      mappedData.target.context mappedData.targetContextExact).forward rawTarget
  let sourceActionEnvironment :=
    (model.interpretation.contextCoherence
      (morphism.mapFormedContext substitution.targetContext)
      (morphism.mapFormedContext data.target.context)
      (morphism.mapSameFormedContext data.targetContextExact)).forward
      targetEnvironment
  let targetEnvironmentExact :=
    contextPathToReceivedEnvironmentAgreement model.interpretation
      (morphism.mapTypedSubstitutionTargetContextExact substitution)
      (morphism.mapSameFormedContext data.targetContextExact)
      mappedData.targetContextExact targetSame.contextExact
      rawTarget targetEnvironment receivedExact
  let reverseTargetEnvironmentExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      targetSame.contextExact targetActionEnvironment
      sourceActionEnvironment targetEnvironmentExact
  let pre :=
    termRealizationReindexAtEnvironment model.interpretation
      (sameTypedTermSymmetric targetSame)
      sourceActionEnvironment targetActionEnvironment
      reverseTargetEnvironmentExact targetRealization
  let action :=
    model.interpretation.structuralLaws.substituteTermExact
      mapped mappedData sourceEnvironment rawTarget rawRealizes
      pre.2.2.1
  let resultEnvironmentExact :=
    (model.interpretation.ContextEnvironment
      (morphism.mapTypedTerm data.result).context).transitive
      (model.interpretation.contextCoherenceParallel
        resultSame.contextExact ⟨rfl⟩ sourceEnvironment)
      (model.interpretation.contextCoherenceRefl
        (morphism.mapTypedTerm data.result).context sourceEnvironment)
  let post :=
    termRealizationReindexAtEnvironment model.interpretation resultSame
      sourceEnvironment sourceEnvironment resultEnvironmentExact
      action.2.2.1
  let totalTransport :=
    ExactSemanticTransport.compose
      (ExactSemanticTransport.compose pre.1 action.1) post.1
  let actionAgreement :=
    (model.interpretation.TypeMeaning mappedData.result.type
      sourceEnvironment).transitive
      (action.1.forwardRespects pre.2.2.2)
      action.2.2.2
  let finalAgreement :=
    (model.interpretation.TypeMeaning
      (morphism.mapTypedTerm data.result).type sourceEnvironment).transitive
      (post.1.forwardRespects actionAgreement)
      post.2.2.2
  exact ⟨totalTransport, post.2.1, post.2.2.1, finalAgreement⟩

def reductSubstitutionCompositionExact
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    (data : ComposedTypedSubstitutionData source)
    (sourceEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext data.first.sourceContext)).Carrier)
    (middleEnvironment :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext data.first.targetContext)).Carrier)
    (sequentialTarget :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext data.second.targetContext)).Carrier)
    (composedTarget :
      (model.interpretation.ContextEnvironment
        (morphism.mapFormedContext data.composed.targetContext)).Carrier)
    (realizesFirst :
      ReductSubstitutionRealization morphism model.interpretation data.first
        sourceEnvironment middleEnvironment)
    (realizesSecond :
      ReductSubstitutionRealization morphism model.interpretation data.second
        ((model.interpretation.contextCoherence
          (morphism.mapFormedContext data.first.targetContext)
          (morphism.mapFormedContext data.second.sourceContext)
          (morphism.mapSameFormedContext data.middleExact)).forward
          middleEnvironment)
        sequentialTarget)
    (realizesComposed :
      ReductSubstitutionRealization morphism model.interpretation data.composed
        ((model.interpretation.contextCoherence
          (morphism.mapFormedContext data.first.sourceContext)
          (morphism.mapFormedContext data.composed.sourceContext)
          (morphism.mapSameFormedContext data.sourceExact)).forward
          sourceEnvironment)
        composedTarget) :
    (model.interpretation.ContextEnvironment
      (morphism.mapFormedContext data.second.targetContext)).Agreement
      ((model.interpretation.contextCoherence
        (morphism.mapFormedContext data.composed.targetContext)
        (morphism.mapFormedContext data.second.targetContext)
        (morphism.mapSameFormedContext data.targetExact)).forward
        composedTarget)
      sequentialTarget := by
  rcases realizesFirst with
    ⟨rawMiddle, rawFirstRealizes, middleExact⟩
  rcases realizesSecond with
    ⟨rawSequential, rawSecondRealizes, sequentialExact⟩
  rcases realizesComposed with
    ⟨rawComposed, rawComposedRealizes, composedExact⟩
  let mappedData := morphism.mapComposedTypedSubstitutionData data
  let firstTargetAlign :=
    morphism.mapTypedSubstitutionTargetContextExact data.first
  let secondTargetAlign :=
    morphism.mapTypedSubstitutionTargetContextExact data.second
  let composedTargetAlign :=
    morphism.mapTypedSubstitutionTargetContextExact data.composed
  let middleBase := morphism.mapSameFormedContext data.middleExact
  let targetBase := morphism.mapSameFormedContext data.targetExact
  let targetSecondSourceEnvironment :=
    (model.interpretation.contextCoherence
      mappedData.first.targetContext mappedData.second.sourceContext
      mappedData.middleExact).forward rawMiddle
  let middlePathExact :=
    contextPathToReceivedEnvironmentAgreement model.interpretation
      firstTargetAlign middleBase mappedData.middleExact ⟨rfl⟩
      rawMiddle middleEnvironment middleExact
  let secondSourceEnvironmentExact :=
    (model.interpretation.ContextEnvironment
      mappedData.second.sourceContext).transitive
      ((model.interpretation.ContextEnvironment
        mappedData.second.sourceContext).symmetric middlePathExact)
      (model.interpretation.contextCoherenceRefl
        mappedData.second.sourceContext targetSecondSourceEnvironment)
  let adjustedSecond :=
    model.interpretation.substitutionRealizationRespectsEnvironment
      mappedData.second secondSourceEnvironmentExact rawSecondRealizes
  let actionAgreement :=
    model.interpretation.structuralLaws.substitutionCompositionExact
      mappedData sourceEnvironment rawMiddle adjustedSecond.1 rawComposed
      rawFirstRealizes adjustedSecond.2.1 rawComposedRealizes
  let leftPathExact :=
    contextPathToReceivedEnvironmentAgreement model.interpretation
      composedTargetAlign targetBase mappedData.targetExact secondTargetAlign
      rawComposed composedTarget composedExact
  let secondTargetTransport :=
    model.interpretation.contextCoherence mappedData.second.targetContext
      (morphism.mapFormedContext data.second.targetContext) secondTargetAlign
  let alignedAction := secondTargetTransport.forwardRespects actionAgreement
  let alignedAdjusted :=
    secondTargetTransport.forwardRespects adjustedSecond.2.2
  exact
    (model.interpretation.ContextEnvironment
      (morphism.mapFormedContext data.second.targetContext)).transitive
      ((model.interpretation.ContextEnvironment
        (morphism.mapFormedContext data.second.targetContext)).symmetric
        leftPathExact)
      ((model.interpretation.ContextEnvironment
        (morphism.mapFormedContext data.second.targetContext)).transitive
        alignedAction
        ((model.interpretation.ContextEnvironment
          (morphism.mapFormedContext data.second.targetContext)).transitive
          ((model.interpretation.ContextEnvironment
            (morphism.mapFormedContext data.second.targetContext)).symmetric
            alignedAdjusted)
          sequentialExact))

def reductInterpretation
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target) : Interpretation.{v} source where
  toInterpretationData := reductInterpretationData morphism model
  structuralLaws := {
    renameTypeExact := reductRenameTypeExact morphism model
    renameTypeRespectsSameData := by
      intro leftRename rightRename sameRename leftData rightData sameData
        leftSourceEnvironment rightSourceEnvironment sourceEnvironmentExact
        leftTargetEnvironment rightTargetEnvironment targetEnvironmentExact
        leftRealizes rightRealizes leftValue
      rcases leftRealizes with
        ⟨leftRawTarget, leftRawRealizes, leftReceivedExact⟩
      rcases rightRealizes with
        ⟨rightRawTarget, rightRawRealizes, rightReceivedExact⟩
      let mappedLeftRename := morphism.mapTypedRenamingData leftRename
      let mappedRightRename := morphism.mapTypedRenamingData rightRename
      let mappedSameRename := morphism.mapSameTypedRenamingData sameRename
      let mappedLeftData := morphism.mapRenamedFormedTypeData leftData
      let mappedRightData := morphism.mapRenamedFormedTypeData rightData
      let mappedSameData := morphism.mapSameRenamedFormedTypeData sameData
      let leftTargetSame := morphism.mapRenamedFormedTypeTargetSame leftData
      let rightTargetSame := morphism.mapRenamedFormedTypeTargetSame rightData
      let leftResultSame := morphism.mapRenamedFormedTypeResultSame leftData
      let rightResultSame := morphism.mapRenamedFormedTypeResultSame rightData
      let leftTargetActionEnvironment :=
        (model.interpretation.contextCoherence
          mappedLeftRename.substitution.targetContext
          mappedLeftData.target.context
          mappedLeftData.targetContextExact).forward leftRawTarget
      let leftExposedActionEnvironment :=
        (model.interpretation.contextCoherence
          (morphism.mapFormedContext leftRename.substitution.targetContext)
          (morphism.mapFormedType leftData.target).context
          (morphism.mapSameFormedContext
            leftData.targetContextExact)).forward leftTargetEnvironment
      let leftTargetEnvironmentAtDataExact :=
        contextPathToReceivedEnvironmentAgreement model.interpretation
          (morphism.mapTypedSubstitutionTargetContextExact
            leftRename.substitution)
          (morphism.mapSameFormedContext leftData.targetContextExact)
          mappedLeftData.targetContextExact leftTargetSame.contextExact
          leftRawTarget leftTargetEnvironment leftReceivedExact
      let leftReverseTargetEnvironmentExact :=
        contextCoherenceReverseReceivedAgreement model.interpretation
          leftTargetSame.contextExact leftTargetActionEnvironment
          leftExposedActionEnvironment leftTargetEnvironmentAtDataExact
      let leftPreTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          (sameFormedTypeSymmetric leftTargetSame)
          leftExposedActionEnvironment leftTargetActionEnvironment
          leftReverseTargetEnvironmentExact
      let rightTargetActionEnvironment :=
        (model.interpretation.contextCoherence
          mappedRightRename.substitution.targetContext
          mappedRightData.target.context
          mappedRightData.targetContextExact).forward rightRawTarget
      let rightExposedActionEnvironment :=
        (model.interpretation.contextCoherence
          (morphism.mapFormedContext rightRename.substitution.targetContext)
          (morphism.mapFormedType rightData.target).context
          (morphism.mapSameFormedContext
            rightData.targetContextExact)).forward rightTargetEnvironment
      let rightTargetEnvironmentAtDataExact :=
        contextPathToReceivedEnvironmentAgreement model.interpretation
          (morphism.mapTypedSubstitutionTargetContextExact
            rightRename.substitution)
          (morphism.mapSameFormedContext rightData.targetContextExact)
          mappedRightData.targetContextExact rightTargetSame.contextExact
          rightRawTarget rightTargetEnvironment rightReceivedExact
      let rightReverseTargetEnvironmentExact :=
        contextCoherenceReverseReceivedAgreement model.interpretation
          rightTargetSame.contextExact rightTargetActionEnvironment
          rightExposedActionEnvironment rightTargetEnvironmentAtDataExact
      let rightPreTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          (sameFormedTypeSymmetric rightTargetSame)
          rightExposedActionEnvironment rightTargetActionEnvironment
          rightReverseTargetEnvironmentExact
      let rawTargetExact :=
        reductRawTargetAgreementOfExposed morphism model.interpretation
          leftRename.substitution rightRename.substitution
          sameRename.substitutionExact leftRawTarget rightRawTarget
          leftTargetEnvironment rightTargetEnvironment leftReceivedExact
          rightReceivedExact targetEnvironmentExact
      let outerTargetDataEnvironmentExact :=
        model.interpretation.contextCoherencePathAgreement
          (morphism.mapSameFormedContext
            sameRename.substitutionExact.targetExact)
          (morphism.mapSameFormedContext rightData.targetContextExact)
          (morphism.mapSameFormedContext leftData.targetContextExact)
          (morphism.mapSameFormedType sameData.targetExact).contextExact
          leftTargetEnvironment rightTargetEnvironment targetEnvironmentExact
      let outerTargetTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          (morphism.mapSameFormedType sameData.targetExact)
          leftExposedActionEnvironment rightExposedActionEnvironment
          outerTargetDataEnvironmentExact
      let innerTargetDataEnvironmentExact :=
        model.interpretation.contextCoherencePathAgreement
          mappedSameRename.substitutionExact.targetExact
          mappedRightData.targetContextExact
          mappedLeftData.targetContextExact
          mappedSameData.targetExact.contextExact
          leftRawTarget rightRawTarget rawTargetExact
      let innerTargetTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          mappedSameData.targetExact leftTargetActionEnvironment
          rightTargetActionEnvironment innerTargetDataEnvironmentExact
      let inputSquare :=
        model.interpretation.typeCoherenceAtEnvironmentSquare
          (sameFormedTypeSymmetric leftTargetSame)
          mappedSameData.targetExact
          (morphism.mapSameFormedType sameData.targetExact)
          (sameFormedTypeSymmetric rightTargetSame)
          leftExposedActionEnvironment leftTargetActionEnvironment
          rightExposedActionEnvironment rightTargetActionEnvironment
          leftReverseTargetEnvironmentExact innerTargetDataEnvironmentExact
          outerTargetDataEnvironmentExact rightReverseTargetEnvironmentExact
          leftValue
      let leftAction :=
        model.interpretation.structuralLaws.renameTypeExact
          mappedLeftRename mappedLeftData leftSourceEnvironment
          leftRawTarget leftRawRealizes
      let rightAction :=
        model.interpretation.structuralLaws.renameTypeExact
          mappedRightRename mappedRightData rightSourceEnvironment
          rightRawTarget rightRawRealizes
      let actionAgreement :=
        model.interpretation.structuralLaws.renameTypeRespectsSameData
          mappedLeftRename mappedRightRename mappedSameRename
          mappedLeftData mappedRightData mappedSameData
          leftSourceEnvironment rightSourceEnvironment sourceEnvironmentExact
          leftRawTarget rightRawTarget rawTargetExact
          leftRawRealizes rightRawRealizes (leftPreTransport.forward leftValue)
      let leftResultEnvironmentExact :=
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedType leftData.result).context).transitive
          (model.interpretation.contextCoherenceParallel
            leftResultSame.contextExact ⟨rfl⟩ leftSourceEnvironment)
          (model.interpretation.contextCoherenceRefl
            (morphism.mapFormedType leftData.result).context
            leftSourceEnvironment)
      let rightResultEnvironmentExact :=
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedType rightData.result).context).transitive
          (model.interpretation.contextCoherenceParallel
            rightResultSame.contextExact ⟨rfl⟩ rightSourceEnvironment)
          (model.interpretation.contextCoherenceRefl
            (morphism.mapFormedType rightData.result).context
            rightSourceEnvironment)
      let leftPostTransport :=
        ExactSemanticTransport.compose
          (model.interpretation.typeCoherence mappedLeftData.result
            (morphism.mapFormedType leftData.result) leftResultSame
            leftSourceEnvironment)
          ((model.interpretation.TypeMeaningFamily
            (morphism.mapFormedType leftData.result)).transport
            leftResultEnvironmentExact)
      let rightPostTransport :=
        ExactSemanticTransport.compose
          (model.interpretation.typeCoherence mappedRightData.result
            (morphism.mapFormedType rightData.result) rightResultSame
            rightSourceEnvironment)
          ((model.interpretation.TypeMeaningFamily
            (morphism.mapFormedType rightData.result)).transport
            rightResultEnvironmentExact)
      let outerResultTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          (morphism.mapSameFormedType sameData.resultExact)
          leftSourceEnvironment rightSourceEnvironment sourceEnvironmentExact
      let innerResultTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          mappedSameData.resultExact leftSourceEnvironment
          rightSourceEnvironment sourceEnvironmentExact
      let outputSquare :=
        model.interpretation.typeCoherenceAtEnvironmentSquare
          leftResultSame (morphism.mapSameFormedType sameData.resultExact)
          mappedSameData.resultExact rightResultSame
          leftSourceEnvironment leftSourceEnvironment rightSourceEnvironment
          rightSourceEnvironment leftResultEnvironmentExact
          sourceEnvironmentExact sourceEnvironmentExact
          rightResultEnvironmentExact
          (leftAction.forward (leftPreTransport.forward leftValue))
      exact
        (model.interpretation.TypeMeaning
          (morphism.mapFormedType rightData.result)
          rightSourceEnvironment).transitive outputSquare
          ((model.interpretation.TypeMeaning
            (morphism.mapFormedType rightData.result)
            rightSourceEnvironment).transitive
            (rightPostTransport.forwardRespects actionAgreement)
            (rightPostTransport.forwardRespects
              (rightAction.forwardRespects inputSquare)))
    renameTermExact := reductRenameTermExact morphism model
    substituteTypeExact := reductSubstituteTypeExact morphism model
    substituteTypeRespectsSameData := by
      intro leftSubstitution rightSubstitution sameSubstitution
        leftData rightData sameData leftSourceEnvironment
        rightSourceEnvironment sourceEnvironmentExact leftTargetEnvironment
        rightTargetEnvironment targetEnvironmentExact leftRealizes
        rightRealizes leftValue
      rcases leftRealizes with
        ⟨leftRawTarget, leftRawRealizes, leftReceivedExact⟩
      rcases rightRealizes with
        ⟨rightRawTarget, rightRawRealizes, rightReceivedExact⟩
      let mappedLeft := morphism.mapTypedSubstitution leftSubstitution
      let mappedRight := morphism.mapTypedSubstitution rightSubstitution
      let mappedSame := morphism.mapSameTypedSubstitution sameSubstitution
      let mappedLeftData := morphism.mapSubstitutedFormedTypeData leftData
      let mappedRightData := morphism.mapSubstitutedFormedTypeData rightData
      let mappedSameData := morphism.mapSameSubstitutedFormedTypeData sameData
      let leftTargetSame := morphism.mapSubstitutedFormedTypeTargetSame leftData
      let rightTargetSame := morphism.mapSubstitutedFormedTypeTargetSame rightData
      let leftResultSame := morphism.mapSubstitutedFormedTypeResultSame leftData
      let rightResultSame := morphism.mapSubstitutedFormedTypeResultSame rightData
      let leftTargetActionEnvironment :=
        (model.interpretation.contextCoherence mappedLeft.targetContext
          mappedLeftData.target.context
          mappedLeftData.targetContextExact).forward leftRawTarget
      let leftExposedActionEnvironment :=
        (model.interpretation.contextCoherence
          (morphism.mapFormedContext leftSubstitution.targetContext)
          (morphism.mapFormedType leftData.target).context
          (morphism.mapSameFormedContext
            leftData.targetContextExact)).forward leftTargetEnvironment
      let leftTargetEnvironmentAtDataExact :=
        contextPathToReceivedEnvironmentAgreement model.interpretation
          (morphism.mapTypedSubstitutionTargetContextExact leftSubstitution)
          (morphism.mapSameFormedContext leftData.targetContextExact)
          mappedLeftData.targetContextExact leftTargetSame.contextExact
          leftRawTarget leftTargetEnvironment leftReceivedExact
      let leftReverseTargetEnvironmentExact :=
        contextCoherenceReverseReceivedAgreement model.interpretation
          leftTargetSame.contextExact leftTargetActionEnvironment
          leftExposedActionEnvironment leftTargetEnvironmentAtDataExact
      let leftPreTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          (sameFormedTypeSymmetric leftTargetSame)
          leftExposedActionEnvironment leftTargetActionEnvironment
          leftReverseTargetEnvironmentExact
      let rightTargetActionEnvironment :=
        (model.interpretation.contextCoherence mappedRight.targetContext
          mappedRightData.target.context
          mappedRightData.targetContextExact).forward rightRawTarget
      let rightExposedActionEnvironment :=
        (model.interpretation.contextCoherence
          (morphism.mapFormedContext rightSubstitution.targetContext)
          (morphism.mapFormedType rightData.target).context
          (morphism.mapSameFormedContext
            rightData.targetContextExact)).forward rightTargetEnvironment
      let rightTargetEnvironmentAtDataExact :=
        contextPathToReceivedEnvironmentAgreement model.interpretation
          (morphism.mapTypedSubstitutionTargetContextExact rightSubstitution)
          (morphism.mapSameFormedContext rightData.targetContextExact)
          mappedRightData.targetContextExact rightTargetSame.contextExact
          rightRawTarget rightTargetEnvironment rightReceivedExact
      let rightReverseTargetEnvironmentExact :=
        contextCoherenceReverseReceivedAgreement model.interpretation
          rightTargetSame.contextExact rightTargetActionEnvironment
          rightExposedActionEnvironment rightTargetEnvironmentAtDataExact
      let rightPreTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          (sameFormedTypeSymmetric rightTargetSame)
          rightExposedActionEnvironment rightTargetActionEnvironment
          rightReverseTargetEnvironmentExact
      let rawTargetExact :=
        reductRawTargetAgreementOfExposed morphism model.interpretation
          leftSubstitution rightSubstitution sameSubstitution
          leftRawTarget rightRawTarget leftTargetEnvironment
          rightTargetEnvironment leftReceivedExact rightReceivedExact
          targetEnvironmentExact
      let outerTargetDataEnvironmentExact :=
        model.interpretation.contextCoherencePathAgreement
          (morphism.mapSameFormedContext sameSubstitution.targetExact)
          (morphism.mapSameFormedContext rightData.targetContextExact)
          (morphism.mapSameFormedContext leftData.targetContextExact)
          (morphism.mapSameFormedType sameData.targetExact).contextExact
          leftTargetEnvironment rightTargetEnvironment targetEnvironmentExact
      let outerTargetTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          (morphism.mapSameFormedType sameData.targetExact)
          leftExposedActionEnvironment rightExposedActionEnvironment
          outerTargetDataEnvironmentExact
      let innerTargetDataEnvironmentExact :=
        model.interpretation.contextCoherencePathAgreement
          mappedSame.targetExact mappedRightData.targetContextExact
          mappedLeftData.targetContextExact
          mappedSameData.targetExact.contextExact leftRawTarget rightRawTarget
          rawTargetExact
      let innerTargetTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          mappedSameData.targetExact leftTargetActionEnvironment
          rightTargetActionEnvironment innerTargetDataEnvironmentExact
      let inputSquare :=
        model.interpretation.typeCoherenceAtEnvironmentSquare
          (sameFormedTypeSymmetric leftTargetSame)
          mappedSameData.targetExact
          (morphism.mapSameFormedType sameData.targetExact)
          (sameFormedTypeSymmetric rightTargetSame)
          leftExposedActionEnvironment leftTargetActionEnvironment
          rightExposedActionEnvironment rightTargetActionEnvironment
          leftReverseTargetEnvironmentExact innerTargetDataEnvironmentExact
          outerTargetDataEnvironmentExact rightReverseTargetEnvironmentExact
          leftValue
      let leftAction :=
        model.interpretation.structuralLaws.substituteTypeExact
          mappedLeft mappedLeftData leftSourceEnvironment
          leftRawTarget leftRawRealizes
      let rightAction :=
        model.interpretation.structuralLaws.substituteTypeExact
          mappedRight mappedRightData rightSourceEnvironment
          rightRawTarget rightRawRealizes
      let actionAgreement :=
        model.interpretation.structuralLaws.substituteTypeRespectsSameData
          mappedLeft mappedRight mappedSame mappedLeftData mappedRightData
          mappedSameData leftSourceEnvironment rightSourceEnvironment
          sourceEnvironmentExact leftRawTarget rightRawTarget rawTargetExact
          leftRawRealizes rightRawRealizes (leftPreTransport.forward leftValue)
      let leftResultEnvironmentExact :=
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedType leftData.result).context).transitive
          (model.interpretation.contextCoherenceParallel
            leftResultSame.contextExact ⟨rfl⟩ leftSourceEnvironment)
          (model.interpretation.contextCoherenceRefl
            (morphism.mapFormedType leftData.result).context
            leftSourceEnvironment)
      let rightResultEnvironmentExact :=
        (model.interpretation.ContextEnvironment
          (morphism.mapFormedType rightData.result).context).transitive
          (model.interpretation.contextCoherenceParallel
            rightResultSame.contextExact ⟨rfl⟩ rightSourceEnvironment)
          (model.interpretation.contextCoherenceRefl
            (morphism.mapFormedType rightData.result).context
            rightSourceEnvironment)
      let leftPostTransport :=
        ExactSemanticTransport.compose
          (model.interpretation.typeCoherence mappedLeftData.result
            (morphism.mapFormedType leftData.result) leftResultSame
            leftSourceEnvironment)
          ((model.interpretation.TypeMeaningFamily
            (morphism.mapFormedType leftData.result)).transport
            leftResultEnvironmentExact)
      let rightPostTransport :=
        ExactSemanticTransport.compose
          (model.interpretation.typeCoherence mappedRightData.result
            (morphism.mapFormedType rightData.result) rightResultSame
            rightSourceEnvironment)
          ((model.interpretation.TypeMeaningFamily
            (morphism.mapFormedType rightData.result)).transport
            rightResultEnvironmentExact)
      let outerResultTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          (morphism.mapSameFormedType sameData.resultExact)
          leftSourceEnvironment rightSourceEnvironment sourceEnvironmentExact
      let innerResultTransport :=
        model.interpretation.typeCoherenceAtEnvironment
          mappedSameData.resultExact leftSourceEnvironment
          rightSourceEnvironment sourceEnvironmentExact
      let outputSquare :=
        model.interpretation.typeCoherenceAtEnvironmentSquare
          leftResultSame (morphism.mapSameFormedType sameData.resultExact)
          mappedSameData.resultExact rightResultSame
          leftSourceEnvironment leftSourceEnvironment rightSourceEnvironment
          rightSourceEnvironment leftResultEnvironmentExact
          sourceEnvironmentExact sourceEnvironmentExact
          rightResultEnvironmentExact
          (leftAction.forward (leftPreTransport.forward leftValue))
      exact
        (model.interpretation.TypeMeaning
          (morphism.mapFormedType rightData.result)
          rightSourceEnvironment).transitive outputSquare
          ((model.interpretation.TypeMeaning
            (morphism.mapFormedType rightData.result)
            rightSourceEnvironment).transitive
            (rightPostTransport.forwardRespects actionAgreement)
            (rightPostTransport.forwardRespects
              (rightAction.forwardRespects inputSquare)))
    substituteTermExact := reductSubstituteTermExact morphism model
    substitutionCompositionExact :=
      reductSubstitutionCompositionExact morphism model
  }

def transportDerivationSatisfactionAlongJudgment
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : presentation.Judgment}
    (exact : left = right)
    (derivation : presentation.Derivation left) :
    DerivationSatisfaction interpretation derivation →
      DerivationSatisfaction interpretation
        (TheoryMorphism.transportDerivation exact derivation) := by
  cases exact
  exact id

def transportDerivationSatisfactionBackwardAlongJudgment
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : presentation.Judgment}
    (exact : left = right)
    (derivation : presentation.Derivation left) :
    DerivationSatisfaction interpretation
        (TheoryMorphism.transportDerivation exact derivation) →
      DerivationSatisfaction interpretation derivation := by
  cases exact
  exact id

theorem derivationSatisfactionTransportExact
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    {left right : presentation.Judgment}
    (exact : left = right)
    (derivation : presentation.Derivation left) :
    derivationSatisfaction model
        (TheoryMorphism.transportDerivation exact derivation) =
      transportDerivationSatisfactionAlongJudgment model.interpretation exact
        derivation (derivationSatisfaction model derivation) := by
  cases exact
  rfl

def transportDerivationSatisfactionRuleAgreementAlongJudgment
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : presentation.Judgment}
    (exact : left = right)
    (derivation : presentation.Derivation left)
    (first second : DerivationSatisfaction interpretation derivation) :
    DerivationSatisfactionRuleAgreement interpretation derivation first second →
      DerivationSatisfactionRuleAgreement interpretation
        (TheoryMorphism.transportDerivation exact derivation)
        (transportDerivationSatisfactionAlongJudgment interpretation exact
          derivation first)
        (transportDerivationSatisfactionAlongJudgment interpretation exact
          derivation second) := by
  cases exact
  exact id

def transportDerivationSatisfactionRuleAgreementBackwardAlongJudgment
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : presentation.Judgment}
    (exact : left = right)
    (derivation : presentation.Derivation left)
    (first second : DerivationSatisfaction interpretation derivation) :
    DerivationSatisfactionRuleAgreement interpretation
        (TheoryMorphism.transportDerivation exact derivation)
        (transportDerivationSatisfactionAlongJudgment interpretation exact
          derivation first)
        (transportDerivationSatisfactionAlongJudgment interpretation exact
          derivation second) →
      DerivationSatisfactionRuleAgreement interpretation derivation
        first second := by
  cases exact
  exact id

theorem derivationSatisfactionEqualityBackwardAlongJudgment
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : presentation.Judgment}
    (exact : left = right)
    (derivation : presentation.Derivation left)
    (first second : DerivationSatisfaction interpretation derivation)
    (transportedExact :
      transportDerivationSatisfactionAlongJudgment interpretation exact
          derivation first =
        transportDerivationSatisfactionAlongJudgment interpretation exact
          derivation second) : first = second := by
  cases exact
  exact transportedExact

def reductDerivationSatisfactionOfMappedAtView
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    {judgment : source.Judgment}
    (derivation : source.Derivation judgment)
    (view : ContextualJudgmentView source.judgments judgment)
    (mappedSatisfaction :
      DerivationSatisfaction model.interpretation
        (morphism.toTheoryMorphism.mapDerivation derivation)) :
    DerivationSatisfactionAtView
      (reductInterpretation morphism model) view derivation := by
  cases view with
  | wellFormedContext context =>
      let mapped := morphism.mapWellFormedContextDerivation derivation
      have satisfaction :=
        transportDerivationSatisfactionAlongJudgment model.interpretation
          (morphism.contextualLaws.wellFormedContextExact context)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          mappedSatisfaction
      unfold DerivationSatisfaction at satisfaction
      rw [target.judgmentClassification.classifyWellFormedContextExact]
        at satisfaction
      exact satisfaction

  | wellFormedType context type =>
      let mapped := morphism.mapWellFormedTypeDerivation derivation
      have satisfaction :=
        transportDerivationSatisfactionAlongJudgment model.interpretation
          (morphism.contextualLaws.wellFormedTypeExact context type)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          mappedSatisfaction
      unfold DerivationSatisfaction at satisfaction
      rw [target.judgmentClassification.classifyWellFormedTypeExact]
        at satisfaction
      change model.interpretation.TypeFormation (formedType mapped)
        at satisfaction
      rw [morphism.mapFormedTypeOfDerivation derivation] at satisfaction
      exact satisfaction
  | hasType context term type =>
      let mapped := morphism.mapTypingDerivation derivation
      have satisfaction :=
        transportDerivationSatisfactionAlongJudgment model.interpretation
          (morphism.contextualLaws.typingPreserved context term type)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          mappedSatisfaction
      unfold DerivationSatisfaction at satisfaction
      rw [target.judgmentClassification.classifyHasTypeExact]
        at satisfaction
      intro environment
      let canonical := typedTerm mapped
      let received := morphism.mapTypedTerm (typedTerm derivation)
      let same : SameTypedTerm canonical received :=
        ⟨⟨rfl⟩, .rfl, .rfl⟩
      let environmentTransport :=
        model.interpretation.contextCoherence
          canonical.context received.context same.contextExact
      let canonicalEnvironment := environmentTransport.backward environment
      let canonicalSatisfaction := satisfaction canonicalEnvironment
      let reindexed :=
        termRealizationReindexAtEnvironment model.interpretation same
          canonicalEnvironment environment
          (environmentTransport.backwardForward environment)
          canonicalSatisfaction.2
      exact ⟨reindexed.2.1, reindexed.2.2.1⟩
  | equalType context left right =>
      let mapped := morphism.mapTypeEqualityDerivation derivation
      have satisfaction :=
        transportDerivationSatisfactionAlongJudgment model.interpretation
          (morphism.contextualLaws.typeEqualityPreserved context left right)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          mappedSatisfaction
      unfold DerivationSatisfaction at satisfaction
      rw [target.judgmentClassification.classifyEqualTypeExact]
        at satisfaction
      unfold DerivationSatisfactionAtView at satisfaction
      dsimp [mapped] at satisfaction
      unfold equalTypes at satisfaction
      dsimp [ContextualTheoryMorphism.mapTypeEqualityDerivation] at satisfaction
      rw [← morphism.contextualLaws.leftTypeFormationOfEqualityNatural
        derivation] at satisfaction
      rw [← morphism.contextualLaws.rightTypeFormationOfEqualityNatural
        derivation] at satisfaction
      rw [← morphism.contextualLaws.wellFormedContextOfTypeNatural
        (source.formationInversion.leftTypeFormationOfEquality derivation)]
        at satisfaction
      exact {
        transportAt := satisfaction.transportAt
        forwardNatural := satisfaction.forwardNatural
        backwardNatural := satisfaction.backwardNatural
      }
  | equalTerm context left right type =>
      let mapped := morphism.mapTermEqualityDerivation derivation
      have satisfaction :=
        transportDerivationSatisfactionAlongJudgment model.interpretation
          (morphism.contextualLaws.termEqualityPreserved
            context left right type)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          mappedSatisfaction
      unfold DerivationSatisfaction at satisfaction
      rw [target.judgmentClassification.classifyEqualTermExact]
        at satisfaction
      unfold DerivationSatisfactionAtView at satisfaction
      dsimp [mapped] at satisfaction
      unfold equalTerms at satisfaction
      dsimp [ContextualTheoryMorphism.mapTermEqualityDerivation] at satisfaction
      rw [← morphism.contextualLaws.leftTypingOfTermEqualityNatural
        derivation] at satisfaction
      rw [← morphism.contextualLaws.rightTypingOfTermEqualityNatural
        derivation] at satisfaction
      rw [← morphism.contextualLaws.wellFormedTypeOfTypingNatural
        (source.formationInversion.leftTypingOfTermEquality derivation)]
        at satisfaction
      rw [← morphism.contextualLaws.wellFormedContextOfTypingNatural
        (source.formationInversion.leftTypingOfTermEquality derivation)]
        at satisfaction
      exact satisfaction

def reductDerivationSatisfactionOfMapped
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    {judgment : source.Judgment}
    (derivation : source.Derivation judgment)
    (mappedSatisfaction :
      DerivationSatisfaction model.interpretation
        (morphism.toTheoryMorphism.mapDerivation derivation)) :
    DerivationSatisfaction (reductInterpretation morphism model) derivation :=
  reductDerivationSatisfactionOfMappedAtView morphism model derivation
    (source.judgmentClassification.classifyJudgment judgment)
    mappedSatisfaction

def reductDerivationSatisfactionRuleAgreementOfMappedAtView
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    {judgment : source.Judgment}
    (derivation : source.Derivation judgment)
    (view : ContextualJudgmentView source.judgments judgment)
    (first second :
      DerivationSatisfaction model.interpretation
        (morphism.toTheoryMorphism.mapDerivation derivation))
    (exact :
      DerivationSatisfactionRuleAgreement model.interpretation
        (morphism.toTheoryMorphism.mapDerivation derivation) first second) :
    DerivationSatisfactionRuleAgreementAtView
      (reductInterpretation morphism model) view derivation
      (reductDerivationSatisfactionOfMappedAtView morphism model derivation
        view first)
      (reductDerivationSatisfactionOfMappedAtView morphism model derivation
        view second) := by
  cases view with
  | wellFormedContext context =>
      let judgmentExact :=
        morphism.contextualLaws.wellFormedContextExact context
      have transportedAgreement :=
        transportDerivationSatisfactionRuleAgreementAlongJudgment
          model.interpretation judgmentExact
          (morphism.toTheoryMorphism.mapDerivation derivation)
          first second exact
      have transportedEquality :=
        derivationSatisfactionEqualityOfRuleAgreement model.interpretation
          (.wellFormedContext (morphism.mapContext context))
          (target.judgmentClassification.classifyWellFormedContextExact
            (morphism.mapContext context))
          (.wellFormedContext (morphism.mapContext context))
          (TheoryMorphism.transportDerivation judgmentExact
            (morphism.toTheoryMorphism.mapDerivation derivation))
          (transportDerivationSatisfactionAlongJudgment model.interpretation
            judgmentExact (morphism.toTheoryMorphism.mapDerivation derivation)
            first)
          (transportDerivationSatisfactionAlongJudgment model.interpretation
            judgmentExact (morphism.toTheoryMorphism.mapDerivation derivation)
            second)
          transportedAgreement
      have firstSecond :=
        derivationSatisfactionEqualityBackwardAlongJudgment
          model.interpretation judgmentExact
          (morphism.toTheoryMorphism.mapDerivation derivation)
          first second transportedEquality
      cases firstSecond
      exact .reflexive
  | wellFormedType context type =>
      let judgmentExact :=
        morphism.contextualLaws.wellFormedTypeExact context type
      have transportedAgreement :=
        transportDerivationSatisfactionRuleAgreementAlongJudgment
          model.interpretation judgmentExact
          (morphism.toTheoryMorphism.mapDerivation derivation)
          first second exact
      have transportedEquality :=
        derivationSatisfactionEqualityOfRuleAgreement model.interpretation
          (.wellFormedType (morphism.mapContext context)
            (morphism.mapType type))
          (target.judgmentClassification.classifyWellFormedTypeExact
            (morphism.mapContext context) (morphism.mapType type))
          (.wellFormedType (morphism.mapContext context)
            (morphism.mapType type))
          (TheoryMorphism.transportDerivation judgmentExact
            (morphism.toTheoryMorphism.mapDerivation derivation))
          (transportDerivationSatisfactionAlongJudgment model.interpretation
            judgmentExact (morphism.toTheoryMorphism.mapDerivation derivation)
            first)
          (transportDerivationSatisfactionAlongJudgment model.interpretation
            judgmentExact (morphism.toTheoryMorphism.mapDerivation derivation)
            second)
          transportedAgreement
      have firstSecond :=
        derivationSatisfactionEqualityBackwardAlongJudgment
          model.interpretation judgmentExact
          (morphism.toTheoryMorphism.mapDerivation derivation)
          first second transportedEquality
      cases firstSecond
      exact .reflexive
  | hasType context term type =>
      intro environment
      exact
        (reductInterpretation morphism model).termRealizationFunctional
          (typedTerm derivation) environment
          ((reductDerivationSatisfactionOfMappedAtView morphism model derivation
            (.hasType context term type) first environment).2)
          ((reductDerivationSatisfactionOfMappedAtView morphism model derivation
            (.hasType context term type) second environment).2)
  | equalType context left right =>
      let judgmentExact :=
        morphism.contextualLaws.typeEqualityPreserved context left right
      have transportedAgreement :=
        transportDerivationSatisfactionRuleAgreementAlongJudgment
          model.interpretation judgmentExact
          (morphism.toTheoryMorphism.mapDerivation derivation)
          first second exact
      have transportedEquality :=
        derivationSatisfactionEqualityOfRuleAgreement model.interpretation
          (.equalType (morphism.mapContext context)
            (morphism.mapType left) (morphism.mapType right))
          (target.judgmentClassification.classifyEqualTypeExact
            (morphism.mapContext context) (morphism.mapType left)
            (morphism.mapType right))
          (.equalType (morphism.mapContext context)
            (morphism.mapType left) (morphism.mapType right))
          (TheoryMorphism.transportDerivation judgmentExact
            (morphism.toTheoryMorphism.mapDerivation derivation))
          (transportDerivationSatisfactionAlongJudgment model.interpretation
            judgmentExact (morphism.toTheoryMorphism.mapDerivation derivation)
            first)
          (transportDerivationSatisfactionAlongJudgment model.interpretation
            judgmentExact (morphism.toTheoryMorphism.mapDerivation derivation)
            second)
          transportedAgreement
      have firstSecond :=
        derivationSatisfactionEqualityBackwardAlongJudgment
          model.interpretation judgmentExact
          (morphism.toTheoryMorphism.mapDerivation derivation)
          first second transportedEquality
      cases firstSecond
      exact .reflexive
  | equalTerm context left right type =>
      intro environment
      constructor
      · exact
          (reductInterpretation morphism model).termRealizationFunctional
            (equalTerms derivation).left environment
            ((reductDerivationSatisfactionOfMappedAtView morphism model
              derivation (.equalTerm context left right type)
              first environment).2.2.1)
            ((reductDerivationSatisfactionOfMappedAtView morphism model
              derivation (.equalTerm context left right type)
              second environment).2.2.1)
      · exact
          (reductInterpretation morphism model).termRealizationFunctional
            (equalTerms derivation).right environment
            ((reductDerivationSatisfactionOfMappedAtView morphism model
              derivation (.equalTerm context left right type)
              first environment).2.2.2.1)
            ((reductDerivationSatisfactionOfMappedAtView morphism model
              derivation (.equalTerm context left right type)
              second environment).2.2.2.1)

def reductDerivationSatisfactionRuleAgreementOfMapped
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    {judgment : source.Judgment}
    (derivation : source.Derivation judgment)
    (first second :
      DerivationSatisfaction model.interpretation
        (morphism.toTheoryMorphism.mapDerivation derivation))
    (exact :
      DerivationSatisfactionRuleAgreement model.interpretation
        (morphism.toTheoryMorphism.mapDerivation derivation) first second) :
    DerivationSatisfactionRuleAgreement
      (reductInterpretation morphism model) derivation
      (reductDerivationSatisfactionOfMapped morphism model derivation first)
      (reductDerivationSatisfactionOfMapped morphism model derivation second) :=
  reductDerivationSatisfactionRuleAgreementOfMappedAtView morphism model
    derivation (source.judgmentClassification.classifyJudgment judgment)
    first second exact

def liftReductDerivationSatisfaction
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    {judgment : source.Judgment}
    (derivation : source.Derivation judgment) :
    DerivationSatisfaction (reductInterpretation morphism model) derivation →
      DerivationSatisfaction model.interpretation
        (morphism.toTheoryMorphism.mapDerivation derivation) := by
  intro satisfaction
  unfold DerivationSatisfaction
  generalize viewExact :
    source.judgmentClassification.classifyJudgment judgment = view
  cases view with
  | wellFormedContext context =>
      let mapped := morphism.mapWellFormedContextDerivation derivation
      have specialized :
          DerivationSatisfaction model.interpretation mapped := by
        unfold DerivationSatisfaction
        rw [target.judgmentClassification.classifyWellFormedContextExact]
        unfold DerivationSatisfaction at satisfaction
        rw [source.judgmentClassification.classifyWellFormedContextExact]
          at satisfaction
        exact satisfaction
      exact
        transportDerivationSatisfactionBackwardAlongJudgment
          model.interpretation
          (morphism.contextualLaws.wellFormedContextExact context)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          specialized

  | wellFormedType context type =>
      let mapped := morphism.mapWellFormedTypeDerivation derivation
      have specialized :
          DerivationSatisfaction model.interpretation mapped := by
        unfold DerivationSatisfaction
        rw [target.judgmentClassification.classifyWellFormedTypeExact]
        change model.interpretation.TypeFormation (formedType mapped)
        rw [morphism.mapFormedTypeOfDerivation derivation]
        unfold DerivationSatisfaction at satisfaction
        rw [source.judgmentClassification.classifyWellFormedTypeExact]
          at satisfaction
        exact satisfaction
      exact
        transportDerivationSatisfactionBackwardAlongJudgment
          model.interpretation
          (morphism.contextualLaws.wellFormedTypeExact context type)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          specialized
  | hasType context term type =>
      let mapped := morphism.mapTypingDerivation derivation
      have specialized :
          DerivationSatisfaction model.interpretation mapped := by
        unfold DerivationSatisfaction
        rw [target.judgmentClassification.classifyHasTypeExact]
        intro canonicalEnvironment
        let canonical := typedTerm mapped
        let received := morphism.mapTypedTerm (typedTerm derivation)
        let same : SameTypedTerm canonical received :=
          ⟨⟨rfl⟩, .rfl, .rfl⟩
        let environmentTransport :=
          model.interpretation.contextCoherence
            canonical.context received.context same.contextExact
        let receivedEnvironment :=
          environmentTransport.forward canonicalEnvironment
        unfold DerivationSatisfaction at satisfaction
        rw [source.judgmentClassification.classifyHasTypeExact]
          at satisfaction
        let receivedSatisfaction := satisfaction receivedEnvironment
        let environmentExact :=
          contextCoherenceReverseReceivedAgreement model.interpretation
            same.contextExact canonicalEnvironment receivedEnvironment
            ((model.interpretation.ContextEnvironment received.context).reflexive
              receivedEnvironment)
        let reindexed :=
          termRealizationReindexAtEnvironment model.interpretation
            (sameTypedTermSymmetric same)
            receivedEnvironment canonicalEnvironment environmentExact
            receivedSatisfaction.2
        exact ⟨reindexed.2.1, reindexed.2.2.1⟩
      exact
        transportDerivationSatisfactionBackwardAlongJudgment
          model.interpretation
          (morphism.contextualLaws.typingPreserved context term type)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          specialized
  | equalType context left right =>
      let mapped := morphism.mapTypeEqualityDerivation derivation
      unfold DerivationSatisfaction at satisfaction
      rw [source.judgmentClassification.classifyEqualTypeExact]
        at satisfaction
      have specialized :
          DerivationSatisfaction model.interpretation mapped := by
        unfold DerivationSatisfaction
        rw [target.judgmentClassification.classifyEqualTypeExact]
        unfold DerivationSatisfactionAtView
        dsimp [mapped]
        unfold equalTypes
        dsimp [ContextualTheoryMorphism.mapTypeEqualityDerivation]
        rw [← morphism.contextualLaws.leftTypeFormationOfEqualityNatural
          derivation]
        rw [← morphism.contextualLaws.rightTypeFormationOfEqualityNatural
          derivation]
        rw [← morphism.contextualLaws.wellFormedContextOfTypeNatural
          (source.formationInversion.leftTypeFormationOfEquality derivation)]
        exact {
          transportAt := satisfaction.transportAt
          forwardNatural := satisfaction.forwardNatural
          backwardNatural := satisfaction.backwardNatural
        }
      exact
        transportDerivationSatisfactionBackwardAlongJudgment
          model.interpretation
          (morphism.contextualLaws.typeEqualityPreserved context left right)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          specialized
  | equalTerm context left right type =>
      let mapped := morphism.mapTermEqualityDerivation derivation
      unfold DerivationSatisfaction at satisfaction
      rw [source.judgmentClassification.classifyEqualTermExact]
        at satisfaction
      have specialized :
          DerivationSatisfaction model.interpretation mapped := by
        unfold DerivationSatisfaction
        rw [target.judgmentClassification.classifyEqualTermExact]
        unfold DerivationSatisfactionAtView
        dsimp [mapped]
        unfold equalTerms
        dsimp [ContextualTheoryMorphism.mapTermEqualityDerivation]
        rw [← morphism.contextualLaws.leftTypingOfTermEqualityNatural
          derivation]
        rw [← morphism.contextualLaws.rightTypingOfTermEqualityNatural
          derivation]
        rw [← morphism.contextualLaws.wellFormedTypeOfTypingNatural
          (source.formationInversion.leftTypingOfTermEquality derivation)]
        rw [← morphism.contextualLaws.wellFormedContextOfTypingNatural
          (source.formationInversion.leftTypingOfTermEquality derivation)]
        exact satisfaction
      exact
        transportDerivationSatisfactionBackwardAlongJudgment
          model.interpretation
          (morphism.contextualLaws.termEqualityPreserved
            context left right type)
          (morphism.toTheoryMorphism.mapDerivation derivation)
          specialized

def liftReductDerivationSatisfactionRuleAgreement
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    {judgment : source.Judgment}
    (derivation : source.Derivation judgment)
    (first second :
      DerivationSatisfaction (reductInterpretation morphism model) derivation)
    (exact :
      DerivationSatisfactionRuleAgreement
        (reductInterpretation morphism model) derivation first second) :
    DerivationSatisfactionRuleAgreement model.interpretation
      (morphism.toTheoryMorphism.mapDerivation derivation)
      (liftReductDerivationSatisfaction morphism model derivation first)
      (liftReductDerivationSatisfaction morphism model derivation second) := by
  generalize viewExact :
    source.judgmentClassification.classifyJudgment judgment = view
  cases view with
  | wellFormedContext context =>
      have firstSecond :=
        derivationSatisfactionEqualityOfRuleAgreement
          (reductInterpretation morphism model)
          (.wellFormedContext context)
          (source.judgmentClassification.classifyWellFormedContextExact context)
          (.wellFormedContext context) derivation first second exact
      cases firstSecond
      let judgmentExact :=
        morphism.contextualLaws.wellFormedContextExact context
      apply transportDerivationSatisfactionRuleAgreementBackwardAlongJudgment
        model.interpretation judgmentExact
        (morphism.toTheoryMorphism.mapDerivation derivation)
      apply derivationSatisfactionRuleAgreementOfAtViewExact
        model.interpretation
        (.wellFormedContext (morphism.mapContext context))
        (target.judgmentClassification.classifyWellFormedContextExact
          (morphism.mapContext context))
      exact .reflexive
  | wellFormedType context type =>
      have firstSecond :=
        derivationSatisfactionEqualityOfRuleAgreement
          (reductInterpretation morphism model)
          (.wellFormedType context type)
          (source.judgmentClassification.classifyWellFormedTypeExact
            context type)
          (.wellFormedType context type) derivation first second exact
      cases firstSecond
      let judgmentExact :=
        morphism.contextualLaws.wellFormedTypeExact context type
      apply transportDerivationSatisfactionRuleAgreementBackwardAlongJudgment
        model.interpretation judgmentExact
        (morphism.toTheoryMorphism.mapDerivation derivation)
      apply derivationSatisfactionRuleAgreementOfAtViewExact
        model.interpretation
        (.wellFormedType (morphism.mapContext context) (morphism.mapType type))
        (target.judgmentClassification.classifyWellFormedTypeExact
          (morphism.mapContext context) (morphism.mapType type))
      exact .reflexive
  | hasType context term type =>
      let judgmentExact :=
        morphism.contextualLaws.typingPreserved context term type
      apply transportDerivationSatisfactionRuleAgreementBackwardAlongJudgment
        model.interpretation judgmentExact
        (morphism.toTheoryMorphism.mapDerivation derivation)
      apply derivationSatisfactionRuleAgreementOfAtViewExact
        model.interpretation
        (.hasType (morphism.mapContext context) (morphism.mapTerm term)
          (morphism.mapType type))
        (target.judgmentClassification.classifyHasTypeExact
          (morphism.mapContext context) (morphism.mapTerm term)
          (morphism.mapType type))
      intro environment
      exact
        model.interpretation.termRealizationFunctional
          (typedTerm (TheoryMorphism.transportDerivation judgmentExact
            (morphism.toTheoryMorphism.mapDerivation derivation)))
          environment
          ((derivationSatisfactionAtViewOfExact model.interpretation
            (.hasType (morphism.mapContext context) (morphism.mapTerm term)
              (morphism.mapType type))
            (target.judgmentClassification.classifyHasTypeExact
              (morphism.mapContext context) (morphism.mapTerm term)
              (morphism.mapType type))
            (TheoryMorphism.transportDerivation judgmentExact
              (morphism.toTheoryMorphism.mapDerivation derivation))
            (transportDerivationSatisfactionAlongJudgment model.interpretation
              judgmentExact (morphism.toTheoryMorphism.mapDerivation derivation)
              (liftReductDerivationSatisfaction morphism model derivation first))
            environment).2)
          ((derivationSatisfactionAtViewOfExact model.interpretation
            (.hasType (morphism.mapContext context) (morphism.mapTerm term)
              (morphism.mapType type))
            (target.judgmentClassification.classifyHasTypeExact
              (morphism.mapContext context) (morphism.mapTerm term)
              (morphism.mapType type))
            (TheoryMorphism.transportDerivation judgmentExact
              (morphism.toTheoryMorphism.mapDerivation derivation))
            (transportDerivationSatisfactionAlongJudgment model.interpretation
              judgmentExact (morphism.toTheoryMorphism.mapDerivation derivation)
              (liftReductDerivationSatisfaction morphism model derivation second))
            environment).2)
  | equalType context left right =>
      have firstSecond :=
        derivationSatisfactionEqualityOfRuleAgreement
          (reductInterpretation morphism model)
          (.equalType context left right)
          (source.judgmentClassification.classifyEqualTypeExact
            context left right)
          (.equalType context left right) derivation first second exact
      cases firstSecond
      let judgmentExact :=
        morphism.contextualLaws.typeEqualityPreserved context left right
      apply transportDerivationSatisfactionRuleAgreementBackwardAlongJudgment
        model.interpretation judgmentExact
        (morphism.toTheoryMorphism.mapDerivation derivation)
      apply derivationSatisfactionRuleAgreementOfAtViewExact
        model.interpretation
        (.equalType (morphism.mapContext context) (morphism.mapType left)
          (morphism.mapType right))
        (target.judgmentClassification.classifyEqualTypeExact
          (morphism.mapContext context) (morphism.mapType left)
          (morphism.mapType right))
      exact .reflexive
  | equalTerm context left right type =>
      let judgmentExact :=
        morphism.contextualLaws.termEqualityPreserved context left right type
      apply transportDerivationSatisfactionRuleAgreementBackwardAlongJudgment
        model.interpretation judgmentExact
        (morphism.toTheoryMorphism.mapDerivation derivation)
      apply derivationSatisfactionRuleAgreementOfAtViewExact
        model.interpretation
        (.equalTerm (morphism.mapContext context) (morphism.mapTerm left)
          (morphism.mapTerm right) (morphism.mapType type))
        (target.judgmentClassification.classifyEqualTermExact
          (morphism.mapContext context) (morphism.mapTerm left)
          (morphism.mapTerm right) (morphism.mapType type))
      intro environment
      constructor
      · exact
          model.interpretation.termRealizationFunctional
            (equalTerms (TheoryMorphism.transportDerivation judgmentExact
              (morphism.toTheoryMorphism.mapDerivation derivation))).left
            environment
            ((derivationSatisfactionAtViewOfExact model.interpretation
              (.equalTerm (morphism.mapContext context) (morphism.mapTerm left)
                (morphism.mapTerm right) (morphism.mapType type))
              (target.judgmentClassification.classifyEqualTermExact
                (morphism.mapContext context) (morphism.mapTerm left)
                (morphism.mapTerm right) (morphism.mapType type))
              (TheoryMorphism.transportDerivation judgmentExact
                (morphism.toTheoryMorphism.mapDerivation derivation))
              (transportDerivationSatisfactionAlongJudgment
                model.interpretation judgmentExact
                (morphism.toTheoryMorphism.mapDerivation derivation)
                (liftReductDerivationSatisfaction morphism model derivation first))
              environment).2.2.1)
            ((derivationSatisfactionAtViewOfExact model.interpretation
              (.equalTerm (morphism.mapContext context) (morphism.mapTerm left)
                (morphism.mapTerm right) (morphism.mapType type))
              (target.judgmentClassification.classifyEqualTermExact
                (morphism.mapContext context) (morphism.mapTerm left)
                (morphism.mapTerm right) (morphism.mapType type))
              (TheoryMorphism.transportDerivation judgmentExact
                (morphism.toTheoryMorphism.mapDerivation derivation))
              (transportDerivationSatisfactionAlongJudgment
                model.interpretation judgmentExact
                (morphism.toTheoryMorphism.mapDerivation derivation)
                (liftReductDerivationSatisfaction morphism model derivation second))
              environment).2.2.1)
      · exact
          model.interpretation.termRealizationFunctional
            (equalTerms (TheoryMorphism.transportDerivation judgmentExact
              (morphism.toTheoryMorphism.mapDerivation derivation))).right
            environment
            ((derivationSatisfactionAtViewOfExact model.interpretation
              (.equalTerm (morphism.mapContext context) (morphism.mapTerm left)
                (morphism.mapTerm right) (morphism.mapType type))
              (target.judgmentClassification.classifyEqualTermExact
                (morphism.mapContext context) (morphism.mapTerm left)
                (morphism.mapTerm right) (morphism.mapType type))
              (TheoryMorphism.transportDerivation judgmentExact
                (morphism.toTheoryMorphism.mapDerivation derivation))
              (transportDerivationSatisfactionAlongJudgment
                model.interpretation judgmentExact
                (morphism.toTheoryMorphism.mapDerivation derivation)
                (liftReductDerivationSatisfaction morphism model derivation first))
              environment).2.2.2.1)
            ((derivationSatisfactionAtViewOfExact model.interpretation
              (.equalTerm (morphism.mapContext context) (morphism.mapTerm left)
                (morphism.mapTerm right) (morphism.mapType type))
              (target.judgmentClassification.classifyEqualTermExact
                (morphism.mapContext context) (morphism.mapTerm left)
                (morphism.mapTerm right) (morphism.mapType type))
              (TheoryMorphism.transportDerivation judgmentExact
                (morphism.toTheoryMorphism.mapDerivation derivation))
              (transportDerivationSatisfactionAlongJudgment
                model.interpretation judgmentExact
                (morphism.toTheoryMorphism.mapDerivation derivation)
                (liftReductDerivationSatisfaction morphism model derivation second))
              environment).2.2.2.1)

def transportSatisfactionDerivationListAlongJudgments
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : List presentation.Judgment}
    (exact : left = right)
    (derivations : presentation.DerivationList left) :
    SatisfactionDerivationList interpretation derivations →
      SatisfactionDerivationList interpretation
        (CheckedRuleSystem.DerivationList.transport
          (system := presentation.ruleSystem) exact derivations) := by
  cases exact
  exact id

def transportSatisfactionDerivationListRuleAgreementAlongJudgments
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {left right : List presentation.Judgment}
    (exact : left = right)
    (derivations : presentation.DerivationList left)
    (first second : SatisfactionDerivationList interpretation derivations) :
    SatisfactionDerivationListRuleAgreement interpretation derivations
        first second →
      SatisfactionDerivationListRuleAgreement interpretation
        (CheckedRuleSystem.DerivationList.transport
          (system := presentation.ruleSystem) exact derivations)
        (transportSatisfactionDerivationListAlongJudgments interpretation exact
          derivations first)
        (transportSatisfactionDerivationListAlongJudgments interpretation exact
          derivations second) := by
  cases exact
  exact id

def liftReductDerivationListSatisfaction
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target) :
    {judgments : List source.Judgment} →
    (derivations : source.DerivationList judgments) →
    SatisfactionDerivationList
        (reductInterpretation morphism model) derivations →
      SatisfactionDerivationList model.interpretation
        (morphism.toTheoryMorphism.mapDerivationList derivations)
  | _, .nil => fun satisfaction => satisfaction
  | _, .cons head tail => fun satisfaction =>
      (liftReductDerivationSatisfaction morphism model head satisfaction.1,
        liftReductDerivationListSatisfaction morphism model tail satisfaction.2)

def liftReductDerivationListRuleAgreement
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target) :
    {judgments : List source.Judgment} →
    (derivations : source.DerivationList judgments) →
    (first second : SatisfactionDerivationList
      (reductInterpretation morphism model) derivations) →
    SatisfactionDerivationListRuleAgreement
        (reductInterpretation morphism model) derivations first second →
      SatisfactionDerivationListRuleAgreement model.interpretation
        (morphism.toTheoryMorphism.mapDerivationList derivations)
        (liftReductDerivationListSatisfaction morphism model derivations first)
        (liftReductDerivationListSatisfaction morphism model derivations second)
  | _, .nil => fun _ _ exact => exact
  | _, .cons head tail => fun first second exact =>
      (liftReductDerivationSatisfactionRuleAgreement morphism model head
          first.1 second.1 exact.1,
        liftReductDerivationListRuleAgreement morphism model tail
          first.2 second.2 exact.2)

def reductDerivationSatisfaction
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    {judgment : source.Judgment}
    (derivation : source.Derivation judgment) :
    DerivationSatisfaction (reductInterpretation morphism model) derivation :=
  reductDerivationSatisfactionOfMapped morphism model derivation
    (derivationSatisfaction model
      (morphism.toTheoryMorphism.mapDerivation derivation))

def modelReduct
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target) : Model.{v} source where
  interpretation := reductInterpretation morphism model
  satisfaction := {
    ruleSound := fun rule premises premiseSatisfaction => by
      let mappedPremises :=
        morphism.toTheoryMorphism.mapDerivationList premises
      let liftedPremiseSatisfaction :=
        liftReductDerivationListSatisfaction morphism model premises
          premiseSatisfaction
      let transportedPremises :=
        CheckedRuleSystem.DerivationList.transport
          (system := target.ruleSystem)
          (morphism.toTheoryMorphism.premisesExact rule) mappedPremises
      let transportedPremiseSatisfaction :=
        transportSatisfactionDerivationListAlongJudgments
          model.interpretation
          (morphism.toTheoryMorphism.premisesExact rule) mappedPremises
          liftedPremiseSatisfaction
      let targetSatisfaction :=
        model.satisfaction.ruleSound
          (morphism.toTheoryMorphism.mapRule rule) transportedPremises
          transportedPremiseSatisfaction
      let mappedSatisfaction :=
        transportDerivationSatisfactionAlongJudgment model.interpretation
          (morphism.toTheoryMorphism.conclusionExact rule).symm
          (.apply (morphism.toTheoryMorphism.mapRule rule)
            transportedPremises) targetSatisfaction
      exact
        reductDerivationSatisfactionOfMapped morphism model
          (.apply rule premises) mappedSatisfaction
    ruleSoundRespectsAgreement :=
      fun rule premises first second => by
        let mappedPremises :=
          morphism.toTheoryMorphism.mapDerivationList premises
        let liftedFirst :=
          liftReductDerivationListSatisfaction morphism model premises first
        let liftedSecond :=
          liftReductDerivationListSatisfaction morphism model premises second
        let transportedPremises :=
          CheckedRuleSystem.DerivationList.transport
            (system := target.ruleSystem)
            (morphism.toTheoryMorphism.premisesExact rule) mappedPremises
        let transportedFirst :=
          transportSatisfactionDerivationListAlongJudgments
            model.interpretation
            (morphism.toTheoryMorphism.premisesExact rule) mappedPremises
            liftedFirst
        let transportedSecond :=
          transportSatisfactionDerivationListAlongJudgments
            model.interpretation
            (morphism.toTheoryMorphism.premisesExact rule) mappedPremises
            liftedSecond
        let targetAgreement :=
          model.satisfaction.ruleSoundRespectsAgreement
            (morphism.toTheoryMorphism.mapRule rule) transportedPremises
            transportedFirst transportedSecond
        let targetFirst :=
          model.satisfaction.ruleSound
            (morphism.toTheoryMorphism.mapRule rule) transportedPremises
            transportedFirst
        let targetSecond :=
          model.satisfaction.ruleSound
            (morphism.toTheoryMorphism.mapRule rule) transportedPremises
            transportedSecond
        let mappedFirst :=
          transportDerivationSatisfactionAlongJudgment model.interpretation
            (morphism.toTheoryMorphism.conclusionExact rule).symm
            (.apply (morphism.toTheoryMorphism.mapRule rule)
              transportedPremises) targetFirst
        let mappedSecond :=
          transportDerivationSatisfactionAlongJudgment model.interpretation
            (morphism.toTheoryMorphism.conclusionExact rule).symm
            (.apply (morphism.toTheoryMorphism.mapRule rule)
              transportedPremises) targetSecond
        let mappedAgreement :=
          transportDerivationSatisfactionRuleAgreementAlongJudgment
            model.interpretation
            (morphism.toTheoryMorphism.conclusionExact rule).symm
            (.apply (morphism.toTheoryMorphism.mapRule rule)
              transportedPremises)
            targetFirst targetSecond targetAgreement
        exact
          reductDerivationSatisfactionRuleAgreementOfMapped morphism model
            (.apply rule premises) mappedFirst mappedSecond mappedAgreement
  }

def modelReductCanonicalRuleAgreement
    {source target : ContextualPresentation}
    (morphism : ContextualTheoryMorphism source target)
    (model : Model.{v} target)
    {judgment : source.Judgment}
    (derivation : source.Derivation judgment) :
    DerivationSatisfactionRuleAgreement
      (reductInterpretation morphism model) derivation
      (reductDerivationSatisfaction morphism model derivation)
      (derivationSatisfaction (modelReduct morphism model) derivation) := by
  cases derivation with
  | apply rule premises =>
      let mappedPremises :=
        morphism.toTheoryMorphism.mapDerivationList premises
      let transportedPremises :=
        CheckedRuleSystem.DerivationList.transport
          (system := target.ruleSystem)
          (morphism.toTheoryMorphism.premisesExact rule) mappedPremises
      let canonicalTargetPremises :=
        derivationListSatisfaction model transportedPremises
      let canonicalSourcePremises :=
        derivationListSatisfaction (modelReduct morphism model) premises
      let liftedSourcePremises :=
        liftReductDerivationListSatisfaction morphism model premises
          canonicalSourcePremises
      let transportedLiftedSourcePremises :=
        transportSatisfactionDerivationListAlongJudgments model.interpretation
          (morphism.toTheoryMorphism.premisesExact rule) mappedPremises
          liftedSourcePremises
      let targetAgreement :=
        model.satisfaction.ruleSoundRespectsAgreement
          (morphism.toTheoryMorphism.mapRule rule) transportedPremises
          canonicalTargetPremises transportedLiftedSourcePremises
      let targetCanonical :=
        model.satisfaction.ruleSound
          (morphism.toTheoryMorphism.mapRule rule) transportedPremises
          canonicalTargetPremises
      let targetLifted :=
        model.satisfaction.ruleSound
          (morphism.toTheoryMorphism.mapRule rule) transportedPremises
          transportedLiftedSourcePremises
      let mappedCanonical :=
        transportDerivationSatisfactionAlongJudgment model.interpretation
          (morphism.toTheoryMorphism.conclusionExact rule).symm
          (.apply (morphism.toTheoryMorphism.mapRule rule)
            transportedPremises) targetCanonical
      let mappedLifted :=
        transportDerivationSatisfactionAlongJudgment model.interpretation
          (morphism.toTheoryMorphism.conclusionExact rule).symm
          (.apply (morphism.toTheoryMorphism.mapRule rule)
            transportedPremises) targetLifted
      let mappedAgreement :=
        transportDerivationSatisfactionRuleAgreementAlongJudgment
          model.interpretation
          (morphism.toTheoryMorphism.conclusionExact rule).symm
          (.apply (morphism.toTheoryMorphism.mapRule rule)
            transportedPremises)
          targetCanonical targetLifted targetAgreement
      have mappedCanonicalExact :
          derivationSatisfaction model
              (morphism.toTheoryMorphism.mapDerivation (.apply rule premises)) =
            mappedCanonical := by
        change derivationSatisfaction model
            (TheoryMorphism.transportDerivation
              (morphism.toTheoryMorphism.conclusionExact rule).symm
              (.apply (morphism.toTheoryMorphism.mapRule rule)
                transportedPremises)) = mappedCanonical
        have transportedExact :=
          derivationSatisfactionTransportExact model
            (morphism.toTheoryMorphism.conclusionExact rule).symm
            (.apply (morphism.toTheoryMorphism.mapRule rule)
              transportedPremises)
        have appliedExact :
            derivationSatisfaction model
                (.apply (morphism.toTheoryMorphism.mapRule rule)
                  transportedPremises) =
              targetCanonical := by
          rfl
        exact transportedExact.trans
          (congrArg
            (transportDerivationSatisfactionAlongJudgment model.interpretation
              (morphism.toTheoryMorphism.conclusionExact rule).symm
              (.apply (morphism.toTheoryMorphism.mapRule rule)
                transportedPremises)) appliedExact)
      have reducedCanonicalExact :
          derivationSatisfaction (modelReduct morphism model)
              (.apply rule premises) =
            reductDerivationSatisfactionOfMapped morphism model
              (.apply rule premises) mappedLifted := by
        rfl
      unfold reductDerivationSatisfaction
      rw [mappedCanonicalExact, reducedCanonicalExact]
      exact
        reductDerivationSatisfactionRuleAgreementOfMapped morphism model
          (.apply rule premises) mappedCanonical mappedLifted mappedAgreement

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualTheoryMorphism.mapFormedContext
#print axioms ContextualTheoryMorphism.mapWellFormedContextDerivation
#print axioms ContextualTheoryMorphism.mapWellFormedTypeDerivation
#print axioms ContextualTheoryMorphism.mapTypingDerivation
#print axioms ContextualTheoryMorphism.mapTypeEqualityDerivation
#print axioms ContextualTheoryMorphism.mapTermEqualityDerivation
#print axioms ContextualTheoryMorphism.mapFormedType
#print axioms ContextualTheoryMorphism.mapTypedTerm
#print axioms ContextualTheoryMorphism.mapFormedTypeOfDerivation
#print axioms ContextualTheoryMorphism.mapEqualTypesLeftOfDerivation
#print axioms ContextualTheoryMorphism.mapEqualTypesContextOfDerivation
#print axioms ContextualTheoryMorphism.mapEqualTypesRightOfDerivation
#print axioms ContextualTheoryMorphism.mapEqualTermsTypeOfDerivation
#print axioms ContextualTheoryMorphism.mapEqualTermsContextOfDerivation
#print axioms ContextualTheoryMorphism.mapEqualTermsLeftOfDerivation
#print axioms ContextualTheoryMorphism.mapEqualTermsRightOfDerivation
#print axioms ContextualTheoryMorphism.mapTypeHEq
#print axioms ContextualTheoryMorphism.mapTermHEq
#print axioms ContextualTheoryMorphism.mapSameFormedContext
#print axioms ContextualTheoryMorphism.mapSameFormedType
#print axioms ContextualTheoryMorphism.mapSameTypedTerm
#print axioms ContextualTheoryMorphism.mappedSubstitutionTarget
#print axioms ContextualTheoryMorphism.mapTypedSubstitutionReceipt
#print axioms ContextualTheoryMorphism.mapTypedSubstitution
#print axioms ContextualTheoryMorphism.mapTypedSubstitutionTargetExact
#print axioms ContextualTheoryMorphism.mapTypedSubstitutionTargetContextExact
#print axioms ContextualTheoryMorphism.mapSameTypedSubstitution
#print axioms ContextualTheoryMorphism.mapTypedRenamingData
#print axioms ContextualTheoryMorphism.mapSameTypedRenamingData
#print axioms ContextualTheoryMorphism.mapRenamedFormedTypeData
#print axioms ContextualTheoryMorphism.mapRenamedTypedTermData
#print axioms ContextualTheoryMorphism.mapSubstitutedFormedTypeData
#print axioms ContextualTheoryMorphism.mapSubstitutedTypedTermData
#print axioms ContextualTheoryMorphism.mapRenamedFormedTypeTargetSame
#print axioms ContextualTheoryMorphism.mapRenamedFormedTypeResultSame
#print axioms ContextualTheoryMorphism.mapRenamedTypedTermTargetSame
#print axioms ContextualTheoryMorphism.mapRenamedTypedTermResultSame
#print axioms ContextualTheoryMorphism.mapSubstitutedFormedTypeTargetSame
#print axioms ContextualTheoryMorphism.mapSubstitutedFormedTypeResultSame
#print axioms ContextualTheoryMorphism.mapSubstitutedTypedTermTargetSame
#print axioms ContextualTheoryMorphism.mapSubstitutedTypedTermResultSame
#print axioms ContextualTheoryMorphism.mapSameRenamedFormedTypeData
#print axioms ContextualTheoryMorphism.mapSameRenamedTypedTermData
#print axioms ContextualTheoryMorphism.mapSameSubstitutedFormedTypeData
#print axioms ContextualTheoryMorphism.mapSameSubstitutedTypedTermData
#print axioms ContextualTheoryMorphism.mapTransportSubstitutionSourceHEq
#print axioms ContextualTheoryMorphism.transportSubstitutionSourceParallel
#print axioms ContextualTheoryMorphism.mapComposedTypedSubstitutionData
#print axioms contextCoherencePathAgreement
#print axioms contextPathToReceivedEnvironmentAgreement
#print axioms contextCoherenceReverseReceivedAgreement
#print axioms reductRawTargetAgreementOfExposed
#print axioms typeCoherenceAtEnvironment
#print axioms termRealizationReindexAtEnvironment
#print axioms ReductSubstitutionRealization
#print axioms reductInterpretationData
#print axioms reductRenameTypeExact
#print axioms reductSubstituteTypeExact
#print axioms reductRenameTermExact
#print axioms reductSubstituteTermExact
#print axioms reductSubstitutionCompositionExact
#print axioms reductInterpretation
#print axioms transportDerivationSatisfactionAlongJudgment
#print axioms transportDerivationSatisfactionBackwardAlongJudgment
#print axioms derivationSatisfactionTransportExact
#print axioms transportDerivationSatisfactionRuleAgreementAlongJudgment
#print axioms transportDerivationSatisfactionRuleAgreementBackwardAlongJudgment
#print axioms derivationSatisfactionEqualityBackwardAlongJudgment
#print axioms reductDerivationSatisfactionOfMappedAtView
#print axioms reductDerivationSatisfactionOfMapped
#print axioms reductDerivationSatisfactionRuleAgreementOfMappedAtView
#print axioms reductDerivationSatisfactionRuleAgreementOfMapped
#print axioms liftReductDerivationSatisfaction
#print axioms liftReductDerivationSatisfactionRuleAgreement
#print axioms transportSatisfactionDerivationListAlongJudgments
#print axioms transportSatisfactionDerivationListRuleAgreementAlongJudgments
#print axioms liftReductDerivationListSatisfaction
#print axioms liftReductDerivationListRuleAgreement
#print axioms reductDerivationSatisfaction
#print axioms modelReductCanonicalRuleAgreement
#print axioms modelReduct
/- AXIOM_AUDIT_END -/
