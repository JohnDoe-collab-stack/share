import ConstitutiveCircularity.Theory.Contextual.Substitution

/-!
# Abstract contextual operations and positive substitution views

This interface is independent of judgments.  It exposes the syntax-level
operations consumed later by a contextual presentation, a total positive
classification of substitutions, and pointwise structural laws.  Functional
codes themselves are never equated globally.
-/

structure ContextualOperations
    (signature : ContextualSignature)
    (ContextCode : Type)
    (TypeCode : ContextCode → Type)
    (TermCode : ContextCode → Type)
    (SubstitutionCode : ContextCode → ContextCode → Type) where
  emptyContext : ContextCode
  extendContext : (context : ContextCode) → TypeCode context → ContextCode
  RenamingCode : ContextCode → ContextCode → Type
  identityRenaming : (context : ContextCode) → RenamingCode context context
  composeRenaming :
    {source middle target : ContextCode} →
      RenamingCode source middle → RenamingCode middle target →
        RenamingCode source target
  weakeningRenaming :
    (context : ContextCode) → (type : TypeCode context) →
      RenamingCode (extendContext context type) context
  renamingAsSubstitution :
    {source target : ContextCode} →
      RenamingCode source target → SubstitutionCode source target
  renameType :
    {source target : ContextCode} →
      RenamingCode source target → TypeCode target → TypeCode source
  renameTerm :
    {source target : ContextCode} →
      RenamingCode source target → TermCode target → TermCode source
  emptySubstitution :
    (source : ContextCode) → SubstitutionCode source emptyContext
  identitySubstitution :
    (context : ContextCode) → SubstitutionCode context context
  composeSubstitution :
    {source middle target : ContextCode} →
      SubstitutionCode source middle → SubstitutionCode middle target →
        SubstitutionCode source target
  extendSubstitution :
    {source target : ContextCode} →
      (initial : SubstitutionCode source target) →
      (type : TypeCode target) →
      (term : TermCode source) →
        SubstitutionCode source (extendContext target type)
  substituteType :
    {source target : ContextCode} →
      SubstitutionCode source target → TypeCode target → TypeCode source
  substituteTerm :
    {source target : ContextCode} →
      SubstitutionCode source target → TermCode target → TermCode source
  liftSubstitution :
    {source target : ContextCode} →
      (substitution : SubstitutionCode source target) →
      (type : TypeCode target) →
        SubstitutionCode
          (extendContext source (substituteType substitution type))
          (extendContext target type)
  substitutionLength :
    {source target : ContextCode} → SubstitutionCode source target → Nat

inductive ContextualSubstitutionView
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    (operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode) :
    {source target : ContextCode} →
      SubstitutionCode source target → Type
  | empty (source : ContextCode) :
      ContextualSubstitutionView operations
        (operations.emptySubstitution source)
  | extend {source target : ContextCode}
      (initial : SubstitutionCode source target)
      (type : TypeCode target)
      (term : TermCode source) :
      ContextualSubstitutionView operations
        (operations.extendSubstitution initial type term)

structure TotalContextualSubstitutionClassification
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    (operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode) where
  classifySubstitution :
    {source target : ContextCode} →
      (substitution : SubstitutionCode source target) →
        ContextualSubstitutionView operations substitution
  classifyEmptyExact :
    (source : ContextCode) →
      classifySubstitution (operations.emptySubstitution source) =
        ContextualSubstitutionView.empty source
  classifyExtendExact :
    {source target : ContextCode} →
      (initial : SubstitutionCode source target) →
      (type : TypeCode target) →
      (term : TermCode source) →
      classifySubstitution
          (operations.extendSubstitution initial type term) =
        ContextualSubstitutionView.extend initial type term

inductive ContextualSubstitutionDescription
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    (operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode) : Type
  | empty (source : ContextCode)
  | extend {source target : ContextCode}
      (initial : SubstitutionCode source target)
      (type : TypeCode target)
      (term : TermCode source)

namespace ContextualSubstitutionDescription

def source
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    {operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode} :
    ContextualSubstitutionDescription operations → ContextCode
  | .empty source => source
  | .extend (source := source) _ _ _ => source

def target
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    {operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode} :
    ContextualSubstitutionDescription operations → ContextCode
  | .empty _ => operations.emptyContext
  | .extend (target := target) _ type _ =>
      operations.extendContext target type

def code
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    {operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode} :
    (description : ContextualSubstitutionDescription operations) →
      SubstitutionCode description.source description.target
  | .empty source => operations.emptySubstitution source
  | .extend initial type term =>
      operations.extendSubstitution initial type term

end ContextualSubstitutionDescription

structure ContextualSubstitutionDescriptionReceipt
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    {operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode}
    {source target : ContextCode}
    (code : SubstitutionCode source target) : Type where
  description : ContextualSubstitutionDescription operations
  sourceExact : description.source = source
  targetExact : description.target = target
  codeExact : HEq description.code code
  lengthExact :
    operations.substitutionLength description.code =
      operations.substitutionLength code

def contextualSubstitutionDescriptionOfView
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    {operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode}
    {source target : ContextCode}
    {code : SubstitutionCode source target}
    (view : ContextualSubstitutionView operations code) :
    ContextualSubstitutionDescriptionReceipt
      (operations := operations) code := by
  cases view with
  | empty => exact ⟨.empty _, rfl, rfl, .rfl, rfl⟩
  | extend initial type term =>
      exact ⟨.extend initial type term, rfl, rfl, .rfl, rfl⟩

structure ContextualOperationLaws
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    (operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode) where
  renameTypeIdentity :
    (context : ContextCode) → (type : TypeCode context) →
      operations.renameType (operations.identityRenaming context) type = type
  renameTermIdentity :
    (context : ContextCode) → (term : TermCode context) →
      operations.renameTerm (operations.identityRenaming context) term = term
  renameTypeComposition :
    {source middle target : ContextCode} →
      (first : operations.RenamingCode source middle) →
      (second : operations.RenamingCode middle target) →
      (type : TypeCode target) →
      operations.renameType
          (operations.composeRenaming first second) type =
        operations.renameType first (operations.renameType second type)
  renameTermComposition :
    {source middle target : ContextCode} →
      (first : operations.RenamingCode source middle) →
      (second : operations.RenamingCode middle target) →
      (term : TermCode target) →
      operations.renameTerm
          (operations.composeRenaming first second) term =
        operations.renameTerm first (operations.renameTerm second term)
  substituteTypeOfRenaming :
    {source target : ContextCode} →
      (mapCode : operations.RenamingCode source target) →
      (type : TypeCode target) →
      operations.substituteType
          (operations.renamingAsSubstitution mapCode) type =
        operations.renameType mapCode type
  substituteTermOfRenaming :
    {source target : ContextCode} →
      (mapCode : operations.RenamingCode source target) →
      (term : TermCode target) →
      operations.substituteTerm
          (operations.renamingAsSubstitution mapCode) term =
        operations.renameTerm mapCode term
  substituteTypeIdentity :
    (context : ContextCode) → (type : TypeCode context) →
      operations.substituteType
          (operations.identitySubstitution context) type = type
  substituteTermIdentity :
    (context : ContextCode) → (term : TermCode context) →
      operations.substituteTerm
          (operations.identitySubstitution context) term = term
  substituteTypeComposition :
    {source middle target : ContextCode} →
      (first : SubstitutionCode source middle) →
      (second : SubstitutionCode middle target) →
      (type : TypeCode target) →
      operations.substituteType
          (operations.composeSubstitution first second) type =
        operations.substituteType first
          (operations.substituteType second type)
  substituteTermComposition :
    {source middle target : ContextCode} →
      (first : SubstitutionCode source middle) →
      (second : SubstitutionCode middle target) →
      (term : TermCode target) →
      operations.substituteTerm
          (operations.composeSubstitution first second) term =
        operations.substituteTerm first
          (operations.substituteTerm second term)
  liftIdentityTypeAction :
    (context : ContextCode) → (type : TypeCode context) →
    (liftedType : TypeCode (operations.extendContext context type)) →
      HEq
        (operations.substituteType
          (operations.liftSubstitution
            (operations.identitySubstitution context) type)
          liftedType)
        liftedType
  liftIdentityTermAction :
    (context : ContextCode) → (type : TypeCode context) →
    (liftedTerm : TermCode (operations.extendContext context type)) →
      HEq
        (operations.substituteTerm
          (operations.liftSubstitution
            (operations.identitySubstitution context) type)
          liftedTerm)
        liftedTerm
  liftCompositionTypeAction :
    {source middle target : ContextCode} →
    (first : SubstitutionCode source middle) →
    (second : SubstitutionCode middle target) →
    (type : TypeCode target) →
    (liftedType : TypeCode (operations.extendContext target type)) →
      HEq
        (operations.substituteType
          (operations.liftSubstitution
            (operations.composeSubstitution first second) type)
          liftedType)
        (operations.substituteType
          (operations.composeSubstitution
            (operations.liftSubstitution first
              (operations.substituteType second type))
            (operations.liftSubstitution second type))
          liftedType)
  liftCompositionTermAction :
    {source middle target : ContextCode} →
    (first : SubstitutionCode source middle) →
    (second : SubstitutionCode middle target) →
    (type : TypeCode target) →
    (liftedTerm : TermCode (operations.extendContext target type)) →
      HEq
        (operations.substituteTerm
          (operations.liftSubstitution
            (operations.composeSubstitution first second) type)
          liftedTerm)
        (operations.substituteTerm
          (operations.composeSubstitution
            (operations.liftSubstitution first
              (operations.substituteType second type))
            (operations.liftSubstitution second type))
          liftedTerm)
  emptySubstitutionLength :
    (source : ContextCode) →
      operations.substitutionLength
          (operations.emptySubstitution source) = 0
  extendSubstitutionLength :
    {source target : ContextCode} →
      (initial : SubstitutionCode source target) →
      (type : TypeCode target) →
      (term : TermCode source) →
      operations.substitutionLength
          (operations.extendSubstitution initial type term) =
        operations.substitutionLength initial + 1

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualOperations
#print axioms ContextualSubstitutionView
#print axioms TotalContextualSubstitutionClassification
#print axioms ContextualSubstitutionDescription
#print axioms ContextualSubstitutionDescription.source
#print axioms ContextualSubstitutionDescription.target
#print axioms ContextualSubstitutionDescription.code
#print axioms ContextualSubstitutionDescriptionReceipt
#print axioms contextualSubstitutionDescriptionOfView
#print axioms ContextualOperationLaws
/- AXIOM_AUDIT_END -/
