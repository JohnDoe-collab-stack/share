import ConstitutiveCircularity.Theory.Contextual.ContextualJudgmentView
import ConstitutiveCircularity.Theory.Contextual.RawContextualOperations

/-!
# Typing premises of contextual substitutions

The generic authority records the exact premise list attached to a
substitution code and its empty/extension equations.  The raw helpers compute
the corresponding source-language premises from the target context.
-/

structure ContextualSubstitutionTyping
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    (operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode)
    (judgments :
      ContextualJudgmentSignature ContextCode TypeCode TermCode) where
  expectedSubstitutionTypingPremises :
    {source target : ContextCode} →
      SubstitutionCode source target → List judgments.Judgment

structure ContextualSubstitutionTypingLaws
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    {operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode}
    {judgments :
      ContextualJudgmentSignature ContextCode TypeCode TermCode}
    (typing : ContextualSubstitutionTyping operations judgments) where
  emptyExact :
    (source : ContextCode) →
      typing.expectedSubstitutionTypingPremises
          (operations.emptySubstitution source) = []
  extendExact :
    {source target : ContextCode} →
      (initial : SubstitutionCode source target) →
      (type : TypeCode target) →
      (term : TermCode source) →
      typing.expectedSubstitutionTypingPremises
          (operations.extendSubstitution initial type term) =
        typing.expectedSubstitutionTypingPremises initial ++
          [judgments.hasType source term
            (operations.substituteType initial type)]

def Context.lookupType {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) :
    Fin scope → RawType signature scope :=
  match context with
  | .empty => fun index => Fin.elim0 index
  | .extend initial latest => fun index =>
      match index with
      | ⟨0, _⟩ => renameType weakenRenaming latest
      | ⟨position + 1, bound⟩ =>
          renameType weakenRenaming
            (Context.lookupType initial
              ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

def substitutionTypingPremises
    {signature : ContextualSignature}
    (source : RawContextCode signature) :
    {target : RawContextCode signature} →
      RawSubstitutionCode signature source target →
        List (RawJudgment signature)
  | _, .empty => []
  | _, .extend initial type term =>
      substitutionTypingPremises source initial ++
        [.hasType source term
          (substituteType (fun current => initial.termAt current) type)]

def substitutionTypingPremisesOfView
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    {substitution : RawSubstitutionCode signature source target}
    (view :
      ContextualSubstitutionView
        (rawContextualOperations signature) substitution) :
    List (RawJudgment signature) :=
  match view with
  | .empty _ => []
  | .extend initial type term =>
      substitutionTypingPremises source initial ++
        [.hasType source term
          (substituteType (fun current => initial.termAt current) type)]

theorem substitutionTypingPremisesOfRawView
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (substitution : RawSubstitutionCode signature source target) :
    substitutionTypingPremisesOfView
        ((rawSubstitutionClassification signature).classifySubstitution
          substitution) =
      substitutionTypingPremises source substitution := by
  cases substitution <;> rfl

def rawContextualSubstitutionTyping (signature : ContextualSignature) :
    ContextualSubstitutionTyping
      (rawContextualOperations signature)
      (rawJudgmentSignature signature) where
  expectedSubstitutionTypingPremises := fun substitution =>
    substitutionTypingPremisesOfView
      ((rawSubstitutionClassification signature).classifySubstitution
        substitution)

theorem rawContextualSubstitutionTypingLaws
    (signature : ContextualSignature) :
    ContextualSubstitutionTypingLaws
      (rawContextualSubstitutionTyping signature) where
  emptyExact _ := rfl
  extendExact initial type term := by
    change
      substitutionTypingPremises _ initial ++ _ =
        substitutionTypingPremisesOfView
            ((rawSubstitutionClassification signature).classifySubstitution
              initial) ++ _
    rw [substitutionTypingPremisesOfRawView]
    change
      substitutionTypingPremises _ initial ++
          [.hasType _ term
            (substituteType (fun current => initial.termAt current) type)] =
        substitutionTypingPremises _ initial ++
          [.hasType _ term
            (substituteType (fun current => initial.termAt current) type)]
    rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualSubstitutionTyping
#print axioms ContextualSubstitutionTypingLaws
#print axioms Context.lookupType
#print axioms substitutionTypingPremises
#print axioms substitutionTypingPremisesOfView
#print axioms substitutionTypingPremisesOfRawView
#print axioms rawContextualSubstitutionTyping
#print axioms rawContextualSubstitutionTypingLaws
/- AXIOM_AUDIT_END -/
