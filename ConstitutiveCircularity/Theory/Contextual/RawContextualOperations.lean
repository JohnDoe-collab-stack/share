import ConstitutiveCircularity.Theory.Contextual.Judgment

/-!
# Positive raw contextual operations

Renamings and substitutions are finite constructor-indexed data.  Their
pointwise actions are calculated from those constructors; the total
substitution classification therefore consumes the code that was actually
formed instead of reconstructing an arbitrary function extensionally.
-/

abbrev extendRawContext
    {signature : ContextualSignature}
    (context : RawContextCode signature)
    (type : RawTypeCode signature context) : RawContextCode signature :=
  ⟨context.scope + 1, .extend context.context type⟩

inductive RawRenamingCode (signature : ContextualSignature)
    (source : RawContextCode signature) :
    RawContextCode signature → Type
  | empty : RawRenamingCode signature source (rawContextCode .empty)
  | extend {scope : Nat} {target : Context signature scope}
      (initial : RawRenamingCode signature source (rawContextCode target))
      (type : RawType signature scope)
      (index : Fin source.scope) :
      RawRenamingCode signature source
        (rawContextCode (.extend target type))

namespace RawRenamingCode

def termAt
    {signature : ContextualSignature}
    {source target : RawContextCode signature} :
    (code : RawRenamingCode signature source target) →
      Fin target.scope → Fin source.scope
  | .empty, index => Fin.elim0 index
  | .extend initial _ latest, ⟨position, bound⟩ =>
      match position with
      | 0 => latest
      | prior + 1 =>
          initial.termAt ⟨prior, Nat.lt_of_succ_lt_succ bound⟩

def weakenSource
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (extensionType : RawTypeCode signature source) :
    RawRenamingCode signature source target →
      RawRenamingCode signature (extendRawContext source extensionType) target
  | .empty => .empty
  | .extend initial type index =>
      .extend (initial.weakenSource extensionType) type index.succ

def identityForContext
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) :
      RawRenamingCode signature (rawContextCode context)
        (rawContextCode context) :=
  match context with
  | .empty => .empty
  | .extend initial type =>
      .extend
        (RawRenamingCode.weakenSource
          (source := rawContextCode initial)
          (target := rawContextCode initial)
          type (identityForContext initial))
        type ⟨0, Nat.zero_lt_succ _⟩

def identity
    {signature : ContextualSignature}
    (context : RawContextCode signature) :
    RawRenamingCode signature context context :=
  match context with
  | ⟨_, entries⟩ => identityForContext entries

def compose
    {signature : ContextualSignature}
    {source middle target : RawContextCode signature}
    (first : RawRenamingCode signature source middle) :
    RawRenamingCode signature middle target →
      RawRenamingCode signature source target
  | .empty => .empty
  | .extend initial type index =>
      .extend (compose first initial) type (first.termAt index)

def toSubstitution
    {signature : ContextualSignature}
    {source target : RawContextCode signature} :
    RawRenamingCode signature source target →
      RawSubstitutionCode signature source target
  | .empty => .empty
  | .extend initial type index =>
      .extend initial.toSubstitution type (.var index)

theorem termAt_weakenSource
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (extensionType : RawTypeCode signature source)
    (code : RawRenamingCode signature source target)
    (index : Fin target.scope) :
    (code.weakenSource extensionType).termAt index =
      (code.termAt index).succ := by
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

theorem termAt_identityForContext
    {signature : ContextualSignature}
    {scope : Nat} (context : Context signature scope)
    (index : Fin scope) :
    (identityForContext context).termAt index = index := by
  induction context with
  | empty => exact Fin.elim0 index
  | @extend scope initial type inductionHypothesis =>
      simp only [identityForContext]
      cases index with
      | mk position bound =>
          cases position with
          | zero => rfl
          | succ prior =>
              change
                ((identityForContext initial).weakenSource type).termAt
                    ⟨prior, Nat.lt_of_succ_lt_succ bound⟩ =
                  ⟨prior + 1, bound⟩
              exact
                (termAt_weakenSource type (identityForContext initial)
                    ⟨prior, Nat.lt_of_succ_lt_succ bound⟩).trans
                  (congrArg Fin.succ
                    (inductionHypothesis
                      ⟨prior, Nat.lt_of_succ_lt_succ bound⟩))

theorem termAt_identity
    {signature : ContextualSignature}
    (context : RawContextCode signature)
    (index : Fin context.scope) :
    (identity context).termAt index = index := by
  cases context with
  | mk scope entries => exact termAt_identityForContext entries index

theorem termAt_compose
    {signature : ContextualSignature}
    {source middle target : RawContextCode signature}
    (first : RawRenamingCode signature source middle)
    (second : RawRenamingCode signature middle target)
    (index : Fin target.scope) :
    (compose first second).termAt index =
      first.termAt (second.termAt index) := by
  induction second with
  | empty => exact Fin.elim0 index
  | extend initial type latest inductionHypothesis =>
      cases index with
      | mk position bound =>
          cases position with
          | zero => rfl
          | succ prior =>
              exact inductionHypothesis
                ⟨prior, Nat.lt_of_succ_lt_succ bound⟩

theorem termAt_toSubstitution
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (code : RawRenamingCode signature source target)
    (index : Fin target.scope) :
    code.toSubstitution.termAt index = .var (code.termAt index) := by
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

end RawRenamingCode

namespace RawSubstitutionCode

def weakenSource
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (extensionType : RawTypeCode signature source) :
    RawSubstitutionCode signature source target →
      RawSubstitutionCode signature
        (extendRawContext source extensionType) target
  | .empty => .empty
  | .extend initial type term =>
      .extend (initial.weakenSource extensionType) type
        (renameTerm weakenRenaming term)

def identity
    {signature : ContextualSignature}
    (context : RawContextCode signature) :
    RawSubstitutionCode signature context context :=
  (RawRenamingCode.identity context).toSubstitution

def compose
    {signature : ContextualSignature}
    {source middle target : RawContextCode signature}
    (first : RawSubstitutionCode signature source middle) :
    RawSubstitutionCode signature middle target →
      RawSubstitutionCode signature source target
  | .empty => .empty
  | .extend initial type term =>
      .extend (compose first initial) type
        (substituteTerm (fun index => first.termAt index) term)

def lift
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (substitution : RawSubstitutionCode signature source target)
    (type : RawTypeCode signature target) :
    RawSubstitutionCode signature
      (extendRawContext source
        (substituteType (fun index => substitution.termAt index) type))
      (extendRawContext target type) :=
  .extend
    (substitution.weakenSource
      (substituteType (fun index => substitution.termAt index) type))
    type (.var ⟨0, Nat.zero_lt_succ _⟩)

theorem termAt_weakenSource
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (extensionType : RawTypeCode signature source)
    (code : RawSubstitutionCode signature source target)
    (index : Fin target.scope) :
    (code.weakenSource extensionType).termAt index =
      renameTerm weakenRenaming (code.termAt index) := by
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

theorem termAt_identity
    {signature : ContextualSignature}
    (context : RawContextCode signature)
    (index : Fin context.scope) :
    (identity context).termAt index = .var index :=
  RawRenamingCode.termAt_toSubstitution
    (RawRenamingCode.identity context) index |>.trans
      (congrArg RawTerm.var (RawRenamingCode.termAt_identity context index))

theorem termAt_compose
    {signature : ContextualSignature}
    {source middle target : RawContextCode signature}
    (first : RawSubstitutionCode signature source middle)
    (second : RawSubstitutionCode signature middle target)
    (index : Fin target.scope) :
    (compose first second).termAt index =
      substituteTerm (fun current => first.termAt current)
        (second.termAt index) := by
  induction second with
  | empty => exact Fin.elim0 index
  | extend initial type latest inductionHypothesis =>
      cases index with
      | mk position bound =>
          cases position with
          | zero => rfl
          | succ prior =>
              exact inductionHypothesis
                ⟨prior, Nat.lt_of_succ_lt_succ bound⟩

theorem termAt_lift
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (substitution : RawSubstitutionCode signature source target)
    (type : RawTypeCode signature target)
    (index : Fin (target.scope + 1)) :
    (substitution.lift type).termAt index =
      liftSubstitution (fun current => substitution.termAt current) index := by
  cases index with
  | mk position bound =>
      cases position with
      | zero => rfl
      | succ prior =>
          exact termAt_weakenSource
            (substituteType (fun current => substitution.termAt current) type)
            substitution ⟨prior, Nat.lt_of_succ_lt_succ bound⟩

theorem termAt_liftIdentity
    {signature : ContextualSignature}
    (context : RawContextCode signature)
    (type : RawTypeCode signature context)
    (index : Fin (context.scope + 1)) :
    ((identity context).lift type).termAt index = .var index := by
  rw [termAt_lift]
  have liftedPointwise :=
    liftSubstitution_pointwise
      (fun current => (identity context).termAt current)
      (identitySubstitution (signature := signature))
      (termAt_identity context) index
  rw [liftedPointwise]
  cases index with
  | mk position bound =>
      cases position <;> rfl

theorem termAt_liftComposition
    {signature : ContextualSignature}
    {source middle target : RawContextCode signature}
    (first : RawSubstitutionCode signature source middle)
    (second : RawSubstitutionCode signature middle target)
    (type : RawTypeCode signature target)
    (index : Fin (target.scope + 1)) :
    ((compose first second).lift type).termAt index =
      (compose
        (first.lift
          (substituteType (fun current => second.termAt current) type))
        (second.lift type)).termAt index := by
  rw [termAt_lift]
  rw [termAt_compose]
  rw [termAt_lift]
  exact
    (liftSubstitution_pointwise
      (fun current => (compose first second).termAt current)
      (composeSubstitution
        (fun current => second.termAt current)
        (fun current => first.termAt current))
      (termAt_compose first second) index).trans
      ((liftSubstitution_composition
          (fun current => second.termAt current)
          (fun current => first.termAt current) index).symm.trans
        (substituteTerm_congr
          (liftSubstitution (fun current => first.termAt current))
          (fun current =>
            (first.lift
              (substituteType
                (fun position => second.termAt position) type)).termAt current)
          (fun current =>
            (termAt_lift first
              (substituteType
                (fun position => second.termAt position) type) current).symm)
          (liftSubstitution
            (fun current => second.termAt current) index)))

end RawSubstitutionCode

def rawContextualOperations (signature : ContextualSignature) :
    ContextualOperations signature
      (RawContextCode signature)
      (RawTypeCode signature)
      (RawTermCode signature)
      (RawSubstitutionCode signature) where
  emptyContext := rawContextCode .empty
  extendContext := extendRawContext
  RenamingCode := RawRenamingCode signature
  identityRenaming := RawRenamingCode.identity
  composeRenaming := RawRenamingCode.compose
  weakeningRenaming := fun context type =>
    (RawRenamingCode.identity context).weakenSource type
  renamingAsSubstitution := RawRenamingCode.toSubstitution
  renameType := fun code type =>
    renameType (fun index => code.termAt index) type
  renameTerm := fun code term =>
    renameTerm (fun index => code.termAt index) term
  emptySubstitution := fun _ => .empty
  identitySubstitution := RawSubstitutionCode.identity
  composeSubstitution := RawSubstitutionCode.compose
  extendSubstitution := fun initial type term => .extend initial type term
  substituteType := fun code type =>
    substituteType (fun index => code.termAt index) type
  substituteTerm := fun code term =>
    substituteTerm (fun index => code.termAt index) term
  liftSubstitution := RawSubstitutionCode.lift
  substitutionLength := RawSubstitutionCode.length

def rawSubstitutionView
    {signature : ContextualSignature}
    {source target : RawContextCode signature}
    (code : RawSubstitutionCode signature source target) :
    ContextualSubstitutionView (rawContextualOperations signature) code :=
  match code with
  | .empty => .empty _
  | @RawSubstitutionCode.extend _ _ scope target initial type term =>
      @ContextualSubstitutionView.extend
        signature
        (RawContextCode signature)
        (RawTypeCode signature)
        (RawTermCode signature)
        (RawSubstitutionCode signature)
        (rawContextualOperations signature)
        source
        (rawContextCode target)
        initial type term

def rawSubstitutionClassification (signature : ContextualSignature) :
    TotalContextualSubstitutionClassification
      (rawContextualOperations signature) where
  classifySubstitution := rawSubstitutionView
  classifyEmptyExact source := by
    change rawSubstitutionView
        ((rawContextualOperations signature).emptySubstitution source) = _
    rfl
  classifyExtendExact initial type term := by
    change rawSubstitutionView
        ((rawContextualOperations signature).extendSubstitution
          initial type term) = _
    rfl

theorem rawContextualOperationLaws (signature : ContextualSignature) :
    ContextualOperationLaws (rawContextualOperations signature) where
  renameTypeIdentity := fun context type => by
    change renameType
        (fun index => (RawRenamingCode.identity context).termAt index) type =
      type
    exact
      (renameType_congr _ _
        (RawRenamingCode.termAt_identity context) type).trans
        (renameType_identity type)
  renameTermIdentity := fun context term => by
    change renameTerm
        (fun index => (RawRenamingCode.identity context).termAt index) term =
      term
    exact
      (renameTerm_congr _ _
        (RawRenamingCode.termAt_identity context) term).trans
        (renameTerm_identity term)
  renameTypeComposition := fun first second type => by
    change renameType
        (fun index => (RawRenamingCode.compose first second).termAt index)
        type =
      renameType (fun index => first.termAt index)
        (renameType (fun index => second.termAt index) type)
    exact
      (renameType_congr _ _
        (RawRenamingCode.termAt_compose first second) type).trans
        (renameType_composition
          (fun index => second.termAt index)
          (fun index => first.termAt index) type).symm
  renameTermComposition := fun first second term => by
    change renameTerm
        (fun index => (RawRenamingCode.compose first second).termAt index)
        term =
      renameTerm (fun index => first.termAt index)
        (renameTerm (fun index => second.termAt index) term)
    exact
      (renameTerm_congr _ _
        (RawRenamingCode.termAt_compose first second) term).trans
        (renameTerm_composition
          (fun index => second.termAt index)
          (fun index => first.termAt index) term).symm
  substituteTypeOfRenaming := fun code type => by
    change substituteType
        (fun index => code.toSubstitution.termAt index) type =
      renameType (fun index => code.termAt index) type
    exact
      (substituteType_congr _ _
        (RawRenamingCode.termAt_toSubstitution code) type).trans
        (substituteType_ofRenaming
          (fun index => code.termAt index) type)
  substituteTermOfRenaming := fun code term => by
    change substituteTerm
        (fun index => code.toSubstitution.termAt index) term =
      renameTerm (fun index => code.termAt index) term
    exact
      (substituteTerm_congr _ _
        (RawRenamingCode.termAt_toSubstitution code) term).trans
        (substituteTerm_ofRenaming
          (fun index => code.termAt index) term)
  substituteTypeIdentity := fun context type => by
    change substituteType
        (fun index => (RawSubstitutionCode.identity context).termAt index)
        type = type
    exact
      (substituteType_congr _ _
        (RawSubstitutionCode.termAt_identity context) type).trans
        (substituteType_identity type)
  substituteTermIdentity := fun context term => by
    change substituteTerm
        (fun index => (RawSubstitutionCode.identity context).termAt index)
        term = term
    exact
      (substituteTerm_congr _ _
        (RawSubstitutionCode.termAt_identity context) term).trans
        (substituteTerm_identity term)
  substituteTypeComposition := fun first second type => by
    change substituteType
        (fun index => (RawSubstitutionCode.compose first second).termAt index)
        type =
      substituteType (fun index => first.termAt index)
        (substituteType (fun index => second.termAt index) type)
    exact
      (substituteType_congr _ _
        (RawSubstitutionCode.termAt_compose first second) type).trans
        (substituteType_composition
          (fun index => second.termAt index)
          (fun index => first.termAt index) type).symm
  substituteTermComposition := fun first second term => by
    change substituteTerm
        (fun index => (RawSubstitutionCode.compose first second).termAt index)
        term =
      substituteTerm (fun index => first.termAt index)
        (substituteTerm (fun index => second.termAt index) term)
    exact
      (substituteTerm_congr _ _
        (RawSubstitutionCode.termAt_compose first second) term).trans
        (substituteTerm_composition
          (fun index => second.termAt index)
          (fun index => first.termAt index) term).symm
  liftIdentityTypeAction := fun context type liftedType => by
    apply heq_of_eq
    change substituteType
        (fun index =>
          ((RawSubstitutionCode.identity context).lift type).termAt index)
        liftedType = liftedType
    exact
      (substituteType_congr _ _
        (RawSubstitutionCode.termAt_liftIdentity context type)
        liftedType).trans
        (substituteType_identity liftedType)
  liftIdentityTermAction := fun context type liftedTerm => by
    apply heq_of_eq
    change substituteTerm
        (fun index =>
          ((RawSubstitutionCode.identity context).lift type).termAt index)
        liftedTerm = liftedTerm
    exact
      (substituteTerm_congr _ _
        (RawSubstitutionCode.termAt_liftIdentity context type)
        liftedTerm).trans
        (substituteTerm_identity liftedTerm)
  liftCompositionTypeAction := fun first second type liftedType => by
    apply heq_of_eq
    apply substituteType_congr
    exact RawSubstitutionCode.termAt_liftComposition first second type
  liftCompositionTermAction := fun first second type liftedTerm => by
    apply heq_of_eq
    apply substituteTerm_congr
    exact RawSubstitutionCode.termAt_liftComposition first second type
  emptySubstitutionLength := fun _ => rfl
  extendSubstitutionLength := fun _ _ _ => rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms extendRawContext
#print axioms RawRenamingCode
#print axioms RawRenamingCode.termAt
#print axioms RawRenamingCode.weakenSource
#print axioms RawRenamingCode.identityForContext
#print axioms RawRenamingCode.identity
#print axioms RawRenamingCode.compose
#print axioms RawRenamingCode.toSubstitution
#print axioms RawRenamingCode.termAt_weakenSource
#print axioms RawRenamingCode.termAt_identityForContext
#print axioms RawRenamingCode.termAt_identity
#print axioms RawRenamingCode.termAt_compose
#print axioms RawRenamingCode.termAt_toSubstitution
#print axioms RawSubstitutionCode.weakenSource
#print axioms RawSubstitutionCode.identity
#print axioms RawSubstitutionCode.compose
#print axioms RawSubstitutionCode.lift
#print axioms RawSubstitutionCode.termAt_weakenSource
#print axioms RawSubstitutionCode.termAt_identity
#print axioms RawSubstitutionCode.termAt_compose
#print axioms RawSubstitutionCode.termAt_lift
#print axioms RawSubstitutionCode.termAt_liftIdentity
#print axioms RawSubstitutionCode.termAt_liftComposition
#print axioms rawContextualOperations
#print axioms rawSubstitutionView
#print axioms rawSubstitutionClassification
#print axioms rawContextualOperationLaws
/- AXIOM_AUDIT_END -/
