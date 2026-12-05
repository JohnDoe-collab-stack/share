import ConstitutiveCircularity.Theory.Reconstruction.Compatibility.K0Signature
import ConstitutiveCircularity.Theory.Reconstruction.Judgment

/-!
# Canonical syntax encoding from contextual `K₀` into `K₁ᵖ`

The encoding is calculated from the received contextual signature.  In a
family application, every term is paired positively with the expected base
type retained by `typeFamilyParameterBase`; no downstream derivation is used
to reconstruct that information.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Encode one base symbol as a nullary target relation. -/
def encodeK0BaseType
    {source : ContextualSignature} {scope : Nat}
    (symbol : Fin source.baseTypeCount) :
    K1pRawType (k0TargetSignature source) scope :=
  .relation (k0BaseRelation source symbol)
    (Eq.symm (k0TargetSignature_baseArity source symbol) ▸
      K1pRelationArguments.nil)

mutual
  /-- Encode a contextual raw type in the canonical target signature. -/
  def encodeK0Type
      {source : ContextualSignature} {scope : Nat} :
      RawType source scope → K1pRawType (k0TargetSignature source) scope
    | .base symbol =>
        encodeK0BaseType symbol
    | .family symbol arguments =>
        .relation (k0FamilyRelation source symbol)
          (Eq.symm (k0TargetSignature_familyArity source symbol) ▸
            encodeK0FamilyArgumentsAt
              (source.typeFamilyParameterBase symbol) arguments)
    | .pi domain codomain =>
        .pi (encodeK0Type domain) (encodeK0Type codomain)

  /-- Encode a contextual raw term. -/
  def encodeK0Term
      {source : ContextualSignature} {scope : Nat} :
      RawTerm source scope → K1pRawTerm (k0TargetSignature source) scope
    | .var index => .variable index
    | .abstraction domain body =>
        .abstraction (encodeK0Type domain) (encodeK0Term body)
    | .application function argument =>
        .application (encodeK0Term function) (encodeK0Term argument)

  /-- Encode a vector of family arguments while retaining, at each position,
  the expected base type supplied by the source signature. -/
  def encodeK0FamilyArgumentsAt
      {source : ContextualSignature} {scope length : Nat}
      (parameterBase : Fin length → Fin source.baseTypeCount) :
      RawTermVector source scope length →
        K1pRelationArguments (k0TargetSignature source) scope length
    | .nil => .nil
    | .cons head tail =>
        .cons
          (encodeK0BaseType
            (parameterBase ⟨0, Nat.zero_lt_succ _⟩))
          (encodeK0Term head)
          (encodeK0FamilyArgumentsAt
            (fun index =>
              parameterBase
                ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)
            tail)
end

/-- Encode a whole context in formation order. -/
def encodeK0Context
    {source : ContextualSignature} :
    {scope : Nat} → Context source scope →
      K1pContext (k0TargetSignature source) scope
  | _, .empty => .empty
  | _, .extend context type =>
      .extend (encodeK0Context context) (encodeK0Type type)

/-- The source renaming is already an intrinsically scoped finite map. -/
def encodeK0Renaming
    {first second : Nat}
    (rho : Fin first → Fin second) : K1pRenaming first second :=
  rho

/-- Encode every term supplied by a contextual substitution. -/
def encodeK0Substitution
    {source : ContextualSignature} {first second : Nat}
    (sigma : RawSubstitution source first second) :
    K1pSubstitution (k0TargetSignature source) first second :=
  fun index => encodeK0Term (sigma index)

/-- Encode the positive contextual substitution code by consuming its
calculated pointwise term lookup. -/
def encodeK0SubstitutionCode
    {source : ContextualSignature}
    {sourceContext targetContext : RawContextCode source}
    (sigma : RawSubstitutionCode source sourceContext targetContext) :
    K1pSubstitution (k0TargetSignature source)
      targetContext.scope sourceContext.scope :=
  encodeK0Substitution (fun index => sigma.termAt index)

@[simp] theorem encodeK0SubstitutionCode_at
    {source : ContextualSignature}
    {sourceContext targetContext : RawContextCode source}
    (sigma : RawSubstitutionCode source sourceContext targetContext)
    (index : Fin targetContext.scope) :
    encodeK0SubstitutionCode sigma index =
      encodeK0Term (sigma.termAt index) :=
  rfl

/-- Encode the five contextual judgment forms into the corresponding `K₁ᵖ`
judgments. -/
def encodeK0Judgment
    {source : ContextualSignature} :
    RawJudgment source → K1pJudgment (k0TargetSignature source)
  | .nonTyping (.wellFormedContext ⟨_, context⟩) =>
      .wellFormedContext (encodeK0Context context)
  | .nonTyping (.wellFormedType ⟨_, context⟩ type) =>
      .wellFormedType (encodeK0Context context) (encodeK0Type type)
  | .typing ⟨⟨_, context⟩, term, type⟩ =>
      .hasType (encodeK0Context context)
        (encodeK0Term term) (encodeK0Type type)
  | .nonTyping (.equalType ⟨_, context⟩ left right) =>
      .equalType (encodeK0Context context)
        (encodeK0Type left) (encodeK0Type right)
  | .nonTyping (.equalTerm ⟨_, context⟩ left right type) =>
      .equalTerm (encodeK0Context context)
        (encodeK0Term left) (encodeK0Term right) (encodeK0Type type)

/-- Encode an ordered source premise list without changing either its order
or the judgment carried at each position. -/
def encodeK0JudgmentList
    {source : ContextualSignature}
    (judgments : List (RawJudgment source)) :
    List (K1pJudgment (k0TargetSignature source)) :=
  judgments.map encodeK0Judgment

@[simp] theorem encodeK0Judgment_wellFormedContext
    {source : ContextualSignature} {scope : Nat}
    (context : Context source scope) :
    encodeK0Judgment (.wellFormedContext (rawContextCode context)) =
      .wellFormedContext (encodeK0Context context) :=
  rfl

@[simp] theorem encodeK0Judgment_wellFormedType
    {source : ContextualSignature} {scope : Nat}
    (context : Context source scope) (type : RawType source scope) :
    encodeK0Judgment (.wellFormedType (rawContextCode context) type) =
      .wellFormedType (encodeK0Context context) (encodeK0Type type) :=
  rfl

@[simp] theorem encodeK0Judgment_hasType
    {source : ContextualSignature} {scope : Nat}
    (context : Context source scope)
    (term : RawTerm source scope) (type : RawType source scope) :
    encodeK0Judgment (.hasType (rawContextCode context) term type) =
      .hasType (encodeK0Context context)
        (encodeK0Term term) (encodeK0Type type) :=
  rfl

@[simp] theorem encodeK0Judgment_equalType
    {source : ContextualSignature} {scope : Nat}
    (context : Context source scope)
    (left right : RawType source scope) :
    encodeK0Judgment (.equalType (rawContextCode context) left right) =
      .equalType (encodeK0Context context)
        (encodeK0Type left) (encodeK0Type right) :=
  rfl

@[simp] theorem encodeK0Judgment_equalTerm
    {source : ContextualSignature} {scope : Nat}
    (context : Context source scope)
    (left right : RawTerm source scope) (type : RawType source scope) :
    encodeK0Judgment (.equalTerm (rawContextCode context) left right type) =
      .equalTerm (encodeK0Context context)
        (encodeK0Term left) (encodeK0Term right) (encodeK0Type type) :=
  rfl

/-- Reindexing the arity of relation arguments commutes with renaming. -/
theorem K1pRelationArguments.rename_transport
    {signature : K1pBindingSignature} {sourceScope targetScope left right : Nat}
    (exact : left = right)
    (arguments : K1pRelationArguments signature sourceScope left)
    (rho : K1pRenaming sourceScope targetScope) :
    (exact ▸ arguments).rename rho = exact ▸ arguments.rename rho := by
  cases exact
  rfl

/-- Reindexing the arity of relation arguments commutes with substitution. -/
theorem K1pRelationArguments.substitute_transport
    {signature : K1pBindingSignature} {sourceScope targetScope left right : Nat}
    (exact : left = right)
    (arguments : K1pRelationArguments signature sourceScope left)
    (sigma : K1pSubstitution signature sourceScope targetScope) :
    (exact ▸ arguments).substitute sigma =
      exact ▸ arguments.substitute sigma := by
  cases exact
  rfl

private theorem k0TwoArgumentExact
    {First Second Result : Type}
    (function : First → Second → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond) :
    function leftFirst leftSecond = function rightFirst rightSecond := by
  cases firstExact
  cases secondExact
  rfl

private theorem k0ThreeArgumentExact
    {First Second Third Result : Type}
    (function : First → Second → Third → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    {leftThird rightThird : Third}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond)
    (thirdExact : leftThird = rightThird) :
    function leftFirst leftSecond leftThird =
      function rightFirst rightSecond rightThird := by
  cases firstExact
  cases secondExact
  cases thirdExact
  rfl

theorem encodeK0BaseType_rename
    {source : ContextualSignature} {first second : Nat}
    (rho : Fin first → Fin second)
    (symbol : Fin source.baseTypeCount) :
    @encodeK0BaseType source second symbol =
      (@encodeK0BaseType source first symbol).rename
        (encodeK0Renaming rho) := by
  unfold encodeK0BaseType
  apply congrArg
    (fun arguments =>
      @K1pRawType.relation (k0TargetSignature source) second
        (k0BaseRelation source symbol) arguments)
  have transported := K1pRelationArguments.rename_transport
    (Eq.symm (k0TargetSignature_baseArity source symbol))
    (@K1pRelationArguments.nil (k0TargetSignature source) first)
    (encodeK0Renaming rho)
  change (Eq.symm (k0TargetSignature_baseArity source symbol) ▸
      (@K1pRelationArguments.nil (k0TargetSignature source) second)) =
    (Eq.symm (k0TargetSignature_baseArity source symbol) ▸
      (@K1pRelationArguments.nil (k0TargetSignature source) first)).rename
        (encodeK0Renaming rho)
  exact transported.symm

set_option linter.defProp false in
mutual
  /-- Encoding commutes pointwise with contextual renaming on types. -/
  def encodeK0Type_rename
      {source : ContextualSignature} {first second : Nat}
      (rho : Fin first → Fin second) :
      (type : RawType source first) →
      encodeK0Type (renameType rho type) =
        (encodeK0Type type).rename
          (encodeK0Renaming rho)
    | .base symbol => encodeK0BaseType_rename rho symbol
    | .family symbol arguments => by
        apply congrArg
          (fun encoded =>
            @K1pRawType.relation (k0TargetSignature source) second
              (k0FamilyRelation source symbol) encoded)
        exact (congrArg
          (fun encoded =>
            Eq.symm (k0TargetSignature_familyArity source symbol) ▸ encoded)
          (encodeK0FamilyArgumentsAt_rename
            rho (source.typeFamilyParameterBase symbol) arguments)).trans
          (K1pRelationArguments.rename_transport
            (Eq.symm (k0TargetSignature_familyArity source symbol))
            (encodeK0FamilyArgumentsAt
              (source.typeFamilyParameterBase symbol) arguments)
            (encodeK0Renaming rho)).symm
    | .pi domain codomain =>
        k0TwoArgumentExact K1pRawType.pi
          (encodeK0Type_rename rho domain)
          (encodeK0Type_rename (liftRenaming rho) codomain)

  /-- Encoding commutes pointwise with contextual renaming on terms. -/
  def encodeK0Term_rename
      {source : ContextualSignature} {first second : Nat}
      (rho : Fin first → Fin second) :
      (term : RawTerm source first) →
      encodeK0Term (renameTerm rho term) =
        (encodeK0Term term).rename
          (encodeK0Renaming rho)
    | .var _ => rfl
    | .abstraction domain body =>
        k0TwoArgumentExact K1pRawTerm.abstraction
          (encodeK0Type_rename rho domain)
          (encodeK0Term_rename (liftRenaming rho) body)
    | .application function argument =>
        k0TwoArgumentExact K1pRawTerm.application
          (encodeK0Term_rename rho function)
          (encodeK0Term_rename rho argument)

  /-- Renaming preserves the exact parameter order and parameter base types
  retained in an encoded family application. -/
  def encodeK0FamilyArgumentsAt_rename
      {source : ContextualSignature} {first second length : Nat}
      (rho : Fin first → Fin second) :
      (parameterBase : Fin length → Fin source.baseTypeCount) →
      (arguments : RawTermVector source first length) →
      encodeK0FamilyArgumentsAt parameterBase
          (renameTermVector rho arguments) =
        (encodeK0FamilyArgumentsAt parameterBase arguments).rename
          (encodeK0Renaming rho)
    | _, .nil => rfl
    | parameterBase, .cons head tail =>
        k0ThreeArgumentExact K1pRelationArguments.cons
          (encodeK0BaseType_rename rho
            (parameterBase ⟨0, Nat.zero_lt_succ _⟩))
          (encodeK0Term_rename rho head)
          (encodeK0FamilyArgumentsAt_rename rho
            (fun index => parameterBase
              ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)
            tail)
end

/-- Encoding a lifted contextual renaming gives the lifted target renaming,
pointwise. -/
theorem encodeK0Renaming_lift
    {first second : Nat}
    (rho : Fin first → Fin second)
    (index : Fin (first + 1)) :
    encodeK0Renaming (liftRenaming rho) index =
      (encodeK0Renaming rho).lift index := by
  rcases index with ⟨position, bound⟩
  cases position <;> rfl

/-- Encoding the lifted contextual substitution gives the lifted target
substitution, pointwise. -/
theorem encodeK0Substitution_lift
    {source : ContextualSignature} {first second : Nat}
    (sigma : RawSubstitution source first second)
    (index : Fin (first + 1)) :
    encodeK0Substitution (liftSubstitution sigma) index =
      (encodeK0Substitution sigma).lift index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      exact encodeK0Term_rename weakenRenaming
        (sigma ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

theorem encodeK0BaseType_substitute
    {source : ContextualSignature} {first second : Nat}
    (sigma : RawSubstitution source first second)
    (symbol : Fin source.baseTypeCount) :
    @encodeK0BaseType source second symbol =
      (@encodeK0BaseType source first symbol).substitute
        (encodeK0Substitution (source := source) sigma) := by
  unfold encodeK0BaseType
  apply congrArg
    (fun arguments =>
      @K1pRawType.relation (k0TargetSignature source) second
        (k0BaseRelation source symbol) arguments)
  exact (K1pRelationArguments.substitute_transport
    (Eq.symm (k0TargetSignature_baseArity source symbol))
    K1pRelationArguments.nil
    (encodeK0Substitution (source := source) sigma)).symm

set_option linter.defProp false in
mutual
  /-- Encoding commutes pointwise with contextual substitution on types. -/
  def encodeK0Type_substitute
      {source : ContextualSignature} {first second : Nat}
      (sigma : RawSubstitution source first second) :
      (type : RawType source first) →
      encodeK0Type (substituteType sigma type) =
        (encodeK0Type type).substitute
          (encodeK0Substitution (source := source) sigma)
    | .base symbol => encodeK0BaseType_substitute sigma symbol
    | .family symbol arguments => by
        apply congrArg
          (fun encoded =>
            @K1pRawType.relation (k0TargetSignature source) second
              (k0FamilyRelation source symbol) encoded)
        exact (congrArg
          (fun encoded =>
            Eq.symm (k0TargetSignature_familyArity source symbol) ▸ encoded)
          (encodeK0FamilyArgumentsAt_substitute
            sigma (source.typeFamilyParameterBase symbol) arguments)).trans
          (K1pRelationArguments.substitute_transport
            (Eq.symm (k0TargetSignature_familyArity source symbol))
            (encodeK0FamilyArgumentsAt
              (source.typeFamilyParameterBase symbol) arguments)
            (encodeK0Substitution (source := source) sigma)).symm
    | .pi domain codomain =>
        k0TwoArgumentExact K1pRawType.pi
          (encodeK0Type_substitute sigma domain)
          ((encodeK0Type_substitute (liftSubstitution sigma) codomain).trans
            ((encodeK0Type codomain).substitute_congr
              (encodeK0Substitution (source := source)
                (liftSubstitution sigma))
              (encodeK0Substitution (source := source) sigma).lift
              (encodeK0Substitution_lift sigma)))

  /-- Encoding commutes pointwise with contextual substitution on terms. -/
  def encodeK0Term_substitute
      {source : ContextualSignature} {first second : Nat}
      (sigma : RawSubstitution source first second) :
      (term : RawTerm source first) →
      encodeK0Term (substituteTerm sigma term) =
        (encodeK0Term term).substitute
          (encodeK0Substitution (source := source) sigma)
    | .var _ => rfl
    | .abstraction domain body =>
        k0TwoArgumentExact K1pRawTerm.abstraction
          (encodeK0Type_substitute sigma domain)
          ((encodeK0Term_substitute (liftSubstitution sigma) body).trans
            ((encodeK0Term body).substitute_congr
              (encodeK0Substitution (source := source)
                (liftSubstitution sigma))
              (encodeK0Substitution (source := source) sigma).lift
              (encodeK0Substitution_lift sigma)))
    | .application function argument =>
        k0TwoArgumentExact K1pRawTerm.application
          (encodeK0Term_substitute sigma function)
          (encodeK0Term_substitute sigma argument)

  /-- Substitution preserves the exact parameter order and retained parameter
  base types of an encoded family application. -/
  def encodeK0FamilyArgumentsAt_substitute
      {source : ContextualSignature} {first second length : Nat}
      (sigma : RawSubstitution source first second) :
      (parameterBase : Fin length → Fin source.baseTypeCount) →
      (arguments : RawTermVector source first length) →
      encodeK0FamilyArgumentsAt parameterBase
          (substituteTermVector sigma arguments) =
        (encodeK0FamilyArgumentsAt parameterBase arguments).substitute
          (encodeK0Substitution (source := source) sigma)
    | _, .nil => rfl
    | parameterBase, .cons head tail =>
        k0ThreeArgumentExact K1pRelationArguments.cons
          (encodeK0BaseType_substitute sigma
            (parameterBase ⟨0, Nat.zero_lt_succ _⟩))
          (encodeK0Term_substitute sigma head)
          (encodeK0FamilyArgumentsAt_substitute sigma
            (fun index => parameterBase
              ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)
            tail)
end

/-- Lookup in an encoded context is exactly the encoding of contextual lookup. -/
theorem encodeK0Context_lookup
    {source : ContextualSignature} :
    {scope : Nat} → (context : Context source scope) → (index : Fin scope) →
      encodeK0Type (context.lookupType index) =
        (encodeK0Context context).lookup index
  | _, .empty, index => Fin.elim0 index
  | _, .extend _ latest, ⟨0, _⟩ =>
      encodeK0Type_rename weakenRenaming latest
  | _, .extend prior _, ⟨position + 1, bound⟩ =>
      (encodeK0Type_rename weakenRenaming
        (prior.lookupType
          ⟨position, Nat.lt_of_succ_lt_succ bound⟩)).trans
        (congrArg
          (fun type => type.rename (K1pRenaming.weaken _))
          (encodeK0Context_lookup prior
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩))

/-- The contextual top-instantiation map is encoded as the target
top-instantiation map, pointwise. -/
theorem encodeK0InstantiateTop
    {source : ContextualSignature} {scope : Nat}
    (argument : RawTerm source scope)
    (index : Fin (scope + 1)) :
    encodeK0Substitution (instantiateTop argument) index =
      K1pSubstitution.instantiate (encodeK0Term argument) index := by
  rcases index with ⟨position, bound⟩
  cases position <;> rfl

/-- Encoding commutes with top instantiation on types. -/
theorem encodeK0Type_instantiateTop
    {source : ContextualSignature} {scope : Nat}
    (body : RawType source (scope + 1))
    (argument : RawTerm source scope) :
    encodeK0Type (substituteType (instantiateTop argument) body) =
      (encodeK0Type body).instantiate (encodeK0Term argument) :=
  (encodeK0Type_substitute (instantiateTop argument) body).trans
    ((encodeK0Type body).substitute_congr
      (encodeK0Substitution (instantiateTop argument))
      (K1pSubstitution.instantiate (encodeK0Term argument))
      (encodeK0InstantiateTop argument))

/-- Encoding commutes with top instantiation on terms. -/
theorem encodeK0Term_instantiateTop
    {source : ContextualSignature} {scope : Nat}
    (body : RawTerm source (scope + 1))
    (argument : RawTerm source scope) :
    encodeK0Term (substituteTerm (instantiateTop argument) body) =
      (encodeK0Term body).instantiate (encodeK0Term argument) :=
  (encodeK0Term_substitute (instantiateTop argument) body).trans
    ((encodeK0Term body).substitute_congr
      (encodeK0Substitution (instantiateTop argument))
      (K1pSubstitution.instantiate (encodeK0Term argument))
      (encodeK0InstantiateTop argument))

/-- Closed image receipt for a source type.  The target is an index calculated
by the encoder, not a freely supplied field. -/
inductive K0TypeImage
    (source : ContextualSignature) :
    {scope : Nat} → K1pRawType (k0TargetSignature source) scope → Type
  | encoded {scope} (type : RawType source scope) :
      K0TypeImage source (encodeK0Type type)

/-- Closed image receipt for a source term. -/
inductive K0TermImage
    (source : ContextualSignature) :
    {scope : Nat} → K1pRawTerm (k0TargetSignature source) scope → Type
  | encoded {scope} (term : RawTerm source scope) :
      K0TermImage source (encodeK0Term term)

/-- Closed image receipt for a source context. -/
inductive K0ContextImage
    (source : ContextualSignature) :
    {scope : Nat} → K1pContext (k0TargetSignature source) scope → Type
  | encoded {scope} (context : Context source scope) :
      K0ContextImage source (encodeK0Context context)

/-- Closed image receipt for a source judgment. -/
inductive K0JudgmentImage
    (source : ContextualSignature) :
    K1pJudgment (k0TargetSignature source) → Type
  | encoded (judgment : RawJudgment source) :
      K0JudgmentImage source (encodeK0Judgment judgment)

/-- Recover the source type retained by an image receipt. -/
def reflectK0TypeImage
    {source : ContextualSignature} {scope : Nat}
    {target : K1pRawType (k0TargetSignature source) scope} :
    K0TypeImage source target → RawType source scope
  | .encoded type => type

/-- Recover the source term retained by an image receipt. -/
def reflectK0TermImage
    {source : ContextualSignature} {scope : Nat}
    {target : K1pRawTerm (k0TargetSignature source) scope} :
    K0TermImage source target → RawTerm source scope
  | .encoded term => term

/-- Recover the source context retained by an image receipt. -/
def reflectK0ContextImage
    {source : ContextualSignature} {scope : Nat}
    {target : K1pContext (k0TargetSignature source) scope} :
    K0ContextImage source target → Context source scope
  | .encoded context => context

/-- Recover the exact source judgment retained by an image receipt. -/
def reflectK0JudgmentImage
    {source : ContextualSignature}
    {target : K1pJudgment (k0TargetSignature source)} :
    K0JudgmentImage source target → RawJudgment source
  | .encoded judgment => judgment

@[simp] theorem reflectK0TypeImage_encoded
    {source : ContextualSignature} {scope : Nat}
    (type : RawType source scope) :
    reflectK0TypeImage (K0TypeImage.encoded type) = type :=
  rfl

@[simp] theorem reflectK0TermImage_encoded
    {source : ContextualSignature} {scope : Nat}
    (term : RawTerm source scope) :
    reflectK0TermImage (K0TermImage.encoded term) = term :=
  rfl

@[simp] theorem reflectK0ContextImage_encoded
    {source : ContextualSignature} {scope : Nat}
    (context : Context source scope) :
    reflectK0ContextImage (K0ContextImage.encoded context) = context :=
  rfl

@[simp] theorem reflectK0JudgmentImage_encoded
    {source : ContextualSignature}
    (judgment : RawJudgment source) :
    reflectK0JudgmentImage (K0JudgmentImage.encoded judgment) = judgment :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Type
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0BaseType
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Term
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0FamilyArgumentsAt
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Context
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Renaming
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Substitution
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0SubstitutionCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0SubstitutionCode_at
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0JudgmentList
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Judgment_wellFormedContext
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Judgment_wellFormedType
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Judgment_hasType
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Judgment_equalType
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Judgment_equalTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments.rename_transport
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments.substitute_transport
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0BaseType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Type_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Term_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0FamilyArgumentsAt_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Renaming_lift
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Substitution_lift
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0BaseType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Type_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Term_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0FamilyArgumentsAt_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Context_lookup
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0InstantiateTop
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Type_instantiateTop
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK0Term_instantiateTop
#print axioms ConstitutiveSearch.TheoryReconstruction.K0TypeImage
#print axioms ConstitutiveSearch.TheoryReconstruction.K0TermImage
#print axioms ConstitutiveSearch.TheoryReconstruction.K0ContextImage
#print axioms ConstitutiveSearch.TheoryReconstruction.K0JudgmentImage
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK0TypeImage
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK0TermImage
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK0ContextImage
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK0JudgmentImage
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK0TypeImage_encoded
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK0TermImage_encoded
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK0ContextImage_encoded
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK0JudgmentImage_encoded
/- AXIOM_AUDIT_END -/
