import ConstitutiveCircularity.Theory.Contextual.SubstitutionView

/-!
# Contextual judgments and their exact raw codes

The generic signature fixes the five contextual judgment forms.  The raw
instance is indexed by the scope-carrying context produced by the preceding
syntax modules, and its encodings admit constructive decoding.
-/

structure ContextualJudgmentSignature
    (ContextCode : Type)
    (TypeCode : ContextCode → Type)
    (TermCode : ContextCode → Type) where
  Judgment : Type
  wellFormedContext : ContextCode → Judgment
  wellFormedType : (context : ContextCode) → TypeCode context → Judgment
  hasType :
    (context : ContextCode) → TermCode context → TypeCode context →
      Judgment
  equalType :
    (context : ContextCode) → TypeCode context → TypeCode context →
      Judgment
  equalTerm :
    (context : ContextCode) →
      TermCode context → TermCode context → TypeCode context →
        Judgment

structure RawContextCode (signature : ContextualSignature) : Type where
  scope : Nat
  context : Context signature scope

def rawContextCode {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) : RawContextCode signature :=
  ⟨scope, context⟩

abbrev RawTypeCode (signature : ContextualSignature)
    (context : RawContextCode signature) : Type :=
  RawType signature context.scope

abbrev RawTermCode (signature : ContextualSignature)
    (context : RawContextCode signature) : Type :=
  RawTerm signature context.scope

inductive RawSubstitutionCode (signature : ContextualSignature)
    (source : RawContextCode signature) :
    RawContextCode signature → Type
  | empty : RawSubstitutionCode signature source (rawContextCode .empty)
  | extend {scope : Nat} {target : Context signature scope}
      (initial :
        RawSubstitutionCode signature source (rawContextCode target))
      (type : RawType signature scope)
      (term : RawTerm signature source.scope) :
      RawSubstitutionCode signature source
        (rawContextCode (.extend target type))

namespace RawSubstitutionCode

def termAt
    {signature : ContextualSignature}
    {source target : RawContextCode signature} :
    (code : RawSubstitutionCode signature source target) →
      Fin target.scope → RawTerm signature source.scope
  | .empty, index => Fin.elim0 index
  | .extend initial _ term, ⟨position, bound⟩ =>
      match position with
      | 0 => term
      | prior + 1 =>
          initial.termAt ⟨prior, Nat.lt_of_succ_lt_succ bound⟩

def length
    {signature : ContextualSignature}
    {source target : RawContextCode signature} :
    RawSubstitutionCode signature source target → Nat
  | .empty => 0
  | .extend initial _ _ => initial.length + 1

end RawSubstitutionCode

structure RawTypingJudgmentPayload
    (signature : ContextualSignature) : Type where
  context : RawContextCode signature
  term : RawTermCode signature context
  type : RawTypeCode signature context

inductive RawNonTypingJudgmentPayload
    (signature : ContextualSignature) : Type
  | wellFormedContext (context : RawContextCode signature)
  | wellFormedType (context : RawContextCode signature)
      (type : RawTypeCode signature context)
  | equalType (context : RawContextCode signature)
      (left right : RawTypeCode signature context)
  | equalTerm (context : RawContextCode signature)
      (left right : RawTermCode signature context)
      (type : RawTypeCode signature context)

inductive RawJudgment (signature : ContextualSignature) : Type
  | typing (payload : RawTypingJudgmentPayload signature)
  | nonTyping (payload : RawNonTypingJudgmentPayload signature)

namespace RawJudgment

def wellFormedContext {signature : ContextualSignature}
    (context : RawContextCode signature) : RawJudgment signature :=
  .nonTyping (.wellFormedContext context)

def wellFormedType {signature : ContextualSignature}
    (context : RawContextCode signature)
    (type : RawTypeCode signature context) : RawJudgment signature :=
  .nonTyping (.wellFormedType context type)

def hasType {signature : ContextualSignature}
    (context : RawContextCode signature)
    (term : RawTermCode signature context)
    (type : RawTypeCode signature context) : RawJudgment signature :=
  .typing ⟨context, term, type⟩

def equalType {signature : ContextualSignature}
    (context : RawContextCode signature)
    (left right : RawTypeCode signature context) : RawJudgment signature :=
  .nonTyping (.equalType context left right)

def equalTerm {signature : ContextualSignature}
    (context : RawContextCode signature)
    (left right : RawTermCode signature context)
    (type : RawTypeCode signature context) : RawJudgment signature :=
  .nonTyping (.equalTerm context left right type)

end RawJudgment

structure RawContextSyntaxCode : Type where
  scope : Nat
  entries : List RawSyntaxCode
  deriving DecidableEq

inductive RawJudgmentCode : Type
  | wellFormedContext : RawContextSyntaxCode → RawJudgmentCode
  | wellFormedType : RawContextSyntaxCode → RawSyntaxCode →
      RawJudgmentCode
  | hasType : RawContextSyntaxCode → RawSyntaxCode → RawSyntaxCode →
      RawJudgmentCode
  | equalType : RawContextSyntaxCode → RawSyntaxCode → RawSyntaxCode →
      RawJudgmentCode
  | equalTerm : RawContextSyntaxCode → RawSyntaxCode → RawSyntaxCode →
      RawSyntaxCode → RawJudgmentCode
  deriving DecidableEq

def encodeContext {signature : ContextualSignature} {scope : Nat} :
    Context signature scope → List RawSyntaxCode
  | .empty => []
  | .extend context type => encodeRawType type :: encodeContext context

def decodeContext (signature : ContextualSignature) :
    (scope : Nat) → List RawSyntaxCode → Option (Context signature scope)
  | 0, [] => some .empty
  | 0, _ :: _ => none
  | _ + 1, [] => none
  | scope + 1, typeCode :: contextCodes =>
      match decodeRawType signature scope typeCode with
      | some type =>
          match decodeContext signature scope contextCodes with
          | some context => some (.extend context type)
          | none => none
      | none => none

set_option linter.defProp false in
def decodeEncodeContextExact
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) :
    decodeContext signature scope (encodeContext context) = some context :=
  match context with
  | .empty => rfl
  | .extend initial type => by
      simp only [encodeContext, decodeContext]
      rw [decodeEncodeRawTypeExact type]
      rw [decodeEncodeContextExact initial]

theorem encodeContext_injective
    {signature : ContextualSignature} {scope : Nat} :
    Function.Injective (@encodeContext signature scope) := by
  intro left right exact
  have decoded := congrArg (decodeContext signature scope) exact
  rw [decodeEncodeContextExact left, decodeEncodeContextExact right] at decoded
  exact Option.some.inj decoded

def encodeRawContextCode {signature : ContextualSignature}
    (context : RawContextCode signature) : RawContextSyntaxCode :=
  ⟨context.scope, encodeContext context.context⟩

def decodeRawContextCode (signature : ContextualSignature)
    (code : RawContextSyntaxCode) : Option (RawContextCode signature) :=
  match decodeContext signature code.scope code.entries with
  | some context => some ⟨code.scope, context⟩
  | none => none

theorem decodeEncodeRawContextCodeExact
    {signature : ContextualSignature}
    (context : RawContextCode signature) :
    decodeRawContextCode signature (encodeRawContextCode context) =
      some context := by
  cases context with
  | mk scope context =>
      simp only [encodeRawContextCode, decodeRawContextCode]
      rw [decodeEncodeContextExact context]

theorem encodeRawContextCode_injective
    {signature : ContextualSignature} :
    Function.Injective (@encodeRawContextCode signature) := by
  intro left right exact
  have decoded := congrArg (decodeRawContextCode signature) exact
  rw [decodeEncodeRawContextCodeExact left,
    decodeEncodeRawContextCodeExact right] at decoded
  exact Option.some.inj decoded

def encodeRawJudgment {signature : ContextualSignature} :
    RawJudgment signature → RawJudgmentCode
  | .nonTyping (.wellFormedContext context) =>
      .wellFormedContext (encodeRawContextCode context)
  | .nonTyping (.wellFormedType context type) =>
      .wellFormedType (encodeRawContextCode context) (encodeRawType type)
  | .typing payload =>
      .hasType (encodeRawContextCode payload.context)
        (encodeRawTerm payload.term) (encodeRawType payload.type)
  | .nonTyping (.equalType context left right) =>
      .equalType (encodeRawContextCode context)
        (encodeRawType left) (encodeRawType right)
  | .nonTyping (.equalTerm context left right type) =>
      .equalTerm (encodeRawContextCode context)
        (encodeRawTerm left) (encodeRawTerm right) (encodeRawType type)

def decodeRawJudgment (signature : ContextualSignature) :
    RawJudgmentCode → Option (RawJudgment signature)
  | .wellFormedContext contextCode =>
      match decodeRawContextCode signature contextCode with
      | some context => some (.wellFormedContext context)
      | none => none
  | .wellFormedType contextCode typeCode =>
      match decodeRawContextCode signature contextCode with
      | some context =>
          match decodeRawType signature context.scope typeCode with
          | some type => some (.wellFormedType context type)
          | none => none
      | none => none
  | .hasType contextCode termCode typeCode =>
      match decodeRawContextCode signature contextCode with
      | some context =>
          match decodeRawTerm signature context.scope termCode with
          | some term =>
              match decodeRawType signature context.scope typeCode with
              | some type => some (.hasType context term type)
              | none => none
          | none => none
      | none => none
  | .equalType contextCode leftCode rightCode =>
      match decodeRawContextCode signature contextCode with
      | some context =>
          match decodeRawType signature context.scope leftCode with
          | some left =>
              match decodeRawType signature context.scope rightCode with
              | some right => some (.equalType context left right)
              | none => none
          | none => none
      | none => none
  | .equalTerm contextCode leftCode rightCode typeCode =>
      match decodeRawContextCode signature contextCode with
      | some context =>
          match decodeRawTerm signature context.scope leftCode with
          | some left =>
              match decodeRawTerm signature context.scope rightCode with
              | some right =>
                  match decodeRawType signature context.scope typeCode with
                  | some type => some (.equalTerm context left right type)
                  | none => none
              | none => none
          | none => none
      | none => none

set_option linter.defProp false in
def decodeEncodeRawJudgmentExact {signature : ContextualSignature}
    (judgment : RawJudgment signature) :
    decodeRawJudgment signature (encodeRawJudgment judgment) =
      some judgment := by
  cases judgment with
  | typing payload =>
      cases payload with
      | mk context term type =>
        simp only [encodeRawJudgment, decodeRawJudgment, RawJudgment.hasType]
        rw [decodeEncodeRawContextCodeExact]
        simp only
        rw [decodeEncodeRawTermExact, decodeEncodeRawTypeExact]
  | nonTyping payload =>
    cases payload with
    | wellFormedContext context =>
      simp only [encodeRawJudgment, decodeRawJudgment,
        RawJudgment.wellFormedContext]
      rw [decodeEncodeRawContextCodeExact]
    | wellFormedType context type =>
      simp only [encodeRawJudgment, decodeRawJudgment,
        RawJudgment.wellFormedType]
      rw [decodeEncodeRawContextCodeExact]
      simp only
      rw [decodeEncodeRawTypeExact]
    | equalType context left right =>
      simp only [encodeRawJudgment, decodeRawJudgment,
        RawJudgment.equalType]
      rw [decodeEncodeRawContextCodeExact]
      simp only
      rw [decodeEncodeRawTypeExact, decodeEncodeRawTypeExact]
    | equalTerm context left right type =>
      simp only [encodeRawJudgment, decodeRawJudgment,
        RawJudgment.equalTerm]
      rw [decodeEncodeRawContextCodeExact]
      simp only
      rw [decodeEncodeRawTermExact, decodeEncodeRawTermExact,
          decodeEncodeRawTypeExact]

theorem encodeRawJudgment_injective {signature : ContextualSignature} :
    Function.Injective (@encodeRawJudgment signature) := by
  intro left right exact
  have decoded := congrArg (decodeRawJudgment signature) exact
  rw [decodeEncodeRawJudgmentExact left,
    decodeEncodeRawJudgmentExact right] at decoded
  exact Option.some.inj decoded

def rawJudgmentEquality {signature : ContextualSignature}
    (left right : RawJudgment signature) : Decidable (left = right) :=
  match decEq (encodeRawJudgment left) (encodeRawJudgment right) with
  | isTrue exact => isTrue (encodeRawJudgment_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeRawJudgment exact))

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualJudgmentSignature
#print axioms RawContextCode
#print axioms RawTypeCode
#print axioms RawTermCode
#print axioms RawSubstitutionCode
#print axioms RawSubstitutionCode.termAt
#print axioms RawSubstitutionCode.length
#print axioms RawTypingJudgmentPayload
#print axioms RawNonTypingJudgmentPayload
#print axioms RawJudgment
#print axioms RawJudgment.wellFormedContext
#print axioms RawJudgment.wellFormedType
#print axioms RawJudgment.hasType
#print axioms RawJudgment.equalType
#print axioms RawJudgment.equalTerm
#print axioms RawContextSyntaxCode
#print axioms RawJudgmentCode
#print axioms encodeContext
#print axioms decodeContext
#print axioms decodeEncodeContextExact
#print axioms encodeContext_injective
#print axioms encodeRawContextCode
#print axioms decodeRawContextCode
#print axioms decodeEncodeRawContextCodeExact
#print axioms encodeRawContextCode_injective
#print axioms encodeRawJudgment
#print axioms decodeRawJudgment
#print axioms decodeEncodeRawJudgmentExact
#print axioms encodeRawJudgment_injective
#print axioms rawJudgmentEquality
#print axioms rawContextCode
/- AXIOM_AUDIT_END -/
