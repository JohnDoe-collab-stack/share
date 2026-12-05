import ConstitutiveCircularity.Theory.Contextual.Judgment

/-!
# Positive classification of contextual judgments

Every judgment is classified into one of the five forms fixed by
`ContextualJudgmentSignature`.  The view's index is the reconstruction
certificate; the raw classifier computes this view directly.
-/

inductive ContextualJudgmentView
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    (signature : ContextualJudgmentSignature ContextCode TypeCode TermCode) :
    signature.Judgment → Type
  | wellFormedContext (context : ContextCode) :
      ContextualJudgmentView signature (signature.wellFormedContext context)
  | wellFormedType (context : ContextCode) (type : TypeCode context) :
      ContextualJudgmentView signature (signature.wellFormedType context type)
  | hasType (context : ContextCode) (term : TermCode context)
      (type : TypeCode context) :
      ContextualJudgmentView signature (signature.hasType context term type)
  | equalType (context : ContextCode) (left right : TypeCode context) :
      ContextualJudgmentView signature (signature.equalType context left right)
  | equalTerm (context : ContextCode) (left right : TermCode context)
      (type : TypeCode context) :
      ContextualJudgmentView signature
        (signature.equalTerm context left right type)

structure TotalContextualJudgmentClassification
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    (signature : ContextualJudgmentSignature ContextCode TypeCode TermCode) where
  classifyJudgment :
    (judgment : signature.Judgment) → ContextualJudgmentView signature judgment
  classifyWellFormedContextExact :
    (context : ContextCode) →
      classifyJudgment (signature.wellFormedContext context) =
        ContextualJudgmentView.wellFormedContext context
  classifyWellFormedTypeExact :
    (context : ContextCode) → (type : TypeCode context) →
      classifyJudgment (signature.wellFormedType context type) =
        ContextualJudgmentView.wellFormedType context type
  classifyHasTypeExact :
    (context : ContextCode) → (term : TermCode context) →
    (type : TypeCode context) →
      classifyJudgment (signature.hasType context term type) =
        ContextualJudgmentView.hasType context term type
  classifyEqualTypeExact :
    (context : ContextCode) → (left right : TypeCode context) →
      classifyJudgment (signature.equalType context left right) =
        ContextualJudgmentView.equalType context left right
  classifyEqualTermExact :
    (context : ContextCode) → (left right : TermCode context) →
    (type : TypeCode context) →
      classifyJudgment (signature.equalTerm context left right type) =
        ContextualJudgmentView.equalTerm context left right type

def rawJudgmentSignature (signature : ContextualSignature) :
    ContextualJudgmentSignature
      (RawContextCode signature)
      (RawTypeCode signature)
      (RawTermCode signature) where
  Judgment := RawJudgment signature
  wellFormedContext := RawJudgment.wellFormedContext
  wellFormedType := RawJudgment.wellFormedType
  hasType := RawJudgment.hasType
  equalType := RawJudgment.equalType
  equalTerm := RawJudgment.equalTerm

def rawJudgmentClassification (signature : ContextualSignature) :
    TotalContextualJudgmentClassification (rawJudgmentSignature signature) where
  classifyJudgment
    | .typing payload =>
        .hasType payload.context payload.term payload.type
    | .nonTyping (.wellFormedContext context) =>
        .wellFormedContext context
    | .nonTyping (.wellFormedType context type) =>
        .wellFormedType context type
    | .nonTyping (.equalType context left right) =>
        .equalType context left right
    | .nonTyping (.equalTerm context left right type) =>
        .equalTerm context left right type
  classifyWellFormedContextExact _ := rfl
  classifyWellFormedTypeExact _ _ := rfl
  classifyHasTypeExact _ _ _ := rfl
  classifyEqualTypeExact _ _ _ := rfl
  classifyEqualTermExact _ _ _ _ := rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualJudgmentView
#print axioms TotalContextualJudgmentClassification
#print axioms rawJudgmentSignature
#print axioms rawJudgmentClassification
/- AXIOM_AUDIT_END -/
