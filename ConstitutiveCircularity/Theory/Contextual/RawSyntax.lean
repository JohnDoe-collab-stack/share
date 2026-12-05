import ConstitutiveCircularity.Theory.Contextual.ContextualSignature

/-!
# Scope-indexed raw contextual syntax

Types and terms are indexed only by their finite scope.  Typing remains a
separate judgment.  Type-family arguments are stored in a vector whose length
is the arity carried by the selected family symbol.
-/

mutual
  inductive RawType (signature : ContextualSignature) : Nat → Type
    | base {scope : Nat} :
        Fin signature.baseTypeCount → RawType signature scope
    | family {scope : Nat} :
        (symbol : Fin signature.typeFamilyCount) →
        RawTermVector signature scope (signature.typeFamilyArity symbol) →
          RawType signature scope
    | pi {scope : Nat} :
        RawType signature scope → RawType signature (scope + 1) →
          RawType signature scope

  inductive RawTerm (signature : ContextualSignature) : Nat → Type
    | var {scope : Nat} : Fin scope → RawTerm signature scope
    | abstraction {scope : Nat} :
        RawType signature scope → RawTerm signature (scope + 1) →
          RawTerm signature scope
    | application {scope : Nat} :
        RawTerm signature scope → RawTerm signature scope →
          RawTerm signature scope

  inductive RawTermVector (signature : ContextualSignature) : Nat → Nat → Type
    | nil {scope : Nat} : RawTermVector signature scope 0
    | cons {scope length : Nat} :
        RawTerm signature scope → RawTermVector signature scope length →
          RawTermVector signature scope (length + 1)
end

inductive RawSyntaxCode : Type
  | typeBase : Nat → RawSyntaxCode
  | typeFamily : Nat → List RawSyntaxCode → RawSyntaxCode
  | typePi : RawSyntaxCode → RawSyntaxCode → RawSyntaxCode
  | termVariable : Nat → RawSyntaxCode
  | termAbstraction : RawSyntaxCode → RawSyntaxCode → RawSyntaxCode
  | termApplication : RawSyntaxCode → RawSyntaxCode → RawSyntaxCode

mutual
  def rawSyntaxCodeEquality :
      (left right : RawSyntaxCode) → Decidable (left = right)
    | .typeBase left, .typeBase right =>
        match decEq left right with
        | isTrue exact => isTrue (by cases exact; rfl)
        | isFalse different => isFalse (fun exact => by
            cases exact
            exact different rfl)
    | .typeFamily leftSymbol leftArguments,
        .typeFamily rightSymbol rightArguments =>
        match decEq leftSymbol rightSymbol with
        | isFalse different => isFalse (fun exact => by
            cases exact
            exact different rfl)
        | isTrue symbolExact =>
            match rawSyntaxCodeListEquality leftArguments rightArguments with
            | isFalse different => isFalse (fun exact => by
                cases exact
                exact different rfl)
            | isTrue argumentsExact => isTrue (by
                cases symbolExact
                cases argumentsExact
                rfl)
    | .typePi leftDomain leftCodomain, .typePi rightDomain rightCodomain =>
        match rawSyntaxCodeEquality leftDomain rightDomain with
        | isFalse different => isFalse (fun exact => by
            cases exact
            exact different rfl)
        | isTrue domainExact =>
            match rawSyntaxCodeEquality leftCodomain rightCodomain with
            | isFalse different => isFalse (fun exact => by
                cases exact
                exact different rfl)
            | isTrue codomainExact => isTrue (by
                cases domainExact
                cases codomainExact
                rfl)
    | .termVariable left, .termVariable right =>
        match decEq left right with
        | isTrue exact => isTrue (by cases exact; rfl)
        | isFalse different => isFalse (fun exact => by
            cases exact
            exact different rfl)
    | .termAbstraction leftDomain leftBody,
        .termAbstraction rightDomain rightBody =>
        match rawSyntaxCodeEquality leftDomain rightDomain with
        | isFalse different => isFalse (fun exact => by
            cases exact
            exact different rfl)
        | isTrue domainExact =>
            match rawSyntaxCodeEquality leftBody rightBody with
            | isFalse different => isFalse (fun exact => by
                cases exact
                exact different rfl)
            | isTrue bodyExact => isTrue (by
                cases domainExact
                cases bodyExact
                rfl)
    | .termApplication leftFunction leftArgument,
        .termApplication rightFunction rightArgument =>
        match rawSyntaxCodeEquality leftFunction rightFunction with
        | isFalse different => isFalse (fun exact => by
            cases exact
            exact different rfl)
        | isTrue functionExact =>
            match rawSyntaxCodeEquality leftArgument rightArgument with
            | isFalse different => isFalse (fun exact => by
                cases exact
                exact different rfl)
            | isTrue argumentExact => isTrue (by
                cases functionExact
                cases argumentExact
                rfl)
    | .typeBase _, .typeFamily _ _ => isFalse (fun exact => by cases exact)
    | .typeBase _, .typePi _ _ => isFalse (fun exact => by cases exact)
    | .typeBase _, .termVariable _ => isFalse (fun exact => by cases exact)
    | .typeBase _, .termAbstraction _ _ => isFalse (fun exact => by cases exact)
    | .typeBase _, .termApplication _ _ => isFalse (fun exact => by cases exact)
    | .typeFamily _ _, .typeBase _ => isFalse (fun exact => by cases exact)
    | .typeFamily _ _, .typePi _ _ => isFalse (fun exact => by cases exact)
    | .typeFamily _ _, .termVariable _ => isFalse (fun exact => by cases exact)
    | .typeFamily _ _, .termAbstraction _ _ => isFalse (fun exact => by cases exact)
    | .typeFamily _ _, .termApplication _ _ => isFalse (fun exact => by cases exact)
    | .typePi _ _, .typeBase _ => isFalse (fun exact => by cases exact)
    | .typePi _ _, .typeFamily _ _ => isFalse (fun exact => by cases exact)
    | .typePi _ _, .termVariable _ => isFalse (fun exact => by cases exact)
    | .typePi _ _, .termAbstraction _ _ => isFalse (fun exact => by cases exact)
    | .typePi _ _, .termApplication _ _ => isFalse (fun exact => by cases exact)
    | .termVariable _, .typeBase _ => isFalse (fun exact => by cases exact)
    | .termVariable _, .typeFamily _ _ => isFalse (fun exact => by cases exact)
    | .termVariable _, .typePi _ _ => isFalse (fun exact => by cases exact)
    | .termVariable _, .termAbstraction _ _ => isFalse (fun exact => by cases exact)
    | .termVariable _, .termApplication _ _ => isFalse (fun exact => by cases exact)
    | .termAbstraction _ _, .typeBase _ => isFalse (fun exact => by cases exact)
    | .termAbstraction _ _, .typeFamily _ _ => isFalse (fun exact => by cases exact)
    | .termAbstraction _ _, .typePi _ _ => isFalse (fun exact => by cases exact)
    | .termAbstraction _ _, .termVariable _ => isFalse (fun exact => by cases exact)
    | .termAbstraction _ _, .termApplication _ _ => isFalse (fun exact => by cases exact)
    | .termApplication _ _, .typeBase _ => isFalse (fun exact => by cases exact)
    | .termApplication _ _, .typeFamily _ _ => isFalse (fun exact => by cases exact)
    | .termApplication _ _, .typePi _ _ => isFalse (fun exact => by cases exact)
    | .termApplication _ _, .termVariable _ => isFalse (fun exact => by cases exact)
    | .termApplication _ _, .termAbstraction _ _ => isFalse (fun exact => by cases exact)

  def rawSyntaxCodeListEquality :
      (left right : List RawSyntaxCode) → Decidable (left = right)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun exact => by cases exact)
    | _ :: _, [] => isFalse (fun exact => by cases exact)
    | leftHead :: leftTail, rightHead :: rightTail =>
        match rawSyntaxCodeEquality leftHead rightHead with
        | isFalse different => isFalse (fun exact => by
            cases exact
            exact different rfl)
        | isTrue headExact =>
            match rawSyntaxCodeListEquality leftTail rightTail with
            | isFalse different => isFalse (fun exact => by
                cases exact
                exact different rfl)
            | isTrue tailExact => isTrue (by
                cases headExact
                cases tailExact
                rfl)
end

instance instDecidableEqRawSyntaxCode : DecidableEq RawSyntaxCode :=
  rawSyntaxCodeEquality

mutual
  def encodeRawType {signature : ContextualSignature} {scope : Nat} :
      RawType signature scope → RawSyntaxCode
    | .base symbol => .typeBase symbol.1
    | .family symbol arguments =>
        .typeFamily symbol.1 (encodeRawTermVector arguments)
    | .pi domain codomain =>
        .typePi (encodeRawType domain) (encodeRawType codomain)

  def encodeRawTerm {signature : ContextualSignature} {scope : Nat} :
      RawTerm signature scope → RawSyntaxCode
    | .var index => .termVariable index.1
    | .abstraction domain body =>
        .termAbstraction (encodeRawType domain) (encodeRawTerm body)
    | .application function argument =>
        .termApplication (encodeRawTerm function) (encodeRawTerm argument)

  def encodeRawTermVector
      {signature : ContextualSignature} {scope length : Nat} :
      RawTermVector signature scope length → List RawSyntaxCode
    | .nil => []
    | .cons head tail => encodeRawTerm head :: encodeRawTermVector tail
end

def finOfNat? (bound value : Nat) : Option (Fin bound) :=
  if inside : value < bound then some ⟨value, inside⟩ else none

theorem finOfNat?_exact {bound : Nat} (value : Fin bound) :
    finOfNat? bound value.1 = some value := by
  unfold finOfNat?
  rw [dif_pos value.2]

mutual
  def decodeRawType (signature : ContextualSignature) (scope : Nat) :
      RawSyntaxCode → Option (RawType signature scope)
    | .typeBase symbolCode =>
        match finOfNat? signature.baseTypeCount symbolCode with
        | some symbol => some (.base symbol)
        | none => none
    | .typeFamily symbolCode argumentCodes =>
        match finOfNat? signature.typeFamilyCount symbolCode with
        | some symbol =>
            match decodeRawTermVector signature scope
                (signature.typeFamilyArity symbol) argumentCodes with
            | some arguments => some (.family symbol arguments)
            | none => none
        | none => none
    | .typePi domainCode codomainCode =>
        match decodeRawType signature scope domainCode with
        | some domain =>
            match decodeRawType signature (scope + 1) codomainCode with
            | some codomain => some (.pi domain codomain)
            | none => none
        | none => none
    | .termVariable _ => none
    | .termAbstraction _ _ => none
    | .termApplication _ _ => none

  def decodeRawTerm (signature : ContextualSignature) (scope : Nat) :
      RawSyntaxCode → Option (RawTerm signature scope)
    | .termVariable indexCode =>
        match finOfNat? scope indexCode with
        | some index => some (.var index)
        | none => none
    | .termAbstraction domainCode bodyCode =>
        match decodeRawType signature scope domainCode with
        | some domain =>
            match decodeRawTerm signature (scope + 1) bodyCode with
            | some body => some (.abstraction domain body)
            | none => none
        | none => none
    | .termApplication functionCode argumentCode =>
        match decodeRawTerm signature scope functionCode with
        | some function =>
            match decodeRawTerm signature scope argumentCode with
            | some argument => some (.application function argument)
            | none => none
        | none => none
    | .typeBase _ => none
    | .typeFamily _ _ => none
    | .typePi _ _ => none

  def decodeRawTermVector (signature : ContextualSignature) (scope : Nat) :
      (length : Nat) → List RawSyntaxCode →
        Option (RawTermVector signature scope length)
    | 0, [] => some .nil
    | 0, _ :: _ => none
    | _ + 1, [] => none
    | length + 1, headCode :: tailCodes =>
        match decodeRawTerm signature scope headCode with
        | some head =>
            match decodeRawTermVector signature scope length tailCodes with
            | some tail => some (.cons head tail)
            | none => none
        | none => none
end

set_option linter.defProp false in
mutual
  def decodeEncodeRawTypeExact
      {signature : ContextualSignature} {scope : Nat}
      (type : RawType signature scope) :
      decodeRawType signature scope (encodeRawType type) = some type :=
    match type with
    | .base symbol => by
        simp only [encodeRawType, decodeRawType]
        rw [finOfNat?_exact]
    | .family symbol arguments => by
        simp only [encodeRawType, decodeRawType]
        rw [finOfNat?_exact]
        simp only
        rw [decodeEncodeRawTermVectorExact arguments]
    | .pi domain codomain => by
        simp only [encodeRawType, decodeRawType]
        rw [decodeEncodeRawTypeExact domain]
        rw [decodeEncodeRawTypeExact codomain]

  def decodeEncodeRawTermExact
      {signature : ContextualSignature} {scope : Nat}
      (term : RawTerm signature scope) :
      decodeRawTerm signature scope (encodeRawTerm term) = some term :=
    match term with
    | .var index => by
        simp only [encodeRawTerm, decodeRawTerm]
        rw [finOfNat?_exact]
    | .abstraction domain body => by
        simp only [encodeRawTerm, decodeRawTerm]
        rw [decodeEncodeRawTypeExact domain]
        rw [decodeEncodeRawTermExact body]
    | .application function argument => by
        simp only [encodeRawTerm, decodeRawTerm]
        rw [decodeEncodeRawTermExact function]
        rw [decodeEncodeRawTermExact argument]

  def decodeEncodeRawTermVectorExact
      {signature : ContextualSignature} {scope length : Nat}
      (arguments : RawTermVector signature scope length) :
      decodeRawTermVector signature scope length
          (encodeRawTermVector arguments) = some arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail => by
        simp only [encodeRawTermVector, decodeRawTermVector]
        rw [decodeEncodeRawTermExact head]
        rw [decodeEncodeRawTermVectorExact tail]
end

theorem encodeRawType_injective
    {signature : ContextualSignature} {scope : Nat} :
    Function.Injective (@encodeRawType signature scope) := by
  intro left right exact
  have decoded := congrArg (decodeRawType signature scope) exact
  rw [decodeEncodeRawTypeExact left, decodeEncodeRawTypeExact right] at decoded
  exact Option.some.inj decoded

theorem encodeRawTerm_injective
    {signature : ContextualSignature} {scope : Nat} :
    Function.Injective (@encodeRawTerm signature scope) := by
  intro left right exact
  have decoded := congrArg (decodeRawTerm signature scope) exact
  rw [decodeEncodeRawTermExact left, decodeEncodeRawTermExact right] at decoded
  exact Option.some.inj decoded

theorem encodeRawTermVector_injective
    {signature : ContextualSignature} {scope length : Nat} :
    Function.Injective (@encodeRawTermVector signature scope length) := by
  intro left right exact
  have decoded := congrArg (decodeRawTermVector signature scope length) exact
  rw [decodeEncodeRawTermVectorExact left,
    decodeEncodeRawTermVectorExact right] at decoded
  exact Option.some.inj decoded

def rawTypeEquality {signature : ContextualSignature} {scope : Nat}
    (left right : RawType signature scope) : Decidable (left = right) :=
  match decEq (encodeRawType left) (encodeRawType right) with
  | isTrue exact => isTrue (encodeRawType_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeRawType exact))

def rawTermEquality {signature : ContextualSignature} {scope : Nat}
    (left right : RawTerm signature scope) : Decidable (left = right) :=
  match decEq (encodeRawTerm left) (encodeRawTerm right) with
  | isTrue exact => isTrue (encodeRawTerm_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeRawTerm exact))

def rawTermVectorEquality
    {signature : ContextualSignature} {scope length : Nat}
    (left right : RawTermVector signature scope length) :
    Decidable (left = right) :=
  match decEq (encodeRawTermVector left) (encodeRawTermVector right) with
  | isTrue exact => isTrue (encodeRawTermVector_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeRawTermVector exact))

instance instDecidableEqRawType
    {signature : ContextualSignature} {scope : Nat} :
    DecidableEq (RawType signature scope) := rawTypeEquality

instance instDecidableEqRawTerm
    {signature : ContextualSignature} {scope : Nat} :
    DecidableEq (RawTerm signature scope) := rawTermEquality

instance instDecidableEqRawTermVector
    {signature : ContextualSignature} {scope length : Nat} :
    DecidableEq (RawTermVector signature scope length) := rawTermVectorEquality

/- AXIOM_AUDIT_BEGIN -/
#print axioms RawType
#print axioms RawTerm
#print axioms RawTermVector
#print axioms RawSyntaxCode
#print axioms rawSyntaxCodeEquality
#print axioms rawSyntaxCodeListEquality
#print axioms instDecidableEqRawSyntaxCode
#print axioms encodeRawType
#print axioms encodeRawTerm
#print axioms encodeRawTermVector
#print axioms finOfNat?
#print axioms finOfNat?_exact
#print axioms decodeRawType
#print axioms decodeRawTerm
#print axioms decodeRawTermVector
#print axioms decodeEncodeRawTypeExact
#print axioms decodeEncodeRawTermExact
#print axioms decodeEncodeRawTermVectorExact
#print axioms encodeRawType_injective
#print axioms encodeRawTerm_injective
#print axioms encodeRawTermVector_injective
#print axioms rawTypeEquality
#print axioms rawTermEquality
#print axioms rawTermVectorEquality
#print axioms instDecidableEqRawType
#print axioms instDecidableEqRawTerm
#print axioms instDecidableEqRawTermVector
/- AXIOM_AUDIT_END -/
