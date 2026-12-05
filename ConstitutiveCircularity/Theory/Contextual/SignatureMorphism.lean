import ConstitutiveCircularity.Theory.Contextual.Renaming

/-!
# Morphisms of contextual signatures

A signature morphism preserves base symbols, family symbols, arities and the
base type expected at every parameter position.  The induced translations of
raw syntax are calculated recursively and retain the original scope.
-/

def transportFin {left right : Nat} (exact : left = right) :
    Fin left → Fin right :=
  exact ▸ id

theorem transportFin_trans
    {first second third : Nat}
    (left : first = second) (right : second = third)
    (value : Fin first) :
    transportFin right (transportFin left value) =
      transportFin (left.trans right) value := by
  cases left
  cases right
  rfl

def transportRawTermVector
    {signature : ContextualSignature} {scope left right : Nat}
    (exact : left = right) :
    RawTermVector signature scope left → RawTermVector signature scope right :=
  exact ▸ id

theorem transportRawTermVector_trans
    {signature : ContextualSignature} {scope first second third : Nat}
    (left : first = second) (right : second = third)
    (arguments : RawTermVector signature scope first) :
    transportRawTermVector right
        (transportRawTermVector left arguments) =
      transportRawTermVector (left.trans right) arguments := by
  cases left
  cases right
  rfl

theorem encodeRawTermVector_transport
    {signature : ContextualSignature} {scope left right : Nat}
    (exact : left = right)
    (arguments : RawTermVector signature scope left) :
    encodeRawTermVector (transportRawTermVector exact arguments) =
      encodeRawTermVector arguments := by
  cases exact
  rfl

inductive SymbolicRawSyntaxCode (BaseSymbol FamilySymbol : Type) : Type
  | typeBase : BaseSymbol → SymbolicRawSyntaxCode BaseSymbol FamilySymbol
  | typeFamily :
      FamilySymbol → List (SymbolicRawSyntaxCode BaseSymbol FamilySymbol) →
        SymbolicRawSyntaxCode BaseSymbol FamilySymbol
  | typePi :
      SymbolicRawSyntaxCode BaseSymbol FamilySymbol →
      SymbolicRawSyntaxCode BaseSymbol FamilySymbol →
        SymbolicRawSyntaxCode BaseSymbol FamilySymbol
  | termVariable : Nat → SymbolicRawSyntaxCode BaseSymbol FamilySymbol
  | termAbstraction :
      SymbolicRawSyntaxCode BaseSymbol FamilySymbol →
      SymbolicRawSyntaxCode BaseSymbol FamilySymbol →
        SymbolicRawSyntaxCode BaseSymbol FamilySymbol
  | termApplication :
      SymbolicRawSyntaxCode BaseSymbol FamilySymbol →
      SymbolicRawSyntaxCode BaseSymbol FamilySymbol →
        SymbolicRawSyntaxCode BaseSymbol FamilySymbol

mutual
  def mapSymbolicRawSyntaxCode
      {SourceBase SourceFamily TargetBase TargetFamily : Type}
      (mapBase : SourceBase → TargetBase)
      (mapFamily : SourceFamily → TargetFamily) :
      SymbolicRawSyntaxCode SourceBase SourceFamily →
        SymbolicRawSyntaxCode TargetBase TargetFamily
    | .typeBase symbol => .typeBase (mapBase symbol)
    | .typeFamily symbol arguments =>
        .typeFamily (mapFamily symbol)
          (mapSymbolicRawSyntaxCodeList mapBase mapFamily arguments)
    | .typePi domain codomain =>
        .typePi (mapSymbolicRawSyntaxCode mapBase mapFamily domain)
          (mapSymbolicRawSyntaxCode mapBase mapFamily codomain)
    | .termVariable index => .termVariable index
    | .termAbstraction domain body =>
        .termAbstraction (mapSymbolicRawSyntaxCode mapBase mapFamily domain)
          (mapSymbolicRawSyntaxCode mapBase mapFamily body)
    | .termApplication function argument =>
        .termApplication (mapSymbolicRawSyntaxCode mapBase mapFamily function)
          (mapSymbolicRawSyntaxCode mapBase mapFamily argument)

  def mapSymbolicRawSyntaxCodeList
      {SourceBase SourceFamily TargetBase TargetFamily : Type}
      (mapBase : SourceBase → TargetBase)
      (mapFamily : SourceFamily → TargetFamily) :
      List (SymbolicRawSyntaxCode SourceBase SourceFamily) →
        List (SymbolicRawSyntaxCode TargetBase TargetFamily)
    | [] => []
    | head :: tail =>
        mapSymbolicRawSyntaxCode mapBase mapFamily head ::
          mapSymbolicRawSyntaxCodeList mapBase mapFamily tail
end

theorem mapSymbolicRawSyntaxCode_injective
    {SourceBase SourceFamily TargetBase TargetFamily : Type}
    (mapBase : SourceBase → TargetBase)
    (mapFamily : SourceFamily → TargetFamily)
    (baseInjective : Function.Injective mapBase)
    (familyInjective : Function.Injective mapFamily) :
    Function.Injective (mapSymbolicRawSyntaxCode mapBase mapFamily) :=
  SymbolicRawSyntaxCode.rec
    (motive_1 := fun left => ∀ right,
      mapSymbolicRawSyntaxCode mapBase mapFamily left =
        mapSymbolicRawSyntaxCode mapBase mapFamily right → left = right)
    (motive_2 := fun left => ∀ right,
      mapSymbolicRawSyntaxCodeList mapBase mapFamily left =
        mapSymbolicRawSyntaxCodeList mapBase mapFamily right → left = right)
    (fun left right exact =>
      match right with
      | .typeBase right => by
          simp only [mapSymbolicRawSyntaxCode] at exact
          injection exact with mappedExact
          cases baseInjective mappedExact
          rfl
      | .typeFamily _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typePi _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termVariable _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termAbstraction _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termApplication _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact)
    (fun leftSymbol leftArguments argumentsInjective right exact =>
      match right with
      | .typeBase _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typeFamily rightSymbol rightArguments => by
          simp only [mapSymbolicRawSyntaxCode] at exact
          injection exact with symbolExact argumentsExact
          cases familyInjective symbolExact
          cases argumentsInjective rightArguments argumentsExact
          rfl
      | .typePi _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termVariable _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termAbstraction _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termApplication _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact)
    (fun leftDomain leftCodomain domainInjective codomainInjective right exact =>
      match right with
      | .typeBase _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typeFamily _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typePi rightDomain rightCodomain => by
          simp only [mapSymbolicRawSyntaxCode] at exact
          injection exact with domainExact codomainExact
          cases domainInjective rightDomain domainExact
          cases codomainInjective rightCodomain codomainExact
          rfl
      | .termVariable _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termAbstraction _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termApplication _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact)
    (fun left right exact =>
      match right with
      | .typeBase _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typeFamily _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typePi _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termVariable right => by
          simp only [mapSymbolicRawSyntaxCode] at exact
          injection exact with indexExact
          cases indexExact
          rfl
      | .termAbstraction _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termApplication _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact)
    (fun leftDomain leftBody domainInjective bodyInjective right exact =>
      match right with
      | .typeBase _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typeFamily _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typePi _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termVariable _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termAbstraction rightDomain rightBody => by
          simp only [mapSymbolicRawSyntaxCode] at exact
          injection exact with domainExact bodyExact
          cases domainInjective rightDomain domainExact
          cases bodyInjective rightBody bodyExact
          rfl
      | .termApplication _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact)
    (fun leftFunction leftArgument functionInjective argumentInjective right exact =>
      match right with
      | .typeBase _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typeFamily _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .typePi _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termVariable _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termAbstraction _ _ => by simp only [mapSymbolicRawSyntaxCode] at exact; cases exact
      | .termApplication rightFunction rightArgument => by
          simp only [mapSymbolicRawSyntaxCode] at exact
          injection exact with functionExact argumentExact
          cases functionInjective rightFunction functionExact
          cases argumentInjective rightArgument argumentExact
          rfl)
    (fun right exact => match right with | [] => rfl)
    (fun leftHead leftTail headInjective tailInjective right exact =>
      match right with
      | rightHead :: rightTail => by
          injection exact with headExact tailExact
          cases headInjective rightHead headExact
          cases tailInjective rightTail tailExact
          rfl)

theorem mapSymbolicRawSyntaxCodeList_injective
    {SourceBase SourceFamily TargetBase TargetFamily : Type}
    (mapBase : SourceBase → TargetBase)
    (mapFamily : SourceFamily → TargetFamily)
    (baseInjective : Function.Injective mapBase)
    (familyInjective : Function.Injective mapFamily) :
    Function.Injective (mapSymbolicRawSyntaxCodeList mapBase mapFamily) := by
  intro left
  induction left with
  | nil =>
      intro right exact
      cases right with
      | nil => rfl
      | cons _ _ =>
          simp only [mapSymbolicRawSyntaxCodeList] at exact
          cases exact
  | cons leftHead leftTail tailInjective =>
      intro right exact
      cases right with
      | nil => cases exact
      | cons rightHead rightTail =>
          simp only [mapSymbolicRawSyntaxCodeList] at exact
          injection exact with headExact tailExact
          cases mapSymbolicRawSyntaxCode_injective mapBase mapFamily
            baseInjective familyInjective headExact
          cases tailInjective tailExact
          rfl

mutual
  def eraseSymbolicRawSyntaxCode
      {BaseSymbol FamilySymbol : Type}
      (baseCode : BaseSymbol → Nat) (familyCode : FamilySymbol → Nat) :
      SymbolicRawSyntaxCode BaseSymbol FamilySymbol → RawSyntaxCode
    | .typeBase symbol => .typeBase (baseCode symbol)
    | .typeFamily symbol arguments =>
        .typeFamily (familyCode symbol)
          (eraseSymbolicRawSyntaxCodeList baseCode familyCode arguments)
    | .typePi domain codomain =>
        .typePi (eraseSymbolicRawSyntaxCode baseCode familyCode domain)
          (eraseSymbolicRawSyntaxCode baseCode familyCode codomain)
    | .termVariable index => .termVariable index
    | .termAbstraction domain body =>
        .termAbstraction (eraseSymbolicRawSyntaxCode baseCode familyCode domain)
          (eraseSymbolicRawSyntaxCode baseCode familyCode body)
    | .termApplication function argument =>
        .termApplication (eraseSymbolicRawSyntaxCode baseCode familyCode function)
          (eraseSymbolicRawSyntaxCode baseCode familyCode argument)

  def eraseSymbolicRawSyntaxCodeList
      {BaseSymbol FamilySymbol : Type}
      (baseCode : BaseSymbol → Nat) (familyCode : FamilySymbol → Nat) :
      List (SymbolicRawSyntaxCode BaseSymbol FamilySymbol) → List RawSyntaxCode
    | [] => []
    | head :: tail =>
        eraseSymbolicRawSyntaxCode baseCode familyCode head ::
          eraseSymbolicRawSyntaxCodeList baseCode familyCode tail
end

mutual
  def encodeSymbolicRawType
      {signature : ContextualSignature} {scope : Nat} :
      RawType signature scope →
        SymbolicRawSyntaxCode
          (Fin signature.baseTypeCount) (Fin signature.typeFamilyCount)
    | .base symbol => .typeBase symbol
    | .family symbol arguments =>
        .typeFamily symbol (encodeSymbolicRawTermVector arguments)
    | .pi domain codomain =>
        .typePi (encodeSymbolicRawType domain) (encodeSymbolicRawType codomain)

  def encodeSymbolicRawTerm
      {signature : ContextualSignature} {scope : Nat} :
      RawTerm signature scope →
        SymbolicRawSyntaxCode
          (Fin signature.baseTypeCount) (Fin signature.typeFamilyCount)
    | .var index => .termVariable index.val
    | .abstraction domain body =>
        .termAbstraction (encodeSymbolicRawType domain)
          (encodeSymbolicRawTerm body)
    | .application function argument =>
        .termApplication (encodeSymbolicRawTerm function)
          (encodeSymbolicRawTerm argument)

  def encodeSymbolicRawTermVector
      {signature : ContextualSignature} {scope length : Nat} :
      RawTermVector signature scope length →
        List (SymbolicRawSyntaxCode
          (Fin signature.baseTypeCount) (Fin signature.typeFamilyCount))
    | .nil => []
    | .cons head tail =>
        encodeSymbolicRawTerm head :: encodeSymbolicRawTermVector tail
end

set_option linter.defProp false in
mutual
  def erase_encodeSymbolicRawType
      {signature : ContextualSignature} {scope : Nat}
      (type : RawType signature scope) :
      eraseSymbolicRawSyntaxCode Fin.val Fin.val
          (encodeSymbolicRawType type) =
        encodeRawType type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawSyntaxCode.typeFamily symbol.val)
          (erase_encodeSymbolicRawTermVector arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawSyntaxCode.typePi
          (erase_encodeSymbolicRawType domain)
          (erase_encodeSymbolicRawType codomain)

  def erase_encodeSymbolicRawTerm
      {signature : ContextualSignature} {scope : Nat}
      (term : RawTerm signature scope) :
      eraseSymbolicRawSyntaxCode Fin.val Fin.val
          (encodeSymbolicRawTerm term) =
        encodeRawTerm term :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawSyntaxCode.termAbstraction
          (erase_encodeSymbolicRawType domain)
          (erase_encodeSymbolicRawTerm body)
    | .application function argument =>
        twoArgumentCongruence RawSyntaxCode.termApplication
          (erase_encodeSymbolicRawTerm function)
          (erase_encodeSymbolicRawTerm argument)

  def erase_encodeSymbolicRawTermVector
      {signature : ContextualSignature} {scope length : Nat}
      (arguments : RawTermVector signature scope length) :
      eraseSymbolicRawSyntaxCodeList Fin.val Fin.val
          (encodeSymbolicRawTermVector arguments) =
        encodeRawTermVector arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence List.cons
          (erase_encodeSymbolicRawTerm head)
          (erase_encodeSymbolicRawTermVector tail)
end

theorem encodeSymbolicRawType_injective
    {signature : ContextualSignature} {scope : Nat} :
    Function.Injective
      (encodeSymbolicRawType (signature := signature) (scope := scope)) := by
  intro left right exact
  apply encodeRawType_injective
  rw [← erase_encodeSymbolicRawType left, ← erase_encodeSymbolicRawType right]
  exact congrArg (eraseSymbolicRawSyntaxCode Fin.val Fin.val) exact

theorem encodeSymbolicRawTerm_injective
    {signature : ContextualSignature} {scope : Nat} :
    Function.Injective
      (encodeSymbolicRawTerm (signature := signature) (scope := scope)) := by
  intro left right exact
  apply encodeRawTerm_injective
  rw [← erase_encodeSymbolicRawTerm left, ← erase_encodeSymbolicRawTerm right]
  exact congrArg (eraseSymbolicRawSyntaxCode Fin.val Fin.val) exact

theorem encodeSymbolicRawTermVector_injective
    {signature : ContextualSignature} {scope length : Nat} :
    Function.Injective
      (encodeSymbolicRawTermVector
        (signature := signature) (scope := scope) (length := length)) := by
  intro left right exact
  apply encodeRawTermVector_injective
  rw [← erase_encodeSymbolicRawTermVector left,
    ← erase_encodeSymbolicRawTermVector right]
  exact congrArg (eraseSymbolicRawSyntaxCodeList Fin.val Fin.val) exact

structure SignatureMorphism
    (source target : ContextualSignature) where
  mapBaseType : Fin source.baseTypeCount → Fin target.baseTypeCount
  mapTypeFamily : Fin source.typeFamilyCount → Fin target.typeFamilyCount
  arityExact :
    (symbol : Fin source.typeFamilyCount) →
      source.typeFamilyArity symbol =
        target.typeFamilyArity (mapTypeFamily symbol)
  parameterBaseExact :
    (symbol : Fin source.typeFamilyCount) →
    (parameter : Fin (source.typeFamilyArity symbol)) →
      mapBaseType (source.typeFamilyParameterBase symbol parameter) =
        target.typeFamilyParameterBase (mapTypeFamily symbol)
          (transportFin (arityExact symbol) parameter)

namespace SignatureMorphism

def identity (signature : ContextualSignature) :
    SignatureMorphism signature signature where
  mapBaseType := id
  mapTypeFamily := id
  arityExact _ := rfl
  parameterBaseExact _ _ := rfl

def compose
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third) :
    SignatureMorphism first third where
  mapBaseType := fun symbol => right.mapBaseType (left.mapBaseType symbol)
  mapTypeFamily := fun symbol =>
    right.mapTypeFamily (left.mapTypeFamily symbol)
  arityExact symbol :=
    (left.arityExact symbol).trans
      (right.arityExact (left.mapTypeFamily symbol))
  parameterBaseExact symbol parameter := by
    rw [left.parameterBaseExact symbol parameter]
    exact
      (right.parameterBaseExact (left.mapTypeFamily symbol)
        (transportFin (left.arityExact symbol) parameter)).trans
        (congrArg
          (third.typeFamilyParameterBase
            (right.mapTypeFamily (left.mapTypeFamily symbol)))
          (transportFin_trans
            (left.arityExact symbol)
            (right.arityExact (left.mapTypeFamily symbol)) parameter))

theorem identity_mapBaseType
    (signature : ContextualSignature)
    (symbol : Fin signature.baseTypeCount) :
    (identity signature).mapBaseType symbol = symbol := rfl

theorem identity_mapTypeFamily
    (signature : ContextualSignature)
    (symbol : Fin signature.typeFamilyCount) :
    (identity signature).mapTypeFamily symbol = symbol := rfl

theorem compose_mapBaseType
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (symbol : Fin first.baseTypeCount) :
    (compose left right).mapBaseType symbol =
      right.mapBaseType (left.mapBaseType symbol) := rfl

theorem compose_mapTypeFamily
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    (symbol : Fin first.typeFamilyCount) :
    (compose left right).mapTypeFamily symbol =
      right.mapTypeFamily (left.mapTypeFamily symbol) := rfl

mutual
  def mapRawType
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target) :
      {scope : Nat} → RawType source scope → RawType target scope
    | _, .base symbol => .base (morphism.mapBaseType symbol)
    | _, .family symbol arguments =>
        .family (morphism.mapTypeFamily symbol)
          (transportRawTermVector (morphism.arityExact symbol)
            (mapRawTermVector morphism arguments))
    | _, .pi domain codomain =>
        .pi (mapRawType morphism domain) (mapRawType morphism codomain)

  def mapRawTerm
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target) :
      {scope : Nat} → RawTerm source scope → RawTerm target scope
    | _, .var index => .var index
    | _, .abstraction domain body =>
        .abstraction (mapRawType morphism domain) (mapRawTerm morphism body)
    | _, .application function argument =>
        .application (mapRawTerm morphism function)
          (mapRawTerm morphism argument)

  def mapRawTermVector
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target) :
      {scope length : Nat} →
        RawTermVector source scope length →
          RawTermVector target scope length
    | _, _, .nil => .nil
    | _, _, .cons head tail =>
        .cons (mapRawTerm morphism head) (mapRawTermVector morphism tail)
end

theorem encodeSymbolicRawTermVector_transport
    {signature : ContextualSignature} {scope left right : Nat}
    (exact : left = right)
    (arguments : RawTermVector signature scope left) :
    encodeSymbolicRawTermVector (transportRawTermVector exact arguments) =
      encodeSymbolicRawTermVector arguments := by
  cases exact
  rfl

set_option linter.defProp false in
mutual
  def encodeSymbolic_mapRawType
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {scope : Nat} (type : RawType source scope) :
      encodeSymbolicRawType (morphism.mapRawType type) =
        mapSymbolicRawSyntaxCode morphism.mapBaseType morphism.mapTypeFamily
          (encodeSymbolicRawType type) :=
    match type with
    | .base _ => rfl
    | .family symbol arguments => by
        simp only [mapRawType, encodeSymbolicRawType,
          mapSymbolicRawSyntaxCode]
        rw [encodeSymbolicRawTermVector_transport]
        exact congrArg (SymbolicRawSyntaxCode.typeFamily
          (morphism.mapTypeFamily symbol))
          (encodeSymbolic_mapRawTermVector morphism arguments)
    | .pi domain codomain =>
        twoArgumentCongruence SymbolicRawSyntaxCode.typePi
          (encodeSymbolic_mapRawType morphism domain)
          (encodeSymbolic_mapRawType morphism codomain)

  def encodeSymbolic_mapRawTerm
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {scope : Nat} (term : RawTerm source scope) :
      encodeSymbolicRawTerm (morphism.mapRawTerm term) =
        mapSymbolicRawSyntaxCode morphism.mapBaseType morphism.mapTypeFamily
          (encodeSymbolicRawTerm term) :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence SymbolicRawSyntaxCode.termAbstraction
          (encodeSymbolic_mapRawType morphism domain)
          (encodeSymbolic_mapRawTerm morphism body)
    | .application function argument =>
        twoArgumentCongruence SymbolicRawSyntaxCode.termApplication
          (encodeSymbolic_mapRawTerm morphism function)
          (encodeSymbolic_mapRawTerm morphism argument)

  def encodeSymbolic_mapRawTermVector
      {source target : ContextualSignature}
      (morphism : SignatureMorphism source target)
      {scope length : Nat}
      (arguments : RawTermVector source scope length) :
      encodeSymbolicRawTermVector (morphism.mapRawTermVector arguments) =
        mapSymbolicRawSyntaxCodeList morphism.mapBaseType morphism.mapTypeFamily
          (encodeSymbolicRawTermVector arguments) :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence List.cons
          (encodeSymbolic_mapRawTerm morphism head)
          (encodeSymbolic_mapRawTermVector morphism tail)
end

theorem mapRawType_injective
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (baseTypeInjective : Function.Injective morphism.mapBaseType)
    (typeFamilyInjective : Function.Injective morphism.mapTypeFamily)
    {scope : Nat} :
    Function.Injective
      (fun type : RawType source scope => morphism.mapRawType type) := by
  intro left right exact
  apply encodeSymbolicRawType_injective
  apply mapSymbolicRawSyntaxCode_injective morphism.mapBaseType
    morphism.mapTypeFamily baseTypeInjective typeFamilyInjective
  rw [← encodeSymbolic_mapRawType morphism left,
    ← encodeSymbolic_mapRawType morphism right]
  exact congrArg encodeSymbolicRawType exact

theorem mapRawTerm_injective
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (baseTypeInjective : Function.Injective morphism.mapBaseType)
    (typeFamilyInjective : Function.Injective morphism.mapTypeFamily)
    {scope : Nat} :
    Function.Injective
      (fun term : RawTerm source scope => morphism.mapRawTerm term) := by
  intro left right exact
  apply encodeSymbolicRawTerm_injective
  apply mapSymbolicRawSyntaxCode_injective morphism.mapBaseType
    morphism.mapTypeFamily baseTypeInjective typeFamilyInjective
  rw [← encodeSymbolic_mapRawTerm morphism left,
    ← encodeSymbolic_mapRawTerm morphism right]
  exact congrArg encodeSymbolicRawTerm exact

theorem mapRawTermVector_injective
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    (baseTypeInjective : Function.Injective morphism.mapBaseType)
    (typeFamilyInjective : Function.Injective morphism.mapTypeFamily)
    {scope length : Nat} :
    Function.Injective
      (fun arguments : RawTermVector source scope length =>
        morphism.mapRawTermVector arguments) := by
  intro left right exact
  apply encodeSymbolicRawTermVector_injective
  apply mapSymbolicRawSyntaxCodeList_injective morphism.mapBaseType
    morphism.mapTypeFamily baseTypeInjective typeFamilyInjective
  rw [← encodeSymbolic_mapRawTermVector morphism left,
    ← encodeSymbolic_mapRawTermVector morphism right]
  exact congrArg encodeSymbolicRawTermVector exact

theorem mapRawType_base
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (symbol : Fin source.baseTypeCount) :
    morphism.mapRawType (.base symbol : RawType source scope) =
      .base (morphism.mapBaseType symbol) :=
  rfl

theorem mapRawType_family
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (symbol : Fin source.typeFamilyCount)
    (arguments :
      RawTermVector source scope (source.typeFamilyArity symbol)) :
    morphism.mapRawType (.family symbol arguments) =
      .family (morphism.mapTypeFamily symbol)
        (transportRawTermVector (morphism.arityExact symbol)
          (morphism.mapRawTermVector arguments)) :=
  rfl

theorem mapRawType_pi
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (domain : RawType source scope)
    (codomain : RawType source (scope + 1)) :
    morphism.mapRawType (.pi domain codomain) =
      .pi (morphism.mapRawType domain) (morphism.mapRawType codomain) :=
  rfl

theorem mapRawTerm_var
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (index : Fin scope) :
    morphism.mapRawTerm (.var index : RawTerm source scope) = .var index :=
  rfl

theorem mapRawTerm_abstraction
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (domain : RawType source scope)
    (body : RawTerm source (scope + 1)) :
    morphism.mapRawTerm (.abstraction domain body) =
      .abstraction (morphism.mapRawType domain)
        (morphism.mapRawTerm body) :=
  rfl

theorem mapRawTerm_application
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (function argument : RawTerm source scope) :
    morphism.mapRawTerm (.application function argument) =
      .application (morphism.mapRawTerm function)
        (morphism.mapRawTerm argument) :=
  rfl

def mapContext
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target) :
    {scope : Nat} → Context source scope → Context target scope
  | _, .empty => .empty
  | _, .extend initial type =>
      .extend (morphism.mapContext initial) (morphism.mapRawType type)

theorem mapContext_empty
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target) :
    morphism.mapContext (.empty : Context source 0) = .empty :=
  rfl

theorem mapContext_extend
    {source target : ContextualSignature}
    (morphism : SignatureMorphism source target)
    {scope : Nat} (context : Context source scope)
    (type : RawType source scope) :
    morphism.mapContext (.extend context type) =
      .extend (morphism.mapContext context) (morphism.mapRawType type) :=
  rfl

theorem mapRawTermVector_transport
    {source target : ContextualSignature} {scope left right : Nat}
    (morphism : SignatureMorphism source target)
    (exact : left = right)
    (arguments : RawTermVector source scope left) :
    mapRawTermVector morphism
        (transportRawTermVector exact arguments) =
      transportRawTermVector exact
        (mapRawTermVector morphism arguments) := by
  cases exact
  rfl

set_option linter.defProp false in
mutual
  def identity_mapRawType
      {scope : Nat} {signature : ContextualSignature}
      (type : RawType signature scope) :
      mapRawType (identity signature) type = type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol)
          (identity_mapRawTermVector arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (identity_mapRawType domain) (identity_mapRawType codomain)

  def identity_mapRawTerm
      {scope : Nat} {signature : ContextualSignature}
      (term : RawTerm signature scope) :
      mapRawTerm (identity signature) term = term :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (identity_mapRawType domain) (identity_mapRawTerm body)
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (identity_mapRawTerm function) (identity_mapRawTerm argument)

  def identity_mapRawTermVector
      {scope length : Nat} {signature : ContextualSignature}
      (arguments : RawTermVector signature scope length) :
      mapRawTermVector (identity signature) arguments = arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (identity_mapRawTerm head) (identity_mapRawTermVector tail)
end

set_option linter.defProp false in
def identity_mapContext
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) :
    (identity signature).mapContext context = context :=
  match context with
  | .empty => rfl
  | .extend initial type =>
      twoArgumentCongruence Context.extend
        (identity_mapContext initial) (identity_mapRawType type)


set_option linter.defProp false in
mutual
  def compose_mapRawType
      {first second third : ContextualSignature}
      (left : SignatureMorphism first second)
      (right : SignatureMorphism second third)
      {scope : Nat} (type : RawType first scope) :
      mapRawType (compose left right) type =
        mapRawType right (mapRawType left type) :=
    match type with
    | .base _ => rfl
    | .family symbol arguments => by
        simp only [mapRawType]
        rw [mapRawTermVector_transport]
        rw [compose_mapRawTermVector left right arguments]
        rw [transportRawTermVector_trans]
        rfl
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (compose_mapRawType left right domain)
          (compose_mapRawType left right codomain)

  def compose_mapRawTerm
      {first second third : ContextualSignature}
      (left : SignatureMorphism first second)
      (right : SignatureMorphism second third)
      {scope : Nat} (term : RawTerm first scope) :
      mapRawTerm (compose left right) term =
        mapRawTerm right (mapRawTerm left term) :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (compose_mapRawType left right domain)
          (compose_mapRawTerm left right body)
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (compose_mapRawTerm left right function)
          (compose_mapRawTerm left right argument)

  def compose_mapRawTermVector
      {first second third : ContextualSignature}
      (left : SignatureMorphism first second)
      (right : SignatureMorphism second third)
      {scope length : Nat}
      (arguments : RawTermVector first scope length) :
      mapRawTermVector (compose left right) arguments =
        mapRawTermVector right (mapRawTermVector left arguments) :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (compose_mapRawTerm left right head)
          (compose_mapRawTermVector left right tail)
end

set_option linter.defProp false in
def compose_mapContext
    {first second third : ContextualSignature}
    (left : SignatureMorphism first second)
    (right : SignatureMorphism second third)
    {scope : Nat} (context : Context first scope) :
    (compose left right).mapContext context =
      right.mapContext (left.mapContext context) :=
  match context with
  | .empty => rfl
  | .extend initial type =>
      twoArgumentCongruence Context.extend
        (compose_mapContext left right initial)
        (compose_mapRawType left right type)

/- AXIOM_AUDIT_BEGIN -/
#print axioms transportFin
#print axioms transportFin_trans
#print axioms transportRawTermVector
#print axioms transportRawTermVector_trans
#print axioms encodeRawTermVector_transport
#print axioms SymbolicRawSyntaxCode
#print axioms mapSymbolicRawSyntaxCode
#print axioms mapSymbolicRawSyntaxCodeList
#print axioms mapSymbolicRawSyntaxCode_injective
#print axioms mapSymbolicRawSyntaxCodeList_injective
#print axioms eraseSymbolicRawSyntaxCode
#print axioms eraseSymbolicRawSyntaxCodeList
#print axioms encodeSymbolicRawType
#print axioms encodeSymbolicRawTerm
#print axioms encodeSymbolicRawTermVector
#print axioms erase_encodeSymbolicRawType
#print axioms erase_encodeSymbolicRawTerm
#print axioms erase_encodeSymbolicRawTermVector
#print axioms encodeSymbolicRawType_injective
#print axioms encodeSymbolicRawTerm_injective
#print axioms encodeSymbolicRawTermVector_injective
#print axioms SignatureMorphism
#print axioms SignatureMorphism.identity
#print axioms SignatureMorphism.compose
#print axioms SignatureMorphism.identity_mapBaseType
#print axioms SignatureMorphism.identity_mapTypeFamily
#print axioms SignatureMorphism.compose_mapBaseType
#print axioms SignatureMorphism.compose_mapTypeFamily
#print axioms SignatureMorphism.mapRawType
#print axioms SignatureMorphism.mapRawTerm
#print axioms SignatureMorphism.mapRawTermVector
#print axioms SignatureMorphism.encodeSymbolicRawTermVector_transport
#print axioms SignatureMorphism.encodeSymbolic_mapRawType
#print axioms SignatureMorphism.encodeSymbolic_mapRawTerm
#print axioms SignatureMorphism.encodeSymbolic_mapRawTermVector
#print axioms SignatureMorphism.mapRawType_injective
#print axioms SignatureMorphism.mapRawTerm_injective
#print axioms SignatureMorphism.mapRawTermVector_injective
#print axioms SignatureMorphism.mapRawType_base
#print axioms SignatureMorphism.mapRawType_family
#print axioms SignatureMorphism.mapRawType_pi
#print axioms SignatureMorphism.mapRawTerm_var
#print axioms SignatureMorphism.mapRawTerm_abstraction
#print axioms SignatureMorphism.mapRawTerm_application
#print axioms SignatureMorphism.mapContext
#print axioms SignatureMorphism.mapContext_empty
#print axioms SignatureMorphism.mapContext_extend
#print axioms SignatureMorphism.mapRawTermVector_transport
#print axioms SignatureMorphism.identity_mapRawType
#print axioms SignatureMorphism.identity_mapRawTerm
#print axioms SignatureMorphism.identity_mapRawTermVector
#print axioms SignatureMorphism.identity_mapContext
#print axioms SignatureMorphism.compose_mapRawType
#print axioms SignatureMorphism.compose_mapRawTerm
#print axioms SignatureMorphism.compose_mapRawTermVector
#print axioms SignatureMorphism.compose_mapContext
/- AXIOM_AUDIT_END -/
