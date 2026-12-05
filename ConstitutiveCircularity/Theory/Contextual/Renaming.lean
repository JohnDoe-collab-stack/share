import ConstitutiveCircularity.Theory.Contextual.Context

/-!
# Renaming of contextual raw syntax

Renaming acts mutually on types, terms and finite term vectors.  Binder
lifting preserves the freshly bound variable and shifts every prior variable.
-/

theorem twoArgumentCongruence
    {First Second Result : Type}
    (function : First → Second → Result)
    {leftFirst rightFirst : First}
    {leftSecond rightSecond : Second}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond) :
    function leftFirst leftSecond = function rightFirst rightSecond := by
  cases firstExact
  cases secondExact
  rfl

def liftRenaming {source target : Nat}
    (mapIndex : Fin source → Fin target) :
    Fin (source + 1) → Fin (target + 1)
  | ⟨0, _sourcePositive⟩ => ⟨0, Nat.zero_lt_succ target⟩
  | ⟨index + 1, indexBound⟩ =>
      ⟨(mapIndex ⟨index, Nat.lt_of_succ_lt_succ indexBound⟩).1 + 1,
        Nat.succ_lt_succ
          (mapIndex ⟨index, Nat.lt_of_succ_lt_succ indexBound⟩).2⟩

mutual
  def renameType {signature : ContextualSignature} {source target : Nat}
      (mapIndex : Fin source → Fin target) :
      RawType signature source → RawType signature target
    | .base symbol => .base symbol
    | .family symbol arguments =>
        .family symbol (renameTermVector mapIndex arguments)
    | .pi domain codomain =>
        .pi (renameType mapIndex domain)
          (renameType (liftRenaming mapIndex) codomain)

  def renameTerm {signature : ContextualSignature} {source target : Nat}
      (mapIndex : Fin source → Fin target) :
      RawTerm signature source → RawTerm signature target
    | .var index => .var (mapIndex index)
    | .abstraction domain body =>
        .abstraction (renameType mapIndex domain)
          (renameTerm (liftRenaming mapIndex) body)
    | .application function argument =>
        .application (renameTerm mapIndex function)
          (renameTerm mapIndex argument)

  def renameTermVector {signature : ContextualSignature} {source target : Nat}
      (mapIndex : Fin source → Fin target) :
      {length : Nat} →
        RawTermVector signature source length →
          RawTermVector signature target length
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (renameTerm mapIndex head) (renameTermVector mapIndex tail)
end

def weakenRenaming {scope : Nat} : Fin scope → Fin (scope + 1) :=
  fun index => ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩

theorem liftRenaming_congr
    {firstSource secondSource firstTarget secondTarget : Nat}
    (sourceExact : firstSource = secondSource)
    (targetExact : firstTarget = secondTarget)
    (left : Fin firstSource → Fin firstTarget)
    (right : Fin secondSource → Fin secondTarget)
    (pointwise : HEq left right)
    (index : Fin (firstSource + 1)) :
    HEq (liftRenaming left index)
      (liftRenaming right
        (sourceExact ▸ index)) := by
  cases sourceExact
  cases targetExact
  cases pointwise
  rfl

theorem liftRenaming_identity {scope : Nat} (index : Fin (scope + 1)) :
    liftRenaming (fun source : Fin scope => source) index = index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value => rfl

theorem liftRenaming_composition
    {source middle target : Nat}
    (first : Fin source → Fin middle)
    (second : Fin middle → Fin target)
    (index : Fin (source + 1)) :
    liftRenaming (fun sourceIndex => second (first sourceIndex)) index =
      liftRenaming second (liftRenaming first index) := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value => rfl

theorem liftRenaming_pointwise
    {source target : Nat}
    (left right : Fin source → Fin target)
    (pointwise : (index : Fin source) → left index = right index)
    (index : Fin (source + 1)) :
    liftRenaming left index = liftRenaming right index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact Fin.ext
        (congrArg (fun output : Fin target => output.1 + 1)
          (pointwise ⟨value, Nat.lt_of_succ_lt_succ bound⟩))

set_option linter.defProp false in
mutual
  def renameType_congr
      {signature : ContextualSignature} {source target : Nat}
      (left right : Fin source → Fin target)
      (pointwise : (index : Fin source) → left index = right index)
      (type : RawType signature source) :
      renameType left type = renameType right type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol)
          (renameTermVector_congr left right pointwise arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (renameType_congr left right pointwise domain)
          (renameType_congr (liftRenaming left) (liftRenaming right)
            (liftRenaming_pointwise left right pointwise) codomain)

  def renameTerm_congr
      {signature : ContextualSignature} {source target : Nat}
      (left right : Fin source → Fin target)
      (pointwise : (index : Fin source) → left index = right index)
      (term : RawTerm signature source) :
      renameTerm left term = renameTerm right term :=
    match term with
    | .var index => congrArg RawTerm.var (pointwise index)
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (renameType_congr left right pointwise domain)
          (renameTerm_congr (liftRenaming left) (liftRenaming right)
            (liftRenaming_pointwise left right pointwise) body)
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (renameTerm_congr left right pointwise function)
          (renameTerm_congr left right pointwise argument)

  def renameTermVector_congr
      {signature : ContextualSignature} {source target length : Nat}
      (left right : Fin source → Fin target)
      (pointwise : (index : Fin source) → left index = right index)
      (arguments : RawTermVector signature source length) :
      renameTermVector left arguments = renameTermVector right arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (renameTerm_congr left right pointwise head)
          (renameTermVector_congr left right pointwise tail)
end

set_option linter.defProp false in
mutual
  def renameType_identity
      {signature : ContextualSignature} {scope : Nat}
      (type : RawType signature scope) :
      renameType (fun index => index) type = type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol) (renameTermVector_identity arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (renameType_identity domain)
          ((renameType_congr (liftRenaming (fun index : Fin scope => index))
              (fun index => index) liftRenaming_identity codomain).trans
            (renameType_identity codomain))

  def renameTerm_identity
      {signature : ContextualSignature} {scope : Nat}
      (term : RawTerm signature scope) :
      renameTerm (fun index => index) term = term :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (renameType_identity domain)
          ((renameTerm_congr (liftRenaming (fun index : Fin scope => index))
              (fun index => index) liftRenaming_identity body).trans
            (renameTerm_identity body))
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (renameTerm_identity function)
          (renameTerm_identity argument)

  def renameTermVector_identity
      {signature : ContextualSignature} {scope length : Nat}
      (arguments : RawTermVector signature scope length) :
      renameTermVector (fun index => index) arguments = arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (renameTerm_identity head)
          (renameTermVector_identity tail)
end

set_option linter.defProp false in
mutual
  def renameType_composition
      {signature : ContextualSignature} {source middle target : Nat}
      (first : Fin source → Fin middle)
      (second : Fin middle → Fin target)
      (type : RawType signature source) :
      renameType second (renameType first type) =
        renameType (fun index => second (first index)) type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol)
          (renameTermVector_composition first second arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (renameType_composition first second domain)
          ((renameType_composition (liftRenaming first)
              (liftRenaming second) codomain).trans
            (renameType_congr
              (fun index => liftRenaming second (liftRenaming first index))
              (liftRenaming (fun index => second (first index)))
              (fun index => (liftRenaming_composition first second index).symm)
              codomain))

  def renameTerm_composition
      {signature : ContextualSignature} {source middle target : Nat}
      (first : Fin source → Fin middle)
      (second : Fin middle → Fin target)
      (term : RawTerm signature source) :
      renameTerm second (renameTerm first term) =
        renameTerm (fun index => second (first index)) term :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (renameType_composition first second domain)
          ((renameTerm_composition (liftRenaming first)
              (liftRenaming second) body).trans
            (renameTerm_congr
              (fun index => liftRenaming second (liftRenaming first index))
              (liftRenaming (fun index => second (first index)))
              (fun index => (liftRenaming_composition first second index).symm)
              body))
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (renameTerm_composition first second function)
          (renameTerm_composition first second argument)

  def renameTermVector_composition
      {signature : ContextualSignature} {source middle target length : Nat}
      (first : Fin source → Fin middle)
      (second : Fin middle → Fin target)
      (arguments : RawTermVector signature source length) :
      renameTermVector second (renameTermVector first arguments) =
        renameTermVector (fun index => second (first index)) arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (renameTerm_composition first second head)
          (renameTermVector_composition first second tail)
end

/- AXIOM_AUDIT_BEGIN -/
#print axioms twoArgumentCongruence
#print axioms liftRenaming
#print axioms renameType
#print axioms renameTerm
#print axioms renameTermVector
#print axioms weakenRenaming
#print axioms liftRenaming_congr
#print axioms liftRenaming_identity
#print axioms liftRenaming_composition
#print axioms liftRenaming_pointwise
#print axioms renameType_congr
#print axioms renameTerm_congr
#print axioms renameTermVector_congr
#print axioms renameType_identity
#print axioms renameTerm_identity
#print axioms renameTermVector_identity
#print axioms renameType_composition
#print axioms renameTerm_composition
#print axioms renameTermVector_composition
/- AXIOM_AUDIT_END -/
