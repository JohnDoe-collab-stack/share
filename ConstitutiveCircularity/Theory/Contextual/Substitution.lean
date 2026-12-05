import ConstitutiveCircularity.Theory.Contextual.Renaming

/-!
# Substitution of contextual raw syntax

Substitution acts mutually on types, terms and finite term vectors.  Its action
on a type-family application substitutes every term argument.  The laws below
are pointwise and therefore require no equality of function-valued codes.
-/

abbrev RawSubstitution (signature : ContextualSignature)
    (source target : Nat) : Type :=
  Fin source → RawTerm signature target

def renamingSubstitution
    {signature : ContextualSignature} {source target : Nat}
    (mapIndex : Fin source → Fin target) :
    RawSubstitution signature source target :=
  fun index => .var (mapIndex index)

def liftSubstitution {signature : ContextualSignature} {source target : Nat}
    (substitution : RawSubstitution signature source target) :
    RawSubstitution signature (source + 1) (target + 1)
  | ⟨0, _sourcePositive⟩ => .var ⟨0, Nat.zero_lt_succ target⟩
  | ⟨index + 1, indexBound⟩ =>
      renameTerm weakenRenaming
        (substitution ⟨index, Nat.lt_of_succ_lt_succ indexBound⟩)

mutual
  def substituteType {signature : ContextualSignature} {source target : Nat}
      (substitution : RawSubstitution signature source target) :
      RawType signature source → RawType signature target
    | .base symbol => .base symbol
    | .family symbol arguments =>
        .family symbol (substituteTermVector substitution arguments)
    | .pi domain codomain =>
        .pi (substituteType substitution domain)
          (substituteType (liftSubstitution substitution) codomain)

  def substituteTerm {signature : ContextualSignature} {source target : Nat}
      (substitution : RawSubstitution signature source target) :
      RawTerm signature source → RawTerm signature target
    | .var index => substitution index
    | .abstraction domain body =>
        .abstraction (substituteType substitution domain)
          (substituteTerm (liftSubstitution substitution) body)
    | .application function argument =>
        .application (substituteTerm substitution function)
          (substituteTerm substitution argument)

  def substituteTermVector
      {signature : ContextualSignature} {source target : Nat}
      (substitution : RawSubstitution signature source target) :
      {length : Nat} →
        RawTermVector signature source length →
          RawTermVector signature target length
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (substituteTerm substitution head)
          (substituteTermVector substitution tail)
end

def identitySubstitution {signature : ContextualSignature} {scope : Nat} :
    RawSubstitution signature scope scope :=
  RawTerm.var

def composeSubstitution {signature : ContextualSignature}
    {first second third : Nat}
    (left : RawSubstitution signature first second)
    (right : RawSubstitution signature second third) :
    RawSubstitution signature first third :=
  fun index => substituteTerm right (left index)

theorem liftSubstitution_pointwise
    {signature : ContextualSignature} {source target : Nat}
    (left right : RawSubstitution signature source target)
    (pointwise : (index : Fin source) → left index = right index)
    (index : Fin (source + 1)) :
    liftSubstitution left index = liftSubstitution right index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact congrArg (renameTerm weakenRenaming)
        (pointwise ⟨value, Nat.lt_of_succ_lt_succ bound⟩)

set_option linter.defProp false in
mutual
  def substituteType_congr
      {signature : ContextualSignature} {source target : Nat}
      (left right : RawSubstitution signature source target)
      (pointwise : (index : Fin source) → left index = right index)
      (type : RawType signature source) :
      substituteType left type = substituteType right type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol)
          (substituteTermVector_congr left right pointwise arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (substituteType_congr left right pointwise domain)
          (substituteType_congr (liftSubstitution left)
            (liftSubstitution right)
            (liftSubstitution_pointwise left right pointwise) codomain)

  def substituteTerm_congr
      {signature : ContextualSignature} {source target : Nat}
      (left right : RawSubstitution signature source target)
      (pointwise : (index : Fin source) → left index = right index)
      (term : RawTerm signature source) :
      substituteTerm left term = substituteTerm right term :=
    match term with
    | .var index => pointwise index
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (substituteType_congr left right pointwise domain)
          (substituteTerm_congr (liftSubstitution left)
            (liftSubstitution right)
            (liftSubstitution_pointwise left right pointwise) body)
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (substituteTerm_congr left right pointwise function)
          (substituteTerm_congr left right pointwise argument)

  def substituteTermVector_congr
      {signature : ContextualSignature} {source target length : Nat}
      (left right : RawSubstitution signature source target)
      (pointwise : (index : Fin source) → left index = right index)
      (arguments : RawTermVector signature source length) :
      substituteTermVector left arguments =
        substituteTermVector right arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (substituteTerm_congr left right pointwise head)
          (substituteTermVector_congr left right pointwise tail)
end

theorem liftSubstitution_ofRenaming
    {signature : ContextualSignature} {source target : Nat}
    (mapIndex : Fin source → Fin target)
    (index : Fin (source + 1)) :
    liftSubstitution (renamingSubstitution (signature := signature) mapIndex)
        index =
      renamingSubstitution (signature := signature)
        (liftRenaming mapIndex) index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value => rfl

set_option linter.defProp false in
mutual
  def substituteType_ofRenaming
      {signature : ContextualSignature} {source target : Nat}
      (mapIndex : Fin source → Fin target)
      (type : RawType signature source) :
      substituteType (renamingSubstitution mapIndex) type =
        renameType mapIndex type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol)
          (substituteTermVector_ofRenaming mapIndex arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (substituteType_ofRenaming mapIndex domain)
          ((substituteType_congr
              (liftSubstitution (renamingSubstitution mapIndex))
              (renamingSubstitution (liftRenaming mapIndex))
              (liftSubstitution_ofRenaming mapIndex) codomain).trans
            (substituteType_ofRenaming (liftRenaming mapIndex) codomain))

  def substituteTerm_ofRenaming
      {signature : ContextualSignature} {source target : Nat}
      (mapIndex : Fin source → Fin target)
      (term : RawTerm signature source) :
      substituteTerm (renamingSubstitution mapIndex) term =
        renameTerm mapIndex term :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (substituteType_ofRenaming mapIndex domain)
          ((substituteTerm_congr
              (liftSubstitution (renamingSubstitution mapIndex))
              (renamingSubstitution (liftRenaming mapIndex))
              (liftSubstitution_ofRenaming mapIndex) body).trans
            (substituteTerm_ofRenaming (liftRenaming mapIndex) body))
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (substituteTerm_ofRenaming mapIndex function)
          (substituteTerm_ofRenaming mapIndex argument)

  def substituteTermVector_ofRenaming
      {signature : ContextualSignature} {source target length : Nat}
      (mapIndex : Fin source → Fin target)
      (arguments : RawTermVector signature source length) :
      substituteTermVector (renamingSubstitution mapIndex) arguments =
        renameTermVector mapIndex arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (substituteTerm_ofRenaming mapIndex head)
          (substituteTermVector_ofRenaming mapIndex tail)
end

theorem substituteType_identity
    {signature : ContextualSignature} {scope : Nat}
    (type : RawType signature scope) :
    substituteType identitySubstitution type = type :=
  (substituteType_ofRenaming (fun index => index) type).trans
    (renameType_identity type)

theorem substituteTerm_identity
    {signature : ContextualSignature} {scope : Nat}
    (term : RawTerm signature scope) :
    substituteTerm identitySubstitution term = term :=
  (substituteTerm_ofRenaming (fun index => index) term).trans
    (renameTerm_identity term)

theorem substituteTermVector_identity
    {signature : ContextualSignature} {scope length : Nat}
    (arguments : RawTermVector signature scope length) :
    substituteTermVector identitySubstitution arguments = arguments :=
  (substituteTermVector_ofRenaming (fun index => index) arguments).trans
    (renameTermVector_identity arguments)

theorem liftSubstitution_afterRenaming
    {signature : ContextualSignature} {source middle target : Nat}
    (mapIndex : Fin source → Fin middle)
    (substitution : RawSubstitution signature middle target)
    (index : Fin (source + 1)) :
    liftSubstitution substitution (liftRenaming mapIndex index) =
      liftSubstitution (fun sourceIndex => substitution (mapIndex sourceIndex))
        index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value => rfl

set_option linter.defProp false in
mutual
  def substituteType_afterRenaming
      {signature : ContextualSignature} {source middle target : Nat}
      (mapIndex : Fin source → Fin middle)
      (substitution : RawSubstitution signature middle target)
      (type : RawType signature source) :
      substituteType substitution (renameType mapIndex type) =
        substituteType (fun index => substitution (mapIndex index)) type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol)
          (substituteTermVector_afterRenaming mapIndex substitution arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (substituteType_afterRenaming mapIndex substitution domain)
          ((substituteType_afterRenaming (liftRenaming mapIndex)
              (liftSubstitution substitution) codomain).trans
            (substituteType_congr
              (fun index =>
                liftSubstitution substitution (liftRenaming mapIndex index))
              (liftSubstitution
                (fun index => substitution (mapIndex index)))
              (liftSubstitution_afterRenaming mapIndex substitution)
              codomain))

  def substituteTerm_afterRenaming
      {signature : ContextualSignature} {source middle target : Nat}
      (mapIndex : Fin source → Fin middle)
      (substitution : RawSubstitution signature middle target)
      (term : RawTerm signature source) :
      substituteTerm substitution (renameTerm mapIndex term) =
        substituteTerm (fun index => substitution (mapIndex index)) term :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (substituteType_afterRenaming mapIndex substitution domain)
          ((substituteTerm_afterRenaming (liftRenaming mapIndex)
              (liftSubstitution substitution) body).trans
            (substituteTerm_congr
              (fun index =>
                liftSubstitution substitution (liftRenaming mapIndex index))
              (liftSubstitution
                (fun index => substitution (mapIndex index)))
              (liftSubstitution_afterRenaming mapIndex substitution)
              body))
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (substituteTerm_afterRenaming mapIndex substitution function)
          (substituteTerm_afterRenaming mapIndex substitution argument)

  def substituteTermVector_afterRenaming
      {signature : ContextualSignature} {source middle target length : Nat}
      (mapIndex : Fin source → Fin middle)
      (substitution : RawSubstitution signature middle target)
      (arguments : RawTermVector signature source length) :
      substituteTermVector substitution (renameTermVector mapIndex arguments) =
        substituteTermVector (fun index => substitution (mapIndex index))
          arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (substituteTerm_afterRenaming mapIndex substitution head)
          (substituteTermVector_afterRenaming mapIndex substitution tail)
end

theorem renameLiftSubstitution
    {signature : ContextualSignature} {source middle target : Nat}
    (substitution : RawSubstitution signature source middle)
    (mapIndex : Fin middle → Fin target)
    (index : Fin (source + 1)) :
    renameTerm (liftRenaming mapIndex) (liftSubstitution substitution index) =
      liftSubstitution
        (fun sourceIndex => renameTerm mapIndex (substitution sourceIndex))
        index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      let sourceIndex : Fin source :=
        ⟨value, Nat.lt_of_succ_lt_succ bound⟩
      exact
        (renameTerm_composition weakenRenaming (liftRenaming mapIndex)
          (substitution sourceIndex)).trans
        ((renameTerm_congr
            (fun index => liftRenaming mapIndex (weakenRenaming index))
            (fun index => weakenRenaming (mapIndex index))
            (fun _ => rfl) (substitution sourceIndex)).trans
          (renameTerm_composition mapIndex weakenRenaming
            (substitution sourceIndex)).symm)

set_option linter.defProp false in
mutual
  def renameType_afterSubstitution
      {signature : ContextualSignature} {source middle target : Nat}
      (substitution : RawSubstitution signature source middle)
      (mapIndex : Fin middle → Fin target)
      (type : RawType signature source) :
      renameType mapIndex (substituteType substitution type) =
        substituteType
          (fun index => renameTerm mapIndex (substitution index)) type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol)
          (renameTermVector_afterSubstitution substitution mapIndex arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (renameType_afterSubstitution substitution mapIndex domain)
          ((renameType_afterSubstitution (liftSubstitution substitution)
              (liftRenaming mapIndex) codomain).trans
            (substituteType_congr
              (fun index => renameTerm (liftRenaming mapIndex)
                (liftSubstitution substitution index))
              (liftSubstitution
                (fun index => renameTerm mapIndex (substitution index)))
              (renameLiftSubstitution substitution mapIndex) codomain))

  def renameTerm_afterSubstitution
      {signature : ContextualSignature} {source middle target : Nat}
      (substitution : RawSubstitution signature source middle)
      (mapIndex : Fin middle → Fin target)
      (term : RawTerm signature source) :
      renameTerm mapIndex (substituteTerm substitution term) =
        substituteTerm
          (fun index => renameTerm mapIndex (substitution index)) term :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (renameType_afterSubstitution substitution mapIndex domain)
          ((renameTerm_afterSubstitution (liftSubstitution substitution)
              (liftRenaming mapIndex) body).trans
            (substituteTerm_congr
              (fun index => renameTerm (liftRenaming mapIndex)
                (liftSubstitution substitution index))
              (liftSubstitution
                (fun index => renameTerm mapIndex (substitution index)))
              (renameLiftSubstitution substitution mapIndex) body))
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (renameTerm_afterSubstitution substitution mapIndex function)
          (renameTerm_afterSubstitution substitution mapIndex argument)

  def renameTermVector_afterSubstitution
      {signature : ContextualSignature} {source middle target length : Nat}
      (substitution : RawSubstitution signature source middle)
      (mapIndex : Fin middle → Fin target)
      (arguments : RawTermVector signature source length) :
      renameTermVector mapIndex (substituteTermVector substitution arguments) =
        substituteTermVector
          (fun index => renameTerm mapIndex (substitution index)) arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (renameTerm_afterSubstitution substitution mapIndex head)
          (renameTermVector_afterSubstitution substitution mapIndex tail)
end

theorem liftSubstitution_composition
    {signature : ContextualSignature} {first second third : Nat}
    (left : RawSubstitution signature first second)
    (right : RawSubstitution signature second third)
    (index : Fin (first + 1)) :
    substituteTerm (liftSubstitution right) (liftSubstitution left index) =
      liftSubstitution (composeSubstitution left right) index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      let sourceIndex : Fin first :=
        ⟨value, Nat.lt_of_succ_lt_succ bound⟩
      exact
        (substituteTerm_afterRenaming weakenRenaming
          (liftSubstitution right) (left sourceIndex)).trans
        ((substituteTerm_congr
            (fun index => liftSubstitution right (weakenRenaming index))
            (fun index => renameTerm weakenRenaming (right index))
            (fun _ => rfl) (left sourceIndex)).trans
          (renameTerm_afterSubstitution right weakenRenaming
            (left sourceIndex)).symm)

set_option linter.defProp false in
mutual
  def substituteType_composition
      {signature : ContextualSignature} {first second third : Nat}
      (left : RawSubstitution signature first second)
      (right : RawSubstitution signature second third)
      (type : RawType signature first) :
      substituteType right (substituteType left type) =
        substituteType (composeSubstitution left right) type :=
    match type with
    | .base _ => rfl
    | .family symbol arguments =>
        congrArg (RawType.family symbol)
          (substituteTermVector_composition left right arguments)
    | .pi domain codomain =>
        twoArgumentCongruence RawType.pi
          (substituteType_composition left right domain)
          ((substituteType_composition (liftSubstitution left)
              (liftSubstitution right) codomain).trans
            (substituteType_congr
              (composeSubstitution (liftSubstitution left)
                (liftSubstitution right))
              (liftSubstitution (composeSubstitution left right))
              (liftSubstitution_composition left right) codomain))

  def substituteTerm_composition
      {signature : ContextualSignature} {first second third : Nat}
      (left : RawSubstitution signature first second)
      (right : RawSubstitution signature second third)
      (term : RawTerm signature first) :
      substituteTerm right (substituteTerm left term) =
        substituteTerm (composeSubstitution left right) term :=
    match term with
    | .var _ => rfl
    | .abstraction domain body =>
        twoArgumentCongruence RawTerm.abstraction
          (substituteType_composition left right domain)
          ((substituteTerm_composition (liftSubstitution left)
              (liftSubstitution right) body).trans
            (substituteTerm_congr
              (composeSubstitution (liftSubstitution left)
                (liftSubstitution right))
              (liftSubstitution (composeSubstitution left right))
              (liftSubstitution_composition left right) body))
    | .application function argument =>
        twoArgumentCongruence RawTerm.application
          (substituteTerm_composition left right function)
          (substituteTerm_composition left right argument)

  def substituteTermVector_composition
      {signature : ContextualSignature} {first second third length : Nat}
      (left : RawSubstitution signature first second)
      (right : RawSubstitution signature second third)
      (arguments : RawTermVector signature first length) :
      substituteTermVector right (substituteTermVector left arguments) =
        substituteTermVector (composeSubstitution left right) arguments :=
    match arguments with
    | .nil => rfl
    | .cons head tail =>
        twoArgumentCongruence RawTermVector.cons
          (substituteTerm_composition left right head)
          (substituteTermVector_composition left right tail)
end

def familyDependsOnLastVariable
    (signature : ContextualSignature)
    (symbol : Fin signature.typeFamilyCount)
    (arityExact : signature.typeFamilyArity symbol = 1)
    (scope : Nat) : RawType signature (scope + 1) :=
  .family symbol
    (arityExact.symm ▸
      RawTermVector.cons
        (.var ⟨0, Nat.zero_lt_succ scope⟩)
        RawTermVector.nil)

/- AXIOM_AUDIT_BEGIN -/
#print axioms RawSubstitution
#print axioms renamingSubstitution
#print axioms liftSubstitution
#print axioms substituteType
#print axioms substituteTerm
#print axioms substituteTermVector
#print axioms identitySubstitution
#print axioms composeSubstitution
#print axioms liftSubstitution_pointwise
#print axioms substituteType_congr
#print axioms substituteTerm_congr
#print axioms substituteTermVector_congr
#print axioms liftSubstitution_ofRenaming
#print axioms substituteType_ofRenaming
#print axioms substituteTerm_ofRenaming
#print axioms substituteTermVector_ofRenaming
#print axioms substituteType_identity
#print axioms substituteTerm_identity
#print axioms substituteTermVector_identity
#print axioms liftSubstitution_afterRenaming
#print axioms substituteType_afterRenaming
#print axioms substituteTerm_afterRenaming
#print axioms substituteTermVector_afterRenaming
#print axioms renameLiftSubstitution
#print axioms renameType_afterSubstitution
#print axioms renameTerm_afterSubstitution
#print axioms renameTermVector_afterSubstitution
#print axioms liftSubstitution_composition
#print axioms substituteType_composition
#print axioms substituteTerm_composition
#print axioms substituteTermVector_composition
#print axioms familyDependsOnLastVariable
/- AXIOM_AUDIT_END -/
