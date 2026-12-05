import Init

/-!
# Independent named syntax for the finite dependent reference

This module deliberately starts before `Theory`.  Natural-number names,
dependent type-family applications, dependent products, named contexts,
renaming and capture-avoiding substitution are generated here.
-/

namespace ConstitutiveCircularity.Reference.FinitaryDependent

abbrev Name := Nat

mutual
  inductive NamedType : Type
    | base : NamedType
    | family : NamedTerm → NamedType
    | pi : Name → NamedType → NamedType → NamedType
    deriving DecidableEq, Repr

  inductive NamedTerm : Type
    | variable : Name → NamedTerm
    | abstraction : Name → NamedType → NamedTerm → NamedTerm
    | application : NamedTerm → NamedTerm → NamedTerm
    deriving DecidableEq, Repr
end

structure NamedBinding : Type where
  name : Name
  type : NamedType
  deriving DecidableEq, Repr

def nameEqual : Name → Name → Bool
  | 0 => fun right =>
      match right with
      | 0 => true
      | Nat.succ _ => false
  | Nat.succ left => fun right =>
      match right with
      | 0 => false
      | Nat.succ right => nameEqual left right

theorem nameEqual_false_of_lt {left right : Name}
    (different : left < right) : nameEqual left right = false := by
  induction left generalizing right with
  | zero =>
      cases right with
      | zero => cases different
      | succ _ => rfl
  | succ left inductionHypothesis =>
      cases right with
      | zero => cases different
      | succ right =>
          exact inductionHypothesis (Nat.lt_of_succ_lt_succ different)

def bindingContainsName (bindings : List NamedBinding) (name : Name) : Bool :=
  bindings.any (fun binding => nameEqual binding.name name)

def namesDistinct : List NamedBinding → Bool
  | [] => true
  | binding :: tail =>
      (!bindingContainsName tail binding.name) && namesDistinct tail

structure NamedContext : Type where
  bindings : List NamedBinding
  distinct : namesDistinct bindings = true
  deriving Repr

def NamedContext.empty : NamedContext where
  bindings := []
  distinct := rfl

def NamedContext.names (context : NamedContext) : List Name :=
  context.bindings.map NamedBinding.name

def nameContained (names : List Name) (name : Name) : Bool :=
  names.any (fun received => nameEqual received name)

mutual
  def typeNames : NamedType → List Name
    | .base => []
    | .family argument => termNames argument
    | .pi binder domain codomain =>
        binder :: (typeNames domain ++ typeNames codomain)

  def termNames : NamedTerm → List Name
    | .variable name => [name]
    | .abstraction binder domain body =>
        binder :: (typeNames domain ++ termNames body)
    | .application function argument =>
        termNames function ++ termNames argument
end

def nameBound : List Name → Name
  | [] => 0
  | head :: tail => head + nameBound tail

def freshNameFor (names : List Name) : Name :=
  Nat.succ (nameBound names)

theorem nameContained_false_of_bound_lt :
    (names : List Name) → (bound : Name) →
      nameBound names < bound → nameContained names bound = false
  | [], _, _ => rfl
  | head :: tail, bound, exact =>
      have headLt : head < bound :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) exact
      have tailLt : nameBound tail < bound :=
        Nat.lt_of_le_of_lt (Nat.le_add_left _ _) exact
      calc
        nameContained (head :: tail) bound =
            (nameEqual head bound || nameContained tail bound) := rfl
        _ = (false || nameContained tail bound) :=
          congrArg (fun value => value || nameContained tail bound)
            (nameEqual_false_of_lt headLt)
        _ = (false || false) :=
          congrArg (fun value => false || value)
            (nameContained_false_of_bound_lt tail bound tailLt)
        _ = false := rfl

def lookupRenamedName : List (Name × Name) → Name → Option Name
  | [], _ => none
  | (source, target) :: tail, name =>
      if nameEqual source name then some target else lookupRenamedName tail name

mutual
  def renameType (source target : Name) : NamedType → NamedType
    | .base => .base
    | .family argument => .family (renameTerm source target argument)
    | .pi binder domain codomain =>
        let renamedBinder := if nameEqual binder source then target else binder
        .pi renamedBinder (renameType source target domain)
          (renameType source target codomain)

  def renameTerm (source target : Name) : NamedTerm → NamedTerm
    | .variable name =>
        .variable (if nameEqual name source then target else name)
    | .abstraction binder domain body =>
        let renamedBinder := if nameEqual binder source then target else binder
        .abstraction renamedBinder (renameType source target domain)
          (renameTerm source target body)
    | .application function argument =>
        .application (renameTerm source target function)
          (renameTerm source target argument)
end

mutual
  def substituteTypeWith
      (boundRenaming : List (Name × Name))
      (needle : Name) (replacement : NamedTerm) : NamedType → NamedType
    | .base => .base
    | .family argument =>
        .family
          (substituteTermWith boundRenaming needle replacement argument)
    | .pi binder domain codomain =>
        let fresh := freshNameFor
          (binder :: needle ::
            (typeNames domain ++ typeNames codomain ++ termNames replacement ++
              boundRenaming.flatMap (fun pair => [pair.1, pair.2])))
        .pi fresh
          (substituteTypeWith boundRenaming needle replacement domain)
          (substituteTypeWith ((binder, fresh) :: boundRenaming)
            needle replacement codomain)

  def substituteTermWith
      (boundRenaming : List (Name × Name))
      (needle : Name) (replacement : NamedTerm) : NamedTerm → NamedTerm
    | .variable name =>
        match lookupRenamedName boundRenaming name with
        | some renamed => .variable renamed
        | none => if nameEqual name needle then replacement else .variable name
    | .abstraction binder domain body =>
        let fresh := freshNameFor
          (binder :: needle ::
            (typeNames domain ++ termNames body ++ termNames replacement ++
              boundRenaming.flatMap (fun pair => [pair.1, pair.2])))
        .abstraction fresh
          (substituteTypeWith boundRenaming needle replacement domain)
          (substituteTermWith ((binder, fresh) :: boundRenaming)
            needle replacement body)
    | .application function argument =>
        .application
          (substituteTermWith boundRenaming needle replacement function)
          (substituteTermWith boundRenaming needle replacement argument)
end

def substituteType (needle : Name) (replacement : NamedTerm)
    (type : NamedType) : NamedType :=
  substituteTypeWith [] needle replacement type

def substituteTerm (needle : Name) (replacement term : NamedTerm) :
    NamedTerm :=
  substituteTermWith [] needle replacement term

mutual
  def typeWellScoped (scope : List Name) : NamedType → Bool
    | .base => true
    | .family argument => termWellScoped scope argument
    | .pi binder domain codomain =>
        typeWellScoped scope domain &&
          (!nameContained scope binder) &&
          typeWellScoped (binder :: scope) codomain

  def termWellScoped (scope : List Name) : NamedTerm → Bool
    | .variable name => nameContained scope name
    | .abstraction binder domain body =>
        typeWellScoped scope domain &&
          (!nameContained scope binder) &&
          termWellScoped (binder :: scope) body
    | .application function argument =>
        termWellScoped scope function && termWellScoped scope argument
end

def bindingsWellScoped : List NamedBinding → Bool
  | [] => true
  | binding :: tail =>
      bindingsWellScoped tail &&
        typeWellScoped (tail.map NamedBinding.name) binding.type

def NamedContext.wellScoped (context : NamedContext) : Bool :=
  bindingsWellScoped context.bindings

def NamedContext.extend?
    (context : NamedContext) (name : Name) (type : NamedType) :
    Option NamedContext :=
  if fresh : bindingContainsName context.bindings name = false then
    some {
      bindings := ⟨name, type⟩ :: context.bindings
      distinct := by
        rw [namesDistinct, fresh, context.distinct]
        rfl }
  else
    none

def canonicalFreshName (context : NamedContext)
    (additional : List Name := []) : Name :=
  freshNameFor (context.names ++ additional)

theorem canonicalFreshName_not_contained
    (context : NamedContext) (additional : List Name) :
    nameContained (context.names ++ additional)
      (canonicalFreshName context additional) = false := by
  unfold canonicalFreshName freshNameFor
  apply nameContained_false_of_bound_lt
  exact Nat.lt_succ_self _

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.Name
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedTerm
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedBinding
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.nameEqual
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.nameEqual_false_of_lt
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.bindingContainsName
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.namesDistinct
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedContext
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedContext.empty
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedContext.names
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.nameContained
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.typeNames
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.termNames
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.freshNameFor
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.nameBound
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.nameContained_false_of_bound_lt
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.lookupRenamedName
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.renameType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.renameTerm
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.substituteTypeWith
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.substituteTermWith
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.substituteType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.substituteTerm
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.typeWellScoped
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.termWellScoped
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.bindingsWellScoped
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedContext.wellScoped
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedContext.extend?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.canonicalFreshName
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.canonicalFreshName_not_contained
/- AXIOM_AUDIT_END -/
