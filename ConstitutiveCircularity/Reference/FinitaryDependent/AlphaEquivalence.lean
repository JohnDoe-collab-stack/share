import ConstitutiveCircularity.Reference.FinitaryDependent.RawSyntax

/-!
# Positive alpha-equivalence

Bound names are read through a finite environment and become de Bruijn
positions in an independent canonical syntax.  Every alpha-equivalence witness
also stores the exact finite pairing of binder occurrences on both sides.
-/

namespace ConstitutiveCircularity.Reference.FinitaryDependent

mutual
  inductive CanonicalType : Type
    | base : CanonicalType
    | family : CanonicalTerm → CanonicalType
    | pi : CanonicalType → CanonicalType → CanonicalType
    deriving DecidableEq, Repr

  inductive CanonicalTerm : Type
    | bound : Nat → CanonicalTerm
    | free : Name → CanonicalTerm
    | abstraction : CanonicalType → CanonicalTerm → CanonicalTerm
    | application : CanonicalTerm → CanonicalTerm → CanonicalTerm
    deriving DecidableEq, Repr
end

theorem binaryCongruence {α β γ : Type} (function : α → β → γ)
    {left₁ left₂ : α} {right₁ right₂ : β}
    (leftExact : left₁ = left₂) (rightExact : right₁ = right₂) :
    function left₁ right₁ = function left₂ right₂ := by
  cases leftExact
  cases rightExact
  rfl

theorem natZeroAdd : (value : Nat) → 0 + value = value
  | 0 => rfl
  | .succ value => congrArg Nat.succ (natZeroAdd value)

theorem natSuccAdd (left : Nat) :
    (right : Nat) → Nat.succ left + right = Nat.succ (left + right)
  | 0 => rfl
  | .succ right => congrArg Nat.succ (natSuccAdd left right)

theorem listLengthAppend {α : Type} :
    (left right : List α) →
      (left ++ right).length = left.length + right.length
  | [], right => (natZeroAdd right.length).symm
  | _ :: tail, right =>
      (congrArg Nat.succ (listLengthAppend tail right)).trans
        (natSuccAdd tail.length right.length).symm

def boundIndex? : List Name → Name → Option Nat
  | [], _ => none
  | head :: tail, name =>
      if nameEqual head name then some 0
      else Option.map Nat.succ (boundIndex? tail name)

mutual
  def canonicalType (bound : List Name) : NamedType → CanonicalType
    | .base => .base
    | .family argument => .family (canonicalTerm bound argument)
    | .pi binder domain codomain =>
        .pi (canonicalType bound domain)
          (canonicalType (binder :: bound) codomain)

  def canonicalTerm (bound : List Name) : NamedTerm → CanonicalTerm
    | .variable name =>
        match boundIndex? bound name with
        | some index => .bound index
        | none => .free name
    | .abstraction binder domain body =>
        .abstraction (canonicalType bound domain)
          (canonicalTerm (binder :: bound) body)
    | .application function argument =>
        .application (canonicalTerm bound function)
          (canonicalTerm bound argument)
end

mutual
  def typeBinderTrace : NamedType → List Name
    | .base => []
    | .family argument => termBinderTrace argument
    | .pi binder domain codomain =>
        binder :: (typeBinderTrace domain ++ typeBinderTrace codomain)

  def termBinderTrace : NamedTerm → List Name
    | .variable _ => []
    | .abstraction binder domain body =>
        binder :: (typeBinderTrace domain ++ termBinderTrace body)
    | .application function argument =>
        termBinderTrace function ++ termBinderTrace argument
end

mutual
  def canonicalTypeBinderCount : CanonicalType → Nat
    | .base => 0
    | .family argument => canonicalTermBinderCount argument
    | .pi domain codomain =>
        Nat.succ
          (canonicalTypeBinderCount domain + canonicalTypeBinderCount codomain)

  def canonicalTermBinderCount : CanonicalTerm → Nat
    | .bound _ => 0
    | .free _ => 0
    | .abstraction domain body =>
        Nat.succ
          (canonicalTypeBinderCount domain + canonicalTermBinderCount body)
    | .application function argument =>
        canonicalTermBinderCount function +
          canonicalTermBinderCount argument
end

mutual
  theorem canonicalType_binderCount (bound : List Name) :
      (type : NamedType) →
        (typeBinderTrace type).length =
          canonicalTypeBinderCount (canonicalType bound type)
    | .base => rfl
    | .family argument => canonicalTerm_binderCount bound argument
    | .pi binder domain codomain => by
        exact congrArg Nat.succ
          ((listLengthAppend
              (typeBinderTrace domain) (typeBinderTrace codomain)).trans
            (binaryCongruence Nat.add
              (canonicalType_binderCount bound domain)
              (canonicalType_binderCount (binder :: bound) codomain)))

  theorem canonicalTerm_binderCount (bound : List Name) :
      (term : NamedTerm) →
        (termBinderTrace term).length =
          canonicalTermBinderCount (canonicalTerm bound term)
    | .variable name => by
        cases exact : boundIndex? bound name <;>
          rw [canonicalTerm, exact] <;> rfl
    | .abstraction binder domain body => by
        exact congrArg Nat.succ
          ((listLengthAppend
              (typeBinderTrace domain) (termBinderTrace body)).trans
            (binaryCongruence Nat.add
              (canonicalType_binderCount bound domain)
              (canonicalTerm_binderCount (binder :: bound) body)))
    | .application function argument => by
        exact ((listLengthAppend
            (termBinderTrace function) (termBinderTrace argument)).trans
          (binaryCongruence Nat.add
            (canonicalTerm_binderCount bound function)
            (canonicalTerm_binderCount bound argument)))
end

structure ListPairing {α β : Type} (left : List α) (right : List β) : Type where
  pairs : List (α × β)
  leftExact : pairs.map Prod.fst = left
  rightExact : pairs.map Prod.snd = right

def listPairingOfLength {α β : Type} :
    (left : List α) → (right : List β) →
      left.length = right.length → ListPairing left right
  | [], [], _ => ⟨[], rfl, rfl⟩
  | leftHead :: leftTail, rightHead :: rightTail, exact =>
      let tailPairing := listPairingOfLength leftTail rightTail
        (Nat.succ.inj exact)
      {
        pairs := (leftHead, rightHead) :: tailPairing.pairs
        leftExact := congrArg (List.cons leftHead) tailPairing.leftExact
        rightExact := congrArg (List.cons rightHead) tailPairing.rightExact }

theorem mapSwappedFirst {α β : Type} :
    (pairs : List (α × β)) →
      (pairs.map fun pair => (pair.2, pair.1)).map Prod.fst =
        pairs.map Prod.snd
  | [] => rfl
  | pair :: tail => congrArg (List.cons pair.2) (mapSwappedFirst tail)

theorem mapSwappedSecond {α β : Type} :
    (pairs : List (α × β)) →
      (pairs.map fun pair => (pair.2, pair.1)).map Prod.snd =
        pairs.map Prod.fst
  | [] => rfl
  | pair :: tail => congrArg (List.cons pair.1) (mapSwappedSecond tail)

def ListPairing.symmetric {α β : Type} {left : List α} {right : List β}
    (pairing : ListPairing left right) : ListPairing right left where
  pairs := pairing.pairs.map fun pair => (pair.2, pair.1)
  leftExact := (mapSwappedFirst pairing.pairs).trans pairing.rightExact
  rightExact := (mapSwappedSecond pairing.pairs).trans pairing.leftExact

theorem typeBinderLengthExact
    {left right : NamedType}
    (canonicalExact : canonicalType [] left = canonicalType [] right) :
    (typeBinderTrace left).length = (typeBinderTrace right).length :=
  (canonicalType_binderCount [] left).trans
    ((congrArg canonicalTypeBinderCount canonicalExact).trans
      (canonicalType_binderCount [] right).symm)

theorem termBinderLengthExact
    {left right : NamedTerm}
    (canonicalExact : canonicalTerm [] left = canonicalTerm [] right) :
    (termBinderTrace left).length = (termBinderTrace right).length :=
  (canonicalTerm_binderCount [] left).trans
    ((congrArg canonicalTermBinderCount canonicalExact).trans
      (canonicalTerm_binderCount [] right).symm)

structure AlphaEquivalentType (left right : NamedType) : Type where
  canonicalExact : canonicalType [] left = canonicalType [] right
  binders : ListPairing (typeBinderTrace left) (typeBinderTrace right)

structure AlphaEquivalentTerm (left right : NamedTerm) : Type where
  canonicalExact : canonicalTerm [] left = canonicalTerm [] right
  binders : ListPairing (termBinderTrace left) (termBinderTrace right)

def alphaEquivalentTypeOfCanonical
    {left right : NamedType}
    (exact : canonicalType [] left = canonicalType [] right) :
    AlphaEquivalentType left right where
  canonicalExact := exact
  binders := listPairingOfLength _ _ (typeBinderLengthExact exact)

def alphaEquivalentTermOfCanonical
    {left right : NamedTerm}
    (exact : canonicalTerm [] left = canonicalTerm [] right) :
    AlphaEquivalentTerm left right where
  canonicalExact := exact
  binders := listPairingOfLength _ _ (termBinderLengthExact exact)

def decideAlphaEquivalentType (left right : NamedType) :
    Option (AlphaEquivalentType left right) :=
  match decEq (canonicalType [] left) (canonicalType [] right) with
  | isTrue exact => some (alphaEquivalentTypeOfCanonical exact)
  | isFalse _ => none

def decideAlphaEquivalentTerm (left right : NamedTerm) :
    Option (AlphaEquivalentTerm left right) :=
  match decEq (canonicalTerm [] left) (canonicalTerm [] right) with
  | isTrue exact => some (alphaEquivalentTermOfCanonical exact)
  | isFalse _ => none

def AlphaEquivalentType.reflexive (type : NamedType) :
    AlphaEquivalentType type type :=
  alphaEquivalentTypeOfCanonical rfl

def AlphaEquivalentType.symmetric {left right : NamedType}
    (exact : AlphaEquivalentType left right) :
    AlphaEquivalentType right left where
  canonicalExact := exact.canonicalExact.symm
  binders := exact.binders.symmetric

def AlphaEquivalentType.transitive {first middle last : NamedType}
    (left : AlphaEquivalentType first middle)
    (right : AlphaEquivalentType middle last) :
    AlphaEquivalentType first last :=
  alphaEquivalentTypeOfCanonical
    (left.canonicalExact.trans right.canonicalExact)

def AlphaEquivalentTerm.reflexive (term : NamedTerm) :
    AlphaEquivalentTerm term term :=
  alphaEquivalentTermOfCanonical rfl

def AlphaEquivalentTerm.symmetric {left right : NamedTerm}
    (exact : AlphaEquivalentTerm left right) :
    AlphaEquivalentTerm right left where
  canonicalExact := exact.canonicalExact.symm
  binders := exact.binders.symmetric

def AlphaEquivalentTerm.transitive {first middle last : NamedTerm}
    (left : AlphaEquivalentTerm first middle)
    (right : AlphaEquivalentTerm middle last) :
    AlphaEquivalentTerm first last :=
  alphaEquivalentTermOfCanonical
    (left.canonicalExact.trans right.canonicalExact)

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.CanonicalType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.CanonicalTerm
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.binaryCongruence
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.natZeroAdd
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.natSuccAdd
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.listLengthAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.boundIndex?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.canonicalType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.canonicalTerm
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.typeBinderTrace
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.termBinderTrace
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.canonicalTypeBinderCount
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.canonicalTermBinderCount
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.canonicalType_binderCount
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.canonicalTerm_binderCount
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.ListPairing
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.listPairingOfLength
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.mapSwappedFirst
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.mapSwappedSecond
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.ListPairing.symmetric
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.typeBinderLengthExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.termBinderLengthExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalentType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalentTerm
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.alphaEquivalentTypeOfCanonical
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.alphaEquivalentTermOfCanonical
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.decideAlphaEquivalentType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.decideAlphaEquivalentTerm
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalentType.reflexive
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalentType.symmetric
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalentType.transitive
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalentTerm.reflexive
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalentTerm.symmetric
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalentTerm.transitive
/- AXIOM_AUDIT_END -/
