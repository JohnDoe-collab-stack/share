import Init

set_option linter.defProp false
set_option warn.classDefReducibility false

/-!
# Constructive continuation transport

A directional transport is positive data mapping each completion of one state
to a completion of another.  An exact binary split records a reversible
structural decomposition without asserting that either branch is inhabited.
-/

namespace ConstitutiveSearch

universe uState uCompletion

structure ContinuationTransport
    {State : Type uState} (Completion : State → Type uCompletion)
    (source target : State) where
  map : Completion source → Completion target

namespace ContinuationTransport

def identity {State : Type uState} {Completion : State → Type uCompletion}
    (state : State) : ContinuationTransport Completion state state :=
  { map := id }

def trans {State : Type uState} {Completion : State → Type uCompletion}
    {first second third : State}
    (left : ContinuationTransport Completion first second)
    (right : ContinuationTransport Completion second third) :
    ContinuationTransport Completion first third :=
  { map := fun completion => right.map (left.map completion) }

def preservesExistence
    {State : Type uState} {Completion : State → Type uCompletion}
    {source target : State}
    (transport : ContinuationTransport Completion source target) :
    Nonempty (Completion source) → Nonempty (Completion target)
  | ⟨completion⟩ => ⟨transport.map completion⟩

def absorbLeft
    {State : Type uState} {Completion : State → Type uCompletion}
    {left right : State}
    (transport : ContinuationTransport Completion left right) :
    Completion left ⊕ Completion right → Completion right
  | .inl completion => transport.map completion
  | .inr completion => completion

def absorbRight
    {State : Type uState} {Completion : State → Type uCompletion}
    {left right : State}
    (transport : ContinuationTransport Completion right left) :
    Completion left ⊕ Completion right → Completion left
  | .inl completion => completion
  | .inr completion => transport.map completion

end ContinuationTransport

structure ExactBinarySplit
    {State : Type uState} (Completion : State → Type uCompletion)
    (parent left right : State) where
  split : Completion parent → Completion left ⊕ Completion right
  merge : Completion left ⊕ Completion right → Completion parent
  splitMerge : (branch : Completion left ⊕ Completion right) →
    split (merge branch) = branch
  mergeSplit : (completion : Completion parent) →
    merge (split completion) = completion

namespace ExactBinarySplit

def eliminateLeft
    {State : Type uState} {Completion : State → Type uCompletion}
    {parent left right : State}
    (splitter : ExactBinarySplit Completion parent left right)
    (transport : ContinuationTransport Completion left right) :
    ContinuationTransport Completion parent right :=
  { map := fun completion =>
      transport.absorbLeft (splitter.split completion) }

def eliminateRight
    {State : Type uState} {Completion : State → Type uCompletion}
    {parent left right : State}
    (splitter : ExactBinarySplit Completion parent left right)
    (transport : ContinuationTransport Completion right left) :
    ContinuationTransport Completion parent left :=
  { map := fun completion =>
      transport.absorbRight (splitter.split completion) }

def eliminateLeft_preservesExistence
    {State : Type uState} {Completion : State → Type uCompletion}
    {parent left right : State}
    (splitter : ExactBinarySplit Completion parent left right)
    (transport : ContinuationTransport Completion left right) :
    Nonempty (Completion parent) → Nonempty (Completion right) :=
  (splitter.eliminateLeft transport).preservesExistence

def eliminateRight_preservesExistence
    {State : Type uState} {Completion : State → Type uCompletion}
    {parent left right : State}
    (splitter : ExactBinarySplit Completion parent left right)
    (transport : ContinuationTransport Completion right left) :
    Nonempty (Completion parent) → Nonempty (Completion left) :=
  (splitter.eliminateRight transport).preservesExistence

end ExactBinarySplit
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationTransport
#print axioms ConstitutiveSearch.ContinuationTransport.identity
#print axioms ConstitutiveSearch.ContinuationTransport.trans
#print axioms ConstitutiveSearch.ContinuationTransport.preservesExistence
#print axioms ConstitutiveSearch.ContinuationTransport.absorbLeft
#print axioms ConstitutiveSearch.ContinuationTransport.absorbRight
#print axioms ConstitutiveSearch.ExactBinarySplit
#print axioms ConstitutiveSearch.ExactBinarySplit.eliminateLeft
#print axioms ConstitutiveSearch.ExactBinarySplit.eliminateRight
#print axioms ConstitutiveSearch.ExactBinarySplit.eliminateLeft_preservesExistence
#print axioms ConstitutiveSearch.ExactBinarySplit.eliminateRight_preservesExistence
/- AXIOM_AUDIT_END -/
