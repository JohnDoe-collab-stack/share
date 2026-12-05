/-!
# Finite relational towers

A finite execution may request only finitely many ordered resources.  This
module records such a resource tower positively: every level is data, every
level law is proved at that exact level, and every adjacent transition is
proved between the two stored levels.

The structure does not postulate an infinite continuation and does not infer
one from arbitrary finite prefixes.  It also does not identify a syntactic
bound with semantic sufficiency; a consumer must separately prove that its
actual requests are covered by the supplied height.
-/

namespace ConstitutiveSearch

universe u

/-- A finite tower of resources related at adjacent indices and satisfying a
levelwise law.  `height` is part of the type, so a tower of height `k` exposes
exactly the indices in `Fin k` and no implicit resource above them. -/
structure FiniteRelationalTower
    (Carrier : Type u)
    (Adjacent : Nat → Carrier → Carrier → Prop)
    (LevelLaw : Nat → Carrier → Prop)
    (height : Nat) where
  level : Fin height → Carrier
  adjacent : ∀ (index : Nat) (inside : index + 1 < height),
    Adjacent index
      (level ⟨index, Nat.lt_trans (Nat.lt_succ_self index) inside⟩)
      (level ⟨index + 1, inside⟩)
  lawful : ∀ index : Fin height, LevelLaw index (level index)

/-- An unrestricted tower.  It is kept separate from
`FiniteRelationalTower`: obtaining this object is precisely what a genuinely
finite supply must not assume in advance. -/
structure RelationalTower
    (Carrier : Type u)
    (Adjacent : Nat → Carrier → Carrier → Prop)
    (LevelLaw : Nat → Carrier → Prop) where
  level : Nat → Carrier
  adjacent : ∀ index, Adjacent index (level index) (level (index + 1))
  lawful : ∀ index, LevelLaw index (level index)

/-- A purportedly finite producer which can be advanced to every height while
preserving every old coordinate exactly.  Although each observation is finite,
the producer as a whole is not weaker than an unrestricted tower; the theorem
`ProgressiveFiniteTowerProducer.toRelationalTower` below constructs that tower.

This interface is therefore a boundary, not the finite support used by an
executed history.  A demand-indexed construction must stop at the height
actually requested by that history instead of supplying this uniform
continuation. -/
structure ProgressiveFiniteTowerProducer
    (Carrier : Type u)
    (Adjacent : Nat → Carrier → Carrier → Prop)
    (LevelLaw : Nat → Carrier → Prop) where
  State : Nat → Type u
  initial : State 0
  advance : ∀ height, State height → State (height + 1)
  observe : ∀ height, State height →
    FiniteRelationalTower Carrier Adjacent LevelLaw (height + 1)
  preserved : ∀ height (old : State height) (index : Fin (height + 1)),
    (observe (height + 1) (advance height old)).level
        ⟨index.val,
          Nat.lt_trans index.isLt (Nat.lt_succ_self (height + 1))⟩ =
      (observe height old).level index

namespace FiniteRelationalTower

/-- A structural maximum used here instead of the library order interface, so
the finite-bound construction remains executable without logical dependencies. -/
def finiteMax : Nat → Nat → Nat
  | 0, right => right
  | left + 1, 0 => left + 1
  | left + 1, right + 1 => finiteMax left right + 1

/-- Compute a strict tower height covering every requested natural index. -/
def requiredHeight : List Nat → Nat
  | [] => 0
  | index :: indices => finiteMax (index + 1) (requiredHeight indices)

/-- Close a finite list of observed levels under the immediate successor used
by one adjacent formation step.  This is a one-step closure only; iterating it
requires a separate, explicit consumer argument. -/
def adjacentClosure : List Nat → List Nat
  | [] => []
  | index :: indices => index :: (index + 1) :: adjacentClosure indices

/-- Every observed level remains in its one-step adjacent closure. -/
theorem mem_adjacentClosure_of_mem
    {index : Nat} {indices : List Nat}
    (member : index ∈ indices) :
    index ∈ adjacentClosure indices := by
  induction indices with
  | nil => exact nomatch member
  | cons first rest inductionHypothesis =>
      cases member with
      | head => exact .head _
      | tail _ restMember =>
          exact .tail _ (.tail _ (inductionHypothesis restMember))

/-- The immediate successor of every observed level is also retained. -/
theorem succ_mem_adjacentClosure_of_mem
    {index : Nat} {indices : List Nat}
    (member : index ∈ indices) :
    index + 1 ∈ adjacentClosure indices := by
  induction indices with
  | nil => exact nomatch member
  | cons first rest inductionHypothesis =>
      cases member with
      | head => exact .tail _ (.head _)
      | tail _ restMember =>
          exact .tail _ (.tail _ (inductionHypothesis restMember))

/-- Constructive left inclusion into `finiteMax`. -/
theorem le_max_left_constructive : ∀ left right : Nat,
    left ≤ finiteMax left right
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl _
  | left + 1, right + 1 =>
      Nat.succ_le_succ (le_max_left_constructive left right)

/-- Constructive right inclusion into `finiteMax`. -/
theorem le_max_right_constructive : ∀ left right : Nat,
    right ≤ finiteMax left right
  | _, 0 => Nat.zero_le _
  | 0, _ + 1 => Nat.le_refl _
  | left + 1, right + 1 =>
      Nat.succ_le_succ (le_max_right_constructive left right)

/-- Every request in a finite list is readable in the tower height computed
from that same list. -/
theorem mem_lt_requiredHeight
    {index : Nat}
    {indices : List Nat}
    (member : index ∈ indices) :
    index < requiredHeight indices := by
  induction indices with
  | nil => exact nomatch member
  | cons first rest inductionHypothesis =>
      cases member with
      | head =>
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (le_max_left_constructive _ _)
      | tail _ restMember =>
          exact Nat.lt_of_lt_of_le (inductionHypothesis restMember)
            (le_max_right_constructive _ _)

/-- Every observed level has its successor inside the height computed from the
one-step adjacent closure. -/
theorem succ_lt_requiredHeight_adjacentClosure
    {index : Nat}
    {indices : List Nat}
    (member : index ∈ indices) :
    index + 1 < requiredHeight (adjacentClosure indices) :=
  mem_lt_requiredHeight (succ_mem_adjacentClosure_of_mem member)

/-- Read the resource stored at one explicitly bounded index. -/
def read
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    {height : Nat}
    (tower : FiniteRelationalTower Carrier Adjacent LevelLaw height)
    (index : Nat)
    (inside : index < height) : Carrier :=
  tower.level ⟨index, inside⟩

/-- Recover the law attached to the same stored resource returned by `read`. -/
theorem read_lawful
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    {height : Nat}
    (tower : FiniteRelationalTower Carrier Adjacent LevelLaw height)
    (index : Nat)
    (inside : index < height) :
    LevelLaw index (tower.read index inside) :=
  tower.lawful ⟨index, inside⟩

/-- Recover the recorded relation between two consecutive stored resources. -/
theorem read_adjacent
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    {height : Nat}
    (tower : FiniteRelationalTower Carrier Adjacent LevelLaw height)
    (index : Nat)
    (inside : index + 1 < height) :
    Adjacent index
      (tower.read index (Nat.lt_trans (Nat.lt_succ_self index) inside))
      (tower.read (index + 1) inside) :=
  tower.adjacent index inside

/-- Consume exactly the adjacent relation requested by one observed level in
the finite closure computed from the complete list of observations. -/
theorem read_adjacent_of_mem
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    {indices : List Nat}
    (tower : FiniteRelationalTower Carrier Adjacent LevelLaw
      (requiredHeight (adjacentClosure indices)))
    {index : Nat}
    (member : index ∈ indices) :
    Adjacent index
      (tower.read index
        (Nat.lt_trans (Nat.lt_succ_self index)
          (succ_lt_requiredHeight_adjacentClosure member)))
      (tower.read (index + 1)
        (succ_lt_requiredHeight_adjacentClosure member)) :=
  tower.read_adjacent index
    (succ_lt_requiredHeight_adjacentClosure member)

end FiniteRelationalTower

namespace ProgressiveFiniteTowerProducer

/-- Execute the producer exactly `height` times. -/
def state
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    (producer : ProgressiveFiniteTowerProducer Carrier Adjacent LevelLaw) :
    (height : Nat) → producer.State height
  | 0 => producer.initial
  | height + 1 => producer.advance height (producer.state height)

/-- The finite prefix actually observed after `height` advances. -/
def finitePrefix
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    (producer : ProgressiveFiniteTowerProducer Carrier Adjacent LevelLaw)
    (height : Nat) :
    FiniteRelationalTower Carrier Adjacent LevelLaw (height + 1) :=
  producer.observe height (producer.state height)

/-- Read the newest coordinate of the finite prefix at exactly that height. -/
def derivedLevel
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    (producer : ProgressiveFiniteTowerProducer Carrier Adjacent LevelLaw)
    (height : Nat) : Carrier :=
  (producer.finitePrefix height).level ⟨height, Nat.lt_succ_self height⟩

/-- Every coordinate of every observed prefix agrees with the corresponding
coordinate reconstructed by repeated production. -/
theorem derivedLevel_agrees
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    (producer : ProgressiveFiniteTowerProducer Carrier Adjacent LevelLaw) :
    ∀ height (index : Fin (height + 1)),
      producer.derivedLevel index.val = (producer.finitePrefix height).level index := by
  intro height
  induction height with
  | zero =>
      intro index
      have indexZero : index.val = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt)
      cases index with
      | mk value inside => cases indexZero; rfl
  | succ height inductionHypothesis =>
      intro index
      by_cases old : index.val < height + 1
      · have preserved := producer.preserved height (producer.state height)
          ⟨index.val, old⟩
        change (producer.finitePrefix (height + 1)).level _ =
          (producer.finitePrefix height).level ⟨index.val, old⟩ at preserved
        exact (inductionHypothesis ⟨index.val, old⟩).trans preserved.symm
      · have newest : index.val = height + 1 :=
          Nat.le_antisymm (Nat.le_of_lt_succ index.isLt)
            (Nat.le_of_not_lt old)
        cases index with
        | mk value inside => cases newest; rfl

/-- Exact preservation of all finite prefixes reconstructs an unrestricted
tower.  Thus the quantifier "for every height, advance coherently" already
contains the global supply which a history-indexed finite construction is meant
to avoid. -/
def toRelationalTower
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    (producer : ProgressiveFiniteTowerProducer Carrier Adjacent LevelLaw) :
    RelationalTower Carrier Adjacent LevelLaw where
  level := producer.derivedLevel
  lawful := fun index => (producer.finitePrefix index).lawful
    ⟨index, Nat.lt_succ_self index⟩
  adjacent := fun index => by
    have nextInside : index + 1 < (index + 1) + 1 :=
      Nat.lt_succ_self (index + 1)
    have currentInside : index < (index + 1) + 1 :=
      Nat.lt_trans (Nat.lt_succ_self index) nextInside
    have edge := (producer.finitePrefix (index + 1)).adjacent index
      nextInside
    have agrees := producer.derivedLevel_agrees (index + 1)
      ⟨index, currentInside⟩
    change Adjacent index
      ((producer.finitePrefix (index + 1)).level ⟨index, currentInside⟩)
      (producer.derivedLevel (index + 1)) at edge
    rw [← agrees] at edge
    exact edge

/-- The reconstructed unrestricted tower agrees with every coordinate of every
finite observation. -/
theorem toRelationalTower_agrees
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    (producer : ProgressiveFiniteTowerProducer Carrier Adjacent LevelLaw)
    (height : Nat) (index : Fin (height + 1)) :
    (producer.toRelationalTower).level index.val =
      (producer.finitePrefix height).level index :=
  producer.derivedLevel_agrees height index

end ProgressiveFiniteTowerProducer

end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.FiniteRelationalTower
#print axioms ConstitutiveSearch.FiniteRelationalTower.finiteMax
#print axioms ConstitutiveSearch.FiniteRelationalTower.requiredHeight
#print axioms ConstitutiveSearch.FiniteRelationalTower.adjacentClosure
#print axioms ConstitutiveSearch.FiniteRelationalTower.mem_adjacentClosure_of_mem
#print axioms ConstitutiveSearch.FiniteRelationalTower.succ_mem_adjacentClosure_of_mem
#print axioms ConstitutiveSearch.FiniteRelationalTower.le_max_left_constructive
#print axioms ConstitutiveSearch.FiniteRelationalTower.le_max_right_constructive
#print axioms ConstitutiveSearch.FiniteRelationalTower.mem_lt_requiredHeight
#print axioms ConstitutiveSearch.FiniteRelationalTower.succ_lt_requiredHeight_adjacentClosure
#print axioms ConstitutiveSearch.FiniteRelationalTower.read
#print axioms ConstitutiveSearch.FiniteRelationalTower.read_lawful
#print axioms ConstitutiveSearch.FiniteRelationalTower.read_adjacent
#print axioms ConstitutiveSearch.FiniteRelationalTower.read_adjacent_of_mem
#print axioms ConstitutiveSearch.RelationalTower
#print axioms ConstitutiveSearch.ProgressiveFiniteTowerProducer
#print axioms ConstitutiveSearch.ProgressiveFiniteTowerProducer.state
#print axioms ConstitutiveSearch.ProgressiveFiniteTowerProducer.finitePrefix
#print axioms ConstitutiveSearch.ProgressiveFiniteTowerProducer.derivedLevel
#print axioms ConstitutiveSearch.ProgressiveFiniteTowerProducer.derivedLevel_agrees
#print axioms ConstitutiveSearch.ProgressiveFiniteTowerProducer.toRelationalTower
#print axioms ConstitutiveSearch.ProgressiveFiniteTowerProducer.toRelationalTower_agrees
/- AXIOM_AUDIT_END -/
