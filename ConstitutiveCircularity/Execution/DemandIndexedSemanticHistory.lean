import ConstitutiveCircularity.Execution.FiniteOccurrenceDemand

/-!
# Demand-indexed semantic histories

This module joins the three pieces that must not be conflated:

* an exact executed occurrence;
* the finite resources positively demanded by that occurrence;
* a semantic successor constructed from the old memory and access only to
  those demanded resources.

The complete history receives one finite tower whose height is computed from
its certified demands.  Each step is handed a local access interface cut out of
that tower; it never receives an unrestricted continuation.  Production and
historical preservation are separate fields of `DemandIndexedStepProducer`.
-/

namespace ConstitutiveSearch

universe u v w x y

/-- The positive demand certificate for one exact occurrence. -/
structure CertifiedOccurrenceDemand
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run)
    {source : State}
    (occurrence : ExecutedRelationalOccurrence Run source) where
  resources : List Resource
  exact : analyzer occurrence = some resources

/-- A demand analysis aligned constructor-for-constructor with one exact
executed history.  Unlike an aggregate equation saying that a partial analyser
returned `some`, this structurally recursive family retains the local demand
certificate of every occurrence as data in `Type`. -/
def CertifiedDemandHistory
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run) :
    {source terminal : State} → {requests : List Request} →
      ExecutedRelationalHistory Run source requests terminal →
      Type (max u v w x)
  | _, _, _, .nil _ => PUnit
  | _, _, _, .cons head tail =>
      CertifiedOccurrenceDemand analyzer head ×
        CertifiedDemandHistory analyzer tail

namespace CertifiedDemandHistory

/-- Certify the empty history without inventing any demand. -/
def nil
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run)
    (source : State) :
    CertifiedDemandHistory analyzer (.nil source) :=
  PUnit.unit

/-- Extend a certified history by one positively analysed occurrence. -/
def cons
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run}
    {source terminal : State} {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal)
    (headResources : List Resource)
    (headExact : analyzer head = some headResources)
    (tailCertified : CertifiedDemandHistory analyzer tail) :
    CertifiedDemandHistory analyzer (.cons head tail) :=
  (⟨headResources, headExact⟩, tailCertified)

/-- Concatenate the resources in exact execution order. -/
def resources
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run} :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
      CertifiedDemandHistory analyzer history → List Resource
  | _, _, _, .nil _, _ => []
  | _, _, _, .cons _ tail, certified =>
      certified.1.resources ++ resources (history := tail) certified.2

/-- Constructive inclusion in the left side of an append. -/
theorem mem_append_left
    {Resource : Type x} {resource : Resource} {left right : List Resource}
    (member : resource ∈ left) : resource ∈ left ++ right := by
  induction left with
  | nil => exact nomatch member
  | cons first rest inductionHypothesis =>
      cases member with
      | head => exact .head _
      | tail _ restMember => exact .tail _ (inductionHypothesis restMember)

/-- Constructive inclusion in the right side of an append. -/
theorem mem_append_right
    {Resource : Type x} {resource : Resource} (left : List Resource)
    {right : List Resource} (member : resource ∈ right) :
    resource ∈ left ++ right :=
  List.mem_append_right left member

/-- Forget the per-occurrence data only after constructing the aggregate
analysis equation. -/
def toAnalyzedRelationalHistory
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run}
    {source terminal : State} {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    (certified : CertifiedDemandHistory analyzer history) :
    AnalyzedRelationalHistory analyzer history :=
  match history with
  | .nil source =>
      AnalyzedRelationalHistory.nil analyzer source
  | .cons head tail =>
      AnalyzedRelationalHistory.cons head tail
        certified.1.resources certified.1.exact
        (toAnalyzedRelationalHistory certified.2)

end CertifiedDemandHistory

/-- The exact finite resource interface visible to one occurrence.  Both the
current level and its immediate formation successor are returned as data, with
their laws and relation.  No coordinate outside `indices` can be requested. -/
structure FiniteDemandAccess
    (Carrier : Type u)
    (Adjacent : Nat → Carrier → Carrier → Prop)
    (LevelLaw : Nat → Carrier → Prop)
    (indices : List Nat) where
  current : ∀ index, index ∈ indices → Carrier
  successor : ∀ index, index ∈ indices → Carrier
  currentLawful : ∀ index (member : index ∈ indices),
    LevelLaw index (current index member)
  successorLawful : ∀ index (member : index ∈ indices),
    LevelLaw (index + 1) (successor index member)
  adjacent : ∀ index (member : index ∈ indices),
    Adjacent index (current index member) (successor index member)

namespace FiniteDemandAccess

/-- Restrict one history-wide finite tower to a local list of demanded
indices.  `included` is the explicit proof that every local demand came from
the certified history. -/
def ofTower
    {Carrier : Type u}
    {Adjacent : Nat → Carrier → Carrier → Prop}
    {LevelLaw : Nat → Carrier → Prop}
    {allIndices localIndices : List Nat}
    (tower : FiniteRelationalTower Carrier Adjacent LevelLaw
      (FiniteRelationalTower.requiredHeight
        (FiniteRelationalTower.adjacentClosure allIndices)))
    (included : ∀ index, index ∈ localIndices → index ∈ allIndices) :
    FiniteDemandAccess Carrier Adjacent LevelLaw localIndices where
  current := fun index member =>
    tower.read index
      (Nat.lt_trans (Nat.lt_succ_self index)
        (FiniteRelationalTower.succ_lt_requiredHeight_adjacentClosure
          (included index member)))
  successor := fun index member =>
    tower.read (index + 1)
      (FiniteRelationalTower.succ_lt_requiredHeight_adjacentClosure
        (included index member))
  currentLawful := fun index member =>
    tower.read_lawful index
      (Nat.lt_trans (Nat.lt_succ_self index)
        (FiniteRelationalTower.succ_lt_requiredHeight_adjacentClosure
          (included index member)))
  successorLawful := fun index member =>
    tower.read_lawful (index + 1)
      (FiniteRelationalTower.succ_lt_requiredHeight_adjacentClosure
        (included index member))
  adjacent := fun index member =>
    tower.read_adjacent index
      (FiniteRelationalTower.succ_lt_requiredHeight_adjacentClosure
        (included index member))

end FiniteDemandAccess

/-- A semantic producer for one exact occurrence.

`produce` constructs the successor memory. `preserves` separately proves the
historical relation between that successor and the old memory.  Both consume
the same exact occurrence, the analyser's exact local output, and the local
finite access cut out for that occurrence. -/
structure DemandIndexedStepProducer
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    (analyzer : OccurrenceDemandAnalyzer (Resource := Nat) Run)
    (ResourceCarrier : Type x)
    (Adjacent : Nat → ResourceCarrier → ResourceCarrier → Prop)
    (LevelLaw : Nat → ResourceCarrier → Prop)
    (Memory : State → Type y) where
  Compatible : ∀ {source : State},
    (occurrence : ExecutedRelationalOccurrence Run source) →
    (localIndices : List Nat) →
    analyzer occurrence = some localIndices →
    Memory source →
    FiniteDemandAccess ResourceCarrier Adjacent LevelLaw localIndices →
    Memory occurrence.target → Prop
  produce : ∀ {source : State}
    (occurrence : ExecutedRelationalOccurrence Run source)
    (localIndices : List Nat),
    analyzer occurrence = some localIndices →
    Memory source →
    FiniteDemandAccess ResourceCarrier Adjacent LevelLaw localIndices →
    Memory occurrence.target
  preserves : ∀ {source : State}
    (occurrence : ExecutedRelationalOccurrence Run source)
    (localIndices : List Nat)
    (exact : analyzer occurrence = some localIndices)
    (old : Memory source)
    (access : FiniteDemandAccess ResourceCarrier Adjacent LevelLaw localIndices),
    Compatible occurrence localIndices exact old access
      (produce occurrence localIndices exact old access)

/-- The constituted semantic trace over an exact operational history.  Each
edge retains the analyser output, its exactness proof, and the finite access
actually consumed by the producer.  Its compatibility proof is therefore
about that precise constituted step, not merely about two memories with the
same endpoints. -/
inductive ProducedRelationalMemoryHistory
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Nat) Run}
    {ResourceCarrier : Type x}
    {Adjacent : Nat → ResourceCarrier → ResourceCarrier → Prop}
    {LevelLaw : Nat → ResourceCarrier → Prop}
    {Memory : State → Type y}
    (producer : DemandIndexedStepProducer analyzer ResourceCarrier Adjacent
      LevelLaw Memory) :
    {source terminal : State} → {requests : List Request} →
    (history : ExecutedRelationalHistory Run source requests terminal) →
      Memory source → Memory terminal → Type (max u v w x y) where
  | nil {source : State} (old : Memory source) :
      ProducedRelationalMemoryHistory producer (.nil source) old old
  | cons {source terminal : State} {requests : List Request}
      (head : ExecutedRelationalOccurrence Run source)
      (tail : ExecutedRelationalHistory Run head.target requests terminal)
      (localIndices : List Nat)
      (exact : analyzer head = some localIndices)
      (access : FiniteDemandAccess ResourceCarrier Adjacent LevelLaw localIndices)
      (old : Memory source) (next : Memory head.target) (last : Memory terminal)
      (compatible : producer.Compatible head localIndices exact old access next)
      (following : ProducedRelationalMemoryHistory producer tail next last) :
      ProducedRelationalMemoryHistory producer (.cons head tail) old last

/-- Result of folding one demand-indexed producer over a certified history. -/
structure DemandIndexedFoldResult
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Nat) Run}
    {ResourceCarrier : Type x}
    {Adjacent : Nat → ResourceCarrier → ResourceCarrier → Prop}
    {LevelLaw : Nat → ResourceCarrier → Prop}
    {Memory : State → Type y}
    (producer : DemandIndexedStepProducer analyzer ResourceCarrier Adjacent
      LevelLaw Memory)
    {source terminal : State} {requests : List Request}
    (history : ExecutedRelationalHistory Run source requests terminal)
    (initial : Memory source) where
  terminalMemory : Memory terminal
  trace : ProducedRelationalMemoryHistory producer history initial terminalMemory

namespace DemandIndexedStepProducer

/-- Structural worker for `fold`.  `allIndices` remains fixed while the exact
history and its aligned demand certificate are consumed together. -/
private def foldFrom
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Nat) Run}
    {ResourceCarrier : Type x}
    {Adjacent : Nat → ResourceCarrier → ResourceCarrier → Prop}
    {LevelLaw : Nat → ResourceCarrier → Prop}
    {Memory : State → Type y}
    (producer : DemandIndexedStepProducer analyzer ResourceCarrier Adjacent
      LevelLaw Memory)
    {allIndices : List Nat}
    (tower : FiniteRelationalTower ResourceCarrier Adjacent LevelLaw
      (FiniteRelationalTower.requiredHeight
        (FiniteRelationalTower.adjacentClosure allIndices)))
    {source terminal : State} {requests : List Request}
    (history : ExecutedRelationalHistory Run source requests terminal)
    (certified : CertifiedDemandHistory analyzer history)
    (included : ∀ index, index ∈ certified.resources → index ∈ allIndices)
    (old : Memory source) :
    DemandIndexedFoldResult producer history old :=
  match history with
  | .nil _ =>
      ⟨old, .nil old⟩
  | .cons head tail =>
      let headCertified := certified.1
      let tailCertified := certified.2
      let headIndices := headCertified.resources
      let access : FiniteDemandAccess ResourceCarrier Adjacent LevelLaw
          headIndices :=
        FiniteDemandAccess.ofTower tower (fun index member =>
          included index (CertifiedDemandHistory.mem_append_left member))
      let next :=
        producer.produce head headIndices headCertified.exact old access
      let compatible :
          producer.Compatible head headIndices headCertified.exact old access next :=
        producer.preserves head headIndices headCertified.exact old access
      let tailIncluded : ∀ index,
          index ∈ tailCertified.resources → index ∈ allIndices :=
        fun index member => included index
          (CertifiedDemandHistory.mem_append_right headIndices member)
      let following :=
        foldFrom producer tower tail tailCertified tailIncluded next
      ⟨following.terminalMemory,
        .cons head tail headIndices headCertified.exact access old next
          following.terminalMemory compatible following.trace⟩

/-- Fold a semantic producer over the exact history, using one tower whose
height is computed from that history's positively certified demands. -/
def fold
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Nat) Run}
    {ResourceCarrier : Type x}
    {Adjacent : Nat → ResourceCarrier → ResourceCarrier → Prop}
    {LevelLaw : Nat → ResourceCarrier → Prop}
    {Memory : State → Type y}
    (producer : DemandIndexedStepProducer analyzer ResourceCarrier Adjacent
      LevelLaw Memory)
    {source terminal : State} {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    (certified : CertifiedDemandHistory analyzer history)
    (tower : FiniteRelationalTower ResourceCarrier Adjacent LevelLaw
      (FiniteRelationalTower.requiredHeight
        (FiniteRelationalTower.adjacentClosure certified.resources)))
    (initial : Memory source) :
    DemandIndexedFoldResult producer history initial :=
  foldFrom producer tower history certified (fun _ member => member) initial

end DemandIndexedStepProducer

end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.CertifiedOccurrenceDemand
#print axioms ConstitutiveSearch.CertifiedDemandHistory
#print axioms ConstitutiveSearch.CertifiedDemandHistory.nil
#print axioms ConstitutiveSearch.CertifiedDemandHistory.cons
#print axioms ConstitutiveSearch.CertifiedDemandHistory.resources
#print axioms ConstitutiveSearch.CertifiedDemandHistory.mem_append_left
#print axioms ConstitutiveSearch.CertifiedDemandHistory.mem_append_right
#print axioms ConstitutiveSearch.CertifiedDemandHistory.toAnalyzedRelationalHistory
#print axioms ConstitutiveSearch.FiniteDemandAccess
#print axioms ConstitutiveSearch.FiniteDemandAccess.ofTower
#print axioms ConstitutiveSearch.DemandIndexedStepProducer
#print axioms ConstitutiveSearch.ProducedRelationalMemoryHistory
#print axioms ConstitutiveSearch.DemandIndexedFoldResult
#print axioms ConstitutiveSearch.DemandIndexedStepProducer.fold
/- AXIOM_AUDIT_END -/
