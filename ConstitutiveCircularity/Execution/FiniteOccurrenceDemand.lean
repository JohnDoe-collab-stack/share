import ConstitutiveCircularity.Execution.ExecutedRelationalOccurrence
import ConstitutiveCircularity.Execution.FiniteRelationalTower

/-!
# Finite demands of an executed history

An analyser may decline an occurrence.  Consequently, an unknown occurrence
cannot silently contribute an empty demand: a finite demand for a complete
history is itself a positive dependent witness that every exact occurrence was
analysed.

The resulting list remains a readout of the history.  It does not replace the
occurrences, their dependent endpoints, or the semantic proof that the listed
resources suffice for a particular consumer.
-/

namespace ConstitutiveSearch

universe u v w x

/-- A partial, executable readout of finite resources from one constituted
occurrence.  `none` means "not analysed", not "requires no resources". -/
abbrev OccurrenceDemandAnalyzer
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    (Run : State → Request → State → Sort w) :=
  ∀ {source : State},
    ExecutedRelationalOccurrence Run source → Option (List Resource)

/-- Combine two successful finite readouts.  Failure on either side remains
failure; in particular it is never replaced by an empty list. -/
def appendAnalyzedResources {Resource : Type x} :
    Option (List Resource) → Option (List Resource) → Option (List Resource) :=
  fun head tail =>
    match head with
    | none => none
    | some headResources =>
        match tail with
        | none => none
        | some tailResources => some (headResources ++ tailResources)

/-- Run a partial occurrence analyser over an exact dependent history.  The
whole result is `none` as soon as one constituted occurrence is not analysed.
-/
def analyzeRelationalHistory
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run) :
    ∀ {source terminal : State} {requests : List Request},
      ExecutedRelationalHistory Run source requests terminal →
        Option (List Resource)
  | _, _, _, .nil _ => some []
  | _, _, _, .cons head tail =>
      appendAnalyzedResources
        (analyzer head)
        (analyzeRelationalHistory analyzer tail)

/-- Positive evidence that the partial analyser succeeded on every occurrence
of one exact dependent history. -/
structure AnalyzedRelationalHistory
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run)
    {source terminal : State}
    {requests : List Request}
    (history : ExecutedRelationalHistory Run source requests terminal) :
    Type (max u v w x) where
  resources : List Resource
  exact : analyzeRelationalHistory analyzer history = some resources

namespace AnalyzedRelationalHistory

/-- The empty exact history is positively analysed with no resources. -/
def nil
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run)
    (source : State) :
    AnalyzedRelationalHistory analyzer (.nil source) :=
  ⟨[], rfl⟩

/-- Extend a positive history analysis by one occurrence whose partial
analyser result is explicitly known. -/
def cons
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Resource) Run}
    {source terminal : State}
    {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal)
    (headResources : List Resource)
    (headExact : analyzer head = some headResources)
    (tailAnalyzed : AnalyzedRelationalHistory analyzer tail) :
    AnalyzedRelationalHistory analyzer (.cons head tail) := by
  refine ⟨headResources ++ tailAnalyzed.resources, ?_⟩
  unfold analyzeRelationalHistory
  rw [headExact, tailAnalyzed.exact]
  rfl

/-- The strict natural height computed from all positively analysed natural
resource requests. -/
def requiredHeight
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Nat) Run}
    {source terminal : State}
    {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    (analyzed : AnalyzedRelationalHistory analyzer history) : Nat :=
  FiniteRelationalTower.requiredHeight analyzed.resources

/-- Every natural resource retained by a successful whole-history analysis is
strictly covered by its computed height. -/
theorem member_lt_requiredHeight
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Nat) Run}
    {source terminal : State}
    {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    (analyzed : AnalyzedRelationalHistory analyzer history)
    {resource : Nat}
    (member : resource ∈ analyzed.resources) :
    resource < requiredHeight analyzed :=
  FiniteRelationalTower.mem_lt_requiredHeight member

end AnalyzedRelationalHistory

end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.OccurrenceDemandAnalyzer
#print axioms ConstitutiveSearch.appendAnalyzedResources
#print axioms ConstitutiveSearch.analyzeRelationalHistory
#print axioms ConstitutiveSearch.AnalyzedRelationalHistory
#print axioms ConstitutiveSearch.AnalyzedRelationalHistory.nil
#print axioms ConstitutiveSearch.AnalyzedRelationalHistory.cons
#print axioms ConstitutiveSearch.AnalyzedRelationalHistory.requiredHeight
#print axioms ConstitutiveSearch.AnalyzedRelationalHistory.member_lt_requiredHeight
/- AXIOM_AUDIT_END -/
