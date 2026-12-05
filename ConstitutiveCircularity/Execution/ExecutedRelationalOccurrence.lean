/-!
# Executed relational occurrences

The primitive object is a positive execution witness indexed by its source,
request, and exact produced target.  The request and target are retained as
data of the occurrence; they are not reconstructed later from an endpoint-only
readout.

This layer deliberately states no terminal property and no global invariant.
It records only the constituted occurrence that later dependent histories may
consume.
-/

namespace ConstitutiveSearch

universe u v w x

/-- One executed occurrence of a relational producer.  Its `target` is the
actual target carried by the same witness that certifies the execution from
`source`; an unrelated state at an equal-looking index cannot be substituted
without an explicit transport. -/
structure ExecutedRelationalOccurrence
    {State : Type u}
    {Request : Type v}
    (Run : State → Request → State → Sort w)
    (source : State) : Type (max u v w) where
  request : Request
  target : State
  execution : Run source request target

namespace ExecutedRelationalOccurrence

/-- Package a concrete run without changing any of its three indices. -/
def ofExecution
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {source target : State}
    {request : Request}
    (execution : Run source request target) :
    ExecutedRelationalOccurrence Run source :=
  { request := request
    target := target
    execution := execution }

/-- Eliminate an occurrence through the request, target, and execution witness
that it actually carries. -/
def consume
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {source : State}
    {Motive : (request : Request) → (target : State) →
      Run source request target → Sort x}
    (occurrence : ExecutedRelationalOccurrence Run source)
    (consumer : (request : Request) → (target : State) →
      (execution : Run source request target) →
      Motive request target execution) :
    Motive occurrence.request occurrence.target occurrence.execution :=
  consumer occurrence.request occurrence.target occurrence.execution

end ExecutedRelationalOccurrence

/-- A finite history indexed by the exact requests it executes.  Its tail must
start at the endpoint actually produced by its head, so callers cannot provide
a second, independently reconstructed intermediate state. -/
inductive ExecutedRelationalHistory
    {State : Type u}
    {Request : Type v}
    (Run : State → Request → State → Sort w) :
    State → List Request → State → Type (max u v w) where
  | nil (source : State) : ExecutedRelationalHistory Run source [] source
  | cons {source terminal : State} {requests : List Request}
      (head : ExecutedRelationalOccurrence Run source)
      (tail : ExecutedRelationalHistory Run head.target requests terminal) :
      ExecutedRelationalHistory Run source (head.request :: requests) terminal

namespace ExecutedRelationalHistory

/-- Reindex only the request-list index of an already executed history. -/
def reindexRequests
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w}
    {source terminal : State} {left right : List Request}
    (exact : left = right)
    (history : ExecutedRelationalHistory Run source left terminal) :
    ExecutedRelationalHistory Run source right terminal :=
  exact ▸ history

/-- Concatenate two exact relational histories at their shared constituted
endpoint. The resulting request list records the same execution order. -/
def append
    {State : Type u}
    {Request : Type v}
    {Run : State → Request → State → Sort w} :
    {source middle terminal : State} →
    {leftRequests rightRequests : List Request} →
    ExecutedRelationalHistory Run source leftRequests middle →
    ExecutedRelationalHistory Run middle rightRequests terminal →
    ExecutedRelationalHistory Run source
      (leftRequests ++ rightRequests) terminal
  | _, _, _, _, _, .nil _, right => right
  | _, _, _, _, _, .cons head tail, right =>
      .cons head (append tail right)

/-- Read finite resources from each exact occurrence, in execution order.

This list is an observation of the dependent history, not a replacement for
it: flattening retains resource order but forgets which dependent source and
target constituted each request.  Any later semantic producer that needs the
occurrence must consume the original history. -/
def collect
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (resourcesOf : ∀ {source : State},
      ExecutedRelationalOccurrence Run source → List Resource) :
    ∀ {source terminal : State} {requests : List Request},
      ExecutedRelationalHistory Run source requests terminal → List Resource
  | _, _, _, .nil _ => []
  | _, _, _, .cons head tail =>
      resourcesOf head ++ collect resourcesOf tail

@[simp] theorem collect_nil
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (resourcesOf : ∀ {source : State},
      ExecutedRelationalOccurrence Run source → List Resource)
    (source : State) :
    collect resourcesOf (.nil source) = [] :=
  rfl

@[simp] theorem collect_cons
    {State : Type u}
    {Request : Type v}
    {Resource : Type x}
    {Run : State → Request → State → Sort w}
    (resourcesOf : ∀ {source : State},
      ExecutedRelationalOccurrence Run source → List Resource)
    {source terminal : State}
    {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal) :
    collect resourcesOf (.cons head tail) =
      resourcesOf head ++ collect resourcesOf tail :=
  rfl

end ExecutedRelationalHistory

end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ExecutedRelationalOccurrence
#print axioms ConstitutiveSearch.ExecutedRelationalOccurrence.ofExecution
#print axioms ConstitutiveSearch.ExecutedRelationalOccurrence.consume
#print axioms ConstitutiveSearch.ExecutedRelationalHistory
#print axioms ConstitutiveSearch.ExecutedRelationalHistory.append
#print axioms ConstitutiveSearch.ExecutedRelationalHistory.reindexRequests
#print axioms ConstitutiveSearch.ExecutedRelationalHistory.collect
#print axioms ConstitutiveSearch.ExecutedRelationalHistory.collect_nil
#print axioms ConstitutiveSearch.ExecutedRelationalHistory.collect_cons
/- AXIOM_AUDIT_END -/
