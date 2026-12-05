import ConstitutiveCircularity.Execution.FiniteOccurrenceDemand

/-!
# Finite parametric demands of an executed history

A finite history may retain finitely many *schemas* even when evaluating one
schema under all valuations yields infinitely many concrete resources.  This
module keeps those two quantifier levels separate:

* `AnalyzedRelationalHistory` positively retains the finite schema list;
* `evaluateResources` instantiates that same list at one valuation;
* `requiredHeightAt` computes the finite bound only after the valuation has
  been fixed.

No uniform numerical bound is inferred from syntactic finiteness.  In
particular, this construction does not commute `forall valuation` with the
existence of a finite bound.
-/

namespace ConstitutiveSearch

universe u v w x y

/-- Evaluate a finite list of symbolic resource requests at one valuation. -/
def evaluateResources
    {Valuation : Type y}
    {Schema : Type x}
    (evaluate : Valuation -> Schema -> Nat)
    (valuation : Valuation)
    (schemas : List Schema) : List Nat :=
  schemas.map (evaluate valuation)

/-- A retained schema contributes its evaluated resource to the pointwise
finite demand list. -/
theorem evaluatedResource_mem
    {Valuation : Type y}
    {Schema : Type x}
    (evaluate : Valuation -> Schema -> Nat)
    (valuation : Valuation)
    {schemas : List Schema}
    {schema : Schema}
    (member : schema ∈ schemas) :
    evaluate valuation schema ∈
      evaluateResources evaluate valuation schemas := by
  induction schemas with
  | nil => exact nomatch member
  | cons first rest inductionHypothesis =>
      cases member with
      | head => exact .head _
      | tail _ restMember =>
          exact .tail _ (inductionHypothesis restMember)

namespace AnalyzedRelationalHistory

/-- The strict finite height required by one positively analysed symbolic
history after fixing a valuation. -/
def requiredHeightAt
    {State : Type u}
    {Request : Type v}
    {Schema : Type x}
    {Run : State -> Request -> State -> Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Schema) Run}
    {source terminal : State}
    {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    (analyzed : AnalyzedRelationalHistory analyzer history)
    {Valuation : Type y}
    (evaluate : Valuation -> Schema -> Nat)
    (valuation : Valuation) : Nat :=
  FiniteRelationalTower.requiredHeight
    (evaluateResources evaluate valuation analyzed.resources)

/-- Every retained symbolic request is covered by the finite height computed
after fixing the valuation. -/
theorem evaluatedResource_lt_requiredHeightAt
    {State : Type u}
    {Request : Type v}
    {Schema : Type x}
    {Run : State -> Request -> State -> Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Schema) Run}
    {source terminal : State}
    {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    (analyzed : AnalyzedRelationalHistory analyzer history)
    {Valuation : Type y}
    (evaluate : Valuation -> Schema -> Nat)
    (valuation : Valuation)
    {schema : Schema}
    (member : schema ∈ analyzed.resources) :
    evaluate valuation schema <
      analyzed.requiredHeightAt evaluate valuation := by
  apply FiniteRelationalTower.mem_lt_requiredHeight
  exact evaluatedResource_mem evaluate valuation member

end AnalyzedRelationalHistory

end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.evaluateResources
#print axioms ConstitutiveSearch.evaluatedResource_mem
#print axioms ConstitutiveSearch.AnalyzedRelationalHistory.requiredHeightAt
#print axioms ConstitutiveSearch.AnalyzedRelationalHistory.evaluatedResource_lt_requiredHeightAt
/- AXIOM_AUDIT_END -/
