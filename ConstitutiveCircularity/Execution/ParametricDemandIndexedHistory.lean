import ConstitutiveCircularity.Execution.ParametricOccurrenceDemand
import ConstitutiveCircularity.Execution.DemandIndexedSemanticHistory

/-!
# Pointwise certification of parametric demand histories

This module connects finite symbolic demand analysis to the existing
demand-indexed semantic fold.  A symbolic analyser is evaluated only after one
valuation is supplied.  Its positive per-occurrence certificates are mapped to
positive numerical certificates on the same exact operational history.

The construction does not select one valuation-independent numerical table and
does not alter any occurrence, endpoint, or request in the history.
-/

namespace ConstitutiveSearch

universe u v w x y

/-- Evaluate the successful output of a symbolic occurrence analyser at one
valuation.  An unsupported symbolic occurrence remains unsupported. -/
def evaluatedDemandAnalyzer
    {State : Type u}
    {Request : Type v}
    {Schema : Type x}
    {Run : State -> Request -> State -> Sort w}
    (analyzer : OccurrenceDemandAnalyzer (Resource := Schema) Run)
    {Valuation : Type y}
    (evaluate : Valuation -> Schema -> Nat)
    (valuation : Valuation) :
    OccurrenceDemandAnalyzer (Resource := Nat) Run :=
  fun occurrence =>
    (analyzer occurrence).map (evaluateResources evaluate valuation)

namespace CertifiedOccurrenceDemand

/-- Evaluate one positive symbolic occurrence certificate without changing
the occurrence it certifies. -/
def evaluateAt
    {State : Type u}
    {Request : Type v}
    {Schema : Type x}
    {Run : State -> Request -> State -> Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Schema) Run}
    {source : State}
    {occurrence : ExecutedRelationalOccurrence Run source}
    (certified : CertifiedOccurrenceDemand analyzer occurrence)
    {Valuation : Type y}
    (evaluate : Valuation -> Schema -> Nat)
    (valuation : Valuation) :
    CertifiedOccurrenceDemand
      (evaluatedDemandAnalyzer analyzer evaluate valuation) occurrence := by
  refine
    { resources := evaluateResources evaluate valuation certified.resources
      exact := ?_ }
  unfold evaluatedDemandAnalyzer
  exact congrArg
    (Option.map (evaluateResources evaluate valuation)) certified.exact

end CertifiedOccurrenceDemand

namespace CertifiedDemandHistory

/-- Evaluate every positive symbolic certificate along the same exact
dependent history. -/
def evaluateAt
    {State : Type u}
    {Request : Type v}
    {Schema : Type x}
    {Run : State -> Request -> State -> Sort w}
    {analyzer : OccurrenceDemandAnalyzer (Resource := Schema) Run}
    {Valuation : Type y}
    (evaluate : Valuation -> Schema -> Nat)
    (valuation : Valuation) :
    {source terminal : State} -> {requests : List Request} ->
    {history : ExecutedRelationalHistory Run source requests terminal} ->
    CertifiedDemandHistory analyzer history ->
    CertifiedDemandHistory
      (evaluatedDemandAnalyzer analyzer evaluate valuation) history
  | _, _, _, .nil source, _ =>
      .nil (evaluatedDemandAnalyzer analyzer evaluate valuation) source
  | _, _, _, .cons head tail, certified =>
      .cons head tail
        (evaluateResources evaluate valuation certified.1.resources)
        (certified.1.evaluateAt evaluate valuation).exact
        (evaluateAt evaluate valuation certified.2)

end CertifiedDemandHistory

end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.evaluatedDemandAnalyzer
#print axioms ConstitutiveSearch.CertifiedOccurrenceDemand.evaluateAt
#print axioms ConstitutiveSearch.CertifiedDemandHistory.evaluateAt
/- AXIOM_AUDIT_END -/
