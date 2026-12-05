import ConstitutiveCircularity.Continuation.ContinuationComparison
import ConstitutiveCircularity.Continuation.Minimality

/-!
# Exact preservation of produced continuations

An exact realization transports the authorization witnesses already contained
in an executed run.  The reduced run is built from that transported admitted
trace; its terminal and event equalities are supplied by the same continuation
bridge.  No contract decision is invoked again.
-/

set_option genInjectivity false
namespace ConstitutiveSearch.ContinuationSignatures
universe u v
variable {S M I : Type u} {E O : Type v}

namespace ExecutedRun

def ofAdmitted (contract : FutureContract S I E O) {source : S} {requests : List I} :
    Grouping.Continuation.Admitted contract.next contract.Allow source requests →
      ExecutedRun contract source requests
        (Grouping.Continuation.run contract.next source requests)
        (Grouping.Continuation.events contract.next contract.event source requests)
  | .nil source => .nil source
  | .cons witness tail =>
      .cons (perform contract _ _ witness) (ofAdmitted contract tail)

end ExecutedRun

variable {contract : FutureContract S I E O}

theorem FutureEquivalent.projected
    (realization : ExactRealization contract M) {left right : S}
    (same : FutureEquivalent contract left right) :
    FutureEquivalent realization.reduced
      (realization.project left) (realization.project right) :=
  fun requests =>
    (realization.outcome_exact left requests).symm.trans
      ((same requests).trans (realization.outcome_exact right requests))

structure ExactRunProjection
    (realization : ExactRealization contract M)
    {source terminal : S} {requests : List I} {events : List E}
    (execution : ExecutedRun contract source requests terminal events) where
  reducedRun : ExecutedRun realization.reduced (realization.project source) requests
    (Grouping.Continuation.run realization.reduced.next
      (realization.project source) requests)
    (Grouping.Continuation.events realization.reduced.next
      realization.reduced.event (realization.project source) requests)
  reducedRunExact : reducedRun =
    ExecutedRun.ofAdmitted realization.reduced
      (realization.continuationBridge.admitted execution.toAdmitted)
  terminalExact : realization.project terminal =
    Grouping.Continuation.run realization.reduced.next
      (realization.project source) requests
  eventsExact : events =
    Grouping.Continuation.events realization.reduced.next
      realization.reduced.event (realization.project source) requests

namespace ExactRealization

def mapExecutedRun (realization : ExactRealization contract M)
    {source terminal : S} {requests : List I} {events : List E}
    (execution : ExecutedRun contract source requests terminal events) :
    ExactRunProjection realization execution :=
  let bridge := realization.continuationBridge
  let reducedAdmission := bridge.admitted execution.toAdmitted
  { reducedRun := ExecutedRun.ofAdmitted realization.reduced reducedAdmission
    reducedRunExact := rfl
    terminalExact :=
      (congrArg realization.project execution.terminal_eq_run).trans
        (bridge.run_exact source requests)
    eventsExact :=
      execution.events_eq_events.trans (bridge.events_exact source requests) }

end ExactRealization

namespace ExactRunProjection
variable {realization : ExactRealization contract M}
  {source terminal : S} {requests : List I} {events : List E}
  {execution : ExecutedRun contract source requests terminal events}

/-- The admitted reduced run is derived from the exact continuation bridge
applied to the authorization witnesses stored by the received execution. -/
def reducedAdmission (_projection : ExactRunProjection realization execution) :
    Grouping.Continuation.Admitted realization.reduced.next
      realization.reduced.Allow (realization.project source) requests :=
  realization.continuationBridge.admitted execution.toAdmitted

theorem reducedRun_exact (projection : ExactRunProjection realization execution) :
    projection.reducedRun =
      ExecutedRun.ofAdmitted realization.reduced
        (realization.continuationBridge.admitted execution.toAdmitted) :=
  projection.reducedRunExact

def reducedPackage (projection : ExactRunProjection realization execution) :
    ExecutedRunPackage realization.reduced (realization.project source) :=
  { requests := requests
    terminal := Grouping.Continuation.run realization.reduced.next
      (realization.project source) requests
    events := Grouping.Continuation.events realization.reduced.next
      realization.reduced.event (realization.project source) requests
    execution := projection.reducedRun }

end ExactRunProjection

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedRun.ofAdmitted
#print axioms ConstitutiveSearch.ContinuationSignatures.FutureEquivalent.projected
#print axioms ConstitutiveSearch.ContinuationSignatures.ExactRunProjection
#print axioms ConstitutiveSearch.ContinuationSignatures.ExactRealization.mapExecutedRun
#print axioms ConstitutiveSearch.ContinuationSignatures.ExactRunProjection.reducedAdmission
#print axioms ConstitutiveSearch.ContinuationSignatures.ExactRunProjection.reducedRun_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.ExactRunProjection.reducedPackage
/- AXIOM_AUDIT_END -/
