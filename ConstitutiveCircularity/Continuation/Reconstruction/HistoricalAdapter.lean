import ConstitutiveCircularity.Continuation.Reconstruction.GeneralContract
import ConstitutiveCircularity.Continuation.CountableFutureSeparation

/-!
# Exact adapter from the historical continuation authority

The reconstructive branch keeps its universe-separated contract in a distinct
namespace.  This module copies every field of a historical contract and
transports its produced outcomes and separators without modifying the
historical continuation sources.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Reconstruction

universe u v

variable {Source Input : Type u} {Event Observation : Type v}

abbrev contractOfHistorical
    (historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation) :
    FutureContract.{u, u, v, v, u} Source Input Event Observation where
  next := historical.next
  event := historical.event
  read := historical.read
  Allow := historical.Allow
  decision := historical.decision

def outcomeOfHistorical :
    _root_.ConstitutiveSearch.ContinuationSignatures.Outcome
      Event Observation → Outcome Event Observation
  | .stop read => .stop read
  | .step read allowed event tail =>
      .step read allowed event (outcomeOfHistorical tail)

def outcomeToHistorical :
    Outcome Event Observation →
      _root_.ConstitutiveSearch.ContinuationSignatures.Outcome
        Event Observation
  | .stop read => .stop read
  | .step read allowed event tail =>
      .step read allowed event (outcomeToHistorical tail)

theorem outcomeToHistorical_ofHistorical
    (outcome :
      _root_.ConstitutiveSearch.ContinuationSignatures.Outcome
        Event Observation) :
    outcomeToHistorical (outcomeOfHistorical outcome) = outcome := by
  induction outcome with
  | stop read => rfl
  | step read allowed event tail inductionHypothesis =>
      exact congrArg
        (fun next =>
          _root_.ConstitutiveSearch.ContinuationSignatures.Outcome.step
            read allowed event next)
        inductionHypothesis

theorem outcomeOfHistorical_injective :
    Function.Injective
      (outcomeOfHistorical :
        _root_.ConstitutiveSearch.ContinuationSignatures.Outcome
          Event Observation → Outcome Event Observation) := by
  intro left right same
  have transported := congrArg outcomeToHistorical same
  exact (outcomeToHistorical_ofHistorical left).symm.trans
    (transported.trans (outcomeToHistorical_ofHistorical right))

theorem contractOfHistorical_decision
    (historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation)
    (source : Source) (input : Input) :
    (contractOfHistorical historical).decision source input =
      historical.decision source input := rfl

theorem contractOfHistorical_enabled
    (historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation)
    (source : Source) (input : Input) :
    FutureContract.enabled (contractOfHistorical historical) source input =
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract.enabled
        historical source input := by
  cases chosen : historical.decision source input with
  | inl witness =>
      unfold FutureContract.enabled
      unfold _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract.enabled
      rw [contractOfHistorical_decision, chosen]
  | inr rejection =>
      unfold FutureContract.enabled
      unfold _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract.enabled
      rw [contractOfHistorical_decision, chosen]

theorem contractOfHistorical_outcome
    (historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation)
    (source : Source) (requests : List Input) :
    FutureContract.outcome (contractOfHistorical historical) source requests =
      outcomeOfHistorical
        (_root_.ConstitutiveSearch.ContinuationSignatures.FutureContract.outcome
          historical source requests) := by
  induction requests generalizing source with
  | nil => rfl
  | cons input rest inductionHypothesis =>
      change
        Outcome.step (historical.read source)
            ((contractOfHistorical historical).enabled source input)
            (historical.event source input)
            ((contractOfHistorical historical).outcome
              (historical.next source input) rest) =
          Outcome.step (historical.read source)
            (historical.enabled source input)
            (historical.event source input)
            (outcomeOfHistorical
              (historical.outcome (historical.next source input) rest))
      rw [contractOfHistorical_enabled]
      exact congrArg
        (fun tail =>
          Outcome.step (historical.read source)
            (historical.enabled source input)
            (historical.event source input) tail)
        (inductionHypothesis (historical.next source input))

def futureSeparatorOfHistorical
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    {left right : Source}
    (separator :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureSeparator
        historical left right) :
    FutureSeparator (contractOfHistorical historical) left right where
  requests := separator.requests
  different := by
    intro same
    apply separator.different
    apply outcomeOfHistorical_injective
    exact (contractOfHistorical_outcome historical left separator.requests).symm.trans
      (same.trans
        (contractOfHistorical_outcome historical right separator.requests))

def countableFutureSeparationOfHistorical
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    (separation :
      _root_.ConstitutiveSearch.ContinuationSignatures.CountableFutureSeparation
        historical) :
    CountableFutureSeparation (contractOfHistorical historical) where
  source := separation.source
  separator different :=
    futureSeparatorOfHistorical (separation.separator different)

end Reconstruction
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.contractOfHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.outcomeOfHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.outcomeToHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.outcomeToHistorical_ofHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.outcomeOfHistorical_injective
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.contractOfHistorical_decision
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.contractOfHistorical_enabled
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.contractOfHistorical_outcome
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.futureSeparatorOfHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.countableFutureSeparationOfHistorical
/- AXIOM_AUDIT_END -/
