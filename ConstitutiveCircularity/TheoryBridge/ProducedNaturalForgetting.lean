import ConstitutiveCircularity.TheoryBridge.ProducedNaturalAuthority

/-!
# Contract-relative limit of decoration forgetting

The provenance contract is carried by exactly the same decorated productions
and uses the same admitted/refused requests.  Its readout consumes the latest
stored formation label.  Two one-step productions therefore collide under
quantity while a finite future separator rejects that collision for the
provenance contract.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open ContinuationSignatures.Reconstruction

universe uLabel

namespace DecoratedProducedNatural

variable {Label : Type uLabel}

/-- A contract on the same histories whose admitted positive request consumes
the latest produced provenance as its event.  The current readout itself is
constant. -/
def provenanceContract (canonical : CanonicalProvenance Label) :
    FutureContract (DecoratedProducedNatural Label) Bool (Option Label) Unit where
  next source request :=
    match request with
    | true => source.extendWith canonical.value
    | false => source
  event source request :=
    match request with
    | true => source.latestLabel
    | false => none
  read _ := ()
  Allow _ request := UnaryRequestAdmission request
  decision _ request := unaryRequestDecision request

def separatedLeft (pair : SeparatedProvenancePair Label) :
    DecoratedProducedNatural Label :=
  zeroD.extendWith pair.left

def separatedRight (pair : SeparatedProvenancePair Label) :
    DecoratedProducedNatural Label :=
  zeroD.extendWith pair.right

/-- The two positively produced one-step histories are distinct because their
stored formation receipts carry the separated labels. -/
theorem separated_histories_distinct
    (pair : SeparatedProvenancePair Label) :
    separatedLeft pair ≠ separatedRight pair := by
  intro sameHistory
  have sameLabel := congrArg latestLabel sameHistory
  change some pair.left = some pair.right at sameLabel
  exact pair.distinct (Option.some.inj sameLabel)

/-- The two produced histories have exactly the same quantitative
projection. -/
theorem separated_forget_collision
    (pair : SeparatedProvenancePair Label) :
    (separatedLeft pair).forgetDecoration =
      (separatedRight pair).forgetDecoration :=
  rfl

/-- The current unit readout identifies the two histories, while one admitted
request consumes their distinct latest formation labels as events. -/
def provenanceSeparator
    (canonical : CanonicalProvenance Label)
    (pair : SeparatedProvenancePair Label) :
    FutureSeparator (provenanceContract canonical)
      (separatedLeft pair) (separatedRight pair) where
  requests := [true]
  different := by
    intro sameOutcome
    have sameEvent := congrArg
      (fun outcome =>
        match outcome with
        | Outcome.stop _ => none
        | Outcome.step _ _ event _ => event)
      sameOutcome
    change some pair.left = some pair.right at sameEvent
    exact pair.distinct (Option.some.inj sameEvent)

/-- Quantity forgetting has no representation authority for the provenance
contract on the same produced histories. -/
theorem provenanceRepresentationImpossible
    (canonical : CanonicalProvenance Label)
    (pair : SeparatedProvenancePair Label) :
    RepresentationSufficient (provenanceContract canonical)
      (forgetDecoration : DecoratedProducedNatural Label → ProducedNatural) →
      False :=
  RepresentationSufficient.impossibleOfSeparator
    (separated_forget_collision pair)
    (provenanceSeparator canonical pair)

theorem provenance_next_true
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (provenanceContract canonical).next source true =
      source.extendWith canonical.value := rfl

theorem provenance_event_false
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (provenanceContract canonical).event source false = none := rfl

theorem provenance_event_true
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (provenanceContract canonical).event source true =
      source.latestLabel := rfl

def provenance_admits_true
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (provenanceContract canonical).Allow source true :=
  .accepted

theorem provenance_rejects_false
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (provenanceContract canonical).Allow source false → False :=
  fun impossible => nomatch impossible

end DecoratedProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.provenanceContract
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.separatedLeft
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.separatedRight
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.separated_histories_distinct
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.separated_forget_collision
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.provenanceSeparator
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.provenanceRepresentationImpossible
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.provenance_next_true
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.provenance_event_false
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.provenance_event_true
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.provenance_admits_true
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.provenance_rejects_false
/- AXIOM_AUDIT_END -/
