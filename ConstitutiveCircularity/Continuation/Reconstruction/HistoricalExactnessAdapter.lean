import ConstitutiveCircularity.Continuation.Minimality
import ConstitutiveCircularity.Continuation.RepresentationNecessity
import ConstitutiveCircularity.Continuation.Reconstruction.HistoricalAdapter

/-!
# Exact historical-to-reconstructive continuation adapter

This module transports the historical exact realization and its produced
separators into the universe-separated reconstructive authority.  Every field
already supplied by the historical realization is reused directly.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Reconstruction

universe u v uTarget

variable {Source Input Memory : Type u}
  {Event Observation : Type v}

/-- Reuse every field of a historical exact realization in the reconstructive
contract obtained by `contractOfHistorical`. -/
def exactRealizationOfHistorical
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    (realization :
      _root_.ConstitutiveSearch.ContinuationSignatures.ExactRealization
        historical Memory) :
    ExactRealization (contractOfHistorical historical) Memory where
  reduced := contractOfHistorical realization.reduced
  project := realization.project
  forward := realization.forward
  backward := realization.backward
  backward_forward := realization.backward_forward
  forward_backward := realization.forward_backward
  next_exact := realization.next_exact
  event_exact := realization.event_exact
  read_exact := realization.read_exact

/-- Historical future equality implies reconstructive future equality. -/
theorem futureEquivalentOfHistorical
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    {left right : Source}
    (same :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureEquivalent
        historical left right) :
    FutureEquivalent (contractOfHistorical historical) left right := by
  intro requests
  calc
    (contractOfHistorical historical).outcome left requests =
        outcomeOfHistorical (historical.outcome left requests) :=
      contractOfHistorical_outcome historical left requests
    _ = outcomeOfHistorical (historical.outcome right requests) :=
      congrArg outcomeOfHistorical (same requests)
    _ = (contractOfHistorical historical).outcome right requests :=
      (contractOfHistorical_outcome historical right requests).symm

/-- Reconstructive future equality reflects to the historical contract. -/
theorem futureEquivalentToHistorical
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    {left right : Source}
    (same : FutureEquivalent (contractOfHistorical historical) left right) :
    _root_.ConstitutiveSearch.ContinuationSignatures.FutureEquivalent
      historical left right := by
  intro requests
  apply outcomeOfHistorical_injective
  calc
    outcomeOfHistorical (historical.outcome left requests) =
        (contractOfHistorical historical).outcome left requests :=
      (contractOfHistorical_outcome historical left requests).symm
    _ = (contractOfHistorical historical).outcome right requests :=
      same requests
    _ = outcomeOfHistorical (historical.outcome right requests) :=
      contractOfHistorical_outcome historical right requests

/-- The historical-to-reconstructive-to-historical passage changes no
propositional future-equivalence evidence. -/
theorem futureEquivalent_historical_roundtrip
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    {left right : Source}
    (same :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureEquivalent
        historical left right) :
    futureEquivalentToHistorical (futureEquivalentOfHistorical same) = same :=
  Subsingleton.elim _ _

/-- The reconstructive-to-historical-to-reconstructive passage changes no
propositional future-equivalence evidence. -/
theorem futureEquivalent_reconstructive_roundtrip
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    {left right : Source}
    (same : FutureEquivalent (contractOfHistorical historical) left right) :
    futureEquivalentOfHistorical (futureEquivalentToHistorical same) = same :=
  Subsingleton.elim _ _

/-- Preserve the request and its exact admission incompatibility. -/
def admissionWitnessSeparatorOfHistorical
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    {left right : Source}
    (separator :
      _root_.ConstitutiveSearch.ContinuationSignatures.AdmissionWitnessSeparator
        historical left right) :
    AdmissionWitnessSeparator (contractOfHistorical historical) left right where
  input := separator.input
  incompatible := separator.incompatible

/-- Reconstruct necessity at any target-memory universe from the converted
positive admission separator; no historical universe quantifier is widened. -/
theorem exactRepresentationNecessityAtOfHistoricalAdmissionSeparator
    {TargetMemory : Type uTarget}
    {historical :
      _root_.ConstitutiveSearch.ContinuationSignatures.FutureContract
        Source Input Event Observation}
    {left right : Source}
    (separator :
      _root_.ConstitutiveSearch.ContinuationSignatures.AdmissionWitnessSeparator
        historical left right) :
    ExactRepresentationNecessityAt
      (contractOfHistorical historical) TargetMemory left right :=
  (admissionWitnessSeparatorOfHistorical separator).exactRepresentationNecessityAt

end Reconstruction
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.exactRealizationOfHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.futureEquivalentOfHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.futureEquivalentToHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.futureEquivalent_historical_roundtrip
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.futureEquivalent_reconstructive_roundtrip
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.admissionWitnessSeparatorOfHistorical
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.exactRepresentationNecessityAtOfHistoricalAdmissionSeparator
/- AXIOM_AUDIT_END -/
