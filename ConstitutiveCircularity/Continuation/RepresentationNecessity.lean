import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Continuation.ExactSeparation

/-!
# Exact representation necessity

This module names the universal obligation already forced by one fixed future
contract.  A behavioral separator and an incompatibility between dependent
authorization witnesses provide two distinct constructive routes to the same
representation-level conclusion.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures

universe u v

variable {Source Input Memory : Type u}
  {Event Observation : Type v}
  {contract : FutureContract Source Input Event Observation}

/-- Universal distinction imposed on every exact realization of one fixed
contract.  Constructors below consume the certificate that establishes it. -/
def ExactRepresentationNecessity
    (contract : FutureContract Source Input Event Observation)
    (left right : Source) : Prop :=
  ∀ (Memory : Type u),
    ∀ realization : ExactRealization contract Memory,
      realization.project left ≠ realization.project right

namespace ExactRepresentationNecessity

theorem ofNotFutureEquivalent
    {left right : Source}
    (different : ¬ FutureEquivalent contract left right) :
    ExactRepresentationNecessity contract left right := by
  intro Memory realization
  exact realization.distinct_memory_of_not_future_equivalent different

theorem ofFutureSeparator
    {left right : Source}
    (separator : FutureSeparator contract left right) :
    ExactRepresentationNecessity contract left right :=
  ofNotFutureEquivalent separator.not_equivalent

end ExactRepresentationNecessity

/-- A request whose dependent admission types have no exact transport. -/
structure AdmissionWitnessSeparator
    (contract : FutureContract Source Input Event Observation)
    (left right : Source) : Type u where
  input : Input
  incompatible :
    ExactTypeTransport (contract.Allow left input)
      (contract.Allow right input) → False

namespace AdmissionWitnessSeparator

theorem exactRepresentationNecessity
    {left right : Source}
    (separator : AdmissionWitnessSeparator contract left right) :
    ExactRepresentationNecessity contract left right := by
  intro Memory realization sameMemory
  exact separator.incompatible
    (realization.allowTransportOfEqualMemory sameMemory separator.input)

end AdmissionWitnessSeparator

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ExactRepresentationNecessity
#print axioms ConstitutiveSearch.ContinuationSignatures.ExactRepresentationNecessity.ofNotFutureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.ExactRepresentationNecessity.ofFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.AdmissionWitnessSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.AdmissionWitnessSeparator.input
#print axioms ConstitutiveSearch.ContinuationSignatures.AdmissionWitnessSeparator.incompatible
#print axioms ConstitutiveSearch.ContinuationSignatures.AdmissionWitnessSeparator.exactRepresentationNecessity
/- AXIOM_AUDIT_END -/
