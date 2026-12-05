import ConstitutiveCircularity.Relation.Projection.NonFactorization
import ConstitutiveCircularity.Continuation.ProducedGroupingSeparation

/-!
# Non-factorization forced by a produced grouping disagreement

The operational target and the exact contractual memory are two readings of
the same retained occurrence.  One executed grouping supplies equal targets;
one finite future disagreement supplies distinct exact memories.  Their
combination constructively refutes factorization of exact memory through the
operational target on the complete occurrence type.
-/

namespace ConstitutiveSearch.ContinuationSignatures

open ConstitutiveGrouping
open ConstitutiveRuntimeAuthority

universe uS uE

variable {Source Input Memory : Type uS}
  {Event Observation : Type uE}
  {authority : Authority}
  {runtime : RuntimeState authority}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}
  {contract : FutureContract Source Input Event Observation}
  {semantics : ProducedContractSemantics image contract}
  {grouping : ExecutedOperationalGrouping image}

namespace ProducedGroupingOutcomeDisagreement

/-- Exact contractual memory cannot be recovered from the operational target
alone once one produced grouping is separated by a finite future. -/
theorem exactMemory_not_factors_through_target
    (disagreement : ProducedGroupingOutcomeDisagreement semantics grouping)
    (realization : ExactRealization contract Memory) :
    ¬ ValueFactorsThrough
      (fun occurrence : ProducedTargetOccurrence image => occurrence.target)
      (fun occurrence =>
        realization.project (semantics.occurrenceTerminal occurrence)) :=
  value_not_factors_of_same_projection
    (fun occurrence : ProducedTargetOccurrence image => occurrence.target)
    (fun occurrence =>
      realization.project (semantics.occurrenceTerminal occurrence))
    grouping.left grouping.right grouping.targetsConverge
    (disagreement.exactRepresentationNecessity Memory realization)

end ProducedGroupingOutcomeDisagreement

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedGroupingOutcomeDisagreement.exactMemory_not_factors_through_target
/- AXIOM_AUDIT_END -/
