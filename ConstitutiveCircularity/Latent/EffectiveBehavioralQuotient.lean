import ConstitutiveCircularity.Latent.EffectiveRealizationQuotient
import ConstitutiveCircularity.Latent.BehavioralMinimality
import ConstitutiveCircularity.Latent.CoveredContractMemory

/-!
# Effective behavioral quotient

The behavioral relation is exactly the fiber relation of the already produced
minimal-memory projection.  Its positive witnesses and the historical future
equivalence determine one another, while the effective presentation reuses the
single split projection constructed from global coverage.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Latent

universe u v

variable {Source Input Memory : Type u}
  {Event Observation : Type v}
  {contract : FutureContract Source Input Event Observation}
  {coverage : Coverage contract}

/-- Behavioral equality retained positively as equality in minimal memory. -/
abbrev BehavioralFiberRelation
    (minimality : BehavioralMinimality contract Memory)
    (left right : Source) : Type :=
  ProjectionFiberRelation minimality.realization.project left right

namespace BehavioralFiberRelation

/-- A positive fiber witness implies equality of every historical future. -/
theorem futureEquivalent
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (related : BehavioralFiberRelation minimality left right) :
    FutureEquivalent contract left right :=
  (minimality.fibers_exact left right).1 related.sameMemory

/-- Historical future equality constructs the corresponding positive fiber
witness without selecting a representative. -/
def ofFutureEquivalent
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (same : FutureEquivalent contract left right) :
    BehavioralFiberRelation minimality left right :=
  ⟨(minimality.fibers_exact left right).2 same⟩

/-- Returning through future equality preserves the positive fiber witness. -/
theorem ofFutureEquivalent_futureEquivalent
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (related : BehavioralFiberRelation minimality left right) :
    ofFutureEquivalent minimality (futureEquivalent minimality related) =
      related :=
  ProjectionFiberRelation.proof_irrelevant _ _

/-- Returning through the positive fiber witness preserves the proposition. -/
theorem futureEquivalent_ofFutureEquivalent
    (minimality : BehavioralMinimality contract Memory)
    {left right : Source}
    (same : FutureEquivalent contract left right) :
    futureEquivalent minimality (ofFutureEquivalent minimality same) = same :=
  Subsingleton.elim _ _

end BehavioralFiberRelation

/-- The effective presentation of a covered minimal memory, definitionally
specialized from the globally covered exact realization. -/
def CoveredContractMemory.effectiveBehavioralQuotient
    (memory : CoveredContractMemory coverage Memory) :
    ConstitutiveReconstruction.EffectiveQuotientPresentation
      Source (BehavioralFiberRelation memory.minimality) Memory :=
  memory.covered.effectiveProjectionQuotient

end Latent
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralFiberRelation
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralFiberRelation.futureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralFiberRelation.ofFutureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralFiberRelation.ofFutureEquivalent_futureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralFiberRelation.futureEquivalent_ofFutureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredContractMemory.effectiveBehavioralQuotient
/- AXIOM_AUDIT_END -/
