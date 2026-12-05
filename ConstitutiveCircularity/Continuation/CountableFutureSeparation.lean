import ConstitutiveCircularity.Continuation.RepresentationNecessity
import ConstitutiveCircularity.Continuation.FiniteMemoryPresentation

/-!
# Countable separation by finite futures

This interface names a countable family of contract sources and constructs a
finite future separator for every pair of distinct indices.  It does not
require the family to be an orbit of `next`, and it does not prescribe how a
concrete instance produces its separators.

Exactness sends that family injectively into every realization memory.
Consequently no positively finite memory can realize the contract exactly.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures

universe u v

variable {Source Input Memory : Type u}
  {Event Observation : Type v}
  {contract : FutureContract Source Input Event Observation}

structure CountableFutureSeparation
    (contract : FutureContract Source Input Event Observation) where
  source : Nat → Source
  separator : ∀ {left right : Nat}, left ≠ right →
    FutureSeparator contract (source left) (source right)

namespace CountableFutureSeparation

def exactMemoryEmbedding
    (separation : CountableFutureSeparation contract)
    (realization : ExactRealization contract Memory) : Nat → Memory :=
  fun index => realization.project (separation.source index)

theorem exactMemoryEmbedding_injective
    (separation : CountableFutureSeparation contract)
    (realization : ExactRealization contract Memory) :
    Function.Injective (separation.exactMemoryEmbedding realization) := by
  intro left right sameMemory
  by_cases sameIndex : left = right
  · exact sameIndex
  · have separated := separation.separator sameIndex
    have memoryDifferent :=
      ExactRepresentationNecessity.ofFutureSeparator separated Memory realization
    exact False.elim (memoryDifferent (by
      change realization.project (separation.source left) =
        realization.project (separation.source right)
      exact sameMemory))

theorem noFiniteExactMemory
    (separation : CountableFutureSeparation contract)
    (finite : FiniteMemoryPresentation Memory) :
    ExactRealization contract Memory → False := by
  intro realization
  exact finite.no_nat_injection
    (separation.exactMemoryEmbedding realization)
    (separation.exactMemoryEmbedding_injective realization)

end CountableFutureSeparation

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.CountableFutureSeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.CountableFutureSeparation.exactMemoryEmbedding
#print axioms ConstitutiveSearch.ContinuationSignatures.CountableFutureSeparation.exactMemoryEmbedding_injective
#print axioms ConstitutiveSearch.ContinuationSignatures.CountableFutureSeparation.noFiniteExactMemory
/- AXIOM_AUDIT_END -/
