import ConstitutiveCircularity.Continuation.ContinuationComparison
import ConstitutiveCircularity.Continuation.ProducedFiniteFutureSeparation

/-!
# Produced separation of compared continuations

The receipt is indexed by the exact terminals retained by the compared runs.
All eliminations delegate to the existing finite-separation and representation-
necessity authorities.
-/

set_option genInjectivity false
namespace ConstitutiveSearch.ContinuationSignatures
universe u v
variable {S I : Type u} {E O : Type v}
  {contract : FutureContract S I E O}
  {leftSource rightSource : S}

structure ProducedContinuationSeparation
    (pair : ProducedContinuationPair contract leftSource rightSource) where
  receipt : ProducedFutureSeparationReceipt contract
    pair.leftTerminal pair.rightTerminal

namespace ProducedContinuationSeparation
variable {pair : ProducedContinuationPair contract leftSource rightSource}

def futureSeparator (separation : ProducedContinuationSeparation pair) :
    FutureSeparator contract pair.leftTerminal pair.rightTerminal :=
  separation.receipt.futureSeparator

theorem exactRepresentationNecessity
    (separation : ProducedContinuationSeparation pair) :
    ExactRepresentationNecessity contract pair.leftTerminal pair.rightTerminal :=
  separation.receipt.exactRepresentationNecessity

end ProducedContinuationSeparation

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationSeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationSeparation.futureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationSeparation.exactRepresentationNecessity
/- AXIOM_AUDIT_END -/
