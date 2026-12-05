import ConstitutiveCircularity.Runtime.ProducedNaturalOccurrencePresentation
import ConstitutiveCircularity.Runtime.ProducedNaturalPositiveGrammar
import ConstitutiveCircularity.TheoryBridge.ProducedNaturalComparison
import ConstitutiveCircularity.TheoryBridge.ProducedNaturalForgetting

/-!
# Terminal coverage of the foundational reconstruction

This certificate stores laws of the canonical P1--P7 constructions.  It does
not reconstruct a second natural, occurrence presentation, grammar transport
or contract realization.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Integration
namespace Reconstruction

open ConstitutiveSearch
open ConstitutiveSearch.ConstitutiveReconstruction
open ConstitutiveSearch.ContinuationSignatures.Reconstruction

universe uLabel uMotive

set_option linter.checkUnivs false in
structure FoundationalReconstructionCoverage :
    Type (max uLabel uMotive + 1) where
  generationUnique :
    (source : ProducedNatural) →
    (candidate : CanonicalUnaryGeneration
      UnaryProductionRegime.canonical source.deployment) →
      candidate = source.generation
  zeroDistinct :
    (source : ProducedNatural) →
      ProducedNatural.zeroC ≠ source.succC
  successorInjective : Function.Injective ProducedNatural.succC
  recursionUnique :
    {Motive : Type uMotive} →
    (atZero : Motive) →
    (atSucc : Motive → Motive) →
    (candidate : ProducedNatural → Motive) →
    (candidateZero : candidate .zeroC = atZero) →
    (candidateSucc : (source : ProducedNatural) →
      candidate source.succC = atSucc (candidate source)) →
    (source : ProducedNatural) →
      candidate source = source.foldC atZero atSucc
  occurrenceSuccessorExact :
    (source : ProducedNatural) →
      source.succC.occurrencePresentation.values =
        source.generation.lastAdvance.freshOccurrence ::
          source.occurrencePresentation.values.map
            source.generation.lastAdvance.oldOccurrence
  occurrenceComplete :
    (source : ProducedNatural) →
    (occurrence : StrongPerimetralTurning.History.Occurrence
      source.reached.history) →
      occurrence ∈ source.occurrencePresentation.values
  naturalComparison : ExactTypeTransport ProducedNatural Nat
  positiveGrammarComparison :
    ExactTypeTransport ProducedNatural ProducedNaturalGrammar.Tree
  grammarRecursionExact :
    {Motive : Type uMotive} →
    (atZero : Motive) →
    (atSucc : Motive → Motive) →
    (source : ProducedNatural) →
      (ProducedNaturalGrammar.toFormationTree source).project
          (ProducedNaturalGrammar.foldAlgebra atZero atSucc) =
        source.foldC atZero atSucc
  grammarPredecessorReceipt :
    (prior : ProducedNaturalGrammar.Tree) →
      FormationHistory.PremiseReferenceReceipt
        (ProducedNaturalGrammar.successorHistory prior)
        PositiveArity.Position.head
  quantityAuthority :
    {Label : Type uLabel} →
    (canonical : CanonicalProvenance Label) →
      RepresentationSufficient
        (DecoratedProducedNatural.quantityContract canonical)
        (DecoratedProducedNatural.forgetDecoration :
          DecoratedProducedNatural Label → ProducedNatural)
  provenanceObstruction :
    {Label : Type uLabel} →
    (canonical : CanonicalProvenance Label) →
    (pair : SeparatedProvenancePair Label) →
      RepresentationSufficient
        (DecoratedProducedNatural.provenanceContract canonical)
        (DecoratedProducedNatural.forgetDecoration :
          DecoratedProducedNatural Label → ProducedNatural) → False

@[noinline] def foundationalReconstructionCoverage :
    FoundationalReconstructionCoverage.{uLabel, uMotive} where
  generationUnique := ProducedNatural.generation_unique
  zeroDistinct := ProducedNatural.zero_ne_succ
  successorInjective := ProducedNatural.succ_injective
  recursionUnique := ProducedNatural.foldC_unique
  occurrenceSuccessorExact := ProducedNatural.occurrence_values_succ
  occurrenceComplete := ProducedNatural.occurrence_complete
  naturalComparison := ProducedNatural.exactNatTransport
  positiveGrammarComparison := ProducedNaturalGrammar.exactTransport
  grammarRecursionExact := ProducedNaturalGrammar.project_to_eq_foldC
  grammarPredecessorReceipt :=
    ProducedNaturalGrammar.predecessorReferenceReceipt
  quantityAuthority := DecoratedProducedNatural.quantityRepresentation
  provenanceObstruction :=
    DecoratedProducedNatural.provenanceRepresentationImpossible

end Reconstruction
end Integration
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Integration.Reconstruction.FoundationalReconstructionCoverage
#print axioms ConstitutiveCircularity.Integration.Reconstruction.foundationalReconstructionCoverage
/- AXIOM_AUDIT_END -/
