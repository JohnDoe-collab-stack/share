import ConstitutiveCircularity.Perimeter.Deployment
import ConstitutiveCircularity.Perimeter.GeneratedOccurrencePersistence
import ConstitutiveCircularity.Perimeter.ExactPerimeter
import ConstitutiveCircularity.Perimeter.ResidualBoundary

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

/-! ## Exact concrete interpretations

The concrete layer interprets the free generators pointwise.  Its path type is
inductive in its own right and stores no free history.  A free prefix together
with exact occurrence round trips is reconstructed from that derivation. -/

structure ConcreteContinuationAlgebra
    (P : CircularPresentation) where
  ConcreteState : Type uA
  ConcreteStep : ConcreteState → ConcreteState → Type uB
  stateAt : PositiveConstitution P → ConcreteState

  ConcreteExplicit : Type uC
  ConcreteImplicit : Type uD
  ConcreteCompatible : ConcreteImplicit → ConcreteExplicit → Type uE
  interpretExplicit : ReturnedExplicit P → ConcreteExplicit
  interpretImplicit : ReturnedImplicit P → ConcreteImplicit
  interpretCompatible :
    {implicit : ReturnedImplicit P} →
    {explicit : ReturnedExplicit P} →
    ReturnedCompatible P implicit explicit →
      ConcreteCompatible
        (interpretImplicit implicit) (interpretExplicit explicit)

  ConcreteDifference : Type uF
  ConcreteProvenance : ConcreteDifference → Type uG
  interpretDifference : ReturnedDifference P → ConcreteDifference
  interpretProvenance :
    {difference : ReturnedDifference P} →
    ReturnedProvenance P difference →
      ConcreteProvenance (interpretDifference difference)

  ConcreteIntegration : ConcreteDifference → Type uH
  ConcreteContinuation :
    ConcreteDifference → ConcreteDifference → Type uI
  ConcreteFreshBoundary :
    ConcreteDifference → ConcreteDifference → Type uJ
  ConcreteBoundaryRecord : Type uK
  boundaryRecordAt : PositiveConstitution P → ConcreteBoundaryRecord

  concreteStep :
    (source : PositiveConstitution P) →
      ConcreteStep (stateAt source) (stateAt (canonicalTarget source))
  explicitPoleStep :
    (source : PositiveConstitution P) →
      ConcreteStep (stateAt source) (stateAt (canonicalTarget source))
  implicitPoleStep :
    (source : PositiveConstitution P) →
      ConcreteStep (stateAt source) (stateAt (canonicalTarget source))
  differenceStep :
    (source : PositiveConstitution P) →
      ConcreteStep (stateAt source) (stateAt (canonicalTarget source))
  admissibleStep :
    (source : PositiveConstitution P) →
    CompatibleExplicitation P source.1 →
      ConcreteStep (stateAt source) (stateAt (canonicalTarget source))

  successorFormationExact :
    (source : PositiveConstitution P) →
      admissibleStep source (successorCompatibleExplicitation source.1) =
        concreteStep source
  compatibilityRealized :
    (source : PositiveConstitution P) →
      ConcreteCompatible
        (interpretImplicit (implicitRead source))
        (interpretExplicit (explicitRead (canonicalTarget source)))
  compatibilityRealizedExact :
    (source : PositiveConstitution P) →
      compatibilityRealized source =
        interpretCompatible (stepCompatibleAt source.1)
  differenceIntegrated :
    (source : PositiveConstitution P) →
      ConcreteIntegration
        (interpretDifference
          (boundaryDifferenceReadout source.2.2))
  provenancePreserved :
    (source : PositiveConstitution P) →
      ConcreteProvenance
        (interpretDifference
          (boundaryDifferenceReadout source.2.2))
  provenancePreservedExact :
    (source : PositiveConstitution P) →
      provenancePreserved source =
        interpretProvenance
          (boundaryProvenanceReadout source.2.2)
  differenceContinued :
    (source : PositiveConstitution P) →
      ConcreteContinuation
        (interpretDifference
          (boundaryDifferenceReadout source.2.2))
        (interpretDifference
          (boundaryDifferenceReadout (canonicalTarget source).2.2))
  boundaryFresh :
    (source : PositiveConstitution P) →
      ConcreteFreshBoundary
        (interpretDifference
          (boundaryDifferenceReadout source.2.2))
        (interpretDifference
          (boundaryDifferenceReadout (canonicalTarget source).2.2))
  boundaryRecordFresh :
    (source : PositiveConstitution P) →
      boundaryRecordAt (canonicalTarget source) ≠ boundaryRecordAt source

namespace ConcreteContinuationAlgebra

def formLayer
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    (source : PositiveConstitution P) :
    FreeKAlgebra P source.1 :=
  { Carrier := A.ConcreteStep
      (A.stateAt source) (A.stateAt (canonicalTarget source))
    explicitPole := A.explicitPoleStep source
    implicitPole := A.implicitPoleStep source
    currentDifference := A.differenceStep source
    admissible := A.admissibleStep source }

theorem successor_fold_exact
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    (source : PositiveConstitution P) :
    FreeKAtom.fold (A.formLayer source) (successorFormationTerm source) =
      A.concreteStep source :=
  A.successorFormationExact source

end ConcreteContinuationAlgebra

structure ConcreteStepAgreement
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    (source : PositiveConstitution P) : Type _ where
  formedByFreeEliminator :
    FreeKAtom.fold (A.formLayer source) (successorFormationTerm source) =
      A.concreteStep source
  interpretsCompatibility :
    A.ConcreteCompatible
      (A.interpretImplicit (implicitRead source))
      (A.interpretExplicit (explicitRead (canonicalTarget source)))
  compatibilityIsExactImage :
    interpretsCompatibility =
      A.interpretCompatible (stepCompatibleAt source.1)
  integratesDifference :
    A.ConcreteIntegration
      (A.interpretDifference (boundaryDifferenceReadout source.2.2))
  preservesProvenance :
    A.ConcreteProvenance
      (A.interpretDifference (boundaryDifferenceReadout source.2.2))
  provenanceIsExactImage :
    preservesProvenance =
      A.interpretProvenance (boundaryProvenanceReadout source.2.2)
  continuesDifference :
    A.ConcreteContinuation
      (A.interpretDifference (boundaryDifferenceReadout source.2.2))
      (A.interpretDifference
        (boundaryDifferenceReadout (canonicalTarget source).2.2))
  distinguishesFreshBoundary :
    A.ConcreteFreshBoundary
      (A.interpretDifference (boundaryDifferenceReadout source.2.2))
      (A.interpretDifference
        (boundaryDifferenceReadout (canonicalTarget source).2.2))
  boundaryRecordIsFresh :
    A.boundaryRecordAt (canonicalTarget source) ≠ A.boundaryRecordAt source

def ConcreteContinuationAlgebra.stepAgreement
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    (source : PositiveConstitution P) :
    ConcreteStepAgreement A source :=
  { formedByFreeEliminator := A.successor_fold_exact source
    interpretsCompatibility := A.compatibilityRealized source
    compatibilityIsExactImage := A.compatibilityRealizedExact source
    integratesDifference := A.differenceIntegrated source
    preservesProvenance := A.provenancePreserved source
    provenanceIsExactImage := A.provenancePreservedExact source
    continuesDifference := A.differenceContinued source
    distinguishesFreshBoundary := A.boundaryFresh source
    boundaryRecordIsFresh := A.boundaryRecordFresh source }

def ConcreteContinuationAlgebra.realizeHistory
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source target : PositiveConstitution P} :
    GeneratedHistory source target →
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)
  | .root => .root
  | .extend history step => by
      cases step.formedByFreeLayer
      exact .extend (A.realizeHistory history) (A.concreteStep _)

def concreteForwardOccurrence
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source target : PositiveConstitution P}
    (history : GeneratedHistory source target) :
    History.Occurrence history →
      History.Occurrence (A.realizeHistory history) :=
  match history with
  | .root => fun occurrence => nomatch occurrence
  | .extend previous step => by
      cases step.formedByFreeLayer
      intro occurrence
      cases occurrence with
      | last => exact .last
      | earlier earlier =>
          exact .earlier (concreteForwardOccurrence A previous earlier)

def concreteBackwardOccurrence
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source target : PositiveConstitution P}
    (history : GeneratedHistory source target) :
    History.Occurrence (A.realizeHistory history) →
      History.Occurrence history :=
  match history with
  | .root => fun occurrence => nomatch occurrence
  | .extend previous step => by
      cases step.formedByFreeLayer
      intro occurrence
      cases occurrence with
      | last => exact .last
      | earlier earlier =>
          exact .earlier (concreteBackwardOccurrence A previous earlier)

theorem concreteBackwardForward
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source target : PositiveConstitution P}
    (history : GeneratedHistory source target)
    (occurrence : History.Occurrence history) :
    concreteBackwardOccurrence A history
      (concreteForwardOccurrence A history occurrence) = occurrence := by
  induction history with
  | root => cases occurrence
  | extend history step inductionHypothesis =>
      cases step.formedByFreeLayer
      cases occurrence with
      | last => rfl
      | earlier earlier =>
          exact congrArg History.Occurrence.earlier
            (inductionHypothesis earlier)

theorem concreteForwardBackward
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source target : PositiveConstitution P}
    (history : GeneratedHistory source target)
    (occurrence : History.Occurrence (A.realizeHistory history)) :
    concreteForwardOccurrence A history
      (concreteBackwardOccurrence A history occurrence) = occurrence := by
  induction history with
  | root => cases occurrence
  | extend history step inductionHypothesis =>
      cases step.formedByFreeLayer
      cases occurrence with
      | last => rfl
      | earlier earlier =>
          exact congrArg History.Occurrence.earlier
            (inductionHypothesis earlier)

structure ConcreteOccurrenceAgreement
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (freeOccurrence : History.Occurrence freeHistory)
    (concreteOccurrence : History.Occurrence concreteHistory) : Type _ where
  sourceExact :
    concreteOccurrence.locatedStep.source =
      A.stateAt freeOccurrence.locatedStep.source
  targetExact :
    concreteOccurrence.locatedStep.target =
      A.stateAt freeOccurrence.locatedStep.target
  stepExact :
    HEq concreteOccurrence.locatedStep.step
      (A.concreteStep freeOccurrence.locatedStep.source)
  interpretedStep : ConcreteStepAgreement A freeOccurrence.locatedStep.source

def concreteOccurrenceAgreement
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source : PositiveConstitution P} :
    {target : PositiveConstitution P} →
    (history : GeneratedHistory source target) →
    (occurrence : History.Occurrence history) →
      ConcreteOccurrenceAgreement A occurrence
        (concreteForwardOccurrence A history occurrence)
  | _, .root, occurrence => nomatch occurrence
  | _, .extend previous step, .last => by
      cases step.formedByFreeLayer
      exact
        { sourceExact := rfl
          targetExact := rfl
          stepExact := HEq.rfl
          interpretedStep := A.stepAgreement _ }
  | _, .extend previous step, .earlier earlier => by
      cases step.formedByFreeLayer
      let prior := concreteOccurrenceAgreement A previous earlier
      exact
        { sourceExact := prior.sourceExact
          targetExact := prior.targetExact
          stepExact := prior.stepExact
          interpretedStep := prior.interpretedStep }

structure ExactHistoryInterpretation
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source target : PositiveConstitution P}
    (freeHistory : GeneratedHistory source target)
    (concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)) : Type _ where
  forwardOccurrence :
    History.Occurrence freeHistory → History.Occurrence concreteHistory
  backwardOccurrence :
    History.Occurrence concreteHistory → History.Occurrence freeHistory
  forwardBackward :
    (occurrence : History.Occurrence freeHistory) →
      backwardOccurrence (forwardOccurrence occurrence) = occurrence
  backwardForward :
    (occurrence : History.Occurrence concreteHistory) →
      forwardOccurrence (backwardOccurrence occurrence) = occurrence
  occurrenceAgreement :
    (occurrence : History.Occurrence freeHistory) →
      ConcreteOccurrenceAgreement A occurrence (forwardOccurrence occurrence)

namespace ExactHistoryInterpretation


def transportConcreteHistory
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {first second :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (equality : first = second) :
    ExactHistoryInterpretation A freeHistory first →
      ExactHistoryInterpretation A freeHistory second := by
  cases equality
  exact id

theorem forwardOccurrence_injective
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (interpretation :
      ExactHistoryInterpretation A freeHistory concreteHistory) :
    Function.Injective interpretation.forwardOccurrence := by
  intro first second equality
  have transported := congrArg interpretation.backwardOccurrence equality
  rw [interpretation.forwardBackward first,
    interpretation.forwardBackward second] at transported
  exact transported

theorem backwardOccurrence_injective
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (interpretation :
      ExactHistoryInterpretation A freeHistory concreteHistory) :
    Function.Injective interpretation.backwardOccurrence := by
  intro first second equality
  have transported := congrArg interpretation.forwardOccurrence equality
  rw [interpretation.backwardForward first,
    interpretation.backwardForward second] at transported
  exact transported

/-- Project the exact occurrence maps as an exact type transport. -/
def occurrenceTransport
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (interpretation :
      ExactHistoryInterpretation A freeHistory concreteHistory) :
    ExactTypeTransport
      (History.Occurrence freeHistory)
      (History.Occurrence concreteHistory) :=
  { forward := interpretation.forwardOccurrence
    backward := interpretation.backwardOccurrence
    forwardBackward := interpretation.forwardBackward
    backwardForward := interpretation.backwardForward }

end ExactHistoryInterpretation

def exactlyInterpretHistory
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {source target : PositiveConstitution P}
    (history : GeneratedHistory source target) :
    ExactHistoryInterpretation A history (A.realizeHistory history) :=
  { forwardOccurrence := concreteForwardOccurrence A history
    backwardOccurrence := concreteBackwardOccurrence A history
    forwardBackward := concreteBackwardForward A history
    backwardForward := concreteForwardBackward A history
    occurrenceAgreement := concreteOccurrenceAgreement A history }


namespace GeneratedOccurrencePersistence

open OccurrencePersistence


abbrev InitialConcreteOccurrence (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :=
  History.Occurrence (A.realizeHistory (perimeterHistory P))

abbrev ExtendedConcreteOccurrence (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :=
  History.Occurrence (A.realizeHistory (oneStepAfterPerimeter P).history)


def canonicalOneStepAlignmentRealization (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) : (canonicalOneStepAlignment P).Realization :=
  { InitialConcrete := InitialConcreteOccurrence P A
    ExtendedConcrete := ExtendedConcreteOccurrence P A
    initialSpoke := ExactHistoryInterpretation.occurrenceTransport (exactlyInterpretHistory A (perimeterHistory P))
    extendedSpoke := ExactHistoryInterpretation.occurrenceTransport
      (exactlyInterpretHistory A (oneStepAfterPerimeter P).history) }


def oneStepResidualConcreteOccurrence (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) : ExtendedConcreteOccurrence P A :=
  (exactlyInterpretHistory A (oneStepAfterPerimeter P).history).forwardOccurrence
    (oneStepResidualFreeOccurrence P)

theorem canonicalAlignmentRealization_fresh_eq_residualConcreteOccurrence
    (P : CircularPresentation) (A : ConcreteContinuationAlgebra P) :
    (canonicalOneStepAlignmentRealization P A).fresh =
      oneStepResidualConcreteOccurrence P A :=
  congrArg (exactlyInterpretHistory A (oneStepAfterPerimeter P).history).forwardOccurrence
    (canonicalAlignment_fresh_eq_residualFreeOccurrence P)

def iteratedRealization
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    (n : Nat) :
    (iteratedAlignment P n).Realization :=
  { Concrete :=
      History.Occurrence (A.realizeHistory (iteratedGeneratedHistory P n).history)
    spoke := ExactHistoryInterpretation.occurrenceTransport
      (exactlyInterpretHistory A (iteratedGeneratedHistory P n).history) }

@[simp] theorem iteratedRealization_atIndex
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    (n : Nat)
    (identity :
      IteratedCarrier
        (InitialFreeOccurrence P) n) :
    (iteratedRealization P A n).indexedSpoke.forward identity =
      (exactlyInterpretHistory A (iteratedGeneratedHistory P n).history).forwardOccurrence
        ((iteratedOccurrenceSpoke P n).forward identity) :=
  rfl

@[simp] theorem iteratedRealization_previous_isEarlier
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    (n : Nat)
    (identity :
      IteratedCarrier
        (InitialFreeOccurrence P) n) :
    (iteratedRealization P A (n + 1)).indexedSpoke.forward
        (IteratedCarrier.embedPrevious identity) =
      History.Occurrence.earlier
        ((iteratedRealization P A n).indexedSpoke.forward identity) :=
  rfl

@[simp] theorem iteratedRealization_fresh_isLast
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    (n : Nat) :
    (iteratedRealization P A (n + 1)).indexedSpoke.forward
        (IteratedCarrier.freshAtStep n) =
      History.Occurrence.last :=
  rfl

/-! ## Two-axis coherence on the actual circular producer -/

/--
Changing concrete realization commutes with finite constitutive extension for
the histories generated by the circular instance.  The identity may originate at any earlier
depth, not only at the perimeter.
-/
theorem iterated_extend_transport_natural
    (P : CircularPresentation)
    (A B : ConcreteContinuationAlgebra P)
    {sourceDepth targetDepth : Nat}
    (depth : DepthExtension sourceDepth targetDepth)
    (occurrence : (iteratedRealization P A sourceDepth).Concrete) :
    (((iteratedRealization P A targetDepth).transport
        (iteratedRealization P B targetDepth)).forward
      ((iteratedRealization P A sourceDepth).extend
        (iteratedRealization P A targetDepth) depth occurrence)) =
      (iteratedRealization P B sourceDepth).extend
        (iteratedRealization P B targetDepth) depth
        (((iteratedRealization P A sourceDepth).transport
          (iteratedRealization P B sourceDepth)).forward occurrence) :=
  FiniteConstitutiveAlignment.Realization.extend_transport_natural
    (iteratedRealization P A sourceDepth)
    (iteratedRealization P B sourceDepth)
    (iteratedRealization P A targetDepth)
    (iteratedRealization P B targetDepth)
    depth occurrence

/--
Natural-depth extension between two supplied concrete realizations depends only on
its source and target depths, not on the `DepthExtension` witness.
-/
theorem iteratedExtension_witness_independent
    (P : CircularPresentation)
    (A B : ConcreteContinuationAlgebra P)
    {sourceDepth targetDepth : Nat}
    (first second : DepthExtension sourceDepth targetDepth)
    (occurrence : (iteratedRealization P A sourceDepth).Concrete) :
    (iteratedRealization P A sourceDepth).extend
        (iteratedRealization P B targetDepth) first occurrence =
      (iteratedRealization P A sourceDepth).extend
        (iteratedRealization P B targetDepth) second occurrence :=
  FiniteConstitutiveAlignment.Realization.extend_witness_independent
    (iteratedRealization P A sourceDepth)
    (iteratedRealization P B targetDepth)
    first second occurrence

/--
At depth one, finite horizontal transport is pointwise the established
one-step transport.  Thus the iterated construction conservatively extends the
earlier interface in both directions, not only at the level of carrier types.
-/
theorem iteratedTransport_one_eq_oneStep
    (P : CircularPresentation)
    (A B : ConcreteContinuationAlgebra P)
    (occurrence : (iteratedRealization P A 1).Concrete) :
    ((iteratedRealization P A 1).transport
        (iteratedRealization P B 1)).forward occurrence =
      ((canonicalOneStepAlignmentRealization P A).extendedTransport
        (canonicalOneStepAlignmentRealization P B)).forward
          occurrence := by
  have roundTrip :=
    (iteratedAlignment P 1).carrierSpoke.backwardForward
      ((canonicalOneStepAlignmentRealization P A).extendedSpoke.backward
        occurrence)
  exact congrArg
    (canonicalOneStepAlignmentRealization P B).extendedSpoke.forward
    roundTrip

/--
At depth one, the backward finite horizontal transport is pointwise the
backward map of the established one-step transport.
-/
theorem iteratedTransport_one_backward_eq_oneStep
    (P : CircularPresentation)
    (A B : ConcreteContinuationAlgebra P)
    (occurrence : (iteratedRealization P B 1).Concrete) :
    ((iteratedRealization P A 1).transport
        (iteratedRealization P B 1)).backward occurrence =
      ((canonicalOneStepAlignmentRealization P A).extendedTransport
        (canonicalOneStepAlignmentRealization P B)).backward
          occurrence :=
  ExactTypeTransport.backward_eq_of_forward_eq
    ((iteratedRealization P A 1).transport (iteratedRealization P B 1))
    ((canonicalOneStepAlignmentRealization P A).extendedTransport
      (canonicalOneStepAlignmentRealization P B))
    (iteratedTransport_one_eq_oneStep P A B)
    occurrence

/-- The finite fresh identity at depth one is the established one-step fresh identity. -/
theorem iteratedRealization_one_fresh_eq_oneStep
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :
    (iteratedRealization P A 1).indexedSpoke.forward
        (IteratedCarrier.freshAtStep 0) =
      (canonicalOneStepAlignmentRealization P A).fresh :=
  rfl

/-! ## Persistence of the operational residual identity -/

/--
At depth one, the fresh identity of the finite circular realization is exactly
the concrete operational residual occurrence.
-/
theorem iteratedRealization_one_fresh_eq_residual
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :
    (iteratedRealization P A 1).indexedSpoke.forward
        (IteratedCarrier.freshAtStep 0) =
      oneStepResidualConcreteOccurrence P A :=
  (iteratedRealization_one_fresh_eq_oneStep P A).trans
    (canonicalAlignmentRealization_fresh_eq_residualConcreteOccurrence P A)

/--
The concrete operational residual identity is preserved by change of exact
realization at depth one.
-/
theorem iteratedResidualOccurrence_transport_natural
    (P : CircularPresentation)
    (A B : ConcreteContinuationAlgebra P) :
    ((iteratedRealization P A 1).transport
        (iteratedRealization P B 1)).forward
        (oneStepResidualConcreteOccurrence P A) =
      oneStepResidualConcreteOccurrence P B := by
  rw [← iteratedRealization_one_fresh_eq_residual P A]
  exact
    (FiniteConstitutiveAlignment.Realization.transport_atIndex
      (iteratedRealization P A 1)
      (iteratedRealization P B 1)
      (IteratedCarrier.freshAtStep 0)).trans
      (iteratedRealization_one_fresh_eq_residual P B)

/--
Once the first operational residual occurrence has been constituted, that
identity persists through every later finite circular depth.
-/
theorem iteratedResidualOccurrence_persists
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    {targetDepth : Nat}
    (depth : DepthExtension 1 targetDepth) :
    (iteratedRealization P A 1).extend
        (iteratedRealization P A targetDepth)
        depth
        (oneStepResidualConcreteOccurrence P A) =
      (iteratedRealization P A targetDepth).indexedSpoke.forward
        (IteratedCarrier.embedFrom depth
          (IteratedCarrier.freshAtStep 0)) := by
  calc
    (iteratedRealization P A 1).extend
        (iteratedRealization P A targetDepth)
        depth
        (oneStepResidualConcreteOccurrence P A) =
      (iteratedRealization P A 1).extend
        (iteratedRealization P A targetDepth)
        depth
        ((iteratedRealization P A 1).indexedSpoke.forward
          (IteratedCarrier.freshAtStep 0)) :=
      congrArg
        ((iteratedRealization P A 1).extend
          (iteratedRealization P A targetDepth) depth)
        (iteratedRealization_one_fresh_eq_residual P A).symm
    _ =
      (iteratedRealization P A targetDepth).indexedSpoke.forward
        (IteratedCarrier.embedFrom depth
          (IteratedCarrier.freshAtStep 0)) :=
      FiniteConstitutiveAlignment.Realization.extend_atIndex
        (iteratedRealization P A 1)
        (iteratedRealization P A targetDepth)
        depth
        (IteratedCarrier.freshAtStep 0)

/--
Persistence of the operational residual identity commutes with change of exact
concrete realization.
-/
theorem iteratedResidualOccurrence_extension_transport_natural
    (P : CircularPresentation)
    (A B : ConcreteContinuationAlgebra P)
    {targetDepth : Nat}
    (depth : DepthExtension 1 targetDepth) :
    ((iteratedRealization P A targetDepth).transport
        (iteratedRealization P B targetDepth)).forward
        ((iteratedRealization P A 1).extend
          (iteratedRealization P A targetDepth)
          depth
          (oneStepResidualConcreteOccurrence P A)) =
      (iteratedRealization P B 1).extend
        (iteratedRealization P B targetDepth)
        depth
        (oneStepResidualConcreteOccurrence P B) := by
  calc
    ((iteratedRealization P A targetDepth).transport
        (iteratedRealization P B targetDepth)).forward
        ((iteratedRealization P A 1).extend
          (iteratedRealization P A targetDepth)
          depth
          (oneStepResidualConcreteOccurrence P A)) =
      (iteratedRealization P B 1).extend
        (iteratedRealization P B targetDepth)
        depth
        (((iteratedRealization P A 1).transport
          (iteratedRealization P B 1)).forward
          (oneStepResidualConcreteOccurrence P A)) :=
      iterated_extend_transport_natural
        P A B depth
        (oneStepResidualConcreteOccurrence P A)
    _ =
      (iteratedRealization P B 1).extend
        (iteratedRealization P B targetDepth)
        depth
        (oneStepResidualConcreteOccurrence P B) :=
      congrArg
        ((iteratedRealization P B 1).extend
          (iteratedRealization P B targetDepth) depth)
        (iteratedResidualOccurrence_transport_natural P A B)

/-- Depth `0 → 1` extension is pointwise the established one-step old map. -/
theorem iteratedExtension_zero_one_eq_oneStep
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    (occurrence : (iteratedRealization P A 0).Concrete) :
    (iteratedRealization P A 0).extend
        (iteratedRealization P A 1) (.step (.refl 0)) occurrence =
      (canonicalOneStepAlignmentRealization P A).old
        occurrence :=
  rfl


/--
The canonical exact transport from perimeter positions to the concrete
occurrences of one supplied realization.
-/
def exactPerimeterConcreteOccurrenceTransport
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :
    ExactTypeTransport
      (NonClosingPosition P.perimeter)
      (History.Occurrence
        (A.realizeHistory (perimeterHistory P))) :=
  (perimeterRealization P).toExactTypeTransport
    |>.compose
      (ExactHistoryInterpretation.occurrenceTransport
        (exactlyInterpretHistory A (perimeterHistory P)))

def concreteOccurrenceAt
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    (position : NonClosingPosition P.perimeter) :
    History.Occurrence
      (A.realizeHistory (perimeterHistory P)) :=
  (exactPerimeterConcreteOccurrenceTransport P A).forward position

/--
Coordinate two concrete realizations through the single canonical perimeter
transport, without adding an independent pairwise matching.
-/
def concreteOccurrenceTransport
    (P : CircularPresentation)
    (A B : ConcreteContinuationAlgebra P) :
    ExactTypeTransport
      (History.Occurrence
        (A.realizeHistory (perimeterHistory P)))
      (History.Occurrence
        (B.realizeHistory (perimeterHistory P))) :=
  (exactPerimeterConcreteOccurrenceTransport P A).reverse
    |>.compose (exactPerimeterConcreteOccurrenceTransport P B)

theorem concreteOccurrenceTransport_atPosition
    (P : CircularPresentation)
    (A B : ConcreteContinuationAlgebra P)
    (position : NonClosingPosition P.perimeter) :
    (concreteOccurrenceTransport P A B).forward
        (concreteOccurrenceAt P A position) =
      concreteOccurrenceAt P B position := by
  change
    (exactPerimeterConcreteOccurrenceTransport P B).forward
        ((exactPerimeterConcreteOccurrenceTransport P A).backward
          ((exactPerimeterConcreteOccurrenceTransport P A).forward position)) =
      (exactPerimeterConcreteOccurrenceTransport P B).forward position
  rw [(exactPerimeterConcreteOccurrenceTransport P A).forwardBackward]

theorem concreteOccurrenceTransport_forward_comp
    (P : CircularPresentation)
    (A B C : ConcreteContinuationAlgebra P)
    (occurrence :
      History.Occurrence
        (A.realizeHistory (perimeterHistory P))) :
    (concreteOccurrenceTransport P B C).forward
        ((concreteOccurrenceTransport P A B).forward occurrence) =
      (concreteOccurrenceTransport P A C).forward occurrence := by
  change
    (exactPerimeterConcreteOccurrenceTransport P C).forward
        ((exactPerimeterConcreteOccurrenceTransport P B).backward
          ((exactPerimeterConcreteOccurrenceTransport P B).forward
            ((exactPerimeterConcreteOccurrenceTransport P A).backward
              occurrence))) =
      (exactPerimeterConcreteOccurrenceTransport P C).forward
        ((exactPerimeterConcreteOccurrenceTransport P A).backward occurrence)
  rw [(exactPerimeterConcreteOccurrenceTransport P B).forwardBackward]

end GeneratedOccurrencePersistence


/-! ## Typed regime-exit diagnostics

The exact concrete interpretation and the circular-refinement regime are kept
as distinct type families on the same rooted-history carrier. The perimetral
structures below compose the abstract diagnostic with the additional positive
witness explaining its geometric origin. -/

def ExactConcreteRealization
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    (history : RootedGeneratedHistory P) : Type _ :=
  ExactHistoryInterpretation
    A history.history (A.realizeHistory history.history)


inductive ConcreteFaithfulPartialPath
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} →
    (remaining : PerimeterSpine P.Compatible node) →
    (data : FreeConstitution P (.within remaining)) →
    (difference : BoundaryDifference P data) →
    (history : History A.ConcreteStep
      (A.stateAt (initialPositive P))
      (A.stateAt (positiveAtRemaining P remaining data difference))) →
    Type _
  | root :
      ConcreteFaithfulPartialPath P A P.perimeter
        FreeConstitution.root BoundaryDifference.initial
        (.root : History A.ConcreteStep
          (A.stateAt (initialPositive P)) (A.stateAt (initialPositive P)))
  | advance
      {node nextNode : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      {compatible : P.Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine P.Compatible nextNode}
      {data : FreeConstitution P (.within (.advance compatible tail))}
      {difference : BoundaryDifference P data}
      {history : History A.ConcreteStep
        (A.stateAt (initialPositive P))
        (A.stateAt
          (positiveAtRemaining P (.advance compatible tail) data difference))} :
      ConcreteFaithfulPartialPath P A
        (.advance compatible tail) data difference history →
      ConcreteFaithfulPartialPath P A tail
        (canonicalTarget
          (positiveAtRemaining P (.advance compatible tail) data difference)).2.1
        (canonicalTarget
          (positiveAtRemaining P (.advance compatible tail) data difference)).2.2
        (.extend history
          (A.concreteStep
            (positiveAtRemaining P (.advance compatible tail) data difference)))

structure ReconstructedFaithfulPartialPath
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (history : History A.ConcreteStep
      (A.stateAt (initialPositive P))
      (A.stateAt (positiveAtRemaining P remaining data difference))) where
  freeHistory : GeneratedHistory (initialPositive P)
    (positiveAtRemaining P remaining data difference)
  freePartialPath : FreePartialPath P remaining data difference freeHistory
  historyExact : A.realizeHistory freeHistory = history

namespace ConcreteFaithfulPartialPath

def reconstruct
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    {data : FreeConstitution P (.within remaining)}
    {difference : BoundaryDifference P data}
    {history : History A.ConcreteStep
      (A.stateAt (initialPositive P))
      (A.stateAt (positiveAtRemaining P remaining data difference))} :
    ConcreteFaithfulPartialPath P A remaining data difference history →
      ReconstructedFaithfulPartialPath P A
        remaining data difference history
  | .root =>
      { freeHistory := .root
        freePartialPath := .root
        historyExact := rfl }
  | @advance _ _ node nextNode compatible tail data difference history previous =>
      let prior := reconstruct previous
      { freeHistory := .extend prior.freeHistory
          (generatedStepOfFreeK
            (positiveAtRemaining P (.advance compatible tail) data difference))
        freePartialPath := .advance prior.freePartialPath
        historyExact := by
          change History.extend
            (A.realizeHistory prior.freeHistory) (A.concreteStep _) =
            History.extend history (A.concreteStep _)
          rw [prior.historyExact] }

end ConcreteFaithfulPartialPath

structure ConcreteFaithfulPartialRealization
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) where
  node : LocalNode
    P.Explicit P.Implicit P.Compatible P.Difference P.Provenance
  remaining : PerimeterSpine P.Compatible node
  data : FreeConstitution P (.within remaining)
  difference : BoundaryDifference P data
  concreteHistory : History A.ConcreteStep
    (A.stateAt (initialPositive P))
    (A.stateAt (positiveAtRemaining P remaining data difference))
  derivation : ConcreteFaithfulPartialPath P A
    remaining data difference concreteHistory

structure FaithfulPartialInterpretation
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    (concrete : ConcreteFaithfulPartialRealization P A) where
  history : RootedGeneratedHistory P
  freePartial : FreePartialRealization P history
  interpretedHistory : History A.ConcreteStep
    (A.stateAt (initialPositive P)) (A.stateAt history.endpoint)
  concreteHistoryExact : HEq interpretedHistory concrete.concreteHistory
  interpretation : ExactHistoryInterpretation A
    history.history interpretedHistory

def interpretEveryFaithfulPartialRealization
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    (concrete : ConcreteFaithfulPartialRealization P A) :
    FaithfulPartialInterpretation A concrete := by
  let reconstructed := concrete.derivation.reconstruct
  let freeHistory := reconstructed.freeHistory
  let rooted : RootedGeneratedHistory P :=
    ⟨positiveAtRemaining P concrete.remaining concrete.data concrete.difference,
      freeHistory⟩
  exact
    { history := rooted
      freePartial := .ofPath reconstructed.freePartialPath
      interpretedHistory := A.realizeHistory freeHistory
      concreteHistoryExact := heq_of_eq reconstructed.historyExact
      interpretation := exactlyInterpretHistory A freeHistory }


end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.ConcreteContinuationAlgebra
#print axioms StrongPerimetralTurning.ConcreteContinuationAlgebra.formLayer
#print axioms StrongPerimetralTurning.ConcreteContinuationAlgebra.successor_fold_exact
#print axioms StrongPerimetralTurning.ConcreteStepAgreement
#print axioms StrongPerimetralTurning.ConcreteContinuationAlgebra.stepAgreement
#print axioms StrongPerimetralTurning.ConcreteContinuationAlgebra.realizeHistory
#print axioms StrongPerimetralTurning.concreteForwardOccurrence
#print axioms StrongPerimetralTurning.concreteBackwardOccurrence
#print axioms StrongPerimetralTurning.concreteBackwardForward
#print axioms StrongPerimetralTurning.concreteForwardBackward
#print axioms StrongPerimetralTurning.ConcreteOccurrenceAgreement
#print axioms StrongPerimetralTurning.concreteOccurrenceAgreement
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation.transportConcreteHistory
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation.forwardOccurrence_injective
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation.backwardOccurrence_injective
#print axioms StrongPerimetralTurning.exactlyInterpretHistory
#print axioms StrongPerimetralTurning.ExactConcreteRealization
#print axioms StrongPerimetralTurning.ConcreteFaithfulPartialPath
#print axioms StrongPerimetralTurning.ReconstructedFaithfulPartialPath
#print axioms StrongPerimetralTurning.ConcreteFaithfulPartialPath.reconstruct
#print axioms StrongPerimetralTurning.ConcreteFaithfulPartialRealization
#print axioms StrongPerimetralTurning.FaithfulPartialInterpretation
#print axioms StrongPerimetralTurning.interpretEveryFaithfulPartialRealization
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.InitialConcreteOccurrence
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.ExtendedConcreteOccurrence
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation.occurrenceTransport
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.canonicalOneStepAlignmentRealization
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.oneStepResidualConcreteOccurrence
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.canonicalAlignmentRealization_fresh_eq_residualConcreteOccurrence
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedRealization
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedRealization_atIndex
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedRealization_previous_isEarlier
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedRealization_fresh_isLast
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iterated_extend_transport_natural
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedExtension_witness_independent
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedTransport_one_eq_oneStep
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedTransport_one_backward_eq_oneStep
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedRealization_one_fresh_eq_oneStep
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedRealization_one_fresh_eq_residual
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedResidualOccurrence_transport_natural
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedResidualOccurrence_persists
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedResidualOccurrence_extension_transport_natural
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedExtension_zero_one_eq_oneStep
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.exactPerimeterConcreteOccurrenceTransport
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.concreteOccurrenceAt
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.concreteOccurrenceTransport
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.concreteOccurrenceTransport_atPosition
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.concreteOccurrenceTransport_forward_comp
/- AXIOM_AUDIT_END -/
