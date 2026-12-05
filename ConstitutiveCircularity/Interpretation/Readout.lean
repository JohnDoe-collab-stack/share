import ConstitutiveCircularity.Foundation.FiniteOccurrencePersistence
import ConstitutiveCircularity.Perimeter.GeneratedOccurrencePersistence
import ConstitutiveCircularity.Interpretation.Concrete

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false


/-!
# Readouts on finitely persistent constitutive carriers

Readout values are attached only after the finite constitutive carriers and
their exact realizations have been built.  The results below show that a
readout constructed by extension to an arbitrary natural-number depth retains its earlier values.  They do
not require arbitrary readouts to be injective and do not identify readouts
that were supplied independently.
-/

namespace StrongPerimetralTurning.OccurrencePersistence

universe uInitial uOld uValue

/-- Extend an existing readout by one independently supplied fresh value. -/
def extendReadout
    {Old : Type uOld}
    {Value : Type uValue}
    (oldReadout : Old → Value)
    (freshValue : Value) :
    Old ⊕ Unit → Value
  | .inl old => oldReadout old
  | .inr _ => freshValue

@[simp] theorem extendReadout_old
    {Old : Type uOld}
    {Value : Type uValue}
    (oldReadout : Old → Value)
    (freshValue : Value)
    (old : Old) :
    extendReadout oldReadout freshValue (.inl old) = oldReadout old :=
  rfl

@[simp] theorem extendReadout_fresh
    {Old : Type uOld}
    {Value : Type uValue}
    (oldReadout : Old → Value)
    (freshValue : Value) :
    extendReadout oldReadout freshValue (.inr ()) = freshValue :=
  rfl

/-- Exactly the finite values introduced during `n` extensions. -/
def FiniteFreshValues (Value : Type uValue) : Nat → Type uValue
  | 0 => PUnit
  | n + 1 => FiniteFreshValues Value n × Value

namespace FiniteFreshValues

/-- Keep the prefix of values belonging to an earlier constitutive depth. -/
def take
    {Value : Type uValue}
    {source target : Nat} :
    DepthExtension source target →
      FiniteFreshValues Value target →
      FiniteFreshValues Value source
  | .refl _, values => values
  | .step depth, (prior, _) => take depth prior

theorem take_refl
    {Value : Type uValue}
    {n : Nat}
    (values : FiniteFreshValues Value n) :
    take (.refl n) values = values :=
  rfl

theorem take_trans
    {Value : Type uValue}
    {first middle last : Nat}
    (firstToMiddle : DepthExtension first middle)
    (middleToLast : DepthExtension middle last)
    (values : FiniteFreshValues Value last) :
    take firstToMiddle (take middleToLast values) =
      take (firstToMiddle.trans middleToLast) values := by
  induction middleToLast with
  | refl => rfl
  | step depth inductionHypothesis =>
      cases values with
      | mk prior fresh => exact inductionHypothesis prior

end FiniteFreshValues

/-- A readout assembled from initial values and one value per natural-depth extension. -/
def iteratedReadout
    {Initial : Type uInitial}
    {Value : Type uValue}
    (initialReadout : Initial → Value) :
    {n : Nat} →
      FiniteFreshValues Value n →
      IteratedCarrier Initial n →
      Value
  | 0, _, identity => initialReadout identity
  | _ + 1, (priorValues, _freshValue), .inl priorIdentity =>
      iteratedReadout initialReadout priorValues priorIdentity
  | _ + 1, (_, freshValue), .inr _ => freshValue

@[simp] theorem iteratedReadout_previous
    {Initial : Type uInitial}
    {Value : Type uValue}
    (initialReadout : Initial → Value)
    {n : Nat}
    (priorValues : FiniteFreshValues Value n)
    (freshValue : Value)
    (identity : IteratedCarrier Initial n) :
    iteratedReadout initialReadout (n := n + 1) (priorValues, freshValue)
        (IteratedCarrier.embedPrevious identity) =
      iteratedReadout initialReadout priorValues identity :=
  rfl

@[simp] theorem iteratedReadout_fresh
    {Initial : Type uInitial}
    {Value : Type uValue}
    (initialReadout : Initial → Value)
    {n : Nat}
    (priorValues : FiniteFreshValues Value n)
    (freshValue : Value) :
    iteratedReadout initialReadout (n := n + 1) (priorValues, freshValue)
        (IteratedCarrier.freshAtStep n) = freshValue :=
  rfl

/-- Values on every previously constituted identity persist to a later depth. -/
theorem iteratedReadout_embedFrom
    {Initial : Type uInitial}
    {Value : Type uValue}
    (initialReadout : Initial → Value)
    {source target : Nat}
    (depth : DepthExtension source target)
    (targetValues : FiniteFreshValues Value target)
    (identity : IteratedCarrier Initial source) :
    iteratedReadout initialReadout targetValues
        (IteratedCarrier.embedFrom depth identity) =
      iteratedReadout initialReadout
        (FiniteFreshValues.take depth targetValues) identity := by
  induction depth with
  | refl => rfl
  | step depth inductionHypothesis =>
      cases targetValues with
      | mk priorValues freshValue =>
          exact inductionHypothesis priorValues

/--
At every earlier identity, the retained readout value depends only on the
source and target depths, not on the supplied extension witness.
-/
theorem iteratedReadout_take_witness_independent
    {Initial : Type uInitial}
    {Value : Type uValue}
    (initialReadout : Initial → Value)
    {source target : Nat}
    (first second : DepthExtension source target)
    (targetValues : FiniteFreshValues Value target)
    (identity : IteratedCarrier Initial source) :
    iteratedReadout initialReadout
        (FiniteFreshValues.take first targetValues) identity =
      iteratedReadout initialReadout
        (FiniteFreshValues.take second targetValues) identity := by
  calc
    iteratedReadout initialReadout
        (FiniteFreshValues.take first targetValues) identity =
      iteratedReadout initialReadout targetValues
        (IteratedCarrier.embedFrom first identity) :=
          (iteratedReadout_embedFrom initialReadout first targetValues identity).symm
    _ = iteratedReadout initialReadout targetValues
        (IteratedCarrier.embedFrom second identity) :=
          congrArg (iteratedReadout initialReadout targetValues)
            (IteratedCarrier.embedFrom_witness_independent first second identity)
    _ = iteratedReadout initialReadout
        (FiniteFreshValues.take second targetValues) identity :=
          iteratedReadout_embedFrom initialReadout second targetValues identity

namespace FiniteFreshValues

/--
A finite value package is determined by its readout on the fresh identities.
`PEmpty` removes any unrelated initial value from this characterization.
-/
theorem eq_of_iteratedReadout_eq
    {Value : Type uValue}
    {depth : Nat}
    (first second : FiniteFreshValues Value depth)
    (agreement :
      (identity : IteratedCarrier (PEmpty : Type) depth) →
        iteratedReadout (Initial := PEmpty) PEmpty.elim first identity =
          iteratedReadout (Initial := PEmpty) PEmpty.elim second identity) :
    first = second := by
  induction depth with
  | zero =>
      cases first
      cases second
      rfl
  | succ depth inductionHypothesis =>
      cases first with
      | mk firstPrior firstFresh =>
          cases second with
          | mk secondPrior secondFresh =>
              have priorEqual : firstPrior = secondPrior :=
                inductionHypothesis firstPrior secondPrior
                  (fun identity => agreement (.inl identity))
              have freshEqual : firstFresh = secondFresh :=
                agreement (.inr ())
              cases priorEqual
              cases freshEqual
              rfl

/-- The retained finite value package is independent of the depth witness. -/
theorem take_witness_independent
    {Value : Type uValue}
    {source target : Nat}
    (first second : DepthExtension source target)
    (targetValues : FiniteFreshValues Value target) :
    take first targetValues = take second targetValues := by
  apply eq_of_iteratedReadout_eq
  intro identity
  exact iteratedReadout_take_witness_independent
    (Initial := PEmpty) PEmpty.elim first second targetValues identity

end FiniteFreshValues

/-- A distinction already made by a readout persists through extension to an arbitrary natural-number depth. -/
theorem iteratedReadout_distinction
    {Initial : Type uInitial}
    {Value : Type uValue}
    (initialReadout : Initial → Value)
    {source target : Nat}
    (depth : DepthExtension source target)
    (targetValues : FiniteFreshValues Value target)
    (first second : IteratedCarrier Initial source)
    (distinguished :
      iteratedReadout initialReadout
          (FiniteFreshValues.take depth targetValues) first ≠
        iteratedReadout initialReadout
          (FiniteFreshValues.take depth targetValues) second) :
    iteratedReadout initialReadout targetValues
        (IteratedCarrier.embedFrom depth first) ≠
      iteratedReadout initialReadout targetValues
        (IteratedCarrier.embedFrom depth second) := by
  intro collapsed
  apply distinguished
  rw [← iteratedReadout_embedFrom initialReadout depth targetValues first]
  rw [← iteratedReadout_embedFrom initialReadout depth targetValues second]
  exact collapsed

namespace FiniteConstitutiveAlignment.Realization

/-- Read a canonical finite value assignment on one exact realization. -/
def realizeReadout
    {Initial : Type uInitial}
    {Value : Type uValue}
    {depth : Nat}
    {alignment : FiniteConstitutiveAlignment Initial depth}
    (realization : alignment.Realization)
    (readout : IteratedCarrier Initial depth → Value) :
    realization.Concrete → Value :=
  fun identity => readout (realization.indexedSpoke.backward identity)

theorem realizeReadout_atIndex
    {Initial : Type uInitial}
    {Value : Type uValue}
    {depth : Nat}
    {alignment : FiniteConstitutiveAlignment Initial depth}
    (realization : alignment.Realization)
    (readout : IteratedCarrier Initial depth → Value)
    (identity : IteratedCarrier Initial depth) :
    realization.realizeReadout readout
        (realization.indexedSpoke.forward identity) = readout identity := by
  change
    readout
        (realization.indexedSpoke.backward
          (realization.indexedSpoke.forward identity)) = readout identity
  rw [realization.indexedSpoke.forwardBackward]

/-- Reindex a concrete readout through the shared finite constitutive carrier. -/
def transportReadout
    {Initial : Type uInitial}
    {Value : Type uValue}
    {depth : Nat}
    {alignment : FiniteConstitutiveAlignment Initial depth}
    (source target : alignment.Realization)
    (readout : source.Concrete → Value) :
    target.Concrete → Value :=
  fun identity => readout ((source.transport target).backward identity)

theorem transportReadout_atIndex
    {Initial : Type uInitial}
    {Value : Type uValue}
    {depth : Nat}
    {alignment : FiniteConstitutiveAlignment Initial depth}
    (source target : alignment.Realization)
    (readout : source.Concrete → Value)
    (identity : IteratedCarrier Initial depth) :
    source.transportReadout target readout
        (target.indexedSpoke.forward identity) =
      readout (source.indexedSpoke.forward identity) := by
  change
    readout
        (source.indexedSpoke.forward
          (target.indexedSpoke.backward
            (target.indexedSpoke.forward identity))) =
      readout (source.indexedSpoke.forward identity)
  rw [target.indexedSpoke.forwardBackward]

theorem transportReadout_roundTrip
    {Initial : Type uInitial}
    {Value : Type uValue}
    {depth : Nat}
    {alignment : FiniteConstitutiveAlignment Initial depth}
    (source target : alignment.Realization)
    (readout : source.Concrete → Value)
    (identity : source.Concrete) :
    target.transportReadout source
        (source.transportReadout target readout) identity = readout identity := by
  change
    readout
        ((source.transport target).backward
          ((target.transport source).backward identity)) = readout identity
  change
    readout
        ((source.transport target).backward
          ((source.transport target).forward identity)) = readout identity
  rw [(source.transport target).forwardBackward]

theorem transportReadout_comp
    {Initial : Type uInitial}
    {Value : Type uValue}
    {depth : Nat}
    {alignment : FiniteConstitutiveAlignment Initial depth}
    (source middle target : alignment.Realization)
    (readout : source.Concrete → Value)
    (identity : target.Concrete) :
    middle.transportReadout target
        (source.transportReadout middle readout) identity =
      source.transportReadout target readout identity := by
  change
    readout
        (source.indexedSpoke.forward
          (middle.indexedSpoke.backward
            (middle.indexedSpoke.forward
              (target.indexedSpoke.backward identity)))) =
      readout
        (source.indexedSpoke.forward
          (target.indexedSpoke.backward identity))
  rw [middle.indexedSpoke.forwardBackward]

/--
A finitely assembled readout persists on concrete identities extended from any
earlier depth.
-/
theorem realizeIteratedReadout_extend
    {Initial : Type uInitial}
    {Value : Type uValue}
    (initialReadout : Initial → Value)
    {sourceDepth targetDepth : Nat}
    {sourceAlignment : FiniteConstitutiveAlignment Initial sourceDepth}
    {targetAlignment : FiniteConstitutiveAlignment Initial targetDepth}
    (source : sourceAlignment.Realization)
    (target : targetAlignment.Realization)
    (depth : DepthExtension sourceDepth targetDepth)
    (targetValues : FiniteFreshValues Value targetDepth)
    (identity : source.Concrete) :
    target.realizeReadout (iteratedReadout initialReadout targetValues)
        (source.extend target depth identity) =
      source.realizeReadout
        (iteratedReadout initialReadout
          (FiniteFreshValues.take depth targetValues)) identity := by
  change
    iteratedReadout initialReadout targetValues
        (target.indexedSpoke.backward
          (target.indexedSpoke.forward
            (IteratedCarrier.embedFrom depth
              (source.indexedSpoke.backward identity)))) =
      iteratedReadout initialReadout
        (FiniteFreshValues.take depth targetValues)
        (source.indexedSpoke.backward identity)
  rw [target.indexedSpoke.forwardBackward]
  exact iteratedReadout_embedFrom initialReadout depth targetValues
    (source.indexedSpoke.backward identity)

theorem realizeIteratedReadout_distinction
    {Initial : Type uInitial}
    {Value : Type uValue}
    (initialReadout : Initial → Value)
    {sourceDepth targetDepth : Nat}
    {sourceAlignment : FiniteConstitutiveAlignment Initial sourceDepth}
    {targetAlignment : FiniteConstitutiveAlignment Initial targetDepth}
    (source : sourceAlignment.Realization)
    (target : targetAlignment.Realization)
    (depth : DepthExtension sourceDepth targetDepth)
    (targetValues : FiniteFreshValues Value targetDepth)
    (first second : source.Concrete)
    (distinguished :
      source.realizeReadout
          (iteratedReadout initialReadout
            (FiniteFreshValues.take depth targetValues)) first ≠
        source.realizeReadout
          (iteratedReadout initialReadout
            (FiniteFreshValues.take depth targetValues)) second) :
    target.realizeReadout (iteratedReadout initialReadout targetValues)
        (source.extend target depth first) ≠
      target.realizeReadout (iteratedReadout initialReadout targetValues)
        (source.extend target depth second) := by
  intro collapsed
  apply distinguished
  rw [← realizeIteratedReadout_extend initialReadout source target depth
    targetValues first]
  rw [← realizeIteratedReadout_extend initialReadout source target depth
    targetValues second]
  exact collapsed

end FiniteConstitutiveAlignment.Realization
end StrongPerimetralTurning.OccurrencePersistence

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

namespace History

/- An occurrence readout is deliberately only a post-constitutive assignment
   of values to occurrences already carried by one history.  The codomain is
   arbitrary, but no inhabitant, injectivity, faithfulness, or compatibility
   law is supplied by this abbreviation.  Such properties must be stated
   separately; the readout neither creates nor identifies occurrences.

   Conceptually, occurrences and their exact correspondences form a structural
   bus onto which independent readouts can be connected after constitution. -/
abbrev OccurrenceReadout
    {State : Type uA}
    {Step : State → State → Type uB}
    {source target : State}
    (history : History Step source target)
    (Value : Type uV) : Type _ :=
  Occurrence history → Value

end History

/- These maps only reindex a supplied readout along the already established
   perimeter/occurrence correspondence.  They add no values and assert no
   semantic adequacy of the supplied readout. -/
def perimeterReadout
    {P : CircularPresentation}
    {Value : Type uV}
    (readout : History.OccurrenceReadout (perimeterHistory P) Value) :
    NonClosingPosition P.perimeter → Value :=
  fun position => readout (requirementToOccurrence P position)

def occurrenceReadoutOfPerimeter
    {P : CircularPresentation}
    {Value : Type uV}
    (readout : NonClosingPosition P.perimeter → Value) :
    History.OccurrenceReadout (perimeterHistory P) Value :=
  fun occurrence => readout (occurrenceToRequirement P occurrence)

theorem occurrenceReadoutOfPerimeter_perimeterReadout
    {P : CircularPresentation}
    {Value : Type uV}
    (readout : History.OccurrenceReadout (perimeterHistory P) Value)
    (occurrence : History.Occurrence (perimeterHistory P)) :
    occurrenceReadoutOfPerimeter (perimeterReadout readout) occurrence =
      readout occurrence := by
  change readout
      (requirementToOccurrence P (occurrenceToRequirement P occurrence)) =
    readout occurrence
  rw [occurrenceToRequirement_toOccurrence]

theorem perimeterReadout_occurrenceReadoutOfPerimeter
    {P : CircularPresentation}
    {Value : Type uV}
    (readout : NonClosingPosition P.perimeter → Value)
    (position : NonClosingPosition P.perimeter) :
    perimeterReadout (occurrenceReadoutOfPerimeter readout) position =
      readout position := by
  change readout
      (occurrenceToRequirement P (requirementToOccurrence P position)) =
    readout position
  rw [requirementToOccurrence_toRequirement]

namespace ExactHistoryInterpretation

/- Readouts transport contravariantly along the exact occurrence maps.  This
   is reindexing only: structural agreement belongs to the interpretation,
   while any semantic law of the values remains an independent obligation. -/
def pullbackReadout
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (interpretation :
      ExactHistoryInterpretation A freeHistory concreteHistory)
    {Value : Type uV}
    (readout : History.OccurrenceReadout concreteHistory Value) :
    History.OccurrenceReadout freeHistory Value :=
  fun occurrence => readout (interpretation.forwardOccurrence occurrence)

def pushforwardReadout
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (interpretation :
      ExactHistoryInterpretation A freeHistory concreteHistory)
    {Value : Type uV}
    (readout : History.OccurrenceReadout freeHistory Value) :
    History.OccurrenceReadout concreteHistory Value :=
  fun occurrence => readout (interpretation.backwardOccurrence occurrence)

theorem pullbackReadout_pushforwardReadout
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (interpretation :
      ExactHistoryInterpretation A freeHistory concreteHistory)
    {Value : Type uV}
    (readout : History.OccurrenceReadout freeHistory Value)
    (occurrence : History.Occurrence freeHistory) :
    interpretation.pullbackReadout
        (interpretation.pushforwardReadout readout) occurrence =
      readout occurrence := by
  change readout
      (interpretation.backwardOccurrence
        (interpretation.forwardOccurrence occurrence)) = readout occurrence
  rw [interpretation.forwardBackward]

theorem pushforwardReadout_pullbackReadout
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    {source target : PositiveConstitution P}
    {freeHistory : GeneratedHistory source target}
    {concreteHistory :
      History A.ConcreteStep (A.stateAt source) (A.stateAt target)}
    (interpretation :
      ExactHistoryInterpretation A freeHistory concreteHistory)
    {Value : Type uV}
    (readout : History.OccurrenceReadout concreteHistory Value)
    (occurrence : History.Occurrence concreteHistory) :
    interpretation.pushforwardReadout
        (interpretation.pullbackReadout readout) occurrence =
      readout occurrence := by
  change readout
      (interpretation.forwardOccurrence
        (interpretation.backwardOccurrence occurrence)) = readout occurrence
  rw [interpretation.backwardForward]


end ExactHistoryInterpretation

end StrongPerimetralTurning


namespace StrongPerimetralTurning.GeneratedOccurrencePersistence

open StrongPerimetralTurning.OccurrencePersistence

universe uValue

theorem finiteReadoutDistinctionPersists
    {Value : Type}
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P)
    (initialReadout :
      InitialFreeOccurrence P → Value)
    {sourceDepth targetDepth : Nat}
    (depth : DepthExtension sourceDepth targetDepth)
    (targetValues : FiniteFreshValues Value targetDepth)
    (first second :
      (iteratedRealization P A sourceDepth).Concrete)
    (distinguished :
      (iteratedRealization P A sourceDepth).realizeReadout
          (iteratedReadout initialReadout
            (FiniteFreshValues.take depth targetValues)) first ≠
        (iteratedRealization P A sourceDepth).realizeReadout
          (iteratedReadout initialReadout
            (FiniteFreshValues.take depth targetValues)) second) :
    (iteratedRealization P A targetDepth).realizeReadout
          (iteratedReadout initialReadout targetValues)
          ((iteratedRealization P A sourceDepth).extend
            (iteratedRealization P A targetDepth)
            depth first) ≠
      (iteratedRealization P A targetDepth).realizeReadout
          (iteratedReadout initialReadout targetValues)
          ((iteratedRealization P A sourceDepth).extend
            (iteratedRealization P A targetDepth)
            depth second) :=
  FiniteConstitutiveAlignment.Realization.realizeIteratedReadout_distinction
    initialReadout
    (iteratedRealization P A sourceDepth)
    (iteratedRealization P A targetDepth)
    depth targetValues first second distinguished

/--
The functions below attach readouts to the exact transports already produced
between perimeter positions, free occurrences, and concrete occurrences. They
compose those canonical transports directly; the historical `ExactReadoutBus`
aggregate is reconstructed only in the compatibility facade.
-/

def toConcreteReadout
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {Value : Type uValue}
    (readout : NonClosingPosition P.perimeter → Value) :
    History.Occurrence
        (A.realizeHistory (perimeterHistory P)) →
      Value :=
  fun occurrence =>
    readout
      ((exactPerimeterConcreteOccurrenceTransport P A).backward occurrence)

def toPerimeterReadout
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {Value : Type uValue}
    (readout :
      History.Occurrence
          (A.realizeHistory (perimeterHistory P)) →
        Value) :
    NonClosingPosition P.perimeter → Value :=
  fun position =>
    readout
      ((exactPerimeterConcreteOccurrenceTransport P A).forward position)

def transportConcreteReadout
    {P : CircularPresentation}
    (A B : ConcreteContinuationAlgebra P)
    {Value : Type uValue}
    (readout :
      History.Occurrence
          (A.realizeHistory (perimeterHistory P)) →
        Value) :
    History.Occurrence
        (B.realizeHistory (perimeterHistory P)) →
      Value :=
  fun occurrence =>
    readout ((concreteOccurrenceTransport P A B).backward occurrence)

theorem transportConcreteReadout_atPosition
    {P : CircularPresentation}
    (A B : ConcreteContinuationAlgebra P)
    {Value : Type uValue}
    (readout :
      History.Occurrence
          (A.realizeHistory (perimeterHistory P)) →
        Value)
    (position : NonClosingPosition P.perimeter) :
    transportConcreteReadout A B readout
        (concreteOccurrenceAt P B position) =
      readout (concreteOccurrenceAt P A position) := by
  change
    readout
        ((exactPerimeterConcreteOccurrenceTransport P A).forward
          ((exactPerimeterConcreteOccurrenceTransport P B).backward
            ((exactPerimeterConcreteOccurrenceTransport P B).forward
              position))) =
      readout
        ((exactPerimeterConcreteOccurrenceTransport P A).forward position)
  rw [(exactPerimeterConcreteOccurrenceTransport P B).forwardBackward]

theorem transportConcreteReadout_roundTrip
    {P : CircularPresentation}
    (A B : ConcreteContinuationAlgebra P)
    {Value : Type uValue}
    (readout :
      History.Occurrence
          (A.realizeHistory (perimeterHistory P)) →
        Value)
    (occurrence :
      History.Occurrence
        (A.realizeHistory (perimeterHistory P))) :
    transportConcreteReadout B A
        (transportConcreteReadout A B readout) occurrence =
      readout occurrence := by
  change
    readout
        ((concreteOccurrenceTransport P A B).backward
          ((concreteOccurrenceTransport P A B).forward occurrence)) =
      readout occurrence
  rw [(concreteOccurrenceTransport P A B).forwardBackward]

theorem transportConcreteReadout_comp
    {P : CircularPresentation}
    (A B C : ConcreteContinuationAlgebra P)
    {Value : Type uValue}
    (readout :
      History.Occurrence
          (A.realizeHistory (perimeterHistory P)) →
        Value)
    (occurrence :
      History.Occurrence
        (C.realizeHistory (perimeterHistory P))) :
    transportConcreteReadout B C
        (transportConcreteReadout A B readout) occurrence =
      transportConcreteReadout A C readout occurrence := by
  exact congrArg readout
    (concreteOccurrenceTransport_forward_comp P C B A occurrence)

theorem toPerimeterReadout_toConcreteReadout
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {Value : Type uValue}
    (readout : NonClosingPosition P.perimeter → Value)
    (position : NonClosingPosition P.perimeter) :
    toPerimeterReadout A (toConcreteReadout A readout) position =
      readout position := by
  change
    readout
      ((exactPerimeterConcreteOccurrenceTransport P A).backward
        ((exactPerimeterConcreteOccurrenceTransport P A).forward position)) =
      readout position
  rw [(exactPerimeterConcreteOccurrenceTransport P A).forwardBackward]

theorem toConcreteReadout_toPerimeterReadout
    {P : CircularPresentation}
    (A : ConcreteContinuationAlgebra P)
    {Value : Type uValue}
    (readout :
      History.Occurrence
          (A.realizeHistory (perimeterHistory P)) →
        Value)
    (occurrence :
      History.Occurrence
        (A.realizeHistory (perimeterHistory P))) :
    toConcreteReadout A (toPerimeterReadout A readout) occurrence =
      readout occurrence := by
  change
    readout
      ((exactPerimeterConcreteOccurrenceTransport P A).forward
        ((exactPerimeterConcreteOccurrenceTransport P A).backward occurrence)) =
      readout occurrence
  rw [(exactPerimeterConcreteOccurrenceTransport P A).backwardForward]

end StrongPerimetralTurning.GeneratedOccurrencePersistence


/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.History.OccurrenceReadout
#print axioms StrongPerimetralTurning.perimeterReadout
#print axioms StrongPerimetralTurning.occurrenceReadoutOfPerimeter
#print axioms StrongPerimetralTurning.occurrenceReadoutOfPerimeter_perimeterReadout
#print axioms StrongPerimetralTurning.perimeterReadout_occurrenceReadoutOfPerimeter
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation.pullbackReadout
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation.pushforwardReadout
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation.pullbackReadout_pushforwardReadout
#print axioms StrongPerimetralTurning.ExactHistoryInterpretation.pushforwardReadout_pullbackReadout
#print axioms StrongPerimetralTurning.OccurrencePersistence.extendReadout
#print axioms StrongPerimetralTurning.OccurrencePersistence.extendReadout_old
#print axioms StrongPerimetralTurning.OccurrencePersistence.extendReadout_fresh
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteFreshValues
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteFreshValues.take
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteFreshValues.take_refl
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteFreshValues.take_trans
#print axioms StrongPerimetralTurning.OccurrencePersistence.iteratedReadout
#print axioms StrongPerimetralTurning.OccurrencePersistence.iteratedReadout_previous
#print axioms StrongPerimetralTurning.OccurrencePersistence.iteratedReadout_fresh
#print axioms StrongPerimetralTurning.OccurrencePersistence.iteratedReadout_embedFrom
#print axioms StrongPerimetralTurning.OccurrencePersistence.iteratedReadout_take_witness_independent
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteFreshValues.eq_of_iteratedReadout_eq
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteFreshValues.take_witness_independent
#print axioms StrongPerimetralTurning.OccurrencePersistence.iteratedReadout_distinction
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteConstitutiveAlignment.Realization.realizeReadout
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteConstitutiveAlignment.Realization.realizeReadout_atIndex
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteConstitutiveAlignment.Realization.transportReadout
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteConstitutiveAlignment.Realization.transportReadout_atIndex
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteConstitutiveAlignment.Realization.transportReadout_roundTrip
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteConstitutiveAlignment.Realization.transportReadout_comp
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteConstitutiveAlignment.Realization.realizeIteratedReadout_extend
#print axioms StrongPerimetralTurning.OccurrencePersistence.FiniteConstitutiveAlignment.Realization.realizeIteratedReadout_distinction
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.finiteReadoutDistinctionPersists
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.toConcreteReadout
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.toPerimeterReadout
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.transportConcreteReadout
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.transportConcreteReadout_atPosition
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.transportConcreteReadout_roundTrip
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.transportConcreteReadout_comp
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.toPerimeterReadout_toConcreteReadout
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.toConcreteReadout_toPerimeterReadout
/- AXIOM_AUDIT_END -/
