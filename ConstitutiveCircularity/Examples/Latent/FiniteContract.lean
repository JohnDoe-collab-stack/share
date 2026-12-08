import ConstitutiveCircularity.Latent.EffectiveBehavioralQuotient

/-!
# Finite constitutive latent example: contract and effective quotient

The first Boolean is the observable contract memory.  The second Boolean is
an actually evolving source detail that every finite contract outcome forgets.
The resulting quotient is therefore finite, executable, and nontrivial.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Examples.Latent

open ConstitutiveSearch
open ConstitutiveSearch.ConstitutiveReconstruction
open ConstitutiveSearch.ContinuationSignatures
open ConstitutiveSearch.ContinuationSignatures.Latent

def finiteXor (memory input : Bool) : Bool :=
  if input then !memory else memory

def finiteNext (source : Bool × Bool) (input : Bool) : Bool × Bool :=
  (finiteXor source.1 input, !source.2)

def finitePositiveContract : FutureContract (Bool × Bool) Bool Bool Bool where
  next := finiteNext
  event := fun _source input => input
  read := Prod.fst
  Allow := fun _source _input => Unit
  decision := fun _source _input => .inl ()

theorem finiteOutcome_eq_of_memory_eq
    (left right : Bool × Bool)
    (sameMemory : left.1 = right.1)
    (requests : List Bool) :
    finitePositiveContract.outcome left requests =
      finitePositiveContract.outcome right requests := by
  induction requests generalizing left right with
  | nil =>
      exact congrArg Outcome.stop sameMemory
  | cons input rest inductionHypothesis =>
      change Outcome.step left.1 true input _ =
        Outcome.step right.1 true input _
      rw [sameMemory]
      apply congrArg (Outcome.step right.1 true input)
      apply inductionHypothesis
      exact congrArg (fun memory => finiteXor memory input) sameMemory

theorem finiteFutureEquivalent_iff
    (left right : Bool × Bool) :
    FutureEquivalent finitePositiveContract left right ↔
      left.1 = right.1 := by
  constructor
  · intro same
    exact same.read
  · intro same requests
    exact finiteOutcome_eq_of_memory_eq left right same requests

theorem finiteHiddenSourcesDistinct (memory : Bool) :
    (memory, false) ≠ (memory, true) := by
  intro same
  have impossible := congrArg Prod.snd same
  cases impossible

theorem finiteHiddenSourcesEquivalent (memory : Bool) :
    FutureEquivalent finitePositiveContract
      (memory, false) (memory, true) :=
  (finiteFutureEquivalent_iff (memory, false) (memory, true)).2 rfl

theorem finiteTrueProjectedMemory (memory hidden : Bool) :
    (finitePositiveContract.next (memory, hidden) true).1 = !memory :=
  rfl

theorem finiteTrueChangesProjectedMemory (memory hidden : Bool) :
    (finitePositiveContract.next (memory, hidden) true).1 ≠ memory := by
  cases memory <;> intro same <;> cases same

theorem finiteTransitionChangesHidden
    (memory hidden input : Bool) :
    (finitePositiveContract.next (memory, hidden) input).2 ≠ hidden := by
  cases hidden <;> intro same <;> cases same

def finiteFutureBasis : FiniteFutureBasis finitePositiveContract where
  tests := [[]]
  complete := by
    intro left right agree requests
    apply finiteOutcome_eq_of_memory_eq left right
    exact congrArg Outcome.read (agree [] (.head _))

def finiteSignatureOfMemory (memory : Bool) : List (Outcome Bool Bool) :=
  [.stop memory]

def finiteBehavioralPresentation :
    BehavioralPresentation finitePositiveContract Bool where
  basis := finiteFutureBasis
  project := Prod.fst
  next := finiteXor
  event := fun _memory input => input
  read := id
  next_exact := fun _source _input => rfl
  event_exact := fun _source _input => rfl
  read_exact := fun _source => rfl
  signatureOfMemory := finiteSignatureOfMemory
  signature_project := fun _source => rfl
  signature_injective := by
    intro left right same
    change ([Outcome.stop left] : List (Outcome Bool Bool)) =
      [Outcome.stop right] at same
    have sameHead := congrArg List.head? same
    change some (Outcome.stop left) = some (Outcome.stop right) at sameHead
    exact congrArg Outcome.read (Option.some.inj sameHead)

def finiteAdmissionPresentation :
    AdmissionPresentation finiteBehavioralPresentation where
  Allow := fun _memory _input => Unit
  decision := fun _memory _input => .inl ()
  transport := fun _source _input => ExactTypeTransport.reflexive Unit

def finiteBehavioralMinimality :
    BehavioralMinimality finitePositiveContract Bool where
  behavior := finiteBehavioralPresentation
  admission := finiteAdmissionPresentation

def finiteCoverage : Coverage finitePositiveContract where
  Covered := fun _source => Unit
  nextCovered := fun covered input =>
    ⟨finitePositiveContract.next covered.1 input, ()⟩
  next_exact := fun _covered _input => rfl

def finiteCoveredSource (source : Bool × Bool) :
    CoveredSource finiteCoverage :=
  ⟨source, ()⟩

def finiteCoveredExactMemory :
    CoveredExactMemory finiteCoverage finiteBehavioralMinimality.realization where
  coverMemory := fun memory =>
    ⟨finiteCoveredSource (memory, false), rfl⟩

def finiteCoveredContractMemory :
    CoveredContractMemory finiteCoverage Bool where
  minimality := finiteBehavioralMinimality
  covered := finiteCoveredExactMemory

def finiteEffectiveBehavioralQuotient :
    EffectiveQuotientPresentation
      (Bool × Bool)
      (BehavioralFiberRelation finiteBehavioralMinimality)
      Bool :=
  finiteCoveredContractMemory.effectiveBehavioralQuotient

theorem finiteCanonicalize
    (memory hidden : Bool) :
    finiteEffectiveBehavioralQuotient.canonicalize (memory, hidden) =
      (memory, false) :=
  rfl

theorem finiteEffectiveQuotient_collapsesHidden (memory : Bool) :
    finiteEffectiveBehavioralQuotient.normalize (memory, false) =
      finiteEffectiveBehavioralQuotient.normalize (memory, true) :=
  rfl

theorem finiteEffectiveQuotient_separatesMemories :
    finiteEffectiveBehavioralQuotient.normalize (false, false) ≠
      finiteEffectiveBehavioralQuotient.normalize (true, false) := by
  intro same
  cases same

def finiteInvariantNegation :
    ClassInvariantMap
      (BehavioralFiberRelation finiteBehavioralMinimality)
      Bool where
  map := fun source => !source.1
  respects := by
    intro left right related
    exact congrArg (fun memory => !memory) related.sameMemory

theorem finiteInvariantNegation_nonconstant :
    finiteInvariantNegation.map (false, false) ≠
      finiteInvariantNegation.map (true, false) := by
  intro same
  cases same

def finiteNegationFactorization :
    PointwiseQuotientFactorization
      finiteEffectiveBehavioralQuotient
      finiteInvariantNegation :=
  PointwiseQuotientFactorization.canonical
    finiteEffectiveBehavioralQuotient finiteInvariantNegation

theorem finiteNegationFactorization_factor (memory : Bool) :
    finiteNegationFactorization.factor memory = !memory :=
  rfl

theorem finiteNegationFactorization_commutes (source : Bool × Bool) :
    finiteNegationFactorization.factor
        (finiteEffectiveBehavioralQuotient.normalize source) =
      finiteInvariantNegation.map source :=
  finiteNegationFactorization.commutes source

theorem finiteNegationFactorization_uniqueAt
    (candidate : PointwiseQuotientFactorization
      finiteEffectiveBehavioralQuotient finiteInvariantNegation)
    (memory : Bool) :
    candidate.factor memory = finiteNegationFactorization.factor memory :=
  PointwiseQuotientFactorization.uniqueAt
    finiteEffectiveBehavioralQuotient finiteInvariantNegation candidate memory

end ConstitutiveCircularity.Examples.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Examples.Latent.finiteXor
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNext
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveContract
#print axioms ConstitutiveCircularity.Examples.Latent.finiteOutcome_eq_of_memory_eq
#print axioms ConstitutiveCircularity.Examples.Latent.finiteFutureEquivalent_iff
#print axioms ConstitutiveCircularity.Examples.Latent.finiteHiddenSourcesDistinct
#print axioms ConstitutiveCircularity.Examples.Latent.finiteHiddenSourcesEquivalent
#print axioms ConstitutiveCircularity.Examples.Latent.finiteTrueProjectedMemory
#print axioms ConstitutiveCircularity.Examples.Latent.finiteTrueChangesProjectedMemory
#print axioms ConstitutiveCircularity.Examples.Latent.finiteTransitionChangesHidden
#print axioms ConstitutiveCircularity.Examples.Latent.finiteFutureBasis
#print axioms ConstitutiveCircularity.Examples.Latent.finiteSignatureOfMemory
#print axioms ConstitutiveCircularity.Examples.Latent.finiteBehavioralPresentation
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionPresentation
#print axioms ConstitutiveCircularity.Examples.Latent.finiteBehavioralMinimality
#print axioms ConstitutiveCircularity.Examples.Latent.finiteCoverage
#print axioms ConstitutiveCircularity.Examples.Latent.finiteCoveredSource
#print axioms ConstitutiveCircularity.Examples.Latent.finiteCoveredExactMemory
#print axioms ConstitutiveCircularity.Examples.Latent.finiteCoveredContractMemory
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEffectiveBehavioralQuotient
#print axioms ConstitutiveCircularity.Examples.Latent.finiteCanonicalize
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEffectiveQuotient_collapsesHidden
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEffectiveQuotient_separatesMemories
#print axioms ConstitutiveCircularity.Examples.Latent.finiteInvariantNegation
#print axioms ConstitutiveCircularity.Examples.Latent.finiteInvariantNegation_nonconstant
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNegationFactorization
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNegationFactorization_factor
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNegationFactorization_commutes
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNegationFactorization_uniqueAt
/- AXIOM_AUDIT_END -/
