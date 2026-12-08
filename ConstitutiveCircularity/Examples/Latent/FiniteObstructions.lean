import ConstitutiveCircularity.Continuation.RepresentationNecessity
import ConstitutiveCircularity.Latent.ModelInputSufficiency
import ConstitutiveCircularity.Examples.Latent.FiniteRefinements

/-!
# Finite constitutive latent example: explicit obstructions

The first obstruction rejects a model input that erases a produced behavioral
separator.  The second uses a separate finite contract to show that equal
finite outcomes do not suffice when dependent admission types are not exactly
transportable.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Examples.Latent

open ConstitutiveSearch
open ConstitutiveSearch.ContinuationSignatures
open ConstitutiveSearch.ContinuationSignatures.Latent

def finiteCollidingDynamics :
    NeuralDynamics finiteCoverage Unit Bool where
  modelInput := fun _source => ()
  encode := fun _unit => false
  predict := finiteXor

def finiteBehavioralSeparator :
    FutureSeparator finitePositiveContract (false, false) (true, false) where
  requests := []
  different := by
    intro same
    have impossible := congrArg Outcome.read same
    cases impossible

theorem finiteCollidingInputsEqual :
    finiteCollidingDynamics.modelInput (false, false) =
      finiteCollidingDynamics.modelInput (true, false) :=
  rfl

theorem finiteNoRefinementOfInputCollision :
    Refinement finiteCoverage finiteBehavioralMinimality.realization
      finiteCollidingDynamics → False :=
  no_refinement_of_input_collision
    finiteBehavioralMinimality
    (finiteCoveredSource (false, false))
    (finiteCoveredSource (true, false))
    finiteCollidingInputsEqual
    finiteBehavioralSeparator.not_equivalent

def finiteAdmissionAllow (source : Bool) (_input : Unit) : Type :=
  match source with
  | false => Unit
  | true => Bool

def finiteAdmissionDecision (source : Bool) (input : Unit) :
    PSum (finiteAdmissionAllow source input)
      (finiteAdmissionAllow source input → False) :=
  match source with
  | false => .inl ()
  | true => .inl false

def finiteAdmissionContract : FutureContract Bool Unit Unit Unit where
  next := fun source _input => source
  event := fun _source _input => ()
  read := fun _source => ()
  Allow := finiteAdmissionAllow
  decision := finiteAdmissionDecision

theorem finiteAdmissionFutureEquivalent :
    FutureEquivalent finiteAdmissionContract false true := by
  intro requests
  induction requests with
  | nil => rfl
  | cons input rest inductionHypothesis =>
      change Outcome.step () true () _ = Outcome.step () true () _
      exact congrArg (Outcome.step () true ()) inductionHypothesis

theorem finiteNoExactTypeTransportUnitBool :
    ExactTypeTransport Unit Bool → False := by
  intro transport
  have sameBackward : transport.backward false = transport.backward true := by
    cases transport.backward false
    cases transport.backward true
    rfl
  have falseEqualsTrue : false = true := by
    calc
      false = transport.forward (transport.backward false) :=
        (transport.backwardForward false).symm
      _ = transport.forward (transport.backward true) :=
        congrArg transport.forward sameBackward
      _ = true := transport.backwardForward true
  cases falseEqualsTrue

def finiteAdmissionWitnessSeparator :
    AdmissionWitnessSeparator finiteAdmissionContract false true where
  input := ()
  incompatible := finiteNoExactTypeTransportUnitBool

theorem finiteAdmissionExactRepresentationNecessity :
    ExactRepresentationNecessity finiteAdmissionContract false true :=
  finiteAdmissionWitnessSeparator.exactRepresentationNecessity

theorem finiteAdmissionMemoriesDistinct
    {Memory : Type}
    (realization : ExactRealization finiteAdmissionContract Memory) :
    realization.project false ≠ realization.project true :=
  finiteAdmissionExactRepresentationNecessity Memory realization

theorem finiteAdmissionNoBehavioralMinimality
    (Memory : Type) :
    BehavioralMinimality finiteAdmissionContract Memory → False := by
  intro minimality
  have sameMemory :
      minimality.realization.project false =
        minimality.realization.project true :=
    (minimality.fibers_exact false true).2 finiteAdmissionFutureEquivalent
  exact
    (finiteAdmissionMemoriesDistinct minimality.realization) sameMemory

end ConstitutiveCircularity.Examples.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Examples.Latent.finiteCollidingDynamics
#print axioms ConstitutiveCircularity.Examples.Latent.finiteBehavioralSeparator
#print axioms ConstitutiveCircularity.Examples.Latent.finiteCollidingInputsEqual
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNoRefinementOfInputCollision
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionAllow
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionDecision
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionContract
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionFutureEquivalent
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNoExactTypeTransportUnitBool
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionWitnessSeparator
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionExactRepresentationNecessity
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionMemoriesDistinct
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionNoBehavioralMinimality
/- AXIOM_AUDIT_END -/
