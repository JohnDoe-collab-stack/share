import ConstitutiveCircularity.Latent.ContractAlignment
import ConstitutiveCircularity.Latent.FiniteCertificate

/-!
# Finite certificates for exact constitutive alignment

This module joins an exact latent refinement to the already constructive finite
closure certificate.  Membership in the checked transition table is rebuilt as
positive data, so every reachable latent and every action receives an explicit
prediction receipt whose output is exact for the reduced contract.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

def PositiveMem.map
    {alpha beta : Type u}
    {value : alpha}
    {values : List alpha}
    (mapValue : alpha → beta) :
    PositiveMem value values →
      PositiveMem (mapValue value) (values.map mapValue)
  | .head rest => .head (rest.map mapValue)
  | .tail current prior => .tail (mapValue current) (PositiveMem.map mapValue prior)

def PositiveMem.appendLeft
    {alpha : Type u}
    {value : alpha}
    {left right : List alpha} :
    PositiveMem value left → PositiveMem value (left ++ right)
  | .head rest => .head (rest ++ right)
  | .tail current prior => .tail current (PositiveMem.appendLeft prior)

def PositiveMem.appendRight
    {alpha : Type u}
    {value : alpha} :
    (left : List alpha) →
    {right : List alpha} →
    PositiveMem value right → PositiveMem value (left ++ right)
  | [], _, member => member
  | List.cons current rest, _, member =>
      .tail current (PositiveMem.appendRight rest member)

def positiveTransitionPairsIntro
    {latent : Latent}
    {input : Input} :
    {latents : List Latent} →
    {actions : List Input} →
    PositiveMem latent latents →
    PositiveMem input actions →
    PositiveMem (latent, input) (transitionPairs latents actions)
  | [], _, latentMember, _ => nomatch latentMember
  | _ :: _, _, .head _, inputMember =>
      PositiveMem.appendLeft
        (PositiveMem.map (fun action => (latent, action)) inputMember)
  | current :: _, actions, .tail _ prior, inputMember =>
      PositiveMem.appendRight (actions.map (fun action => (current, action)))
        (positiveTransitionPairsIntro prior inputMember)

/-- Exact alignment together with a constructive enumeration and a receipt for
every checked reachable transition. -/
structure FiniteExactAlignmentCertificate
    (realization : ExactRealization contract Memory)
    (dynamics : NeuralDynamics coverage ModelInput Latent) : Type u where
  refinement : Refinement coverage realization dynamics
  finite : FiniteCertificate dynamics
  reachableEnumerated :
    (latent : Latent) →
    ReachableLatent coverage dynamics latent →
    PositiveMem latent finite.closure.allReachableLatents
  actionEnumerated :
    (input : Input) → PositiveMem input finite.closure.actions.values

def FiniteExactAlignmentCertificate.checkedPairMember
    {realization : ExactRealization contract Memory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (certificate : FiniteExactAlignmentCertificate realization dynamics)
    (latent : Latent)
    (reachable : ReachableLatent coverage dynamics latent)
    (input : Input) :
    PositiveMem (latent, input) certificate.finite.checkedPairs :=
  positiveTransitionPairsIntro
    (certificate.reachableEnumerated latent reachable)
    (certificate.actionEnumerated input)

def FiniteExactAlignmentCertificate.receiptForReachable
    {realization : ExactRealization contract Memory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (certificate : FiniteExactAlignmentCertificate realization dynamics)
    (latent : Latent)
    (reachable : ReachableLatent coverage dynamics latent)
    (input : Input) :
    PredictionReceipt dynamics certificate.finite.closure.actions.values latent input :=
  certificate.finite.receipt latent input
    (certificate.checkedPairMember latent reachable input)

theorem FiniteExactAlignmentCertificate.checkedPairExact
    {realization : ExactRealization contract Memory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (certificate : FiniteExactAlignmentCertificate realization dynamics)
    (latent : Latent)
    (input : Input)
    (member : PositiveMem (latent, input) certificate.finite.checkedPairs) :
    certificate.refinement.abstract
        (certificate.finite.receipt latent input member).output =
      realization.reduced.next
        (certificate.refinement.abstract latent) input := by
  rw [certificate.finite.receipt_exact latent input member]
  exact certificate.refinement.predict_exact latent
    (certificate.finite.closure.list_sound latent
      (positiveTransitionPairsLeft
        certificate.finite.closure.allReachableLatents
        certificate.finite.closure.actions.values member))
    input

theorem FiniteExactAlignmentCertificate.reachablePairExact
    {realization : ExactRealization contract Memory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (certificate : FiniteExactAlignmentCertificate realization dynamics)
    (latent : Latent)
    (reachable : ReachableLatent coverage dynamics latent)
    (input : Input) :
    certificate.refinement.abstract
        (certificate.receiptForReachable latent reachable input).output =
      realization.reduced.next
        (certificate.refinement.abstract latent) input := by
  unfold FiniteExactAlignmentCertificate.receiptForReachable
  rw [certificate.finite.receipt_exact latent input
    (certificate.checkedPairMember latent reachable input)]
  exact certificate.refinement.predict_exact latent reachable input

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.PositiveMem.map
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.PositiveMem.appendLeft
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.PositiveMem.appendRight
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.positiveTransitionPairsIntro
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteExactAlignmentCertificate
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteExactAlignmentCertificate.checkedPairMember
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteExactAlignmentCertificate.receiptForReachable
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteExactAlignmentCertificate.checkedPairExact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteExactAlignmentCertificate.reachablePairExact
/- AXIOM_AUDIT_END -/
