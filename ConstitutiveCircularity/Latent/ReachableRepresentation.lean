import ConstitutiveCircularity.Latent.BehavioralMinimality
import ConstitutiveCircularity.Latent.Refinement

/-! Reachability is eliminated into an actually constructed covered terminal source. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {realization : ExactRealization contract Memory}
variable {dynamics : NeuralDynamics coverage ModelInput Latent}

structure ReachedSource
    (refinement : Refinement coverage realization dynamics)
    (latent : Latent) where
  terminal : CoveredSource coverage
  abstract_exact : refinement.abstract latent = realization.project terminal.1

def Refinement.represent
    (refinement : Refinement coverage realization dynamics)
    {latent : Latent}
    (reachable : ReachableLatent coverage dynamics latent) :
    ReachedSource refinement latent :=
  match reachable with
  | .seed covered =>
      { terminal := covered
        abstract_exact := refinement.initial_exact covered }
  | .step prior input =>
      let represented := refinement.represent prior
      let terminal := coverage.nextCovered represented.terminal input
      { terminal := terminal
        abstract_exact := by
          calc
            refinement.abstract (dynamics.predict _ input) =
                realization.reduced.next (refinement.abstract _) input :=
              refinement.predict_exact _ prior input
            _ = realization.reduced.next
                  (realization.project represented.terminal.1) input :=
              congrArg (fun memory => realization.reduced.next memory input)
                represented.abstract_exact
            _ = realization.project
                  (contract.next represented.terminal.1 input) :=
              (realization.next_exact represented.terminal.1 input).symm
            _ = realization.project terminal.1 :=
              congrArg realization.project
                (coverage.next_exact represented.terminal input).symm }

theorem Refinement.reachable_fibers_exact
    (minimality : BehavioralMinimality contract Memory)
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (refinement : Refinement coverage minimality.realization dynamics)
    {left right : Latent}
    (leftReachable : ReachableLatent coverage dynamics left)
    (rightReachable : ReachableLatent coverage dynamics right) :
    refinement.abstract left = refinement.abstract right ↔
      FutureEquivalent contract
        (refinement.represent leftReachable).terminal.1
        (refinement.represent rightReachable).terminal.1 := by
  constructor
  · intro same
    apply (minimality.fibers_exact _ _).1
    calc
      minimality.realization.project
          (refinement.represent leftReachable).terminal.1 =
        refinement.abstract left :=
      (refinement.represent leftReachable).abstract_exact.symm
      _ = refinement.abstract right := same
      _ = minimality.realization.project
          (refinement.represent rightReachable).terminal.1 :=
        (refinement.represent rightReachable).abstract_exact
  · intro equivalent
    calc
      refinement.abstract left =
          minimality.realization.project
            (refinement.represent leftReachable).terminal.1 :=
        (refinement.represent leftReachable).abstract_exact
      _ = minimality.realization.project
            (refinement.represent rightReachable).terminal.1 :=
        (minimality.fibers_exact _ _).2 equivalent
      _ = refinement.abstract right :=
        (refinement.represent rightReachable).abstract_exact.symm

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ReachedSource
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.represent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.reachable_fibers_exact
/- AXIOM_AUDIT_END -/
