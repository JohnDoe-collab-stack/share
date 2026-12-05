import ConstitutiveCircularity.Search.Constitutive.OperationalInterface
import ConstitutiveCircularity.Foundation.History

/-!
# Generic traversal of constituted states

Generated steps and discovered local relations remain separate.  Exploration
retains failure, while a discovered history stores the actual local relation
returned at every reached target.
-/

namespace ConstitutiveSearch

open StrongPerimetralTurning

namespace ConstitutiveOperationalInterface

universe u

abbrev LocalDiscovery (I : ConstitutiveOperationalInterface.{u})
    (operational : I.OperationalState) :=
  Sigma fun endpoints : I.LocalState operational × I.LocalState operational =>
    I.OperationalRelation operational endpoints.1 endpoints.2

structure Exploration (I : ConstitutiveOperationalInterface.{u})
    (operational : I.OperationalState) where
  result : Option (I.LocalDiscovery operational)
  tested : List I.Candidate
  attempts : Nat

def explore (I : ConstitutiveOperationalInterface.{u})
    (operational : I.OperationalState) :
    List I.Candidate → I.Exploration operational
  | [] => ⟨none, [], 0⟩
  | candidate :: rest =>
    match I.discover operational candidate with
    | some relation => ⟨some relation, [candidate], 1⟩
    | none =>
      let tail := I.explore operational rest
      ⟨tail.result, candidate :: tail.tested, tail.attempts + 1⟩

theorem explore_tested (I : ConstitutiveOperationalInterface.{u})
    (operational : I.OperationalState) (candidates : List I.Candidate) :
    (I.explore operational candidates).tested.length =
      (I.explore operational candidates).attempts := by
  induction candidates with
  | nil => rfl
  | cons candidate rest ih =>
    unfold explore
    split
    · rfl
    · exact congrArg (fun n => n + 1) ih

def discoverState (I : ConstitutiveOperationalInterface.{u})
    (target : I.ConstitutiveState) : I.Exploration (I.realize target) :=
  let operational := I.realize target
  I.explore operational (I.extract operational)

def produceHistory (I : ConstitutiveOperationalInterface.{u})
    (source : I.ConstitutiveState) : Nat →
    Sigma fun target => History I.ConstitutiveGenerator source target
  | 0 => ⟨source, .root⟩
  | count + 1 =>
    let prior := I.produceHistory source count
    let next := I.generate prior.1
    ⟨next.1, .extend prior.2 next.2⟩

inductive DiscoveredHistory (I : ConstitutiveOperationalInterface.{u}) :
    {source target : I.ConstitutiveState} →
    History I.ConstitutiveGenerator source target → Type u where
  | root {source} : DiscoveredHistory I (.root (a := source))
  | extend {source middle target}
      {prior : History I.ConstitutiveGenerator source middle}
      (step : I.ConstitutiveGenerator middle target)
      (previous : DiscoveredHistory I prior)
      (relation : I.LocalDiscovery (I.realize target))
      (found : (I.discoverState target).result = some relation) :
      DiscoveredHistory I (.extend prior step)

def discoverHistory (I : ConstitutiveOperationalInterface.{u})
    {source target : I.ConstitutiveState}
    (history : History I.ConstitutiveGenerator source target) :
    Option (I.DiscoveredHistory history) :=
  match history with
  | .root => some .root
  | .extend prior step =>
    match I.discoverHistory prior with
    | none => none
    | some previous =>
      match found : (I.discoverState target).result with
      | none => none
      | some relation => some (.extend step previous relation found)
termination_by structural history

theorem discoverHistory_failure (I : ConstitutiveOperationalInterface.{u})
    {source middle target : I.ConstitutiveState}
    (prior : History I.ConstitutiveGenerator source middle)
    (step : I.ConstitutiveGenerator middle target)
    (failed : (I.discoverState target).result = none) :
    I.discoverHistory (.extend prior step) = none := by
  unfold discoverHistory
  split
  · rfl
  · split
    · rfl
    · rename_i relation found
      rw [failed] at found
      cases found

end ConstitutiveOperationalInterface
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.LocalDiscovery
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.Exploration
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.explore
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.explore_tested
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.discoverState
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.produceHistory
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.DiscoveredHistory
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.discoverHistory
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface.discoverHistory_failure
/- AXIOM_AUDIT_END -/
