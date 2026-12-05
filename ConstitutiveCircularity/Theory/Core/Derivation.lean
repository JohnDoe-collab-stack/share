import ConstitutiveCircularity.Theory.Core.CheckedRuleSystem

/-!
# Finitary derivations

Derivations are indexed by their exact conclusion.  An application consumes a
checked rule and one derivation for every premise, in the rule's list order.
-/

namespace CheckedRuleSystem

variable {Judgment : Type} (system : CheckedRuleSystem Judgment)

mutual
  inductive DerivationList : List Judgment → Type
    | nil : DerivationList []
    | cons {head : Judgment} {tail : List Judgment} :
        Derivation head → DerivationList tail →
          DerivationList (head :: tail)

  inductive Derivation : Judgment → Type
    | apply (rule : system.Rule) :
        DerivationList (system.premises rule) →
          Derivation (system.conclusion rule)
end

structure CheckedDerivation : Type where
  judgment : Judgment
  derivation : system.Derivation judgment

structure CheckedDerivationList : Type where
  judgments : List Judgment
  derivations : system.DerivationList judgments

def DerivationList.transport {left right : List Judgment}
    (exact : left = right) :
    system.DerivationList left → system.DerivationList right :=
  exact ▸ id

def DerivationList.append {left right : List Judgment}
    (leftDerivations : system.DerivationList left)
    (rightDerivations : system.DerivationList right) :
    system.DerivationList (left ++ right) :=
  match leftDerivations with
  | .nil => rightDerivations
  | .cons head tail => .cons head (tail.append rightDerivations)

def DerivationList.leftOfAppend :
    {left right : List Judgment} →
      system.DerivationList (left ++ right) → system.DerivationList left
  | [], _, _ => .nil
  | _ :: _, _, .cons head tail =>
      .cons head (DerivationList.leftOfAppend tail)

def DerivationList.rightOfAppend :
    {left right : List Judgment} →
      system.DerivationList (left ++ right) → system.DerivationList right
  | [], _, derivations => derivations
  | _ :: _, _, .cons _ tail => DerivationList.rightOfAppend tail

theorem DerivationList.append_leftOfAppend_rightOfAppend
    {left right : List Judgment}
    (derivations : system.DerivationList (left ++ right)) :
    DerivationList.append (system := system)
        (DerivationList.leftOfAppend (system := system) derivations)
        (DerivationList.rightOfAppend (system := system) derivations) =
      derivations := by
  induction left with
  | nil => rfl
  | cons _ _ inductionHypothesis =>
      cases derivations with
      | cons head tail =>
          exact congrArg
            (fun remaining => DerivationList.cons head remaining)
            (inductionHypothesis tail)

end CheckedRuleSystem

/- AXIOM_AUDIT_BEGIN -/
#print axioms CheckedRuleSystem.DerivationList
#print axioms CheckedRuleSystem.Derivation
#print axioms CheckedRuleSystem.CheckedDerivation
#print axioms CheckedRuleSystem.CheckedDerivationList
#print axioms CheckedRuleSystem.DerivationList.transport
#print axioms CheckedRuleSystem.DerivationList.append
#print axioms CheckedRuleSystem.DerivationList.leftOfAppend
#print axioms CheckedRuleSystem.DerivationList.rightOfAppend
#print axioms CheckedRuleSystem.DerivationList.append_leftOfAppend_rightOfAppend
/- AXIOM_AUDIT_END -/
