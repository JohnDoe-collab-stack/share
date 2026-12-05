/-!
# Finitary contextual rule regimes

A rule regime records, by positive executable flags, the fixed families of
rules available to a contextual signature.  It does not receive an arbitrary
host predicate.
-/

structure RuleRegime where
  contextFormation : Bool
  typeFormation : Bool
  termTyping : Bool
  typeEquality : Bool
  termEquality : Bool
  beta : Bool
  congruence : Bool
  reflexivity : Bool
  symmetry : Bool
  transitivity : Bool

structure RuleRegimeExtension (source target : RuleRegime) where
  contextFormation : source.contextFormation = true →
    target.contextFormation = true
  typeFormation : source.typeFormation = true →
    target.typeFormation = true
  termTyping : source.termTyping = true → target.termTyping = true
  typeEquality : source.typeEquality = true → target.typeEquality = true
  termEquality : source.termEquality = true → target.termEquality = true
  beta : source.beta = true → target.beta = true
  congruence : source.congruence = true → target.congruence = true
  reflexivity : source.reflexivity = true → target.reflexivity = true
  symmetry : source.symmetry = true → target.symmetry = true
  transitivity : source.transitivity = true → target.transitivity = true

namespace RuleRegimeExtension

theorem identity (regime : RuleRegime) : RuleRegimeExtension regime regime where
  contextFormation := id
  typeFormation := id
  termTyping := id
  typeEquality := id
  termEquality := id
  beta := id
  congruence := id
  reflexivity := id
  symmetry := id
  transitivity := id

theorem compose
    {first middle last : RuleRegime}
    (left : RuleRegimeExtension first middle)
    (right : RuleRegimeExtension middle last) :
    RuleRegimeExtension first last where
  contextFormation := fun enabled => right.contextFormation
    (left.contextFormation enabled)
  typeFormation := fun enabled => right.typeFormation
    (left.typeFormation enabled)
  termTyping := fun enabled => right.termTyping (left.termTyping enabled)
  typeEquality := fun enabled => right.typeEquality (left.typeEquality enabled)
  termEquality := fun enabled => right.termEquality (left.termEquality enabled)
  beta := fun enabled => right.beta (left.beta enabled)
  congruence := fun enabled => right.congruence (left.congruence enabled)
  reflexivity := fun enabled => right.reflexivity (left.reflexivity enabled)
  symmetry := fun enabled => right.symmetry (left.symmetry enabled)
  transitivity := fun enabled => right.transitivity (left.transitivity enabled)

end RuleRegimeExtension

/- AXIOM_AUDIT_BEGIN -/
#print axioms RuleRegime
#print axioms RuleRegimeExtension
#print axioms RuleRegimeExtension.identity
#print axioms RuleRegimeExtension.compose
/- AXIOM_AUDIT_END -/
