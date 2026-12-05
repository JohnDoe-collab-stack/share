import ConstitutiveCircularity.Theory.Core.TheoryMorphism

/-!
# Derivational conservativity interface

A conservative translation transports every source derivation forward and
reflects every target derivation whose conclusion is the transported source
judgment.  Reflection is quantified over arbitrary target derivations, rather
than only over derivations already known to be encoded.
-/

structure ConservativeTranslation
    {SourceJudgment TargetJudgment : Type}
    (Source : CheckedRuleSystem SourceJudgment)
    (Target : CheckedRuleSystem TargetJudgment) : Type where
  forward : TheoryMorphism Source Target
  reflectDerivation :
    {judgment : SourceJudgment} →
      Target.Derivation (forward.mapJudgment judgment) →
        Source.Derivation judgment

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConservativeTranslation
/- AXIOM_AUDIT_END -/
