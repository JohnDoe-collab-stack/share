import ConstitutiveCircularity.Theory.Contextual.RuleRegime

/-!
# Positive contextual signatures

The signature positively enumerates base types and dependent type-family
symbols.  Every parameter position of a family records the base type expected
for the term occupying that position.
-/

structure ContextualSignature where
  baseTypeCount : Nat
  typeFamilyCount : Nat
  typeFamilyArity : Fin typeFamilyCount → Nat
  typeFamilyParameterBase :
    (symbol : Fin typeFamilyCount) →
      Fin (typeFamilyArity symbol) → Fin baseTypeCount
  ruleRegime : RuleRegime

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualSignature
/- AXIOM_AUDIT_END -/
