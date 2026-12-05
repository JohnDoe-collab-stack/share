import ConstitutiveCircularity.Theory.Contextual.RuleCode

/-!
# Positive contextual formation

Formation is constructed only by derivations of the checked contextual rule
system already received.  No parallel proof authority is introduced.
-/

structure ContextualFormationConstruction
    {signature : ContextualSignature}
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {SubstitutionCode : ContextCode → ContextCode → Type}
    (operations :
      ContextualOperations
        signature ContextCode TypeCode TermCode SubstitutionCode)
    (judgments :
      ContextualJudgmentSignature ContextCode TypeCode TermCode)
    (ruleSystem : CheckedRuleSystem judgments.Judgment) where
  emptyContextFormation :
    ruleSystem.Derivation
      (judgments.wellFormedContext operations.emptyContext)
  extendContextFormation :
    {context : ContextCode} → {type : TypeCode context} →
      ruleSystem.Derivation (judgments.wellFormedContext context) →
      ruleSystem.Derivation (judgments.wellFormedType context type) →
        ruleSystem.Derivation
          (judgments.wellFormedContext
            (operations.extendContext context type))

def rawContextualFormationConstruction
    (signature : ContextualSignature)
    (contextFormationEnabled :
      signature.ruleRegime.contextFormation = true) :
    ContextualFormationConstruction
      (rawContextualOperations signature)
      (rawJudgmentSignature signature)
      (rawRuleSystem signature) where
  emptyContextFormation :=
    .apply
      (acceptedNonBetaRule .emptyContextFormation contextFormationEnabled)
      .nil
  extendContextFormation := fun {context} {type} contextFormation
      typeFormation => by
    rcases context with ⟨scope, context⟩
    exact
      .apply
        (acceptedNonBetaRule
          (.extendContextFormation context type) contextFormationEnabled)
        (.cons contextFormation (.cons typeFormation .nil))

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualFormationConstruction
#print axioms rawContextualFormationConstruction
/- AXIOM_AUDIT_END -/
