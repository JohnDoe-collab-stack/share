import ConstitutiveCircularity.Theory.Contextual.FormationConstruction
import ConstitutiveCircularity.Theory.Contextual.FormationInversion

/-!
# Canonical contextual presentation interface

A presentation packages one checked rule authority together with its syntax,
positive classifications, structural laws, and formation constructions.
Every downstream derivation check is computed directly by that same rule
system; the presentation stores no second checker authority.
-/

structure ContextualPresentation where
  signature : ContextualSignature
  ContextCode : Type
  TypeCode : ContextCode → Type
  TermCode : ContextCode → Type
  SubstitutionCode : ContextCode → ContextCode → Type
  judgments :
    ContextualJudgmentSignature ContextCode TypeCode TermCode
  judgmentClassification :
    TotalContextualJudgmentClassification judgments
  ruleSystem : CheckedRuleSystem judgments.Judgment
  contextualOperations :
    ContextualOperations
      signature ContextCode TypeCode TermCode SubstitutionCode
  substitutionClassification :
    TotalContextualSubstitutionClassification contextualOperations
  contextualOperationLaws :
    ContextualOperationLaws contextualOperations
  substitutionTyping :
    ContextualSubstitutionTyping contextualOperations judgments
  substitutionTypingLaws :
    ContextualSubstitutionTypingLaws substitutionTyping
  formationConstruction :
    ContextualFormationConstruction
      contextualOperations judgments ruleSystem
  formationInversion :
    ContextualFormationInversion contextualOperations judgments ruleSystem

namespace ContextualPresentation

abbrev Judgment (presentation : ContextualPresentation) : Type :=
  presentation.judgments.Judgment

abbrev Rule (presentation : ContextualPresentation) : Type :=
  presentation.ruleSystem.Rule

abbrev Derivation (presentation : ContextualPresentation)
    (judgment : presentation.Judgment) : Type :=
  presentation.ruleSystem.Derivation judgment

abbrev DerivationList (presentation : ContextualPresentation)
    (judgments : List presentation.Judgment) : Type :=
  presentation.ruleSystem.DerivationList judgments

abbrev substitutionTypingPremises (presentation : ContextualPresentation)
    {source target : presentation.ContextCode}
    (substitution : presentation.SubstitutionCode source target) :
    List presentation.Judgment :=
  presentation.substitutionTyping.expectedSubstitutionTypingPremises
    substitution

theorem substitutionTypingPremisesExact
    (presentation : ContextualPresentation)
    {source target : presentation.ContextCode}
    (substitution : presentation.SubstitutionCode source target) :
    presentation.substitutionTypingPremises substitution =
      presentation.substitutionTyping.expectedSubstitutionTypingPremises
        substitution := rfl

end ContextualPresentation

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualPresentation
#print axioms ContextualPresentation.Judgment
#print axioms ContextualPresentation.Rule
#print axioms ContextualPresentation.Derivation
#print axioms ContextualPresentation.DerivationList
#print axioms ContextualPresentation.substitutionTypingPremises
#print axioms ContextualPresentation.substitutionTypingPremisesExact
/- AXIOM_AUDIT_END -/
