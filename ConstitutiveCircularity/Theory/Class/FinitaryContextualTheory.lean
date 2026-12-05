import ConstitutiveCircularity.Theory.Class.LogicRegime
import ConstitutiveCircularity.Theory.Class.UniverseRegime
import ConstitutiveCircularity.Theory.Contextual.ContextualPresentation

/-!
# The closed source class `K₀`

The syntax, judgments, rules, contextual operations and derivations are
calculated from the received signature.  An inhabitant supplies the positive
receipt enabling context formation and the two fixed metatheoretic regimes.
No replaceable operation, classification, checker, runtime, grouping,
continuation or representability datum occurs in this class.
-/

structure FinitaryContextualTheory : Type 1 where
  signature : ContextualSignature
  contextFormationEnabled : signature.ruleRegime.contextFormation = true
  logicRegime : LogicRegime
  logicRegimeExact : logicRegime = .constructive
  universeRegime : UniverseRegime
  universeRegimeExact : universeRegime = .smallNoncumulative

namespace FinitaryContextualTheory

def ofSignature (signature : ContextualSignature)
    (contextFormationEnabled :
      signature.ruleRegime.contextFormation = true) :
    FinitaryContextualTheory where
  signature := signature
  contextFormationEnabled := contextFormationEnabled
  logicRegime := .constructive
  logicRegimeExact := rfl
  universeRegime := .smallNoncumulative
  universeRegimeExact := rfl

def contextualOperations (theory : FinitaryContextualTheory) :
    ContextualOperations theory.signature
      (RawContextCode theory.signature)
      (RawTypeCode theory.signature)
      (RawTermCode theory.signature)
      (RawSubstitutionCode theory.signature) :=
  rawContextualOperations theory.signature

def substitutionClassification (theory : FinitaryContextualTheory) :
    TotalContextualSubstitutionClassification theory.contextualOperations :=
  rawSubstitutionClassification theory.signature

theorem contextualOperationLaws (theory : FinitaryContextualTheory) :
    ContextualOperationLaws theory.contextualOperations :=
  rawContextualOperationLaws theory.signature

def substitutionTyping (theory : FinitaryContextualTheory) :
    ContextualSubstitutionTyping theory.contextualOperations
      (rawJudgmentSignature theory.signature) :=
  rawContextualSubstitutionTyping theory.signature

theorem substitutionTypingLaws (theory : FinitaryContextualTheory) :
    ContextualSubstitutionTypingLaws theory.substitutionTyping :=
  rawContextualSubstitutionTypingLaws theory.signature

def formationConstruction (theory : FinitaryContextualTheory) :
    ContextualFormationConstruction theory.contextualOperations
      (rawJudgmentSignature theory.signature) (rawRuleSystem theory.signature) :=
  rawContextualFormationConstruction theory.signature
    theory.contextFormationEnabled

def formationInversion (theory : FinitaryContextualTheory) :
    ContextualFormationInversion theory.contextualOperations
      (rawJudgmentSignature theory.signature) (rawRuleSystem theory.signature) :=
  rawContextualFormationInversion theory.signature

def ruleSystem (theory : FinitaryContextualTheory) :
    CheckedRuleSystem (RawJudgment theory.signature) :=
  rawRuleSystem theory.signature

def toPresentation (theory : FinitaryContextualTheory) :
    ContextualPresentation where
  signature := theory.signature
  ContextCode := RawContextCode theory.signature
  TypeCode := RawTypeCode theory.signature
  TermCode := RawTermCode theory.signature
  SubstitutionCode := RawSubstitutionCode theory.signature
  judgments := rawJudgmentSignature theory.signature
  judgmentClassification := rawJudgmentClassification theory.signature
  ruleSystem := theory.ruleSystem
  contextualOperations := theory.contextualOperations
  substitutionClassification := theory.substitutionClassification
  contextualOperationLaws := theory.contextualOperationLaws
  substitutionTyping := theory.substitutionTyping
  substitutionTypingLaws := theory.substitutionTypingLaws
  formationConstruction := theory.formationConstruction
  formationInversion := theory.formationInversion

theorem toPresentation_ruleSystem
    (theory : FinitaryContextualTheory) :
    theory.toPresentation.ruleSystem = theory.ruleSystem :=
  rfl

theorem toPresentation_judgments
    (theory : FinitaryContextualTheory) :
    theory.toPresentation.judgments =
      rawJudgmentSignature theory.signature :=
  rfl

end FinitaryContextualTheory

/- AXIOM_AUDIT_BEGIN -/
#print axioms FinitaryContextualTheory
#print axioms FinitaryContextualTheory.ofSignature
#print axioms FinitaryContextualTheory.contextualOperations
#print axioms FinitaryContextualTheory.substitutionClassification
#print axioms FinitaryContextualTheory.contextualOperationLaws
#print axioms FinitaryContextualTheory.substitutionTyping
#print axioms FinitaryContextualTheory.substitutionTypingLaws
#print axioms FinitaryContextualTheory.formationConstruction
#print axioms FinitaryContextualTheory.formationInversion
#print axioms FinitaryContextualTheory.ruleSystem
#print axioms FinitaryContextualTheory.toPresentation
#print axioms FinitaryContextualTheory.toPresentation_ruleSystem
#print axioms FinitaryContextualTheory.toPresentation_judgments
/- AXIOM_AUDIT_END -/
