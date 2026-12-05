import ConstitutiveCircularity.Theory.Contextual.ContextualTheoryExtension

/-!
# Dependent chains of contextual theory imports

An ordinary import is built only from positive contextual extensions.  A
reflecting import is a distinct chain whose every step supplies reflection of
the raw rule and derivation checkers.  Both chains calculate their transported
contextual morphism in dependency order.
-/

inductive TheoryImport :
    ContextualPresentation → ContextualPresentation → Type 2
  | refl (presentation : ContextualPresentation) :
      TheoryImport presentation presentation
  | step {source middle target : ContextualPresentation}
      (extension : ContextualTheoryExtension source middle)
      (rest : TheoryImport middle target) :
      TheoryImport source target

namespace TheoryImport

def morphism :
    {source target : ContextualPresentation} →
      TheoryImport source target → ContextualTheoryMorphism source target
  | _, _, .refl presentation => ContextualTheoryMorphism.identity presentation
  | _, _, .step extension rest =>
      ContextualTheoryMorphism.compose extension.morphism (morphism rest)

def append :
    {source middle target : ContextualPresentation} →
      TheoryImport source middle → TheoryImport middle target →
        TheoryImport source target
  | _, _, _, .refl _, right => right
  | _, _, _, .step extension rest, right =>
      .step extension (append rest right)

theorem morphism_refl_mapContext
    (presentation : ContextualPresentation)
    (context : presentation.ContextCode) :
    (morphism (.refl presentation)).mapContext context = context := rfl

theorem morphism_step_mapContext
    {source middle target : ContextualPresentation}
    (extension : ContextualTheoryExtension source middle)
    (rest : TheoryImport middle target)
    (context : source.ContextCode) :
    (morphism (.step extension rest)).mapContext context =
      (morphism rest).mapContext (extension.morphism.mapContext context) := rfl

theorem append_morphism_mapContext
    {source middle target : ContextualPresentation}
    (left : TheoryImport source middle)
    (right : TheoryImport middle target)
    (context : source.ContextCode) :
    (morphism (append left right)).mapContext context =
      (morphism right).mapContext ((morphism left).mapContext context) := by
  induction left with
  | refl => rfl
  | step extension rest inductionHypothesis =>
      exact inductionHypothesis right (extension.morphism.mapContext context)

theorem append_morphism_mapType
    {source middle target : ContextualPresentation}
    (left : TheoryImport source middle)
    (right : TheoryImport middle target)
    {context : source.ContextCode}
    (type : source.TypeCode context) :
    HEq ((morphism (append left right)).mapType type)
      ((morphism right).mapType ((morphism left).mapType type)) := by
  induction left with
  | refl => exact .rfl
  | step extension rest inductionHypothesis =>
      exact inductionHypothesis right (extension.morphism.mapType type)

theorem append_morphism_mapTerm
    {source middle target : ContextualPresentation}
    (left : TheoryImport source middle)
    (right : TheoryImport middle target)
    {context : source.ContextCode}
    (term : source.TermCode context) :
    HEq ((morphism (append left right)).mapTerm term)
      ((morphism right).mapTerm ((morphism left).mapTerm term)) := by
  induction left with
  | refl => exact .rfl
  | step extension rest inductionHypothesis =>
      exact inductionHypothesis right (extension.morphism.mapTerm term)

theorem append_morphism_mapRenaming
    {source middle target : ContextualPresentation}
    (left : TheoryImport source middle)
    (right : TheoryImport middle target)
    {sourceContext targetContext : source.ContextCode}
    (renamingCode :
      source.contextualOperations.RenamingCode sourceContext targetContext) :
    HEq ((morphism (append left right)).mapRenaming renamingCode)
      ((morphism right).mapRenaming
        ((morphism left).mapRenaming renamingCode)) := by
  induction left with
  | refl => exact .rfl
  | step extension rest inductionHypothesis =>
      exact inductionHypothesis right
        (extension.morphism.mapRenaming renamingCode)

theorem append_morphism_mapSubstitution
    {source middle target : ContextualPresentation}
    (left : TheoryImport source middle)
    (right : TheoryImport middle target)
    {sourceContext targetContext : source.ContextCode}
    (substitution : source.SubstitutionCode sourceContext targetContext) :
    HEq ((morphism (append left right)).mapSubstitution substitution)
      ((morphism right).mapSubstitution
        ((morphism left).mapSubstitution substitution)) := by
  induction left with
  | refl => exact .rfl
  | step extension rest inductionHypothesis =>
      exact inductionHypothesis right
        (extension.morphism.mapSubstitution substitution)

theorem append_morphism_mapJudgment
    {source middle target : ContextualPresentation}
    (left : TheoryImport source middle)
    (right : TheoryImport middle target)
    (judgment : source.Judgment) :
    (morphism (append left right)).toTheoryMorphism.mapJudgment judgment =
      (morphism right).toTheoryMorphism.mapJudgment
        ((morphism left).toTheoryMorphism.mapJudgment judgment) := by
  induction left with
  | refl => rfl
  | step extension rest inductionHypothesis =>
      exact inductionHypothesis right
        (extension.morphism.toTheoryMorphism.mapJudgment judgment)

end TheoryImport

inductive ReflectingTheoryImport :
    ContextualPresentation → ContextualPresentation → Type 2
  | refl (presentation : ContextualPresentation) :
      ReflectingTheoryImport presentation presentation
  | step {source middle target : ContextualPresentation}
      (morphism : ReflectingContextualTheoryMorphism source middle)
      (rest : ReflectingTheoryImport middle target) :
      ReflectingTheoryImport source target

namespace ReflectingTheoryImport

def reflectingMorphism :
    {source target : ContextualPresentation} →
      ReflectingTheoryImport source target →
        ReflectingContextualTheoryMorphism source target
  | _, _, .refl presentation =>
      ReflectingContextualTheoryMorphism.identity presentation
  | _, _, .step morphism rest =>
      ReflectingContextualTheoryMorphism.compose morphism
        (reflectingMorphism rest)

def contextualMorphism
    {source target : ContextualPresentation}
    (importChain : ReflectingTheoryImport source target) :
    ContextualTheoryMorphism source target :=
  (reflectingMorphism importChain).toContextualTheoryMorphism

def append :
    {source middle target : ContextualPresentation} →
      ReflectingTheoryImport source middle →
      ReflectingTheoryImport middle target →
        ReflectingTheoryImport source target
  | _, _, _, .refl _, right => right
  | _, _, _, .step morphism rest, right =>
      .step morphism (append rest right)

theorem contextualMorphism_refl_mapContext
    (presentation : ContextualPresentation)
    (context : presentation.ContextCode) :
    (contextualMorphism (.refl presentation)).mapContext context = context := rfl

theorem contextualMorphism_step_mapContext
    {source middle target : ContextualPresentation}
    (first : ReflectingContextualTheoryMorphism source middle)
    (rest : ReflectingTheoryImport middle target)
    (context : source.ContextCode) :
    (contextualMorphism (.step first rest)).mapContext context =
      (contextualMorphism rest).mapContext (first.mapContext context) := rfl

theorem append_contextualMorphism_mapContext
    {source middle target : ContextualPresentation}
    (left : ReflectingTheoryImport source middle)
    (right : ReflectingTheoryImport middle target)
    (context : source.ContextCode) :
    (contextualMorphism (append left right)).mapContext context =
      (contextualMorphism right).mapContext
        ((contextualMorphism left).mapContext context) := by
  induction left with
  | refl => rfl
  | step first rest inductionHypothesis =>
      exact inductionHypothesis right (first.mapContext context)

theorem append_contextualMorphism_mapType
    {source middle target : ContextualPresentation}
    (left : ReflectingTheoryImport source middle)
    (right : ReflectingTheoryImport middle target)
    {context : source.ContextCode}
    (type : source.TypeCode context) :
    HEq ((contextualMorphism (append left right)).mapType type)
      ((contextualMorphism right).mapType
        ((contextualMorphism left).mapType type)) := by
  induction left with
  | refl => exact .rfl
  | step first rest inductionHypothesis =>
      exact inductionHypothesis right (first.mapType type)

theorem append_contextualMorphism_mapTerm
    {source middle target : ContextualPresentation}
    (left : ReflectingTheoryImport source middle)
    (right : ReflectingTheoryImport middle target)
    {context : source.ContextCode}
    (term : source.TermCode context) :
    HEq ((contextualMorphism (append left right)).mapTerm term)
      ((contextualMorphism right).mapTerm
        ((contextualMorphism left).mapTerm term)) := by
  induction left with
  | refl => exact .rfl
  | step first rest inductionHypothesis =>
      exact inductionHypothesis right (first.mapTerm term)

theorem append_contextualMorphism_mapRenaming
    {source middle target : ContextualPresentation}
    (left : ReflectingTheoryImport source middle)
    (right : ReflectingTheoryImport middle target)
    {sourceContext targetContext : source.ContextCode}
    (renamingCode :
      source.contextualOperations.RenamingCode sourceContext targetContext) :
    HEq ((contextualMorphism (append left right)).mapRenaming renamingCode)
      ((contextualMorphism right).mapRenaming
        ((contextualMorphism left).mapRenaming renamingCode)) := by
  induction left with
  | refl => exact .rfl
  | step first rest inductionHypothesis =>
      exact inductionHypothesis right (first.mapRenaming renamingCode)

theorem append_contextualMorphism_mapSubstitution
    {source middle target : ContextualPresentation}
    (left : ReflectingTheoryImport source middle)
    (right : ReflectingTheoryImport middle target)
    {sourceContext targetContext : source.ContextCode}
    (substitution : source.SubstitutionCode sourceContext targetContext) :
    HEq ((contextualMorphism (append left right)).mapSubstitution substitution)
      ((contextualMorphism right).mapSubstitution
        ((contextualMorphism left).mapSubstitution substitution)) := by
  induction left with
  | refl => exact .rfl
  | step first rest inductionHypothesis =>
      exact inductionHypothesis right (first.mapSubstitution substitution)

theorem append_contextualMorphism_mapJudgment
    {source middle target : ContextualPresentation}
    (left : ReflectingTheoryImport source middle)
    (right : ReflectingTheoryImport middle target)
    (judgment : source.Judgment) :
    (contextualMorphism (append left right)).toTheoryMorphism.mapJudgment
        judgment =
      (contextualMorphism right).toTheoryMorphism.mapJudgment
        ((contextualMorphism left).toTheoryMorphism.mapJudgment judgment) := by
  induction left with
  | refl => rfl
  | step first rest inductionHypothesis =>
      exact inductionHypothesis right
        (first.toTheoryMorphism.mapJudgment judgment)

theorem reflectingMorphism_checkRule
    {source target : ContextualPresentation}
    (importChain : ReflectingTheoryImport source target)
    (code : source.ruleSystem.RawRuleCode) :
    target.ruleSystem.checkRule
        ((reflectingMorphism importChain).mapRawRuleCode code) =
      Option.map
        (reflectingMorphism importChain).toTheoryMorphism.mapRule
        (source.ruleSystem.checkRule code) :=
  (reflectingMorphism importChain).checkRuleReflecting code

theorem reflectingMorphism_checkDerivation
    {source target : ContextualPresentation}
    (importChain : ReflectingTheoryImport source target)
    (code : source.ruleSystem.RawDerivationCode) :
    target.ruleSystem.checkDerivation
        ((reflectingMorphism importChain).mapRawDerivationCode code) =
      Option.map
        (reflectingMorphism importChain).toTheoryMorphism.mapCheckedDerivation
        (source.ruleSystem.checkDerivation code) :=
  (reflectingMorphism importChain).checkDerivationReflecting code

theorem append_reflectingMorphism_mapRawRuleCode
    {source middle target : ContextualPresentation}
    (left : ReflectingTheoryImport source middle)
    (right : ReflectingTheoryImport middle target)
    (code : source.ruleSystem.RawRuleCode) :
    (reflectingMorphism (append left right)).mapRawRuleCode code =
      (reflectingMorphism right).mapRawRuleCode
        ((reflectingMorphism left).mapRawRuleCode code) := by
  induction left with
  | refl => rfl
  | step first rest inductionHypothesis =>
      exact inductionHypothesis right (first.mapRawRuleCode code)

theorem append_reflectingMorphism_mapRawDerivationCode
    {source middle target : ContextualPresentation}
    (left : ReflectingTheoryImport source middle)
    (right : ReflectingTheoryImport middle target)
    (code : source.ruleSystem.RawDerivationCode) :
    (reflectingMorphism (append left right)).mapRawDerivationCode code =
      (reflectingMorphism right).mapRawDerivationCode
        ((reflectingMorphism left).mapRawDerivationCode code) := by
  induction left with
  | refl => rfl
  | step first rest inductionHypothesis =>
      exact inductionHypothesis right (first.mapRawDerivationCode code)

end ReflectingTheoryImport

/- AXIOM_AUDIT_BEGIN -/
#print axioms TheoryImport
#print axioms TheoryImport.morphism
#print axioms TheoryImport.append
#print axioms TheoryImport.morphism_refl_mapContext
#print axioms TheoryImport.morphism_step_mapContext
#print axioms TheoryImport.append_morphism_mapContext
#print axioms TheoryImport.append_morphism_mapType
#print axioms TheoryImport.append_morphism_mapTerm
#print axioms TheoryImport.append_morphism_mapRenaming
#print axioms TheoryImport.append_morphism_mapSubstitution
#print axioms TheoryImport.append_morphism_mapJudgment
#print axioms ReflectingTheoryImport
#print axioms ReflectingTheoryImport.reflectingMorphism
#print axioms ReflectingTheoryImport.contextualMorphism
#print axioms ReflectingTheoryImport.append
#print axioms ReflectingTheoryImport.contextualMorphism_refl_mapContext
#print axioms ReflectingTheoryImport.contextualMorphism_step_mapContext
#print axioms ReflectingTheoryImport.append_contextualMorphism_mapContext
#print axioms ReflectingTheoryImport.append_contextualMorphism_mapType
#print axioms ReflectingTheoryImport.append_contextualMorphism_mapTerm
#print axioms ReflectingTheoryImport.append_contextualMorphism_mapRenaming
#print axioms ReflectingTheoryImport.append_contextualMorphism_mapSubstitution
#print axioms ReflectingTheoryImport.append_contextualMorphism_mapJudgment
#print axioms ReflectingTheoryImport.reflectingMorphism_checkRule
#print axioms ReflectingTheoryImport.reflectingMorphism_checkDerivation
#print axioms ReflectingTheoryImport.append_reflectingMorphism_mapRawRuleCode
#print axioms ReflectingTheoryImport.append_reflectingMorphism_mapRawDerivationCode
/- AXIOM_AUDIT_END -/
