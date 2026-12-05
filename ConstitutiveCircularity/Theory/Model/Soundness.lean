import ConstitutiveCircularity.Theory.Model.Satisfaction

/-!
# Soundness of contextual models

A model packages one interpretation with a rule-by-rule satisfaction proof.
Soundness is then computed recursively from the stored derivation and the
corresponding rule authority.  Term and substitution meanings are projections
of the resulting positive satisfaction witnesses.
-/

universe v

structure Model (presentation : ContextualPresentation) : Type (v + 1) where
  interpretation : Interpretation.{v} presentation
  satisfaction : ModelSatisfaction interpretation

mutual
  def derivationSatisfaction
      {presentation : ContextualPresentation}
      (model : Model.{v} presentation) :
      {judgment : presentation.Judgment} →
        (derivation : presentation.Derivation judgment) →
          DerivationSatisfaction model.interpretation derivation
    | _, .apply rule premises =>
        model.satisfaction.ruleSound rule premises
          (derivationListSatisfaction model premises)

  def derivationListSatisfaction
      {presentation : ContextualPresentation}
      (model : Model.{v} presentation) :
      {judgments : List presentation.Judgment} →
      (derivations : presentation.DerivationList judgments) →
        SatisfactionDerivationList model.interpretation derivations
    | _, .nil => ⟨()⟩
    | _, .cons head tail =>
        (derivationSatisfaction model head,
          derivationListSatisfaction model tail)
end

def Soundness
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    {judgment : presentation.Judgment} :
    JudgmentSatisfaction model.interpretation judgment :=
  derivationSatisfaction model

def reindexedTermSatisfaction
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    (typed : TypedTerm presentation)
    (environment :
      (model.interpretation.ContextEnvironment typed.context).Carrier) :
    Σ value :
        ((model.interpretation.TypeMeaningFamily typed.type).object
          environment).Carrier,
      model.interpretation.TermRealization typed environment value := by
  let canonical := typedTerm typed.typing
  let same : SameTypedTerm canonical typed :=
    ⟨⟨rfl⟩, .rfl, .rfl⟩
  let environmentTransport :=
    model.interpretation.contextCoherence
      canonical.context typed.context same.contextExact
  let canonicalEnvironment := environmentTransport.backward environment
  have exactSatisfaction :=
    derivationSatisfaction model typed.typing
  unfold DerivationSatisfaction at exactSatisfaction
  rw [presentation.judgmentClassification.classifyHasTypeExact]
    at exactSatisfaction
  let canonicalSatisfaction := exactSatisfaction canonicalEnvironment
  let reindexed :=
    model.interpretation.termRealizationReindex
      canonical typed same canonicalEnvironment canonicalSatisfaction.2
  let final :=
    model.interpretation.termRealizationRespectsEnvironment
      typed (environmentTransport.backwardForward environment) reindexed.2.1
  exact ⟨final.1, final.2.1⟩

namespace Model

def TermMeaning
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    (typed : TypedTerm presentation)
    (environment :
      (model.interpretation.ContextEnvironment typed.context).Carrier) :
    ((model.interpretation.TypeMeaningFamily typed.type).object
      environment).Carrier :=
  (reindexedTermSatisfaction model typed environment).1

def termMeaningRealizes
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    (typed : TypedTerm presentation)
    (environment :
      (model.interpretation.ContextEnvironment typed.context).Carrier) :
    model.interpretation.TermRealization typed environment
      (model.TermMeaning typed environment) :=
  (reindexedTermSatisfaction model typed environment).2

end Model

def substitutionSpineSatisfaction
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    (source : FormedContext presentation) :
    {targetCode : presentation.ContextCode} →
    {code : presentation.SubstitutionCode source.code targetCode} →
    (spine : TypedSubstitutionSpine presentation source targetCode code) →
    (environment :
      (model.interpretation.ContextEnvironment source).Carrier) →
      let typed : TypedSubstitution presentation :=
        ⟨source, targetCode, code, spine⟩
      Σ target :
          (model.interpretation.ContextEnvironment
            typed.targetContext).Carrier,
        model.interpretation.SubstitutionRealization
          typed environment target
  | _, _, .empty, environment =>
      model.interpretation.emptySubstitutionRealization source environment
  | _, _, .extend initial typeCode typeFormation termCode termTyping,
      environment =>
      let initialTyped : TypedSubstitution presentation :=
        ⟨source, _, _, initial⟩
      let initialSatisfaction :=
        substitutionSpineSatisfaction model source initial environment
      let component :=
        typedSubstitutionComponent initialTyped typeCode termCode termTyping
      let componentSatisfaction :=
        reindexedTermSatisfaction model component environment
      model.interpretation.extendSubstitutionRealization
        initialTyped typeCode typeFormation termCode termTyping environment
        initialSatisfaction.1 initialSatisfaction.2
        componentSatisfaction.1 componentSatisfaction.2

def substitutionSatisfaction
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    (typed : TypedSubstitution presentation)
    (environment :
      (model.interpretation.ContextEnvironment
        typed.sourceContext).Carrier) :
    Σ target :
        (model.interpretation.ContextEnvironment
          typed.targetContext).Carrier,
      model.interpretation.SubstitutionRealization
        typed environment target :=
  substitutionSpineSatisfaction model typed.sourceContext
    typed.spine environment

namespace Model

def SubstitutionMeaning
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    (typed : TypedSubstitution presentation)
    (environment :
      (model.interpretation.ContextEnvironment
        typed.sourceContext).Carrier) :
    (model.interpretation.ContextEnvironment typed.targetContext).Carrier :=
  (substitutionSatisfaction model typed environment).1

def substitutionMeaningRealizes
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    (typed : TypedSubstitution presentation)
    (environment :
      (model.interpretation.ContextEnvironment
        typed.sourceContext).Carrier) :
    model.interpretation.SubstitutionRealization typed environment
      (model.SubstitutionMeaning typed environment) :=
  (substitutionSatisfaction model typed environment).2

end Model

/- AXIOM_AUDIT_BEGIN -/
#print axioms Model
#print axioms derivationSatisfaction
#print axioms derivationListSatisfaction
#print axioms Soundness
#print axioms reindexedTermSatisfaction
#print axioms Model.TermMeaning
#print axioms Model.termMeaningRealizes
#print axioms substitutionSpineSatisfaction
#print axioms substitutionSatisfaction
#print axioms Model.SubstitutionMeaning
#print axioms Model.substitutionMeaningRealizes
/- AXIOM_AUDIT_END -/
