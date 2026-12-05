import ConstitutiveCircularity.Theory.Model.Soundness

/-!
# Canonical one-point model

Every contextual presentation admits a canonical one-point interpretation.
All semantic carriers, agreements, formations and realizations are the same
positive singleton.  Satisfaction is constructed for every stored rule, so
the result is a genuine model rather than a postulated readout.
-/

universe v

set_option autoImplicit false

def onePointValue : ULift.{v, 0} Unit := ⟨()⟩

def onePointSemanticObject : SemanticObject.{v} where
  Carrier := ULift.{v, 0} Unit
  Agreement := fun _ _ => ULift.{v, 0} Unit
  reflexive := fun _ => onePointValue
  symmetric := fun _ => onePointValue
  transitive := fun _ _ => onePointValue

def onePointSemanticFamily :
    SemanticFamily (onePointSemanticObject : SemanticObject.{v}) where
  object := fun _ => onePointSemanticObject
  transport := fun _ => ExactSemanticTransport.reflexive onePointSemanticObject
  transportRefl := fun _ _ => onePointValue
  transportTrans := fun _ _ _ => onePointValue
  transportParallel := fun _ _ _ => onePointValue
  transportSymmetric := fun _ _ => onePointValue

def onePointInterpretationData
    (presentation : ContextualPresentation) :
    InterpretationData.{v} presentation where
  ContextEnvironment := fun _ => onePointSemanticObject
  ContextFormation := fun _ => ULift.{v, 0} Unit
  TypeMeaningFamily := fun _ => onePointSemanticFamily
  TypeFormation := fun _ => ULift.{v, 0} Unit
  TermRealization := fun _ _ _ => ULift.{v, 0} Unit
  SubstitutionRealization := fun _ _ _ => ULift.{v, 0} Unit
  contextCoherence := fun _ _ _ =>
    ExactSemanticTransport.reflexive onePointSemanticObject
  contextCoherenceRefl := fun _ _ => onePointValue
  contextCoherenceTrans := fun _ _ _ => onePointValue
  contextCoherenceParallel := fun _ _ _ => onePointValue
  emptySubstitutionRealization := fun _ _ => ⟨onePointValue, onePointValue⟩
  extendSubstitutionRealization :=
    fun _ _ _ _ _ _ _ _ _ _ => ⟨onePointValue, onePointValue⟩
  substitutionRealizationFunctional := fun _ _ _ _ _ _ => onePointValue
  typeCoherence := fun _ _ _ _ =>
    ExactSemanticTransport.reflexive onePointSemanticObject
  typeCoherenceRefl := fun _ _ _ => onePointValue
  typeCoherenceSquare := fun _ _ _ _ _ _ => onePointValue
  typeCoherenceEnvironmentNatural := fun _ _ _ _ _ _ _ => onePointValue
  typeCoherenceInverse := fun _ _ _ _ _ => onePointValue
  termRealizationFunctional := fun _ _ _ _ _ _ => onePointValue
  termRealizationReindex := fun _ _ _ _ _ _ =>
    ⟨onePointValue, onePointValue, onePointValue⟩
  substitutionCoherence := fun _ _ _ _ _ _ _ _ => onePointValue
  substitutionRealizationReindex := fun _ _ _ _ _ _ =>
    ⟨onePointValue, onePointValue, onePointValue⟩
  termRealizationRespectsEnvironment := fun _ _ _ _ _ _ =>
    ⟨onePointValue, onePointValue, onePointValue⟩
  termRealizationRespectsValue := fun _ _ _ _ _ _ => onePointValue
  substitutionRealizationRespectsEnvironment :=
    fun _ _ _ _ _ _ => ⟨onePointValue, onePointValue, onePointValue⟩
  substitutionRealizationRespectsTarget :=
    fun _ _ _ _ _ _ => onePointValue

def onePointInterpretationStructuralLaws
    (presentation : ContextualPresentation) :
    InterpretationStructuralLaws
      (onePointInterpretationData presentation :
        InterpretationData.{v} presentation) where
  renameTypeExact := fun _ _ _ _ _ =>
    ExactSemanticTransport.reflexive onePointSemanticObject
  renameTypeRespectsSameData := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    onePointValue
  renameTermExact := fun _ _ _ _ _ _ _ =>
    ⟨ExactSemanticTransport.reflexive onePointSemanticObject,
      onePointValue, onePointValue, onePointValue⟩
  substituteTypeExact := fun _ _ _ _ _ =>
    ExactSemanticTransport.reflexive onePointSemanticObject
  substituteTypeRespectsSameData :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => onePointValue
  substituteTermExact := fun _ _ _ _ _ _ _ =>
    ⟨ExactSemanticTransport.reflexive onePointSemanticObject,
      onePointValue, onePointValue, onePointValue⟩
  substitutionCompositionExact := fun _ _ _ _ _ _ _ _ => onePointValue

def onePointInterpretation
    (presentation : ContextualPresentation) :
    Interpretation.{v} presentation where
  toInterpretationData := onePointInterpretationData presentation
  structuralLaws := onePointInterpretationStructuralLaws presentation

def onePointDerivationSatisfactionAtView
    (presentation : ContextualPresentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionAtView (onePointInterpretation presentation)
      view derivation := by
  cases view with
  | wellFormedContext _ =>
      exact onePointValue
  | wellFormedType _ _ =>
      exact onePointValue
  | hasType _ _ _ =>
      intro _environment
      exact ⟨onePointValue, onePointValue⟩
  | equalType _ _ _ =>
      exact
        { transportAt := fun _ =>
            ExactSemanticTransport.reflexive onePointSemanticObject
          forwardNatural := fun _ _ => onePointValue
          backwardNatural := fun _ _ => onePointValue }
  | equalTerm _ _ _ _ =>
      intro _environment
      exact ⟨onePointValue, onePointValue,
        onePointValue, onePointValue, onePointValue⟩

def onePointDerivationSatisfaction
    (presentation : ContextualPresentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfaction (onePointInterpretation presentation) derivation :=
  onePointDerivationSatisfactionAtView presentation
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation

def onePointDerivationRuleAgreementAtView
    (presentation : ContextualPresentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionRuleAgreementAtView
      (onePointInterpretation presentation) view derivation
      (onePointDerivationSatisfactionAtView presentation view derivation)
      (onePointDerivationSatisfactionAtView presentation view derivation) := by
  cases view with
  | wellFormedContext _ => exact .reflexive
  | wellFormedType _ _ => exact .reflexive
  | hasType _ _ _ =>
      intro _environment
      exact onePointValue
  | equalType _ _ _ => exact .reflexive
  | equalTerm _ _ _ _ =>
      intro _environment
      exact ⟨onePointValue, onePointValue⟩

def onePointDerivationRuleAgreement
    (presentation : ContextualPresentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionRuleAgreement
      (onePointInterpretation presentation) derivation
      (onePointDerivationSatisfaction presentation derivation)
      (onePointDerivationSatisfaction presentation derivation) :=
  onePointDerivationRuleAgreementAtView presentation
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation

def onePointModelSatisfaction
    (presentation : ContextualPresentation) :
    ModelSatisfaction (onePointInterpretation presentation) where
  ruleSound := fun rule premises _ =>
    onePointDerivationSatisfaction presentation (.apply rule premises)
  ruleSoundRespectsAgreement := fun rule premises _ _ =>
    onePointDerivationRuleAgreement presentation (.apply rule premises)

def onePointModel
    (presentation : ContextualPresentation) : Model.{v} presentation where
  interpretation := onePointInterpretation presentation
  satisfaction := onePointModelSatisfaction presentation

/- AXIOM_AUDIT_BEGIN -/
#print axioms onePointValue
#print axioms onePointSemanticObject
#print axioms onePointSemanticFamily
#print axioms onePointInterpretationData
#print axioms onePointInterpretationStructuralLaws
#print axioms onePointInterpretation
#print axioms onePointDerivationSatisfactionAtView
#print axioms onePointDerivationSatisfaction
#print axioms onePointDerivationRuleAgreementAtView
#print axioms onePointDerivationRuleAgreement
#print axioms onePointModelSatisfaction
#print axioms onePointModel
/- AXIOM_AUDIT_END -/
