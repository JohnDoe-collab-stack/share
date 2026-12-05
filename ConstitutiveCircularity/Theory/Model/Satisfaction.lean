import ConstitutiveCircularity.Theory.Model.InterpretationTransport

/-!
# Satisfaction of contextual derivations

Satisfaction is indexed by the exact derivation and consumes the canonical
formed data extracted from that derivation.  Equality satisfaction is an exact
semantic transport equipped with its two environment-naturality squares.
-/

universe v

inductive PositiveEquality {Carrier : Type v} (left : Carrier) : Carrier → Type v
  | reflexive : PositiveEquality left left

namespace PositiveEquality

def ofEq {Carrier : Type v} {left right : Carrier} :
    left = right → PositiveEquality left right := by
  intro exact
  cases exact
  exact .reflexive

end PositiveEquality

structure TypeEqualitySatisfaction
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation) : Type v where
  transportAt :
    (environment :
      (interpretation.ContextEnvironment data.context).Carrier) →
      ExactSemanticTransport
        ((interpretation.TypeMeaningFamily data.left).object environment)
        ((interpretation.TypeMeaningFamily data.right).object environment)
  forwardNatural :
    {leftEnvironment rightEnvironment :
      (interpretation.ContextEnvironment data.context).Carrier} →
    (same :
      (interpretation.ContextEnvironment data.context).Agreement
        leftEnvironment rightEnvironment) →
    (value :
      ((interpretation.TypeMeaningFamily data.left).object
        leftEnvironment).Carrier) →
      ((interpretation.TypeMeaningFamily data.right).object
        rightEnvironment).Agreement
        (((interpretation.TypeMeaningFamily data.right).transport same).forward
          ((transportAt leftEnvironment).forward value))
        ((transportAt rightEnvironment).forward
          (((interpretation.TypeMeaningFamily data.left).transport same).forward
            value))
  backwardNatural :
    {leftEnvironment rightEnvironment :
      (interpretation.ContextEnvironment data.context).Carrier} →
    (same :
      (interpretation.ContextEnvironment data.context).Agreement
        leftEnvironment rightEnvironment) →
    (value :
      ((interpretation.TypeMeaningFamily data.right).object
        leftEnvironment).Carrier) →
      ((interpretation.TypeMeaningFamily data.left).object
        rightEnvironment).Agreement
        (((interpretation.TypeMeaningFamily data.left).transport same).forward
          ((transportAt leftEnvironment).backward value))
        ((transportAt rightEnvironment).backward
          (((interpretation.TypeMeaningFamily data.right).transport same).forward
            value))

def typeEqualitySatisfactionOfForwardNatural
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (transportAt :
      (environment :
        (interpretation.ContextEnvironment data.context).Carrier) →
        ExactSemanticTransport
          (interpretation.TypeMeaning data.left environment)
          (interpretation.TypeMeaning data.right environment))
    (forwardNatural :
      {leftEnvironment rightEnvironment :
        (interpretation.ContextEnvironment data.context).Carrier} →
      (same :
        (interpretation.ContextEnvironment data.context).Agreement
          leftEnvironment rightEnvironment) →
      (value :
        (interpretation.TypeMeaning data.left leftEnvironment).Carrier) →
        (interpretation.TypeMeaning data.right rightEnvironment).Agreement
          (((interpretation.TypeMeaningFamily data.right).transport same).forward
            ((transportAt leftEnvironment).forward value))
          ((transportAt rightEnvironment).forward
            (((interpretation.TypeMeaningFamily data.left).transport same).forward
              value))) :
    TypeEqualitySatisfaction interpretation data where
  transportAt := transportAt
  forwardNatural := forwardNatural
  backwardNatural := by
    intro leftEnvironment rightEnvironment same value
    let leftFamily := interpretation.TypeMeaningFamily data.left
    let rightFamily := interpretation.TypeMeaningFamily data.right
    let leftTransport := transportAt leftEnvironment
    let rightTransport := transportAt rightEnvironment
    let transportedLeft :=
      (leftFamily.transport same).forward (leftTransport.backward value)
    let forwardAgreement :
        (rightFamily.object rightEnvironment).Agreement
          (rightTransport.forward transportedLeft)
          ((rightFamily.transport same).forward value) :=
      (rightFamily.object rightEnvironment).transitive
        ((rightFamily.object rightEnvironment).symmetric
          (forwardNatural same (leftTransport.backward value)))
        ((rightFamily.transport same).forwardRespects
          (leftTransport.backwardForward value))
    exact
      (leftFamily.object rightEnvironment).transitive
        ((leftFamily.object rightEnvironment).symmetric
          (rightTransport.forwardBackward transportedLeft))
        (rightTransport.backwardRespects forwardAgreement)

def typeEqualityTransportAtForward
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction source data)
    (environment : (target.ContextEnvironment data.context).Carrier) :
    ExactSemanticTransport
      (target.TypeMeaning data.left environment)
      (target.TypeMeaning data.right environment) :=
  ExactSemanticTransport.compose
    (transport.typeMeaningTransportBackward data.left environment)
    (ExactSemanticTransport.compose
      (satisfaction.transportAt
        ((transport.environmentTransport data.context).backward environment))
      (ExactSemanticTransport.compose
        (transport.typeMeaningTransport data.right
          ((transport.environmentTransport data.context).backward environment))
        ((target.TypeMeaningFamily data.right).transport
          ((transport.environmentTransport data.context).backwardForward
            environment))))

def typeEqualityTransportAtBackward
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction target data)
    (environment : (source.ContextEnvironment data.context).Carrier) :
    ExactSemanticTransport
      (source.TypeMeaning data.left environment)
      (source.TypeMeaning data.right environment) :=
  ExactSemanticTransport.compose
    (transport.typeMeaningTransport data.left environment)
    (ExactSemanticTransport.compose
      (satisfaction.transportAt
        ((transport.environmentTransport data.context).forward environment))
      (ExactSemanticTransport.compose
        (transport.typeMeaningTransportBackward data.right
          ((transport.environmentTransport data.context).forward environment))
        ((source.TypeMeaningFamily data.right).transport
          ((transport.environmentTransport data.context).forwardBackward
            environment))))

def transportTypeEqualitySatisfactionForward
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction source data) :
    TypeEqualitySatisfaction target data :=
  typeEqualitySatisfactionOfForwardNatural target data
    (typeEqualityTransportAtForward transport data satisfaction) (by
      intro leftEnvironment rightEnvironment same value
      let environmentTransport :=
        transport.environmentTransport data.context
      let backwardSame := environmentTransport.backwardRespects same
      let sourceLeftValue :=
        (transport.typeMeaningTransportBackward data.left
          leftEnvironment).forward value
      let sourceRightValue :=
        (satisfaction.transportAt
          (environmentTransport.backward leftEnvironment)).forward
          sourceLeftValue
      let targetRightValue :=
        (transport.typeMeaningTransport data.right
          (environmentTransport.backward leftEnvironment)).forward
          sourceRightValue
      let leftBackwardNatural :=
        transport.naturality.typeMeaningEnvironmentBackwardNatural
          data.left same value
      let sourceAgreement :=
        (source.TypeMeaning data.right
          (environmentTransport.backward rightEnvironment)).transitive
          (satisfaction.forwardNatural backwardSame sourceLeftValue)
          ((satisfaction.transportAt
            (environmentTransport.backward rightEnvironment)).forwardRespects
            leftBackwardNatural)
      let forwardBackwardSame :=
        environmentTransport.forwardRespects backwardSame
      let middleAgreement :=
        (target.TypeMeaning data.right
          (environmentTransport.forward
            (environmentTransport.backward rightEnvironment))).transitive
          (transport.naturality.typeMeaningEnvironmentForwardNatural
            data.right backwardSame sourceRightValue)
          ((transport.typeMeaningTransport data.right
            (environmentTransport.backward rightEnvironment)).forwardRespects
            sourceAgreement)
      let leftReturn := environmentTransport.backwardForward leftEnvironment
      let rightReturn := environmentTransport.backwardForward rightEnvironment
      let leftThenSame :=
        (target.ContextEnvironment data.context).transitive leftReturn same
      let middleThenRight :=
        (target.ContextEnvironment data.context).transitive
          forwardBackwardSame rightReturn
      let rightFamily := target.TypeMeaningFamily data.right
      exact
        (rightFamily.object rightEnvironment).transitive
          (rightFamily.transportTrans leftReturn same targetRightValue)
          ((rightFamily.object rightEnvironment).transitive
            (rightFamily.transportParallel
              leftThenSame middleThenRight targetRightValue)
            ((rightFamily.object rightEnvironment).transitive
              ((rightFamily.object rightEnvironment).symmetric
                (rightFamily.transportTrans
                  forwardBackwardSame rightReturn targetRightValue))
              ((rightFamily.transport rightReturn).forwardRespects
                middleAgreement))))

def transportTypeEqualitySatisfactionBackward
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction target data) :
    TypeEqualitySatisfaction source data :=
  typeEqualitySatisfactionOfForwardNatural source data
    (typeEqualityTransportAtBackward transport data satisfaction) (by
      intro leftEnvironment rightEnvironment same value
      let environmentTransport :=
        transport.environmentTransport data.context
      let forwardSame := environmentTransport.forwardRespects same
      let targetLeftValue :=
        (transport.typeMeaningTransport data.left
          leftEnvironment).forward value
      let targetRightValue :=
        (satisfaction.transportAt
          (environmentTransport.forward leftEnvironment)).forward
          targetLeftValue
      let sourceRightValue :=
        (transport.typeMeaningTransportBackward data.right
          (environmentTransport.forward leftEnvironment)).forward
          targetRightValue
      let leftForwardNatural :=
        transport.naturality.typeMeaningEnvironmentForwardNatural
          data.left same value
      let targetAgreement :=
        (target.TypeMeaning data.right
          (environmentTransport.forward rightEnvironment)).transitive
          (satisfaction.forwardNatural forwardSame targetLeftValue)
          ((satisfaction.transportAt
            (environmentTransport.forward rightEnvironment)).forwardRespects
            leftForwardNatural)
      let backwardForwardSame :=
        environmentTransport.backwardRespects forwardSame
      let rightBackwardNatural :=
        transport.naturality.typeMeaningEnvironmentBackwardNatural
          data.right forwardSame targetRightValue
      let middleAgreement :=
        (source.TypeMeaning data.right
          (environmentTransport.backward
            (environmentTransport.forward rightEnvironment))).transitive
          rightBackwardNatural
          ((transport.typeMeaningTransportBackward data.right
            (environmentTransport.forward rightEnvironment)).forwardRespects
            targetAgreement)
      let leftReturn := environmentTransport.forwardBackward leftEnvironment
      let rightReturn := environmentTransport.forwardBackward rightEnvironment
      let leftThenSame :=
        (source.ContextEnvironment data.context).transitive leftReturn same
      let middleThenRight :=
        (source.ContextEnvironment data.context).transitive
          backwardForwardSame rightReturn
      let rightFamily := source.TypeMeaningFamily data.right
      exact
        (rightFamily.object rightEnvironment).transitive
          (rightFamily.transportTrans leftReturn same sourceRightValue)
          ((rightFamily.object rightEnvironment).transitive
            (rightFamily.transportParallel
              leftThenSame middleThenRight sourceRightValue)
            ((rightFamily.object rightEnvironment).transitive
              ((rightFamily.object rightEnvironment).symmetric
                (rightFamily.transportTrans
                  backwardForwardSame rightReturn sourceRightValue))
              ((rightFamily.transport rightReturn).forwardRespects
                middleAgreement))))

def transportTermSatisfactionForwardAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    (typed : TypedTerm presentation)
    (environment : (target.ContextEnvironment typed.context).Carrier)
    {value :
      (source.TypeMeaning typed.type
        ((transport.environmentTransport typed.context).backward
          environment)).Carrier}
    (realizes :
      source.TermRealization typed
        ((transport.environmentTransport typed.context).backward environment)
        value) :
    Σ targetValue : (target.TypeMeaning typed.type environment).Carrier,
      target.TermRealization typed environment targetValue ×
        (target.TypeMeaning typed.type environment).Agreement
          (((target.TypeMeaningFamily typed.type).transport
            ((transport.environmentTransport typed.context).backwardForward
              environment)).forward
            ((transport.typeMeaningTransport typed.type
              ((transport.environmentTransport typed.context).backward
                environment)).forward value))
          targetValue :=
  let mapped :=
    transport.termRealizationForward typed
      ((transport.environmentTransport typed.context).backward environment)
      realizes
  target.termRealizationRespectsEnvironment typed
    ((transport.environmentTransport typed.context).backwardForward environment)
    mapped

def transportTermSatisfactionBackwardAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    (typed : TypedTerm presentation)
    (environment : (source.ContextEnvironment typed.context).Carrier)
    {value :
      (target.TypeMeaning typed.type
        ((transport.environmentTransport typed.context).forward
          environment)).Carrier}
    (realizes :
      target.TermRealization typed
        ((transport.environmentTransport typed.context).forward environment)
        value) :
    Σ sourceValue : (source.TypeMeaning typed.type environment).Carrier,
      source.TermRealization typed environment sourceValue ×
        (source.TypeMeaning typed.type environment).Agreement
          (((source.TypeMeaningFamily typed.type).transport
            ((transport.environmentTransport typed.context).forwardBackward
              environment)).forward
            ((transport.typeMeaningTransportBackward typed.type
              ((transport.environmentTransport typed.context).forward
                environment)).forward value))
          sourceValue :=
  let mapped :=
    transport.termRealizationBackward typed
      ((transport.environmentTransport typed.context).forward environment)
      realizes
  source.termRealizationRespectsEnvironment typed
    ((transport.environmentTransport typed.context).forwardBackward environment)
    mapped

def DerivationSatisfactionAtView
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment) : Type v :=
  match view with
  | .wellFormedContext _ =>
      interpretation.ContextFormation (formedContext derivation)
  | .wellFormedType _ _ =>
      interpretation.TypeFormation (formedType derivation)
  | .hasType _ _ _ =>
      (environment :
        (interpretation.ContextEnvironment
          (typedTerm derivation).context).Carrier) →
        Σ value :
            ((interpretation.TypeMeaningFamily
              (typedTerm derivation).type).object environment).Carrier,
          interpretation.TermRealization
            (typedTerm derivation) environment value
  | .equalType _ _ _ =>
      TypeEqualitySatisfaction interpretation (equalTypes derivation)
  | .equalTerm _ _ _ _ =>
      (environment :
        (interpretation.ContextEnvironment
          (equalTerms derivation).context).Carrier) →
        Σ leftValue :
            ((interpretation.TypeMeaningFamily
              (equalTerms derivation).type).object environment).Carrier,
        Σ rightValue :
            ((interpretation.TypeMeaningFamily
              (equalTerms derivation).type).object environment).Carrier,
          interpretation.TermRealization
              (equalTerms derivation).left environment leftValue ×
            interpretation.TermRealization
              (equalTerms derivation).right environment rightValue ×
            ((interpretation.TypeMeaningFamily
              (equalTerms derivation).type).object environment).Agreement
                leftValue rightValue

def DerivationSatisfaction
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) : Type v :=
  DerivationSatisfactionAtView interpretation
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation

structure TypeEqualitySatisfactionSelfAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (first second : TypeEqualitySatisfaction interpretation data) : Type v where
  forwardAt :
    (environment : (interpretation.ContextEnvironment data.context).Carrier) →
    (value : (interpretation.TypeMeaning data.left environment).Carrier) →
      (interpretation.TypeMeaning data.right environment).Agreement
        ((first.transportAt environment).forward value)
        ((second.transportAt environment).forward value)
  backwardAt :
    (environment : (interpretation.ContextEnvironment data.context).Carrier) →
    (value : (interpretation.TypeMeaning data.right environment).Carrier) →
      (interpretation.TypeMeaning data.left environment).Agreement
        ((first.transportAt environment).backward value)
        ((second.transportAt environment).backward value)

def typeEqualitySatisfactionSelfAgreementOfForward
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (first second : TypeEqualitySatisfaction interpretation data)
    (forwardAt :
      (environment :
        (interpretation.ContextEnvironment data.context).Carrier) →
      (value : (interpretation.TypeMeaning data.left environment).Carrier) →
        (interpretation.TypeMeaning data.right environment).Agreement
          ((first.transportAt environment).forward value)
          ((second.transportAt environment).forward value)) :
    TypeEqualitySatisfactionSelfAgreement interpretation data first second where
  forwardAt := forwardAt
  backwardAt := by
    intro environment value
    let reverseSquare :=
      ExactSemanticTransport.squareBackward
        (first.transportAt environment) (second.transportAt environment)
        (ExactSemanticTransport.reflexive
          (interpretation.TypeMeaning data.left environment))
        (ExactSemanticTransport.reflexive
          (interpretation.TypeMeaning data.right environment))
        (forwardAt environment) value
    exact
      (interpretation.TypeMeaning data.left environment).symmetric reverseSquare

def DerivationSatisfactionSelfAgreementAtView
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (first second :
      DerivationSatisfactionAtView interpretation view derivation) : Type v :=
  match view with
  | .wellFormedContext _ =>
      ULift.{v, 0} Unit
  | .wellFormedType _ _ =>
      ULift.{v, 0} Unit
  | .hasType _ _ _ =>
      (environment :
        (interpretation.ContextEnvironment
          (typedTerm derivation).context).Carrier) →
      (interpretation.TypeMeaning (typedTerm derivation).type
        environment).Agreement
        (first environment).1 (second environment).1
  | .equalType _ _ _ =>
      ULift.{v, 0} Unit
  | .equalTerm _ _ _ _ =>
      (environment :
        (interpretation.ContextEnvironment
          (equalTerms derivation).context).Carrier) →
      (interpretation.TypeMeaning (equalTerms derivation).type
        environment).Agreement
          (first environment).1 (second environment).1 ×
        (interpretation.TypeMeaning (equalTerms derivation).type
          environment).Agreement
          (first environment).2.1 (second environment).2.1

def DerivationSatisfactionSelfAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment)
    (first second : DerivationSatisfaction interpretation derivation) : Type v :=
  DerivationSatisfactionSelfAgreementAtView interpretation
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation first second

def derivationSatisfactionSelfAgreementTransitiveAtView
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (first second third :
      DerivationSatisfactionAtView interpretation view derivation) :
    DerivationSatisfactionSelfAgreementAtView interpretation view derivation
        first second →
      DerivationSatisfactionSelfAgreementAtView interpretation view derivation
        second third →
      DerivationSatisfactionSelfAgreementAtView interpretation view derivation
        first third := by
  intro firstSecond secondThird
  cases view with
  | wellFormedContext _ => exact ULift.up ()
  | wellFormedType _ _ => exact ULift.up ()
  | hasType _ _ _ =>
      intro environment
      exact
        (interpretation.TypeMeaning (typedTerm derivation).type environment)
          |>.transitive (firstSecond environment) (secondThird environment)
  | equalType _ _ _ => exact ULift.up ()
  | equalTerm _ _ _ _ =>
      intro environment
      exact
        ((interpretation.TypeMeaning (equalTerms derivation).type environment)
            |>.transitive (firstSecond environment).1 (secondThird environment).1,
          (interpretation.TypeMeaning (equalTerms derivation).type environment)
            |>.transitive (firstSecond environment).2 (secondThird environment).2)

def derivationSatisfactionSelfAgreementTransitive
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment)
    (first second third : DerivationSatisfaction interpretation derivation) :
    DerivationSatisfactionSelfAgreement interpretation derivation first second →
      DerivationSatisfactionSelfAgreement interpretation derivation second third →
      DerivationSatisfactionSelfAgreement interpretation derivation first third :=
  derivationSatisfactionSelfAgreementTransitiveAtView interpretation
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation first second third

def DerivationSatisfactionRuleAgreementAtView
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (first second :
      DerivationSatisfactionAtView interpretation view derivation) : Type v :=
  match view with
  | .wellFormedContext _ => PositiveEquality first second
  | .wellFormedType _ _ => PositiveEquality first second
  | .hasType _ _ _ =>
      (environment :
        (interpretation.ContextEnvironment
          (typedTerm derivation).context).Carrier) →
      (interpretation.TypeMeaning (typedTerm derivation).type
        environment).Agreement
        (first environment).1 (second environment).1
  | .equalType _ _ _ => PositiveEquality first second
  | .equalTerm _ _ _ _ =>
      (environment :
        (interpretation.ContextEnvironment
          (equalTerms derivation).context).Carrier) →
      (interpretation.TypeMeaning (equalTerms derivation).type
        environment).Agreement
          (first environment).1 (second environment).1 ×
        (interpretation.TypeMeaning (equalTerms derivation).type
          environment).Agreement
          (first environment).2.1 (second environment).2.1

def DerivationSatisfactionRuleAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment)
    (first second : DerivationSatisfaction interpretation derivation) : Type v :=
  DerivationSatisfactionRuleAgreementAtView interpretation
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation first second

def derivationSatisfactionRuleAgreementTransitiveAtView
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (first second third :
      DerivationSatisfactionAtView interpretation view derivation) :
    DerivationSatisfactionRuleAgreementAtView interpretation view derivation
        first second →
      DerivationSatisfactionRuleAgreementAtView interpretation view derivation
        second third →
      DerivationSatisfactionRuleAgreementAtView interpretation view derivation
        first third := by
  intro firstSecond secondThird
  cases view with
  | wellFormedContext _ =>
      cases firstSecond
      exact secondThird
  | wellFormedType _ _ =>
      cases firstSecond
      exact secondThird
  | hasType _ _ _ =>
      intro environment
      exact
        (interpretation.TypeMeaning (typedTerm derivation).type environment)
          |>.transitive (firstSecond environment) (secondThird environment)
  | equalType _ _ _ =>
      cases firstSecond
      exact secondThird
  | equalTerm _ _ _ _ =>
      intro environment
      exact
        ((interpretation.TypeMeaning (equalTerms derivation).type environment)
            |>.transitive (firstSecond environment).1 (secondThird environment).1,
          (interpretation.TypeMeaning (equalTerms derivation).type environment)
            |>.transitive (firstSecond environment).2 (secondThird environment).2)

def derivationSatisfactionRuleAgreementTransitive
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment)
    (first second third : DerivationSatisfaction interpretation derivation) :
    DerivationSatisfactionRuleAgreement interpretation derivation first second →
      DerivationSatisfactionRuleAgreement interpretation derivation second third →
      DerivationSatisfactionRuleAgreement interpretation derivation first third :=
  derivationSatisfactionRuleAgreementTransitiveAtView interpretation
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation first second third

def derivationSatisfactionRuleAgreementToSelfAgreementAtView
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (first second :
      DerivationSatisfactionAtView interpretation view derivation) :
    DerivationSatisfactionRuleAgreementAtView interpretation view derivation
        first second →
      DerivationSatisfactionSelfAgreementAtView interpretation view derivation
        first second := by
  intro exact
  cases view with
  | wellFormedContext _ => exact ULift.up ()
  | wellFormedType _ _ => exact ULift.up ()
  | hasType _ _ _ => exact exact
  | equalType _ _ _ =>
      exact ULift.up ()
  | equalTerm _ _ _ _ => exact exact

def derivationSatisfactionRuleAgreementToSelfAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment)
    (first second : DerivationSatisfaction interpretation derivation) :
    DerivationSatisfactionRuleAgreement interpretation derivation first second →
      DerivationSatisfactionSelfAgreement interpretation derivation
        first second :=
  derivationSatisfactionRuleAgreementToSelfAgreementAtView interpretation
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation first second

inductive ProofLikeJudgmentView
    {ContextCode : Type}
    {TypeCode : ContextCode → Type}
    {TermCode : ContextCode → Type}
    {signature : ContextualJudgmentSignature ContextCode TypeCode TermCode} :
    {judgment : signature.Judgment} →
    ContextualJudgmentView signature judgment → Type
  | wellFormedContext (context : ContextCode) :
      ProofLikeJudgmentView (.wellFormedContext context)
  | wellFormedType (context : ContextCode)
      (type : TypeCode context) :
      ProofLikeJudgmentView (.wellFormedType context type)
  | equalType (context : ContextCode)
      (left right : TypeCode context) :
      ProofLikeJudgmentView (.equalType context left right)

theorem derivationSatisfactionAtViewEqualityOfRuleAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (proofLike : ProofLikeJudgmentView view)
    (derivation : presentation.Derivation judgment)
    (first second :
      DerivationSatisfactionAtView interpretation view derivation)
    (exact :
      DerivationSatisfactionRuleAgreementAtView interpretation view derivation
        first second) : first = second := by
  cases proofLike <;> cases exact <;> rfl

theorem derivationSatisfactionEqualityOfRuleAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (classificationExact :
      presentation.judgmentClassification.classifyJudgment judgment = view)
    (proofLike : ProofLikeJudgmentView view)
    (derivation : presentation.Derivation judgment)
    (first second : DerivationSatisfaction interpretation derivation)
    (exact :
      DerivationSatisfactionRuleAgreement interpretation derivation
        first second) : first = second := by
  cases classificationExact
  exact derivationSatisfactionAtViewEqualityOfRuleAgreement interpretation
    (presentation.judgmentClassification.classifyJudgment judgment)
    proofLike derivation first second exact

def derivationSatisfactionAtViewOfExact
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (classificationExact :
      presentation.judgmentClassification.classifyJudgment judgment = view)
    (derivation : presentation.Derivation judgment)
    (satisfaction : DerivationSatisfaction interpretation derivation) :
    DerivationSatisfactionAtView interpretation view derivation := by
  cases classificationExact
  exact satisfaction

def derivationSatisfactionRuleAgreementOfAtViewExact
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (classificationExact :
      presentation.judgmentClassification.classifyJudgment judgment = view)
    (derivation : presentation.Derivation judgment)
    (first second : DerivationSatisfaction interpretation derivation)
    (exact :
      DerivationSatisfactionRuleAgreementAtView interpretation view derivation
        (derivationSatisfactionAtViewOfExact interpretation view
          classificationExact derivation first)
        (derivationSatisfactionAtViewOfExact interpretation view
          classificationExact derivation second)) :
    DerivationSatisfactionRuleAgreement interpretation derivation
      first second := by
  cases classificationExact
  exact exact

def derivationSatisfactionSelfAgreementAtViewOfExact
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (classificationExact :
      presentation.judgmentClassification.classifyJudgment judgment = view)
    (derivation : presentation.Derivation judgment)
    (first second : DerivationSatisfaction interpretation derivation)
    (exact :
      DerivationSatisfactionSelfAgreement interpretation derivation
        first second) :
    DerivationSatisfactionSelfAgreementAtView interpretation view derivation
      (derivationSatisfactionAtViewOfExact interpretation view
        classificationExact derivation first)
      (derivationSatisfactionAtViewOfExact interpretation view
        classificationExact derivation second) := by
  cases classificationExact
  exact exact

def JudgmentSatisfaction
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    (judgment : presentation.Judgment) : Type v :=
  (derivation : presentation.Derivation judgment) →
    DerivationSatisfaction interpretation derivation

def SatisfactionDerivationList
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation) :
    {judgments : List presentation.Judgment} →
      presentation.DerivationList judgments → Type v
  | _, .nil => ULift.{v, 0} Unit
  | _, .cons head tail =>
      DerivationSatisfaction interpretation head ×
        SatisfactionDerivationList interpretation tail

def SatisfactionDerivationListSelfAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation) :
    {judgments : List presentation.Judgment} →
    (derivations : presentation.DerivationList judgments) →
    SatisfactionDerivationList interpretation derivations →
    SatisfactionDerivationList interpretation derivations → Type v
  | _, .nil, _, _ => ULift.{v, 0} Unit
  | _, .cons head tail, first, second =>
      DerivationSatisfactionSelfAgreement interpretation head
          first.1 second.1 ×
        SatisfactionDerivationListSelfAgreement interpretation tail
          first.2 second.2

def SatisfactionDerivationListRuleAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation) :
    {judgments : List presentation.Judgment} →
    (derivations : presentation.DerivationList judgments) →
    SatisfactionDerivationList interpretation derivations →
    SatisfactionDerivationList interpretation derivations → Type v
  | _, .nil, _, _ => ULift.{v, 0} Unit
  | _, .cons head tail, first, second =>
      DerivationSatisfactionRuleAgreement interpretation head
          first.1 second.1 ×
        SatisfactionDerivationListRuleAgreement interpretation tail
          first.2 second.2

structure ModelSatisfaction
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation) : Type v where
  ruleSound :
    (rule : presentation.Rule) →
    (premises :
      presentation.DerivationList
        (presentation.ruleSystem.premises rule)) →
    SatisfactionDerivationList interpretation premises →
      DerivationSatisfaction interpretation
        (CheckedRuleSystem.Derivation.apply rule premises)
  ruleSoundRespectsAgreement :
    (rule : presentation.Rule) →
    (premises :
      presentation.DerivationList
        (presentation.ruleSystem.premises rule)) →
    (first second : SatisfactionDerivationList interpretation premises) →
      DerivationSatisfactionRuleAgreement interpretation
        (CheckedRuleSystem.Derivation.apply rule premises)
        (ruleSound rule premises first)
        (ruleSound rule premises second)


/- AXIOM_AUDIT_BEGIN -/
#print axioms PositiveEquality
#print axioms PositiveEquality.ofEq
#print axioms TypeEqualitySatisfaction
#print axioms typeEqualitySatisfactionOfForwardNatural
#print axioms typeEqualityTransportAtForward
#print axioms typeEqualityTransportAtBackward
#print axioms transportTypeEqualitySatisfactionForward
#print axioms transportTypeEqualitySatisfactionBackward
#print axioms transportTermSatisfactionForwardAt
#print axioms transportTermSatisfactionBackwardAt
#print axioms DerivationSatisfactionAtView
#print axioms DerivationSatisfaction
#print axioms TypeEqualitySatisfactionSelfAgreement
#print axioms typeEqualitySatisfactionSelfAgreementOfForward
#print axioms DerivationSatisfactionSelfAgreementAtView
#print axioms DerivationSatisfactionSelfAgreement
#print axioms derivationSatisfactionSelfAgreementTransitiveAtView
#print axioms derivationSatisfactionSelfAgreementTransitive
#print axioms DerivationSatisfactionRuleAgreementAtView
#print axioms DerivationSatisfactionRuleAgreement
#print axioms derivationSatisfactionRuleAgreementTransitiveAtView
#print axioms derivationSatisfactionRuleAgreementTransitive
#print axioms derivationSatisfactionRuleAgreementToSelfAgreementAtView
#print axioms derivationSatisfactionRuleAgreementToSelfAgreement
#print axioms ProofLikeJudgmentView
#print axioms derivationSatisfactionAtViewEqualityOfRuleAgreement
#print axioms derivationSatisfactionEqualityOfRuleAgreement
#print axioms derivationSatisfactionAtViewOfExact
#print axioms derivationSatisfactionRuleAgreementOfAtViewExact
#print axioms derivationSatisfactionSelfAgreementAtViewOfExact
#print axioms JudgmentSatisfaction
#print axioms SatisfactionDerivationList
#print axioms SatisfactionDerivationListSelfAgreement
#print axioms SatisfactionDerivationListRuleAgreement
#print axioms ModelSatisfaction
/- AXIOM_AUDIT_END -/
