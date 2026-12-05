import ConstitutiveCircularity.Theory.Model.Soundness

/-!
# Exact transports of contextual models

An exact model transport extends an exact interpretation transport with the
exact preservation, in both directions, of the soundness witnesses computed
from each stored derivation.
-/

universe v

structure TypeEqualitySatisfactionAgreement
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
    (sourceSatisfaction : TypeEqualitySatisfaction source data)
    (targetSatisfaction : TypeEqualitySatisfaction target data) : Type v where
  forwardAt :
    (environment : (source.ContextEnvironment data.context).Carrier) →
    (value : (source.TypeMeaning data.left environment).Carrier) →
      (target.TypeMeaning data.right
        ((transport.environmentTransport data.context).forward
          environment)).Agreement
        ((transport.typeMeaningTransport data.right environment).forward
          ((sourceSatisfaction.transportAt environment).forward value))
        ((targetSatisfaction.transportAt
          ((transport.environmentTransport data.context).forward
            environment)).forward
          ((transport.typeMeaningTransport data.left environment).forward value))
  backwardAt :
    (environment : (target.ContextEnvironment data.context).Carrier) →
    (value : (target.TypeMeaning data.right environment).Carrier) →
      (source.TypeMeaning data.left
        ((transport.environmentTransport data.context).backward
          environment)).Agreement
        ((transport.typeMeaningTransportBackward data.left environment).forward
          ((targetSatisfaction.transportAt environment).backward value))
        ((sourceSatisfaction.transportAt
          ((transport.environmentTransport data.context).backward
            environment)).backward
          ((transport.typeMeaningTransportBackward data.right environment).forward
            value))

def transportDerivationSatisfactionForwardAtView
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionAtView source view derivation →
      DerivationSatisfactionAtView target view derivation :=
  by
  cases view with
  | wellFormedContext _ =>
      exact
        (transport.contextFormationTransport
          (formedContext derivation)).forward
  | wellFormedType _ _ =>
      exact
        (transport.typeFormationTransport (formedType derivation)).forward
  | hasType _ _ _ =>
      intro satisfaction environment
      let sourceEnvironment :=
        (transport.environmentTransport
          (typedTerm derivation).context).backward environment
      let sourceResult := satisfaction sourceEnvironment
      let targetResult :=
        transportTermSatisfactionForwardAt transport
          (typedTerm derivation) environment sourceResult.2
      exact ⟨targetResult.1, targetResult.2.1⟩
  | equalType _ _ _ =>
      exact
        transportTypeEqualitySatisfactionForward transport
          (equalTypes derivation)
  | equalTerm _ _ _ _ =>
      intro satisfaction environment
      let data := equalTerms derivation
      let environmentTransport :=
        transport.environmentTransport data.context
      let sourceEnvironment := environmentTransport.backward environment
      let sourceResult := satisfaction sourceEnvironment
      let leftResult :=
        transportTermSatisfactionForwardAt transport data.left environment
          sourceResult.2.2.1
      let rightResult :=
        transportTermSatisfactionForwardAt transport data.right environment
          sourceResult.2.2.2.1
      let mappedAgreement :=
        (transport.typeMeaningTransport data.type sourceEnvironment).forwardRespects
          sourceResult.2.2.2.2
      let transportedAgreement :=
        ((target.TypeMeaningFamily data.type).transport
          (environmentTransport.backwardForward environment)).forwardRespects
          mappedAgreement
      let finalAgreement :=
        (target.TypeMeaning data.type environment).transitive
          ((target.TypeMeaning data.type environment).symmetric leftResult.2.2)
          ((target.TypeMeaning data.type environment).transitive
            transportedAgreement rightResult.2.2)
      exact
        ⟨leftResult.1, rightResult.1,
          leftResult.2.1, rightResult.2.1, finalAgreement⟩

def transportDerivationSatisfactionBackwardAtView
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionAtView target view derivation →
      DerivationSatisfactionAtView source view derivation :=
  by
  cases view with
  | wellFormedContext _ =>
      exact
        (transport.contextFormationTransport
          (formedContext derivation)).backward
  | wellFormedType _ _ =>
      exact
        (transport.typeFormationTransport (formedType derivation)).backward
  | hasType _ _ _ =>
      intro satisfaction environment
      let targetEnvironment :=
        (transport.environmentTransport
          (typedTerm derivation).context).forward environment
      let targetResult := satisfaction targetEnvironment
      let sourceResult :=
        transportTermSatisfactionBackwardAt transport
          (typedTerm derivation) environment targetResult.2
      exact ⟨sourceResult.1, sourceResult.2.1⟩
  | equalType _ _ _ =>
      exact
        transportTypeEqualitySatisfactionBackward transport
          (equalTypes derivation)
  | equalTerm _ _ _ _ =>
      intro satisfaction environment
      let data := equalTerms derivation
      let environmentTransport :=
        transport.environmentTransport data.context
      let targetEnvironment := environmentTransport.forward environment
      let targetResult := satisfaction targetEnvironment
      let leftResult :=
        transportTermSatisfactionBackwardAt transport data.left environment
          targetResult.2.2.1
      let rightResult :=
        transportTermSatisfactionBackwardAt transport data.right environment
          targetResult.2.2.2.1
      let mappedAgreement :=
        (transport.typeMeaningTransportBackward data.type
          targetEnvironment).forwardRespects targetResult.2.2.2.2
      let transportedAgreement :=
        ((source.TypeMeaningFamily data.type).transport
          (environmentTransport.forwardBackward environment)).forwardRespects
          mappedAgreement
      let finalAgreement :=
        (source.TypeMeaning data.type environment).transitive
          ((source.TypeMeaning data.type environment).symmetric leftResult.2.2)
          ((source.TypeMeaning data.type environment).transitive
            transportedAgreement rightResult.2.2)
      exact
        ⟨leftResult.1, rightResult.1,
          leftResult.2.1, rightResult.2.1, finalAgreement⟩

def transportDerivationSatisfactionForward
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfaction source derivation →
      DerivationSatisfaction target derivation :=
  transportDerivationSatisfactionForwardAtView transport
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation

def transportDerivationSatisfactionBackward
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfaction target derivation →
      DerivationSatisfaction source derivation :=
  transportDerivationSatisfactionBackwardAtView transport
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation

def DerivationSatisfactionAgreementAtView
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (sourceSatisfaction :
      DerivationSatisfactionAtView source view derivation)
    (targetSatisfaction :
      DerivationSatisfactionAtView target view derivation) : Type v :=
  match view with
  | .wellFormedContext _ =>
      PositiveEquality
        (Carrier := target.ContextFormation (formedContext derivation))
        ((transport.contextFormationTransport
          (formedContext derivation)).forward sourceSatisfaction)
        targetSatisfaction
  | .wellFormedType _ _ =>
      PositiveEquality
        (Carrier := target.TypeFormation (formedType derivation))
        ((transport.typeFormationTransport
          (formedType derivation)).forward sourceSatisfaction)
        targetSatisfaction
  | .hasType _ _ _ =>
      (environment :
        (source.ContextEnvironment (typedTerm derivation).context).Carrier) →
      let sourceResult := sourceSatisfaction environment
      let targetResult :=
        targetSatisfaction
          ((transport.environmentTransport
            (typedTerm derivation).context).forward environment)
      (target.TypeMeaning (typedTerm derivation).type
        ((transport.environmentTransport
          (typedTerm derivation).context).forward environment)).Agreement
        ((transport.typeMeaningTransport
          (typedTerm derivation).type environment).forward sourceResult.1)
        targetResult.1
  | .equalType _ _ _ =>
      TypeEqualitySatisfactionAgreement transport (equalTypes derivation)
        sourceSatisfaction targetSatisfaction
  | .equalTerm _ _ _ _ =>
      (environment :
        (source.ContextEnvironment (equalTerms derivation).context).Carrier) →
      let sourceResult := sourceSatisfaction environment
      let targetResult :=
        targetSatisfaction
          ((transport.environmentTransport
            (equalTerms derivation).context).forward environment)
      (target.TypeMeaning (equalTerms derivation).type
        ((transport.environmentTransport
          (equalTerms derivation).context).forward environment)).Agreement
          ((transport.typeMeaningTransport
            (equalTerms derivation).type environment).forward sourceResult.1)
          targetResult.1 ×
        (target.TypeMeaning (equalTerms derivation).type
          ((transport.environmentTransport
            (equalTerms derivation).context).forward environment)).Agreement
          ((transport.typeMeaningTransport
            (equalTerms derivation).type environment).forward sourceResult.2.1)
          targetResult.2.1

def DerivationSatisfactionAgreement
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment)
    (sourceSatisfaction : DerivationSatisfaction source derivation)
    (targetSatisfaction : DerivationSatisfaction target derivation) : Type v :=
  DerivationSatisfactionAgreementAtView transport
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation sourceSatisfaction targetSatisfaction

structure TypeEqualitySatisfactionTransportExactAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)}
    (data : EqualTypesData derivation) : Type v where
  forwardExact :
    (satisfaction : TypeEqualitySatisfaction source data) →
      TypeEqualitySatisfactionAgreement transport data satisfaction
        (transportTypeEqualitySatisfactionForward transport data satisfaction)
  backwardExact :
    (satisfaction : TypeEqualitySatisfaction target data) →
      TypeEqualitySatisfactionAgreement transport data
        (transportTypeEqualitySatisfactionBackward transport data satisfaction)
        satisfaction
  forwardBackward :
    (satisfaction : TypeEqualitySatisfaction source data) →
      TypeEqualitySatisfactionSelfAgreement source data
        (transportTypeEqualitySatisfactionBackward transport data
          (transportTypeEqualitySatisfactionForward transport data
            satisfaction))
        satisfaction
  backwardForward :
    (satisfaction : TypeEqualitySatisfaction target data) →
      TypeEqualitySatisfactionSelfAgreement target data
        (transportTypeEqualitySatisfactionForward transport data
          (transportTypeEqualitySatisfactionBackward transport data
            satisfaction))
        satisfaction

def typeEqualityTransportForwardExactAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction source data)
    (environment : (source.ContextEnvironment data.context).Carrier)
    (value : (source.TypeMeaning data.left environment).Carrier) :
    (target.TypeMeaning data.right
      ((transport.environmentTransport data.context).forward
        environment)).Agreement
      ((transport.typeMeaningTransport data.right environment).forward
        ((satisfaction.transportAt environment).forward value))
      (((transportTypeEqualitySatisfactionForward transport data satisfaction)
        |>.transportAt
          ((transport.environmentTransport data.context).forward
            environment)).forward
        ((transport.typeMeaningTransport data.left environment).forward
          value)) := by
  let environmentTransport := transport.environmentTransport data.context
  let returnedEnvironment :=
    environmentTransport.backward (environmentTransport.forward environment)
  let returnedExact := environmentTransport.forwardBackward environment
  let returnedTargetExact :=
    environmentTransport.forwardRespects returnedExact
  let targetReturn :=
    environmentTransport.backwardForward
      (environmentTransport.forward environment)
  let returnedLeftValue :=
    (transport.typeMeaningTransportBackward data.left
      (environmentTransport.forward environment)).forward
      ((transport.typeMeaningTransport data.left environment).forward value)
  let returnedRightValue :=
    (satisfaction.transportAt returnedEnvironment).forward returnedLeftValue
  let mappedReturnedRightValue :=
    (transport.typeMeaningTransport data.right returnedEnvironment).forward
      returnedRightValue
  let leftRoundTrip :=
    transport.naturality.typeMeaningForwardBackwardExact data.left environment
      value
  let sourceNatural :=
    satisfaction.forwardNatural returnedExact returnedLeftValue
  let sourceNormalized :=
    (source.TypeMeaning data.right environment).transitive sourceNatural
      ((satisfaction.transportAt environment).forwardRespects leftRoundTrip)
  let targetNatural :=
    transport.naturality.typeMeaningEnvironmentForwardNatural data.right
      returnedExact returnedRightValue
  let mappedSourceNormalized :=
    (transport.typeMeaningTransport data.right environment).forwardRespects
      sourceNormalized
  let targetNormalized :=
    (target.TypeMeaning data.right
      (environmentTransport.forward environment)).transitive targetNatural
      mappedSourceNormalized
  let compareReturns :=
    (target.TypeMeaningFamily data.right).transportParallel
      returnedTargetExact targetReturn mappedReturnedRightValue
  exact
    (target.TypeMeaning data.right
      (environmentTransport.forward environment)).transitive
      ((target.TypeMeaning data.right
        (environmentTransport.forward environment)).symmetric targetNormalized)
      compareReturns

def typeEqualityTransportBackwardForwardExactAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction target data)
    (environment : (source.ContextEnvironment data.context).Carrier)
    (value : (source.TypeMeaning data.left environment).Carrier) :
    (target.TypeMeaning data.right
      ((transport.environmentTransport data.context).forward
        environment)).Agreement
      ((transport.typeMeaningTransport data.right environment).forward
        (((transportTypeEqualitySatisfactionBackward transport data satisfaction)
          |>.transportAt environment).forward value))
      ((satisfaction.transportAt
        ((transport.environmentTransport data.context).forward
          environment)).forward
        ((transport.typeMeaningTransport data.left environment).forward
          value)) := by
  let environmentTransport := transport.environmentTransport data.context
  let targetEnvironment := environmentTransport.forward environment
  let returnedEnvironment := environmentTransport.backward targetEnvironment
  let returnedExact := environmentTransport.forwardBackward environment
  let returnedTargetExact :=
    environmentTransport.forwardRespects returnedExact
  let targetReturn := environmentTransport.backwardForward targetEnvironment
  let targetValue :=
    (satisfaction.transportAt targetEnvironment).forward
      ((transport.typeMeaningTransport data.left environment).forward value)
  let returnedSourceValue :=
    (transport.typeMeaningTransportBackward data.right
      targetEnvironment).forward targetValue
  let normalizedSourceValue :=
    ((source.TypeMeaningFamily data.right).transport returnedExact).forward
      returnedSourceValue
  let remappedValue :=
    (transport.typeMeaningTransport data.right environment).forward
      normalizedSourceValue
  let forwardNatural :=
    transport.naturality.typeMeaningEnvironmentForwardNatural data.right
      returnedExact returnedSourceValue
  let compareReturns :=
    (target.TypeMeaningFamily data.right).transportParallel
      returnedTargetExact targetReturn
      ((transport.typeMeaningTransport data.right returnedEnvironment).forward
        returnedSourceValue)
  let backwardForward :=
    transport.naturality.typeMeaningBackwardForwardExact data.right
      targetEnvironment targetValue
  exact
    (target.TypeMeaning data.right targetEnvironment).transitive
      ((target.TypeMeaning data.right targetEnvironment).symmetric
        forwardNatural)
      ((target.TypeMeaning data.right targetEnvironment).transitive
        compareReturns backwardForward)

def typeEqualityTransportForwardBackwardExactAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction source data)
    (environment : (target.ContextEnvironment data.context).Carrier)
    (value : (target.TypeMeaning data.right environment).Carrier) :
    (source.TypeMeaning data.left
      ((transport.environmentTransport data.context).backward
        environment)).Agreement
      ((transport.typeMeaningTransportBackward data.left environment).forward
        (((transportTypeEqualitySatisfactionForward transport data satisfaction)
          |>.transportAt environment).backward value))
      ((satisfaction.transportAt
        ((transport.environmentTransport data.context).backward
          environment)).backward
        ((transport.typeMeaningTransportBackward data.right environment).forward
          value)) := by
  let environmentTransport := transport.environmentTransport data.context
  let sourceEnvironment := environmentTransport.backward environment
  let targetReturn := environmentTransport.backwardForward environment
  let returnedTargetValue :=
    ((target.TypeMeaningFamily data.right).transport targetReturn).backward value
  let sourceRightValue :=
    (transport.typeMeaningTransport data.right sourceEnvironment).backward
      returnedTargetValue
  let sourceLeftValue :=
    (satisfaction.transportAt sourceEnvironment).backward sourceRightValue
  let backwardLeft :=
    transport.typeMeaningTransportBackward data.left environment
  let returnedSourceLeft :=
    backwardLeft.forward (backwardLeft.backward sourceLeftValue)
  let combinedRight :=
    ExactSemanticTransport.compose
      (transport.typeMeaningTransport data.right sourceEnvironment)
      ((target.TypeMeaningFamily data.right).transport targetReturn)
  let backwardForward :=
    transport.naturality.typeMeaningBackwardForwardExact data.right
      environment value
  let mappedBackwardForward := combinedRight.backwardRespects backwardForward
  let normalizeRight :
      (source.TypeMeaning data.right sourceEnvironment).Agreement
        ((transport.typeMeaningTransportBackward data.right environment).forward
          value)
        sourceRightValue :=
    (source.TypeMeaning data.right sourceEnvironment).transitive
      ((source.TypeMeaning data.right sourceEnvironment).symmetric
        (combinedRight.forwardBackward
          ((transport.typeMeaningTransportBackward data.right
            environment).forward value)))
      mappedBackwardForward
  exact
    (source.TypeMeaning data.left sourceEnvironment).transitive
      (backwardLeft.backwardForward sourceLeftValue)
      ((satisfaction.transportAt sourceEnvironment).backwardRespects
        ((source.TypeMeaning data.right sourceEnvironment).symmetric
          normalizeRight))

def typeEqualityTransportForwardExactBackwardAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction source data)
    (environment : (target.ContextEnvironment data.context).Carrier)
    (value : (target.TypeMeaning data.right environment).Carrier) :
    (source.TypeMeaning data.left
      ((transport.environmentTransport data.context).backward
        environment)).Agreement
      ((transport.typeMeaningTransportBackward data.left environment).forward
        (((transportTypeEqualitySatisfactionForward transport data satisfaction)
          |>.transportAt environment).backward value))
      ((satisfaction.transportAt
        ((transport.environmentTransport data.context).backward
          environment)).backward
        ((transport.typeMeaningTransportBackward data.right environment).forward
          value)) := by
  let environmentTransport := transport.environmentTransport data.context
  let sourceEnvironment := environmentTransport.backward environment
  let targetEnvironment := environmentTransport.forward sourceEnvironment
  let targetReturn := environmentTransport.backwardForward environment
  let leftVertical :=
    ExactSemanticTransport.compose
      (transport.typeMeaningTransport data.left sourceEnvironment)
      ((target.TypeMeaningFamily data.left).transport targetReturn)
  let rightVertical :=
    ExactSemanticTransport.compose
      (transport.typeMeaningTransport data.right sourceEnvironment)
      ((target.TypeMeaningFamily data.right).transport targetReturn)
  let transportedSatisfaction :=
    transportTypeEqualitySatisfactionForward transport data satisfaction
  let forwardSquare := fun
      (sourceValue : (source.TypeMeaning data.left sourceEnvironment).Carrier) =>
    (target.TypeMeaning data.right environment).transitive
      (((target.TypeMeaningFamily data.right).transport
        targetReturn).forwardRespects
        (typeEqualityTransportForwardExactAt transport data satisfaction
          sourceEnvironment sourceValue))
      (transportedSatisfaction.forwardNatural targetReturn
        ((transport.typeMeaningTransport data.left sourceEnvironment).forward
          sourceValue))
  let reverseSquare :=
    ExactSemanticTransport.squareBackward
      (satisfaction.transportAt sourceEnvironment)
      (transportedSatisfaction.transportAt environment)
      leftVertical rightVertical forwardSquare value
  let leftBackward :=
    transport.typeMeaningTransportBackward data.left environment
  let rightBackward :=
    transport.typeMeaningTransportBackward data.right environment
  let normalizeLeft :
      (source.TypeMeaning data.left sourceEnvironment).Agreement
        (leftBackward.forward
          ((transportedSatisfaction.transportAt environment).backward value))
        (leftVertical.backward
          ((transportedSatisfaction.transportAt environment).backward value)) :=
    (source.TypeMeaning data.left sourceEnvironment).transitive
      ((source.TypeMeaning data.left sourceEnvironment).symmetric
        (leftVertical.forwardBackward
          (leftBackward.forward
            ((transportedSatisfaction.transportAt environment).backward
              value))))
      (leftVertical.backwardRespects
        (transport.naturality.typeMeaningBackwardForwardExact data.left
          environment
          ((transportedSatisfaction.transportAt environment).backward value)))
  let normalizeRight :
      (source.TypeMeaning data.right sourceEnvironment).Agreement
        (rightVertical.backward value) (rightBackward.forward value) :=
    (source.TypeMeaning data.right sourceEnvironment).transitive
      ((source.TypeMeaning data.right sourceEnvironment).symmetric
        (rightVertical.backwardRespects
          (transport.naturality.typeMeaningBackwardForwardExact data.right
            environment value)))
      (rightVertical.forwardBackward (rightBackward.forward value))
  exact
    (source.TypeMeaning data.left sourceEnvironment).transitive normalizeLeft
      ((source.TypeMeaning data.left sourceEnvironment).transitive
        reverseSquare
        ((satisfaction.transportAt sourceEnvironment).backwardRespects
          normalizeRight))

def typeEqualityTransportBackwardExactBackwardAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction target data)
    (environment : (target.ContextEnvironment data.context).Carrier)
    (value : (target.TypeMeaning data.right environment).Carrier) :
    (source.TypeMeaning data.left
      ((transport.environmentTransport data.context).backward
        environment)).Agreement
      ((transport.typeMeaningTransportBackward data.left environment).forward
        ((satisfaction.transportAt environment).backward value))
      (((transportTypeEqualitySatisfactionBackward transport data satisfaction)
        |>.transportAt
          ((transport.environmentTransport data.context).backward
            environment)).backward
        ((transport.typeMeaningTransportBackward data.right environment).forward
          value)) := by
  let environmentTransport := transport.environmentTransport data.context
  let sourceEnvironment := environmentTransport.backward environment
  let targetReturn := environmentTransport.backwardForward environment
  let leftVertical :=
    ExactSemanticTransport.compose
      (transport.typeMeaningTransport data.left sourceEnvironment)
      ((target.TypeMeaningFamily data.left).transport targetReturn)
  let rightVertical :=
    ExactSemanticTransport.compose
      (transport.typeMeaningTransport data.right sourceEnvironment)
      ((target.TypeMeaningFamily data.right).transport targetReturn)
  let transportedSatisfaction :=
    transportTypeEqualitySatisfactionBackward transport data satisfaction
  let forwardSquare := fun
      (sourceValue : (source.TypeMeaning data.left sourceEnvironment).Carrier) =>
    (target.TypeMeaning data.right environment).transitive
      (((target.TypeMeaningFamily data.right).transport
        targetReturn).forwardRespects
        (typeEqualityTransportBackwardForwardExactAt transport data satisfaction
          sourceEnvironment sourceValue))
      (satisfaction.forwardNatural targetReturn
        ((transport.typeMeaningTransport data.left sourceEnvironment).forward
          sourceValue))
  let reverseSquare :=
    ExactSemanticTransport.squareBackward
      (transportedSatisfaction.transportAt sourceEnvironment)
      (satisfaction.transportAt environment)
      leftVertical rightVertical forwardSquare value
  let leftBackward :=
    transport.typeMeaningTransportBackward data.left environment
  let rightBackward :=
    transport.typeMeaningTransportBackward data.right environment
  let normalizeLeft :
      (source.TypeMeaning data.left sourceEnvironment).Agreement
        (leftBackward.forward
          ((satisfaction.transportAt environment).backward value))
        (leftVertical.backward
          ((satisfaction.transportAt environment).backward value)) :=
    (source.TypeMeaning data.left sourceEnvironment).transitive
      ((source.TypeMeaning data.left sourceEnvironment).symmetric
        (leftVertical.forwardBackward
          (leftBackward.forward
            ((satisfaction.transportAt environment).backward value))))
      (leftVertical.backwardRespects
        (transport.naturality.typeMeaningBackwardForwardExact data.left
          environment ((satisfaction.transportAt environment).backward value)))
  let normalizeRight :
      (source.TypeMeaning data.right sourceEnvironment).Agreement
        (rightVertical.backward value) (rightBackward.forward value) :=
    (source.TypeMeaning data.right sourceEnvironment).transitive
      ((source.TypeMeaning data.right sourceEnvironment).symmetric
        (rightVertical.backwardRespects
          (transport.naturality.typeMeaningBackwardForwardExact data.right
            environment value)))
      (rightVertical.forwardBackward (rightBackward.forward value))
  exact
    (source.TypeMeaning data.left sourceEnvironment).transitive normalizeLeft
      ((source.TypeMeaning data.left sourceEnvironment).transitive
        reverseSquare
        ((transportedSatisfaction.transportAt sourceEnvironment)
          |>.backwardRespects normalizeRight))

def typeEqualityTransportBackwardForwardSelfExactAt
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {rawContext : presentation.ContextCode}
    {leftCode rightCode : presentation.TypeCode rawContext}
    {derivation :
      presentation.Derivation
        (presentation.judgments.equalType rawContext leftCode rightCode)}
    (data : EqualTypesData derivation)
    (satisfaction : TypeEqualitySatisfaction target data)
    (environment : (target.ContextEnvironment data.context).Carrier)
    (value : (target.TypeMeaning data.left environment).Carrier) :
    (target.TypeMeaning data.right environment).Agreement
      (((transportTypeEqualitySatisfactionForward transport data
        (transportTypeEqualitySatisfactionBackward transport data
          satisfaction)) |>.transportAt environment).forward value)
      ((satisfaction.transportAt environment).forward value) := by
  let environmentTransport := transport.environmentTransport data.context
  let sourceEnvironment := environmentTransport.backward environment
  let targetEnvironment := environmentTransport.forward sourceEnvironment
  let targetReturn := environmentTransport.backwardForward environment
  let backwardSatisfaction :=
    transportTypeEqualitySatisfactionBackward transport data satisfaction
  let sourceValue :=
    (transport.typeMeaningTransportBackward data.left environment).forward value
  let core :=
    typeEqualityTransportBackwardForwardExactAt transport data satisfaction
      sourceEnvironment sourceValue
  let mappedCore :=
    ((target.TypeMeaningFamily data.right).transport
      targetReturn).forwardRespects core
  let targetNatural := satisfaction.forwardNatural targetReturn
    ((transport.typeMeaningTransport data.left sourceEnvironment).forward
      sourceValue)
  let inputRoundTrip :=
    transport.naturality.typeMeaningBackwardForwardExact data.left
      environment value
  exact
    (target.TypeMeaning data.right environment).transitive mappedCore
      ((target.TypeMeaning data.right environment).transitive targetNatural
        ((satisfaction.transportAt environment).forwardRespects inputRoundTrip))

structure TypeEqualitySatisfactionTransportExactness
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target) : Type v where
  exactAt :
    {rawContext : presentation.ContextCode} →
    {leftCode rightCode : presentation.TypeCode rawContext} →
    (derivation :
      presentation.Derivation
        (presentation.judgments.equalType
          rawContext leftCode rightCode)) →
      TypeEqualitySatisfactionTransportExactAt transport
        (equalTypes derivation)

namespace TypeEqualitySatisfactionTransportExactness

def reflexive
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation) :
    TypeEqualitySatisfactionTransportExactness
      (ExactInterpretationTransport.reflexive interpretation) where
  exactAt := fun derivation => {
    forwardExact := by
      intro satisfaction
      constructor
      · intro environment value
        let family :=
          interpretation.TypeMeaningFamily (equalTypes derivation).right
        let same :=
          (interpretation.ContextEnvironment
            (equalTypes derivation).context).reflexive environment
        simpa [transportTypeEqualitySatisfactionForward,
          typeEqualitySatisfactionOfForwardNatural,
          typeEqualityTransportAtForward,
          ExactInterpretationTransport.reflexive,
          ExactSemanticTransport.reflexive, ExactSemanticTransport.compose,
          id] using
          (family.object environment).symmetric
            (family.forwardAtReflexiveProof environment same
              ((satisfaction.transportAt environment).forward value))
      · intro environment value
        let family :=
          interpretation.TypeMeaningFamily (equalTypes derivation).right
        let same :=
          (interpretation.ContextEnvironment
            (equalTypes derivation).context).reflexive environment
        simpa [transportTypeEqualitySatisfactionForward,
          typeEqualitySatisfactionOfForwardNatural,
          typeEqualityTransportAtForward,
          ExactInterpretationTransport.reflexive,
          ExactSemanticTransport.reflexive, ExactSemanticTransport.compose,
          id] using
          (satisfaction.transportAt environment).backwardRespects
            (family.backwardAtReflexiveProof environment same value)
    backwardExact := by
      intro satisfaction
      constructor
      · intro environment value
        let family :=
          interpretation.TypeMeaningFamily (equalTypes derivation).right
        let same :=
          (interpretation.ContextEnvironment
            (equalTypes derivation).context).reflexive environment
        simpa [transportTypeEqualitySatisfactionBackward,
          typeEqualitySatisfactionOfForwardNatural,
          typeEqualityTransportAtBackward,
          ExactInterpretationTransport.reflexive,
          ExactSemanticTransport.reflexive, ExactSemanticTransport.compose,
          id] using
          family.forwardAtReflexiveProof environment same
            ((satisfaction.transportAt environment).forward value)
      · intro environment value
        let family :=
          interpretation.TypeMeaningFamily (equalTypes derivation).right
        let same :=
          (interpretation.ContextEnvironment
            (equalTypes derivation).context).reflexive environment
        simpa [transportTypeEqualitySatisfactionBackward,
          typeEqualitySatisfactionOfForwardNatural,
          typeEqualityTransportAtBackward,
          ExactInterpretationTransport.reflexive,
          ExactSemanticTransport.reflexive, ExactSemanticTransport.compose,
          id] using
          (satisfaction.transportAt environment).backwardRespects
            ((family.object environment).symmetric
              (family.backwardAtReflexiveProof environment same value))
    forwardBackward := by
      intro satisfaction
      constructor
      · intro environment value
        let family :=
          interpretation.TypeMeaningFamily (equalTypes derivation).right
        let same :=
          (interpretation.ContextEnvironment
            (equalTypes derivation).context).reflexive environment
        let member := (satisfaction.transportAt environment).forward value
        simpa [transportTypeEqualitySatisfactionForward,
          transportTypeEqualitySatisfactionBackward,
          typeEqualitySatisfactionOfForwardNatural,
          typeEqualityTransportAtForward, typeEqualityTransportAtBackward,
          ExactInterpretationTransport.reflexive,
          ExactSemanticTransport.reflexive, ExactSemanticTransport.compose,
          id] using
          (family.object environment).transitive
            (family.forwardAtReflexiveProof environment same
              ((family.transport same).forward member))
            (family.forwardAtReflexiveProof environment same member)
      · intro environment value
        let family :=
          interpretation.TypeMeaningFamily (equalTypes derivation).right
        let same :=
          (interpretation.ContextEnvironment
            (equalTypes derivation).context).reflexive environment
        simpa [transportTypeEqualitySatisfactionForward,
          transportTypeEqualitySatisfactionBackward,
          typeEqualitySatisfactionOfForwardNatural,
          typeEqualityTransportAtForward, typeEqualityTransportAtBackward,
          ExactInterpretationTransport.reflexive,
          ExactSemanticTransport.reflexive, ExactSemanticTransport.compose,
          id] using
          (satisfaction.transportAt environment).backwardRespects
            ((family.object environment).transitive
              (family.backwardAtReflexiveProof environment same
                ((family.transport same).backward value))
              (family.backwardAtReflexiveProof environment same value))
    backwardForward := by
      intro satisfaction
      constructor
      · intro environment value
        let family :=
          interpretation.TypeMeaningFamily (equalTypes derivation).right
        let same :=
          (interpretation.ContextEnvironment
            (equalTypes derivation).context).reflexive environment
        let member := (satisfaction.transportAt environment).forward value
        simpa [transportTypeEqualitySatisfactionForward,
          transportTypeEqualitySatisfactionBackward,
          typeEqualitySatisfactionOfForwardNatural,
          typeEqualityTransportAtForward, typeEqualityTransportAtBackward,
          ExactInterpretationTransport.reflexive,
          ExactSemanticTransport.reflexive, ExactSemanticTransport.compose,
          id] using
          (family.object environment).transitive
            (family.forwardAtReflexiveProof environment same
              ((family.transport same).forward member))
            (family.forwardAtReflexiveProof environment same member)
      · intro environment value
        let family :=
          interpretation.TypeMeaningFamily (equalTypes derivation).right
        let same :=
          (interpretation.ContextEnvironment
            (equalTypes derivation).context).reflexive environment
        simpa [transportTypeEqualitySatisfactionForward,
          transportTypeEqualitySatisfactionBackward,
          typeEqualitySatisfactionOfForwardNatural,
          typeEqualityTransportAtForward, typeEqualityTransportAtBackward,
          ExactInterpretationTransport.reflexive,
          ExactSemanticTransport.reflexive, ExactSemanticTransport.compose,
          id] using
          (satisfaction.transportAt environment).backwardRespects
            ((family.object environment).transitive
              (family.backwardAtReflexiveProof environment same
                ((family.transport same).backward value))
              (family.backwardAtReflexiveProof environment same value))
  }

def ofTransport
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target) :
    TypeEqualitySatisfactionTransportExactness transport where
  exactAt := by
    intro rawContext leftCode rightCode derivation
    let data := equalTypes derivation
    exact {
      forwardExact := by
        intro satisfaction
        exact {
          forwardAt :=
            typeEqualityTransportForwardExactAt transport data satisfaction
          backwardAt :=
            typeEqualityTransportForwardExactBackwardAt transport data
              satisfaction }
      backwardExact := by
        intro satisfaction
        exact {
          forwardAt :=
            typeEqualityTransportBackwardForwardExactAt transport data
              satisfaction
          backwardAt :=
            typeEqualityTransportBackwardExactBackwardAt transport data
              satisfaction }
      forwardBackward := by
        intro satisfaction
        let forwardSatisfaction :=
          transportTypeEqualitySatisfactionForward transport data satisfaction
        let returnedSatisfaction :=
          transportTypeEqualitySatisfactionBackward transport data
            forwardSatisfaction
        exact
          typeEqualitySatisfactionSelfAgreementOfForward source data
            returnedSatisfaction satisfaction (by
              intro environment value
              let returnedSquare :=
                typeEqualityTransportBackwardForwardExactAt transport data
                  forwardSatisfaction environment value
              let directSquare :=
                typeEqualityTransportForwardExactAt transport data satisfaction
                  environment value
              exact
                (transport.typeMeaningTransport data.right environment)
                  |>.reflectsAgreement
                    ((target.TypeMeaning data.right
                      ((transport.environmentTransport data.context).forward
                        environment)).transitive returnedSquare
                      ((target.TypeMeaning data.right
                        ((transport.environmentTransport
                          data.context).forward environment)).symmetric
                        directSquare)))
      backwardForward := by
        intro satisfaction
        let returnedSatisfaction :=
          transportTypeEqualitySatisfactionForward transport data
            (transportTypeEqualitySatisfactionBackward transport data
              satisfaction)
        exact
          typeEqualitySatisfactionSelfAgreementOfForward target data
            returnedSatisfaction satisfaction
            (typeEqualityTransportBackwardForwardSelfExactAt transport data
              satisfaction) }

end TypeEqualitySatisfactionTransportExactness

structure DerivationSatisfactionTransportAtView
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment) : Type v where
  forwardExact :
    (satisfaction :
      DerivationSatisfactionAtView source view derivation) →
      DerivationSatisfactionAgreementAtView transport view derivation
        satisfaction
        (transportDerivationSatisfactionForwardAtView transport view derivation
          satisfaction)
  backwardExact :
    (satisfaction :
      DerivationSatisfactionAtView target view derivation) →
      DerivationSatisfactionAgreementAtView transport view derivation
        (transportDerivationSatisfactionBackwardAtView transport view derivation
          satisfaction)
        satisfaction
  forwardBackward :
    (satisfaction :
      DerivationSatisfactionAtView source view derivation) →
      DerivationSatisfactionSelfAgreementAtView source view derivation
        (transportDerivationSatisfactionBackwardAtView transport view derivation
          (transportDerivationSatisfactionForwardAtView transport view derivation
            satisfaction))
        satisfaction
  backwardForward :
    (satisfaction :
      DerivationSatisfactionAtView target view derivation) →
      DerivationSatisfactionSelfAgreementAtView target view derivation
        (transportDerivationSatisfactionForwardAtView transport view derivation
          (transportDerivationSatisfactionBackwardAtView transport view derivation
            satisfaction))
        satisfaction

def DerivationSatisfactionTransport
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) : Type v :=
  DerivationSatisfactionTransportAtView transport
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation

namespace DerivationSatisfactionTransport

def forward
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    {transport : ExactInterpretationTransport source target}
    {judgment : presentation.Judgment}
    {derivation : presentation.Derivation judgment}
    (_ : DerivationSatisfactionTransport transport derivation) :
    DerivationSatisfaction source derivation →
      DerivationSatisfaction target derivation :=
  transportDerivationSatisfactionForward transport derivation

def backward
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    {transport : ExactInterpretationTransport source target}
    {judgment : presentation.Judgment}
    {derivation : presentation.Derivation judgment}
    (_ : DerivationSatisfactionTransport transport derivation) :
    DerivationSatisfaction target derivation →
      DerivationSatisfaction source derivation :=
  transportDerivationSatisfactionBackward transport derivation

end DerivationSatisfactionTransport

def derivationSatisfactionTransportAtView
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    (typeEqualityExact :
      TypeEqualitySatisfactionTransportExactness transport)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionTransportAtView transport view derivation := by
  cases view with
  | wellFormedContext _ =>
      let exactTransport :=
        transport.contextFormationTransport (formedContext derivation)
      exact
        { forwardExact := fun _ => .reflexive
          backwardExact := fun satisfaction =>
            PositiveEquality.ofEq (exactTransport.backwardForward satisfaction)
          forwardBackward := fun _ => ULift.up ()
          backwardForward := fun _ => ULift.up () }
  | wellFormedType _ _ =>
      let exactTransport :=
        transport.typeFormationTransport (formedType derivation)
      exact
        { forwardExact := fun _ => .reflexive
          backwardExact := fun satisfaction =>
            PositiveEquality.ofEq (exactTransport.backwardForward satisfaction)
          forwardBackward := fun _ => ULift.up ()
          backwardForward := fun _ => ULift.up () }
  | hasType _ _ _ =>
      let typed := typedTerm derivation
      let environmentTransport :=
        transport.environmentTransport typed.context
      exact
        { forwardExact := by
            intro satisfaction environment
            let sourceResult := satisfaction environment
            let directRealization :=
              transport.termRealizationForward typed environment sourceResult.2
            let targetSatisfaction :=
              transportDerivationSatisfactionForwardAtView transport
                (.hasType _ _ _) derivation satisfaction
            let targetResult :=
              targetSatisfaction (environmentTransport.forward environment)
            exact target.termRealizationFunctional typed
              (environmentTransport.forward environment)
              directRealization targetResult.2
          backwardExact := by
            intro satisfaction environment
            let sourceSatisfaction :=
              transportDerivationSatisfactionBackwardAtView transport
                (.hasType _ _ _) derivation satisfaction
            let sourceResult := sourceSatisfaction environment
            let directRealization :=
              transport.termRealizationForward typed environment sourceResult.2
            let targetResult :=
              satisfaction (environmentTransport.forward environment)
            exact target.termRealizationFunctional typed
              (environmentTransport.forward environment)
              directRealization targetResult.2
          forwardBackward := by
            intro satisfaction environment
            let roundTrip :=
              transportDerivationSatisfactionBackwardAtView transport
                (.hasType _ _ _) derivation
                (transportDerivationSatisfactionForwardAtView transport
                  (.hasType _ _ _) derivation satisfaction)
            exact source.termRealizationFunctional typed environment
              (roundTrip environment).2 (satisfaction environment).2
          backwardForward := by
            intro satisfaction environment
            let roundTrip :=
              transportDerivationSatisfactionForwardAtView transport
                (.hasType _ _ _) derivation
                (transportDerivationSatisfactionBackwardAtView transport
                  (.hasType _ _ _) derivation satisfaction)
            exact target.termRealizationFunctional typed environment
              (roundTrip environment).2 (satisfaction environment).2 }
  | equalType _ _ _ =>
      let exact := typeEqualityExact.exactAt derivation
      exact
        { forwardExact := exact.forwardExact
          backwardExact := exact.backwardExact
          forwardBackward := fun _ => ULift.up ()
          backwardForward := fun _ => ULift.up () }
  | equalTerm _ _ _ _ =>
      let data := equalTerms derivation
      let environmentTransport :=
        transport.environmentTransport data.context
      exact
        { forwardExact := by
            intro satisfaction environment
            let sourceResult := satisfaction environment
            let targetSatisfaction :=
              transportDerivationSatisfactionForwardAtView transport
                (.equalTerm _ _ _ _) derivation satisfaction
            let targetResult :=
              targetSatisfaction (environmentTransport.forward environment)
            exact
              (target.termRealizationFunctional data.left
                  (environmentTransport.forward environment)
                  (transport.termRealizationForward data.left environment
                    sourceResult.2.2.1)
                  targetResult.2.2.1,
                target.termRealizationFunctional data.right
                  (environmentTransport.forward environment)
                  (transport.termRealizationForward data.right environment
                    sourceResult.2.2.2.1)
                  targetResult.2.2.2.1)
          backwardExact := by
            intro satisfaction environment
            let sourceSatisfaction :=
              transportDerivationSatisfactionBackwardAtView transport
                (.equalTerm _ _ _ _) derivation satisfaction
            let sourceResult := sourceSatisfaction environment
            let targetResult :=
              satisfaction (environmentTransport.forward environment)
            exact
              (target.termRealizationFunctional data.left
                  (environmentTransport.forward environment)
                  (transport.termRealizationForward data.left environment
                    sourceResult.2.2.1)
                  targetResult.2.2.1,
                target.termRealizationFunctional data.right
                  (environmentTransport.forward environment)
                  (transport.termRealizationForward data.right environment
                    sourceResult.2.2.2.1)
                  targetResult.2.2.2.1)
          forwardBackward := by
            intro satisfaction environment
            let roundTrip :=
              transportDerivationSatisfactionBackwardAtView transport
                (.equalTerm _ _ _ _) derivation
                (transportDerivationSatisfactionForwardAtView transport
                  (.equalTerm _ _ _ _) derivation satisfaction)
            exact
              (source.termRealizationFunctional data.left environment
                  (roundTrip environment).2.2.1
                  (satisfaction environment).2.2.1,
                source.termRealizationFunctional data.right environment
                  (roundTrip environment).2.2.2.1
                  (satisfaction environment).2.2.2.1)
          backwardForward := by
            intro satisfaction environment
            let roundTrip :=
              transportDerivationSatisfactionForwardAtView transport
                (.equalTerm _ _ _ _) derivation
                (transportDerivationSatisfactionBackwardAtView transport
                  (.equalTerm _ _ _ _) derivation satisfaction)
            exact
              (target.termRealizationFunctional data.left environment
                  (roundTrip environment).2.2.1
                  (satisfaction environment).2.2.1,
                target.termRealizationFunctional data.right environment
                  (roundTrip environment).2.2.2.1
                  (satisfaction environment).2.2.2.1) }

def derivationSatisfactionTransport
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    (typeEqualityExact :
      TypeEqualitySatisfactionTransportExactness transport)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionTransport transport derivation :=
  derivationSatisfactionTransportAtView transport typeEqualityExact
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation

def reflexiveAgreementToSelfAgreementAtView
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (first second :
      DerivationSatisfactionAtView interpretation view derivation) :
    DerivationSatisfactionAgreementAtView
      (ExactInterpretationTransport.reflexive interpretation)
      view derivation first second →
    DerivationSatisfactionSelfAgreementAtView interpretation view derivation
      first second := by
  intro exact
  cases view with
  | wellFormedContext _ =>
      exact ULift.up ()
  | wellFormedType _ _ =>
      exact ULift.up ()
  | hasType _ _ _ =>
      intro environment
      simpa [ExactInterpretationTransport.reflexive,
        ExactSemanticTransport.reflexive, id] using exact environment
  | equalType _ _ _ =>
      exact ULift.up ()
  | equalTerm _ _ _ _ =>
      intro environment
      simpa [ExactInterpretationTransport.reflexive,
        ExactSemanticTransport.reflexive, id] using exact environment

def reverseReflexiveAgreementToSelfAgreementAtView
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (first second :
      DerivationSatisfactionAtView interpretation view derivation) :
    DerivationSatisfactionAgreementAtView
      (ExactInterpretationTransport.reflexive interpretation)
      view derivation first second →
    DerivationSatisfactionSelfAgreementAtView interpretation view derivation
      second first := by
  intro exact
  cases view with
  | wellFormedContext _ =>
      exact ULift.up ()
  | wellFormedType _ _ =>
      exact ULift.up ()
  | hasType _ _ _ =>
      intro environment
      exact
        (interpretation.TypeMeaning (typedTerm derivation).type
          environment).symmetric (by
            simpa [ExactInterpretationTransport.reflexive,
              ExactSemanticTransport.reflexive, id] using exact environment)
  | equalType _ _ _ =>
      exact ULift.up ()
  | equalTerm _ _ _ _ =>
      intro environment
      constructor
      · exact
          (interpretation.TypeMeaning (equalTerms derivation).type
            environment).symmetric (by
              simpa [ExactInterpretationTransport.reflexive,
                ExactSemanticTransport.reflexive, id] using
                (exact environment).1)
      · exact
          (interpretation.TypeMeaning (equalTerms derivation).type
            environment).symmetric (by
              simpa [ExactInterpretationTransport.reflexive,
                ExactSemanticTransport.reflexive, id] using
                (exact environment).2)

def forwardSelfAgreementOfBackwardSelfAgreementAtView
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    (typeEqualityExactness :
      TypeEqualitySatisfactionTransportExactness transport)
    {judgment : presentation.Judgment}
    (view : ContextualJudgmentView presentation.judgments judgment)
    (derivation : presentation.Derivation judgment)
    (sourceSatisfaction :
      DerivationSatisfactionAtView source view derivation)
    (targetSatisfaction :
      DerivationSatisfactionAtView target view derivation) :
    DerivationSatisfactionSelfAgreementAtView source view derivation
        (transportDerivationSatisfactionBackwardAtView transport view derivation
          targetSatisfaction)
        sourceSatisfaction →
      DerivationSatisfactionSelfAgreementAtView target view derivation
        (transportDerivationSatisfactionForwardAtView transport view derivation
          sourceSatisfaction)
        targetSatisfaction := by
  intro backwardAgreement
  let satisfactionTransport :=
    derivationSatisfactionTransportAtView transport typeEqualityExactness
      view derivation
  cases view with
  | wellFormedContext _ =>
      exact ULift.up ()
  | wellFormedType _ _ =>
      exact ULift.up ()
  | hasType _ _ _ =>
      intro environment
      let forwardSatisfaction :=
        transportDerivationSatisfactionForwardAtView transport
          (.hasType _ _ _) derivation sourceSatisfaction
      exact
        target.termRealizationFunctional (typedTerm derivation) environment
          (forwardSatisfaction environment).2
          (targetSatisfaction environment).2
  | equalType _ _ _ =>
      exact ULift.up ()
  | equalTerm _ _ _ _ =>
      intro environment
      let forwardSatisfaction :=
        transportDerivationSatisfactionForwardAtView transport
          (.equalTerm _ _ _ _) derivation sourceSatisfaction
      exact
        (target.termRealizationFunctional (equalTerms derivation).left
            environment (forwardSatisfaction environment).2.2.1
            (targetSatisfaction environment).2.2.1,
          target.termRealizationFunctional (equalTerms derivation).right
            environment (forwardSatisfaction environment).2.2.2.1
            (targetSatisfaction environment).2.2.2.1)

def forwardSelfAgreementOfBackwardSelfAgreement
    {presentation : ContextualPresentation}
    {source target : Interpretation.{v} presentation}
    (transport : ExactInterpretationTransport source target)
    (typeEqualityExactness :
      TypeEqualitySatisfactionTransportExactness transport)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment)
    (sourceSatisfaction : DerivationSatisfaction source derivation)
    (targetSatisfaction : DerivationSatisfaction target derivation) :
    DerivationSatisfactionSelfAgreement source derivation
        (transportDerivationSatisfactionBackward transport derivation
          targetSatisfaction)
        sourceSatisfaction →
      DerivationSatisfactionSelfAgreement target derivation
        (transportDerivationSatisfactionForward transport derivation
          sourceSatisfaction)
        targetSatisfaction :=
  forwardSelfAgreementOfBackwardSelfAgreementAtView transport
    typeEqualityExactness
    (presentation.judgmentClassification.classifyJudgment judgment)
    derivation sourceSatisfaction targetSatisfaction

structure ExactModelTransport
    {presentation : ContextualPresentation}
    (source target : Model.{v} presentation) : Type v where
  interpretation :
    ExactInterpretationTransport
      source.interpretation target.interpretation
  typeEqualityExactness :
    TypeEqualitySatisfactionTransportExactness interpretation
  soundnessForwardExact :
    {judgment : presentation.Judgment} →
    (derivation : presentation.Derivation judgment) →
      let satisfactionTransport :=
        derivationSatisfactionTransport interpretation
          typeEqualityExactness derivation
      DerivationSatisfactionSelfAgreement target.interpretation derivation
        (satisfactionTransport.forward
          (derivationSatisfaction source derivation))
        (derivationSatisfaction target derivation)
  soundnessBackwardExact :
    {judgment : presentation.Judgment} →
    (derivation : presentation.Derivation judgment) →
      let satisfactionTransport :=
        derivationSatisfactionTransport interpretation
          typeEqualityExactness derivation
      DerivationSatisfactionSelfAgreement source.interpretation derivation
        (satisfactionTransport.backward
          (derivationSatisfaction target derivation))
        (derivationSatisfaction source derivation)

namespace ExactModelTransport

def reflexive
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation) :
    ExactModelTransport model model where
  interpretation := ExactInterpretationTransport.reflexive model.interpretation
  typeEqualityExactness :=
    TypeEqualitySatisfactionTransportExactness.reflexive model.interpretation
  soundnessForwardExact := by
    intro judgment derivation
    let transport :=
      derivationSatisfactionTransport
        (ExactInterpretationTransport.reflexive model.interpretation)
        (TypeEqualitySatisfactionTransportExactness.reflexive
          model.interpretation)
        derivation
    exact
      reverseReflexiveAgreementToSelfAgreementAtView model.interpretation
        (presentation.judgmentClassification.classifyJudgment judgment)
        derivation _ _
        (transport.forwardExact (derivationSatisfaction model derivation))
  soundnessBackwardExact := by
    intro judgment derivation
    let transport :=
      derivationSatisfactionTransport
        (ExactInterpretationTransport.reflexive model.interpretation)
        (TypeEqualitySatisfactionTransportExactness.reflexive
          model.interpretation)
        derivation
    exact
      reflexiveAgreementToSelfAgreementAtView model.interpretation
        (presentation.judgmentClassification.classifyJudgment judgment)
        derivation _ _
        (transport.backwardExact (derivationSatisfaction model derivation))

def satisfaction
    {presentation : ContextualPresentation}
    {source target : Model.{v} presentation}
    (transport : ExactModelTransport source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionTransport transport.interpretation derivation :=
  derivationSatisfactionTransport transport.interpretation
    transport.typeEqualityExactness derivation

end ExactModelTransport

/- AXIOM_AUDIT_BEGIN -/
#print axioms TypeEqualitySatisfactionAgreement
#print axioms transportDerivationSatisfactionForwardAtView
#print axioms transportDerivationSatisfactionBackwardAtView
#print axioms transportDerivationSatisfactionForward
#print axioms transportDerivationSatisfactionBackward
#print axioms DerivationSatisfactionAgreementAtView
#print axioms DerivationSatisfactionAgreement
#print axioms TypeEqualitySatisfactionSelfAgreement
#print axioms DerivationSatisfactionSelfAgreementAtView
#print axioms DerivationSatisfactionSelfAgreement
#print axioms TypeEqualitySatisfactionTransportExactAt
#print axioms TypeEqualitySatisfactionTransportExactness
#print axioms TypeEqualitySatisfactionTransportExactness.reflexive
#print axioms typeEqualityTransportForwardExactAt
#print axioms typeEqualityTransportBackwardForwardExactAt
#print axioms typeEqualityTransportForwardBackwardExactAt
#print axioms typeEqualityTransportForwardExactBackwardAt
#print axioms typeEqualityTransportBackwardExactBackwardAt
#print axioms typeEqualityTransportBackwardForwardSelfExactAt
#print axioms TypeEqualitySatisfactionTransportExactness.ofTransport
#print axioms DerivationSatisfactionTransportAtView
#print axioms DerivationSatisfactionTransport
#print axioms DerivationSatisfactionTransport.forward
#print axioms DerivationSatisfactionTransport.backward
#print axioms derivationSatisfactionTransportAtView
#print axioms derivationSatisfactionTransport
#print axioms ExactModelTransport
#print axioms reflexiveAgreementToSelfAgreementAtView
#print axioms reverseReflexiveAgreementToSelfAgreementAtView
#print axioms forwardSelfAgreementOfBackwardSelfAgreementAtView
#print axioms forwardSelfAgreementOfBackwardSelfAgreement
#print axioms ExactModelTransport.reflexive
#print axioms ExactModelTransport.satisfaction
/- AXIOM_AUDIT_END -/
