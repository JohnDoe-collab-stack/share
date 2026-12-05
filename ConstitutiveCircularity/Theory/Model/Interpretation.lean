import ConstitutiveCircularity.Theory.Contextual.FormedObjects
import ConstitutiveCircularity.Theory.Model.SemanticObject

/-!
# Contextual interpretations

An interpretation consumes formed and typed objects.  Context coherence is a
proof-relevant transport with explicit identity, composition, and parallel-path
laws; substitution realization has the same constructive reindexing authority
as term realization.
-/

universe v

structure InterpretationData
    (presentation : ContextualPresentation) : Type (v + 1) where
  ContextEnvironment : FormedContext presentation → SemanticObject.{v}
  ContextFormation : FormedContext presentation → Type v
  TypeMeaningFamily :
    (formed : FormedType presentation) →
      SemanticFamily (ContextEnvironment formed.context)
  TypeFormation : FormedType presentation → Type v
  TermRealization :
    (typed : TypedTerm presentation) →
    (environment : (ContextEnvironment typed.context).Carrier) →
    ((TypeMeaningFamily typed.type).object environment).Carrier → Type v
  SubstitutionRealization :
    (typed : TypedSubstitution presentation) →
    (ContextEnvironment typed.sourceContext).Carrier →
    (ContextEnvironment typed.targetContext).Carrier → Type v
  contextCoherence :
    (left right : FormedContext presentation) →
      SameFormedContext left right →
        ExactSemanticTransport
          (ContextEnvironment left) (ContextEnvironment right)
  contextCoherenceRefl :
    (formed : FormedContext presentation) →
    (environment : (ContextEnvironment formed).Carrier) →
      (ContextEnvironment formed).Agreement
        ((contextCoherence formed formed ⟨rfl⟩).forward environment)
        environment
  contextCoherenceTrans :
    {left middle right : FormedContext presentation} →
    (leftMiddle : SameFormedContext left middle) →
    (middleRight : SameFormedContext middle right) →
    (environment : (ContextEnvironment left).Carrier) →
      (ContextEnvironment right).Agreement
        ((contextCoherence middle right middleRight).forward
          ((contextCoherence left middle leftMiddle).forward environment))
        ((contextCoherence left right
          ⟨leftMiddle.contextCodeExact.trans
            middleRight.contextCodeExact⟩).forward environment)
  contextCoherenceParallel :
    {left right : FormedContext presentation} →
    (first second : SameFormedContext left right) →
    (environment : (ContextEnvironment left).Carrier) →
      (ContextEnvironment right).Agreement
        ((contextCoherence left right first).forward environment)
        ((contextCoherence left right second).forward environment)
  emptySubstitutionRealization :
    (source : FormedContext presentation) →
    (environment : (ContextEnvironment source).Carrier) →
      Σ target :
          (ContextEnvironment
            (emptyTypedSubstitution source).targetContext).Carrier,
        SubstitutionRealization
          (emptyTypedSubstitution source) environment target
  extendSubstitutionRealization :
    (initial : TypedSubstitution presentation) →
    (typeCode : presentation.TypeCode initial.targetCode) →
    (typeFormation :
      presentation.Derivation
        (presentation.judgments.wellFormedType
          initial.targetCode typeCode)) →
    (termCode : presentation.TermCode initial.sourceContext.code) →
    (termTyping :
      presentation.Derivation
        (presentation.judgments.hasType initial.sourceContext.code termCode
          (presentation.contextualOperations.substituteType
            initial.code typeCode))) →
    (environment : (ContextEnvironment initial.sourceContext).Carrier) →
    (initialTarget : (ContextEnvironment initial.targetContext).Carrier) →
    SubstitutionRealization initial environment initialTarget →
    (componentValue :
      ((TypeMeaningFamily
        (typedSubstitutionComponent
          initial typeCode termCode termTyping).type).object
        environment).Carrier) →
    TermRealization
      (typedSubstitutionComponent initial typeCode termCode termTyping)
      environment componentValue →
      Σ target :
          (ContextEnvironment
            (extendTypedSubstitution initial typeCode typeFormation
              termCode termTyping).targetContext).Carrier,
        SubstitutionRealization
          (extendTypedSubstitution initial typeCode typeFormation
            termCode termTyping)
          environment target
  substitutionRealizationFunctional :
    (typed : TypedSubstitution presentation) →
    (environment : (ContextEnvironment typed.sourceContext).Carrier) →
    {leftTarget rightTarget :
      (ContextEnvironment typed.targetContext).Carrier} →
    SubstitutionRealization typed environment leftTarget →
    SubstitutionRealization typed environment rightTarget →
      (ContextEnvironment typed.targetContext).Agreement
        leftTarget rightTarget
  typeCoherence :
    (left right : FormedType presentation) →
    (same : SameFormedType left right) →
    (environment : (ContextEnvironment left.context).Carrier) →
      ExactSemanticTransport
        ((TypeMeaningFamily left).object environment)
        ((TypeMeaningFamily right).object
          ((contextCoherence _ _ same.contextExact).forward environment))
  typeCoherenceRefl :
    (formed : FormedType presentation) →
    (environment : (ContextEnvironment formed.context).Carrier) →
    (value : ((TypeMeaningFamily formed).object environment).Carrier) →
      let same : SameFormedType formed formed := ⟨⟨rfl⟩, .rfl⟩
      let environmentReturn :=
        contextCoherenceRefl formed.context environment
      ((TypeMeaningFamily formed).object environment).Agreement
        (((TypeMeaningFamily formed).transport environmentReturn).forward
          ((typeCoherence formed formed same environment).forward value))
        value
  typeCoherenceSquare :
    {first second third fourth : FormedType presentation} →
    (firstSecond : SameFormedType first second) →
    (secondFourth : SameFormedType second fourth) →
    (firstThird : SameFormedType first third) →
    (thirdFourth : SameFormedType third fourth) →
    (environment : (ContextEnvironment first.context).Carrier) →
    (value : ((TypeMeaningFamily first).object environment).Carrier) →
      let secondEnvironment :=
        (contextCoherence first.context second.context
          firstSecond.contextExact).forward environment
      let thirdEnvironment :=
        (contextCoherence first.context third.context
          firstThird.contextExact).forward environment
      let leftEnvironment :=
        (contextCoherence second.context fourth.context
          secondFourth.contextExact).forward secondEnvironment
      let rightEnvironment :=
        (contextCoherence third.context fourth.context
          thirdFourth.contextExact).forward thirdEnvironment
      let leftDirect : SameFormedContext first.context fourth.context :=
        ⟨firstSecond.contextExact.contextCodeExact.trans
          secondFourth.contextExact.contextCodeExact⟩
      let rightDirect : SameFormedContext first.context fourth.context :=
        ⟨firstThird.contextExact.contextCodeExact.trans
          thirdFourth.contextExact.contextCodeExact⟩
      let environmentSquare :
          (ContextEnvironment fourth.context).Agreement
            leftEnvironment rightEnvironment :=
        (ContextEnvironment fourth.context).transitive
          (contextCoherenceTrans firstSecond.contextExact
            secondFourth.contextExact environment)
          ((ContextEnvironment fourth.context).transitive
            (contextCoherenceParallel leftDirect rightDirect environment)
            ((ContextEnvironment fourth.context).symmetric
              (contextCoherenceTrans firstThird.contextExact
                thirdFourth.contextExact environment)))
      ((TypeMeaningFamily fourth).object rightEnvironment).Agreement
        (((TypeMeaningFamily fourth).transport environmentSquare).forward
          ((typeCoherence second fourth secondFourth secondEnvironment).forward
            ((typeCoherence first second firstSecond environment).forward
              value)))
        ((typeCoherence third fourth thirdFourth thirdEnvironment).forward
          ((typeCoherence first third firstThird environment).forward value))
  typeCoherenceEnvironmentNatural :
    (left right : FormedType presentation) →
    (same : SameFormedType left right) →
    {leftEnvironment rightEnvironment :
      (ContextEnvironment left.context).Carrier} →
    (environmentExact :
      (ContextEnvironment left.context).Agreement
        leftEnvironment rightEnvironment) →
    (value : ((TypeMeaningFamily left).object leftEnvironment).Carrier) →
      ((TypeMeaningFamily right).object
        ((contextCoherence left.context right.context
          same.contextExact).forward rightEnvironment)).Agreement
        (((TypeMeaningFamily right).transport
          ((contextCoherence left.context right.context
            same.contextExact).forwardRespects environmentExact)).forward
          ((typeCoherence left right same leftEnvironment).forward value))
        ((typeCoherence left right same rightEnvironment).forward
          (((TypeMeaningFamily left).transport environmentExact).forward value))
  typeCoherenceInverse :
    (left right : FormedType presentation) →
    (same : SameFormedType left right) →
    (environment : (ContextEnvironment left.context).Carrier) →
    (value : ((TypeMeaningFamily left).object environment).Carrier) →
      let reverse := sameFormedTypeSymmetric same
      let rightEnvironment :=
        (contextCoherence left.context right.context
          same.contextExact).forward environment
      let direct : SameFormedContext left.context left.context :=
        ⟨same.contextExact.contextCodeExact.trans
          reverse.contextExact.contextCodeExact⟩
      let returnedEnvironment :=
        (contextCoherence right.context left.context
          reverse.contextExact).forward rightEnvironment
      let environmentReturn :
          (ContextEnvironment left.context).Agreement
            returnedEnvironment environment :=
        (ContextEnvironment left.context).transitive
          (contextCoherenceTrans same.contextExact reverse.contextExact
            environment)
          ((ContextEnvironment left.context).transitive
            (contextCoherenceParallel direct ⟨rfl⟩ environment)
            (contextCoherenceRefl left.context environment))
      ((TypeMeaningFamily left).object environment).Agreement
        (((TypeMeaningFamily left).transport environmentReturn).forward
          ((typeCoherence right left reverse rightEnvironment).forward
            ((typeCoherence left right same environment).forward value)))
        value
  termRealizationFunctional :
    (typed : TypedTerm presentation) →
    (environment : (ContextEnvironment typed.context).Carrier) →
    {leftValue rightValue :
      ((TypeMeaningFamily typed.type).object environment).Carrier} →
    TermRealization typed environment leftValue →
    TermRealization typed environment rightValue →
      ((TypeMeaningFamily typed.type).object environment).Agreement
        leftValue rightValue
  termRealizationReindex :
    (left right : TypedTerm presentation) →
    (same : SameTypedTerm left right) →
    (environment : (ContextEnvironment left.context).Carrier) →
    {leftValue : ((TypeMeaningFamily left.type).object environment).Carrier} →
    TermRealization left environment leftValue →
      Σ rightValue :
          ((TypeMeaningFamily right.type).object
            ((contextCoherence _ _ same.contextExact).forward
              environment)).Carrier,
        TermRealization right
          ((contextCoherence _ _ same.contextExact).forward environment)
          rightValue ×
        ((TypeMeaningFamily right.type).object
          ((contextCoherence _ _ same.contextExact).forward environment)).Agreement
          ((typeCoherence left.type right.type
            ⟨same.contextExact, same.typeCodeExact⟩ environment).forward
            leftValue)
          rightValue
  substitutionCoherence :
    (left right : TypedSubstitution presentation) →
    (same : SameTypedSubstitution left right) →
    (environment : (ContextEnvironment left.sourceContext).Carrier) →
    {leftEnvironment : (ContextEnvironment left.targetContext).Carrier} →
    {rightEnvironment : (ContextEnvironment right.targetContext).Carrier} →
    SubstitutionRealization left environment leftEnvironment →
    SubstitutionRealization right
      ((contextCoherence _ _ same.sourceExact).forward environment)
      rightEnvironment →
      (ContextEnvironment right.targetContext).Agreement
        ((contextCoherence _ _ same.targetExact).forward leftEnvironment)
        rightEnvironment
  substitutionRealizationReindex :
    (left right : TypedSubstitution presentation) →
    (same : SameTypedSubstitution left right) →
    (environment : (ContextEnvironment left.sourceContext).Carrier) →
    {leftTarget : (ContextEnvironment left.targetContext).Carrier} →
    SubstitutionRealization left environment leftTarget →
      Σ rightTarget :
          (ContextEnvironment right.targetContext).Carrier,
        SubstitutionRealization right
          ((contextCoherence _ _ same.sourceExact).forward environment)
          rightTarget ×
        (ContextEnvironment right.targetContext).Agreement
          ((contextCoherence _ _ same.targetExact).forward leftTarget)
          rightTarget
  termRealizationRespectsEnvironment :
    (typed : TypedTerm presentation) →
    {left right : (ContextEnvironment typed.context).Carrier} →
    (same : (ContextEnvironment typed.context).Agreement left right) →
    {value : ((TypeMeaningFamily typed.type).object left).Carrier} →
    TermRealization typed left value →
      Σ targetValue : ((TypeMeaningFamily typed.type).object right).Carrier,
        TermRealization typed right targetValue ×
        ((TypeMeaningFamily typed.type).object right).Agreement
          (((TypeMeaningFamily typed.type).transport same).forward value)
          targetValue
  termRealizationRespectsValue :
    (typed : TypedTerm presentation) →
    (environment : (ContextEnvironment typed.context).Carrier) →
    {leftValue rightValue :
      ((TypeMeaningFamily typed.type).object environment).Carrier} →
    (same :
      ((TypeMeaningFamily typed.type).object environment).Agreement
        leftValue rightValue) →
    TermRealization typed environment leftValue →
      TermRealization typed environment rightValue
  substitutionRealizationRespectsEnvironment :
    (typed : TypedSubstitution presentation) →
    {left right : (ContextEnvironment typed.sourceContext).Carrier} →
    (same : (ContextEnvironment typed.sourceContext).Agreement left right) →
    {target : (ContextEnvironment typed.targetContext).Carrier} →
    SubstitutionRealization typed left target →
      Σ target' : (ContextEnvironment typed.targetContext).Carrier,
        SubstitutionRealization typed right target' ×
        (ContextEnvironment typed.targetContext).Agreement target target'
  substitutionRealizationRespectsTarget :
    (typed : TypedSubstitution presentation) →
    (environment : (ContextEnvironment typed.sourceContext).Carrier) →
    {leftTarget rightTarget :
      (ContextEnvironment typed.targetContext).Carrier} →
    (same :
      (ContextEnvironment typed.targetContext).Agreement
        leftTarget rightTarget) →
    SubstitutionRealization typed environment leftTarget →
      SubstitutionRealization typed environment rightTarget

namespace InterpretationData

abbrev TypeMeaning {presentation : ContextualPresentation}
    (interpretation : InterpretationData.{v} presentation)
    (formed : FormedType presentation)
    (environment :
      (interpretation.ContextEnvironment formed.context).Carrier) :
    SemanticObject.{v} :=
  (interpretation.TypeMeaningFamily formed).object environment

/-- Compare two context-coherence paths with the same endpoints. -/
def contextCoherenceParallelPath
    {presentation : ContextualPresentation}
    (interpretation : InterpretationData.{v} presentation)
    {first second third fourth : FormedContext presentation}
    (firstSecond : SameFormedContext first second)
    (secondFourth : SameFormedContext second fourth)
    (firstThird : SameFormedContext first third)
    (thirdFourth : SameFormedContext third fourth)
    (environment : (interpretation.ContextEnvironment first).Carrier) :
    (interpretation.ContextEnvironment fourth).Agreement
      ((interpretation.contextCoherence second fourth secondFourth).forward
        ((interpretation.contextCoherence first second firstSecond).forward
          environment))
      ((interpretation.contextCoherence third fourth thirdFourth).forward
        ((interpretation.contextCoherence first third firstThird).forward
          environment)) := by
  let leftDirect : SameFormedContext first fourth :=
    ⟨firstSecond.contextCodeExact.trans secondFourth.contextCodeExact⟩
  let rightDirect : SameFormedContext first fourth :=
    ⟨firstThird.contextCodeExact.trans thirdFourth.contextCodeExact⟩
  exact
    (interpretation.ContextEnvironment fourth).transitive
      (interpretation.contextCoherenceTrans firstSecond secondFourth
        environment)
      ((interpretation.ContextEnvironment fourth).transitive
        (interpretation.contextCoherenceParallel leftDirect rightDirect
          environment)
        ((interpretation.ContextEnvironment fourth).symmetric
          (interpretation.contextCoherenceTrans firstThird thirdFourth
            environment)))

/-- Compare two context-coherence paths after the received intermediate
environment has been aligned.  This is the semantic square used by structural
actions whose formation receipts are distinct but constitute the same formed
objects. -/
def contextCoherencePathAgreement
    {presentation : ContextualPresentation}
    (interpretation : InterpretationData.{v} presentation)
    {first second third fourth : FormedContext presentation}
    (firstSecond : SameFormedContext first second)
    (secondFourth : SameFormedContext second fourth)
    (firstThird : SameFormedContext first third)
    (thirdFourth : SameFormedContext third fourth)
    (firstEnvironment :
      (interpretation.ContextEnvironment first).Carrier)
    (secondEnvironment :
      (interpretation.ContextEnvironment second).Carrier)
    (secondExact :
      (interpretation.ContextEnvironment second).Agreement
        ((interpretation.contextCoherence first second firstSecond).forward
          firstEnvironment)
        secondEnvironment) :
    (interpretation.ContextEnvironment fourth).Agreement
      ((interpretation.contextCoherence third fourth thirdFourth).forward
        ((interpretation.contextCoherence first third firstThird).forward
          firstEnvironment))
      ((interpretation.contextCoherence second fourth secondFourth).forward
        secondEnvironment) :=
  (interpretation.ContextEnvironment fourth).transitive
    ((interpretation.ContextEnvironment fourth).symmetric
      (contextCoherenceParallelPath interpretation firstSecond secondFourth
        firstThird thirdFourth firstEnvironment))
    ((interpretation.contextCoherence second fourth
      secondFourth).forwardRespects secondExact)

/-- Transport a type meaning between two formed types while consuming the
received agreement between their actual environments. -/
def typeCoherenceAtEnvironment
    {presentation : ContextualPresentation}
    (interpretation : InterpretationData.{v} presentation)
    {left right : FormedType presentation}
    (same : SameFormedType left right)
    (leftEnvironment :
      (interpretation.ContextEnvironment left.context).Carrier)
    (rightEnvironment :
      (interpretation.ContextEnvironment right.context).Carrier)
    (environmentExact :
      (interpretation.ContextEnvironment right.context).Agreement
        ((interpretation.contextCoherence left.context right.context
          same.contextExact).forward leftEnvironment)
        rightEnvironment) :
    ExactSemanticTransport
      (interpretation.TypeMeaning left leftEnvironment)
      (interpretation.TypeMeaning right rightEnvironment) :=
  ExactSemanticTransport.compose
    (interpretation.typeCoherence left right same leftEnvironment)
    ((interpretation.TypeMeaningFamily right).transport environmentExact)

/-- The environment-adjusted type transports preserve every formed-type
square.  This theorem is derived from the primitive type square, environment
naturality, and the composition and parallel-path laws of semantic families. -/
def typeCoherenceAtEnvironmentSquare
    {presentation : ContextualPresentation}
    (interpretation : InterpretationData.{v} presentation)
    {first second third fourth : FormedType presentation}
    (firstSecond : SameFormedType first second)
    (secondFourth : SameFormedType second fourth)
    (firstThird : SameFormedType first third)
    (thirdFourth : SameFormedType third fourth)
    (firstEnvironment :
      (interpretation.ContextEnvironment first.context).Carrier)
    (secondEnvironment :
      (interpretation.ContextEnvironment second.context).Carrier)
    (thirdEnvironment :
      (interpretation.ContextEnvironment third.context).Carrier)
    (fourthEnvironment :
      (interpretation.ContextEnvironment fourth.context).Carrier)
    (firstSecondEnvironmentExact :
      (interpretation.ContextEnvironment second.context).Agreement
        ((interpretation.contextCoherence first.context second.context
          firstSecond.contextExact).forward firstEnvironment)
        secondEnvironment)
    (secondFourthEnvironmentExact :
      (interpretation.ContextEnvironment fourth.context).Agreement
        ((interpretation.contextCoherence second.context fourth.context
          secondFourth.contextExact).forward secondEnvironment)
        fourthEnvironment)
    (firstThirdEnvironmentExact :
      (interpretation.ContextEnvironment third.context).Agreement
        ((interpretation.contextCoherence first.context third.context
          firstThird.contextExact).forward firstEnvironment)
        thirdEnvironment)
    (thirdFourthEnvironmentExact :
      (interpretation.ContextEnvironment fourth.context).Agreement
        ((interpretation.contextCoherence third.context fourth.context
          thirdFourth.contextExact).forward thirdEnvironment)
        fourthEnvironment)
    (value : (interpretation.TypeMeaning first firstEnvironment).Carrier) :
    (interpretation.TypeMeaning fourth fourthEnvironment).Agreement
      ((interpretation.typeCoherenceAtEnvironment secondFourth
        secondEnvironment fourthEnvironment secondFourthEnvironmentExact).forward
        ((interpretation.typeCoherenceAtEnvironment firstSecond
          firstEnvironment secondEnvironment firstSecondEnvironmentExact).forward
          value))
      ((interpretation.typeCoherenceAtEnvironment thirdFourth
        thirdEnvironment fourthEnvironment thirdFourthEnvironmentExact).forward
        ((interpretation.typeCoherenceAtEnvironment firstThird
          firstEnvironment thirdEnvironment firstThirdEnvironmentExact).forward
          value)) := by
  let secondCanonical :=
    (interpretation.contextCoherence first.context second.context
      firstSecond.contextExact).forward firstEnvironment
  let thirdCanonical :=
    (interpretation.contextCoherence first.context third.context
      firstThird.contextExact).forward firstEnvironment
  let leftCanonical :=
    (interpretation.contextCoherence second.context fourth.context
      secondFourth.contextExact).forward secondCanonical
  let rightCanonical :=
    (interpretation.contextCoherence third.context fourth.context
      thirdFourth.contextExact).forward thirdCanonical
  let leftDirect : SameFormedContext first.context fourth.context :=
    ⟨firstSecond.contextExact.contextCodeExact.trans
      secondFourth.contextExact.contextCodeExact⟩
  let rightDirect : SameFormedContext first.context fourth.context :=
    ⟨firstThird.contextExact.contextCodeExact.trans
      thirdFourth.contextExact.contextCodeExact⟩
  let environmentSquare :
      (interpretation.ContextEnvironment fourth.context).Agreement
        leftCanonical rightCanonical :=
    (interpretation.ContextEnvironment fourth.context).transitive
      (interpretation.contextCoherenceTrans firstSecond.contextExact
        secondFourth.contextExact firstEnvironment)
      ((interpretation.ContextEnvironment fourth.context).transitive
        (interpretation.contextCoherenceParallel leftDirect rightDirect
          firstEnvironment)
        ((interpretation.ContextEnvironment fourth.context).symmetric
          (interpretation.contextCoherenceTrans firstThird.contextExact
            thirdFourth.contextExact firstEnvironment)))
  let secondValue :=
    (interpretation.typeCoherence first second firstSecond
      firstEnvironment).forward value
  let thirdValue :=
    (interpretation.typeCoherence first third firstThird
      firstEnvironment).forward value
  let leftCanonicalValue :=
    (interpretation.typeCoherence second fourth secondFourth
      secondCanonical).forward secondValue
  let rightCanonicalValue :=
    (interpretation.typeCoherence third fourth thirdFourth
      thirdCanonical).forward thirdValue
  let leftEnvironmentStep :=
    (interpretation.contextCoherence second.context fourth.context
      secondFourth.contextExact).forwardRespects
      firstSecondEnvironmentExact
  let rightEnvironmentStep :=
    (interpretation.contextCoherence third.context fourth.context
      thirdFourth.contextExact).forwardRespects
      firstThirdEnvironmentExact
  let leftComposite :=
    (interpretation.ContextEnvironment fourth.context).transitive
      leftEnvironmentStep secondFourthEnvironmentExact
  let rightComposite :=
    (interpretation.ContextEnvironment fourth.context).transitive
      rightEnvironmentStep thirdFourthEnvironmentExact
  let square :=
    interpretation.typeCoherenceSquare firstSecond secondFourth
      firstThird thirdFourth firstEnvironment value
  let secondNatural :=
    interpretation.typeCoherenceEnvironmentNatural second fourth
      secondFourth firstSecondEnvironmentExact secondValue
  let thirdNatural :=
    interpretation.typeCoherenceEnvironmentNatural third fourth
      thirdFourth firstThirdEnvironmentExact thirdValue
  let actualLeftCore :=
    (interpretation.typeCoherence second fourth secondFourth
      secondEnvironment).forward
      (((interpretation.TypeMeaningFamily second).transport
        firstSecondEnvironmentExact).forward secondValue)
  let actualRightCore :=
    (interpretation.typeCoherence third fourth thirdFourth
      thirdEnvironment).forward
      (((interpretation.TypeMeaningFamily third).transport
        firstThirdEnvironmentExact).forward thirdValue)
  have normalizeLeft :
      (interpretation.TypeMeaning fourth fourthEnvironment).Agreement
        (((interpretation.TypeMeaningFamily fourth).transport
          leftComposite).forward leftCanonicalValue)
        (((interpretation.TypeMeaningFamily fourth).transport
          secondFourthEnvironmentExact).forward actualLeftCore) := by
    exact
      (interpretation.TypeMeaning fourth fourthEnvironment).transitive
        ((interpretation.TypeMeaning fourth fourthEnvironment).symmetric
          ((interpretation.TypeMeaningFamily fourth).transportTrans
            leftEnvironmentStep secondFourthEnvironmentExact
            leftCanonicalValue))
        ((interpretation.TypeMeaningFamily fourth).transport
          secondFourthEnvironmentExact |>.forwardRespects secondNatural)
  have normalizeRight :
      (interpretation.TypeMeaning fourth fourthEnvironment).Agreement
        (((interpretation.TypeMeaningFamily fourth).transport
          rightComposite).forward rightCanonicalValue)
        (((interpretation.TypeMeaningFamily fourth).transport
          thirdFourthEnvironmentExact).forward actualRightCore) := by
    exact
      (interpretation.TypeMeaning fourth fourthEnvironment).transitive
        ((interpretation.TypeMeaning fourth fourthEnvironment).symmetric
          ((interpretation.TypeMeaningFamily fourth).transportTrans
            rightEnvironmentStep thirdFourthEnvironmentExact
            rightCanonicalValue))
        ((interpretation.TypeMeaningFamily fourth).transport
          thirdFourthEnvironmentExact |>.forwardRespects thirdNatural)
  let squareThenRight :=
    (interpretation.ContextEnvironment fourth.context).transitive
      environmentSquare rightComposite
  have compareLeftPath :
      (interpretation.TypeMeaning fourth fourthEnvironment).Agreement
        (((interpretation.TypeMeaningFamily fourth).transport
          leftComposite).forward leftCanonicalValue)
        (((interpretation.TypeMeaningFamily fourth).transport
          squareThenRight).forward leftCanonicalValue) :=
    (interpretation.TypeMeaningFamily fourth).transportParallel
      leftComposite squareThenRight leftCanonicalValue
  have expandSquareThenRight :
      (interpretation.TypeMeaning fourth fourthEnvironment).Agreement
        (((interpretation.TypeMeaningFamily fourth).transport
          squareThenRight).forward leftCanonicalValue)
        (((interpretation.TypeMeaningFamily fourth).transport
          rightComposite).forward
          (((interpretation.TypeMeaningFamily fourth).transport
            environmentSquare).forward leftCanonicalValue)) :=
    (interpretation.TypeMeaning fourth fourthEnvironment).symmetric
      ((interpretation.TypeMeaningFamily fourth).transportTrans
        environmentSquare rightComposite leftCanonicalValue)
  have mappedSquare :
      (interpretation.TypeMeaning fourth fourthEnvironment).Agreement
        (((interpretation.TypeMeaningFamily fourth).transport
          rightComposite).forward
          (((interpretation.TypeMeaningFamily fourth).transport
            environmentSquare).forward leftCanonicalValue))
        (((interpretation.TypeMeaningFamily fourth).transport
          rightComposite).forward rightCanonicalValue) :=
    ((interpretation.TypeMeaningFamily fourth).transport
      rightComposite).forwardRespects square
  exact
    (interpretation.TypeMeaning fourth fourthEnvironment).transitive
      ((interpretation.TypeMeaning fourth fourthEnvironment).symmetric
        normalizeLeft)
      ((interpretation.TypeMeaning fourth fourthEnvironment).transitive
        compareLeftPath
        ((interpretation.TypeMeaning fourth fourthEnvironment).transitive
          expandSquareThenRight
          ((interpretation.TypeMeaning fourth fourthEnvironment).transitive
            mappedSquare normalizeRight)))

/-- The environment-adjusted type transport along two consecutive formed-type
relations agrees with the transport along their composite. -/
def typeCoherenceAtEnvironmentTrans
    {presentation : ContextualPresentation}
    (interpretation : InterpretationData.{v} presentation)
    {first middle final : FormedType presentation}
    (firstMiddle : SameFormedType first middle)
    (middleFinal : SameFormedType middle final)
    (firstEnvironment :
      (interpretation.ContextEnvironment first.context).Carrier)
    (middleEnvironment :
      (interpretation.ContextEnvironment middle.context).Carrier)
    (finalEnvironment :
      (interpretation.ContextEnvironment final.context).Carrier)
    (firstMiddleEnvironmentExact :
      (interpretation.ContextEnvironment middle.context).Agreement
        ((interpretation.contextCoherence first.context middle.context
          firstMiddle.contextExact).forward firstEnvironment)
        middleEnvironment)
    (middleFinalEnvironmentExact :
      (interpretation.ContextEnvironment final.context).Agreement
        ((interpretation.contextCoherence middle.context final.context
          middleFinal.contextExact).forward middleEnvironment)
        finalEnvironment)
    (value : (interpretation.TypeMeaning first firstEnvironment).Carrier) :
    let composite : SameFormedType first final :=
      sameFormedTypeTransitive firstMiddle middleFinal
    let directEnvironmentExact :
        (interpretation.ContextEnvironment final.context).Agreement
          ((interpretation.contextCoherence first.context final.context
            composite.contextExact).forward firstEnvironment)
          finalEnvironment :=
      (interpretation.ContextEnvironment final.context).transitive
        ((interpretation.ContextEnvironment final.context).symmetric
          (interpretation.contextCoherenceTrans firstMiddle.contextExact
            middleFinal.contextExact firstEnvironment))
        ((interpretation.ContextEnvironment final.context).transitive
          ((interpretation.contextCoherence middle.context final.context
            middleFinal.contextExact).forwardRespects
            firstMiddleEnvironmentExact)
          middleFinalEnvironmentExact)
    (interpretation.TypeMeaning final finalEnvironment).Agreement
      ((interpretation.typeCoherenceAtEnvironment middleFinal
        middleEnvironment finalEnvironment middleFinalEnvironmentExact).forward
        ((interpretation.typeCoherenceAtEnvironment firstMiddle
          firstEnvironment middleEnvironment
          firstMiddleEnvironmentExact).forward value))
      ((interpretation.typeCoherenceAtEnvironment composite
        firstEnvironment finalEnvironment directEnvironmentExact).forward
        value) := by
  let reflexive : SameFormedType first first := ⟨⟨rfl⟩, .rfl⟩
  let composite := sameFormedTypeTransitive firstMiddle middleFinal
  let directEnvironmentExact :
      (interpretation.ContextEnvironment final.context).Agreement
        ((interpretation.contextCoherence first.context final.context
          composite.contextExact).forward firstEnvironment)
        finalEnvironment :=
    (interpretation.ContextEnvironment final.context).transitive
      ((interpretation.ContextEnvironment final.context).symmetric
        (interpretation.contextCoherenceTrans firstMiddle.contextExact
          middleFinal.contextExact firstEnvironment))
      ((interpretation.ContextEnvironment final.context).transitive
        ((interpretation.contextCoherence middle.context final.context
          middleFinal.contextExact).forwardRespects firstMiddleEnvironmentExact)
        middleFinalEnvironmentExact)
  let reflexiveEnvironmentExact :=
    interpretation.contextCoherenceRefl first.context firstEnvironment
  let square :=
    interpretation.typeCoherenceAtEnvironmentSquare firstMiddle middleFinal
      reflexive composite firstEnvironment middleEnvironment firstEnvironment
      finalEnvironment firstMiddleEnvironmentExact middleFinalEnvironmentExact
      reflexiveEnvironmentExact directEnvironmentExact value
  let reflexiveExact :=
    interpretation.typeCoherenceRefl first firstEnvironment value
  exact
    (interpretation.TypeMeaning final finalEnvironment).transitive square
      ((interpretation.typeCoherenceAtEnvironment composite firstEnvironment
        finalEnvironment directEnvironmentExact).forwardRespects
        reflexiveExact)

/-- Two environment-adjusted transports between the same formed endpoints
agree, including when their proof-relevant formation receipts differ. -/
def typeCoherenceAtEnvironmentParallel
    {presentation : ContextualPresentation}
    (interpretation : InterpretationData.{v} presentation)
    {left right : FormedType presentation}
    (first second : SameFormedType left right)
    (leftEnvironment :
      (interpretation.ContextEnvironment left.context).Carrier)
    (rightEnvironment :
      (interpretation.ContextEnvironment right.context).Carrier)
    (firstEnvironmentExact :
      (interpretation.ContextEnvironment right.context).Agreement
        ((interpretation.contextCoherence left.context right.context
          first.contextExact).forward leftEnvironment)
        rightEnvironment)
    (secondEnvironmentExact :
      (interpretation.ContextEnvironment right.context).Agreement
        ((interpretation.contextCoherence left.context right.context
          second.contextExact).forward leftEnvironment)
        rightEnvironment)
    (value : (interpretation.TypeMeaning left leftEnvironment).Carrier) :
    (interpretation.TypeMeaning right rightEnvironment).Agreement
      ((interpretation.typeCoherenceAtEnvironment first leftEnvironment
        rightEnvironment firstEnvironmentExact).forward value)
      ((interpretation.typeCoherenceAtEnvironment second leftEnvironment
        rightEnvironment secondEnvironmentExact).forward value) := by
  let reflexive : SameFormedType right right := ⟨⟨rfl⟩, .rfl⟩
  let reflexiveEnvironmentExact :=
    interpretation.contextCoherenceRefl right.context rightEnvironment
  let reflexiveTransport :=
    interpretation.typeCoherenceAtEnvironment reflexive rightEnvironment
      rightEnvironment reflexiveEnvironmentExact
  let square :=
    interpretation.typeCoherenceAtEnvironmentSquare first reflexive second
      reflexive leftEnvironment rightEnvironment rightEnvironment
      rightEnvironment firstEnvironmentExact reflexiveEnvironmentExact
      secondEnvironmentExact reflexiveEnvironmentExact value
  let pulledBack := reflexiveTransport.backwardRespects square
  exact
    (interpretation.TypeMeaning right rightEnvironment).transitive
      ((interpretation.TypeMeaning right rightEnvironment).symmetric
        (reflexiveTransport.forwardBackward
          ((interpretation.typeCoherenceAtEnvironment first leftEnvironment
            rightEnvironment firstEnvironmentExact).forward value)))
      ((interpretation.TypeMeaning right rightEnvironment).transitive pulledBack
        (reflexiveTransport.forwardBackward
          ((interpretation.typeCoherenceAtEnvironment second leftEnvironment
            rightEnvironment secondEnvironmentExact).forward value)))

/-- Three consecutive environment-adjusted type transports agree with any
direct transport carrying the same formed endpoints and final environment. -/
def typeCoherenceAtEnvironmentThree
    {presentation : ContextualPresentation}
    (interpretation : InterpretationData.{v} presentation)
    {first second third final : FormedType presentation}
    (firstSecond : SameFormedType first second)
    (secondThird : SameFormedType second third)
    (thirdFinal : SameFormedType third final)
    (direct : SameFormedType first final)
    (firstEnvironment :
      (interpretation.ContextEnvironment first.context).Carrier)
    (secondEnvironment :
      (interpretation.ContextEnvironment second.context).Carrier)
    (thirdEnvironment :
      (interpretation.ContextEnvironment third.context).Carrier)
    (finalEnvironment :
      (interpretation.ContextEnvironment final.context).Carrier)
    (firstSecondExact :
      (interpretation.ContextEnvironment second.context).Agreement
        ((interpretation.contextCoherence first.context second.context
          firstSecond.contextExact).forward firstEnvironment)
        secondEnvironment)
    (secondThirdExact :
      (interpretation.ContextEnvironment third.context).Agreement
        ((interpretation.contextCoherence second.context third.context
          secondThird.contextExact).forward secondEnvironment)
        thirdEnvironment)
    (thirdFinalExact :
      (interpretation.ContextEnvironment final.context).Agreement
        ((interpretation.contextCoherence third.context final.context
          thirdFinal.contextExact).forward thirdEnvironment)
        finalEnvironment)
    (directExact :
      (interpretation.ContextEnvironment final.context).Agreement
        ((interpretation.contextCoherence first.context final.context
          direct.contextExact).forward firstEnvironment)
        finalEnvironment)
    (value : (interpretation.TypeMeaning first firstEnvironment).Carrier) :
    (interpretation.TypeMeaning final finalEnvironment).Agreement
      ((interpretation.typeCoherenceAtEnvironment thirdFinal thirdEnvironment
        finalEnvironment thirdFinalExact).forward
        ((interpretation.typeCoherenceAtEnvironment secondThird
          secondEnvironment thirdEnvironment secondThirdExact).forward
          ((interpretation.typeCoherenceAtEnvironment firstSecond
            firstEnvironment secondEnvironment firstSecondExact).forward
            value)))
      ((interpretation.typeCoherenceAtEnvironment direct firstEnvironment
        finalEnvironment directExact).forward value) := by
  let firstThird := sameFormedTypeTransitive firstSecond secondThird
  let firstThirdExact :
      (interpretation.ContextEnvironment third.context).Agreement
        ((interpretation.contextCoherence first.context third.context
          firstThird.contextExact).forward firstEnvironment)
        thirdEnvironment :=
    (interpretation.ContextEnvironment third.context).transitive
      ((interpretation.ContextEnvironment third.context).symmetric
        (interpretation.contextCoherenceTrans firstSecond.contextExact
          secondThird.contextExact firstEnvironment))
      ((interpretation.ContextEnvironment third.context).transitive
        ((interpretation.contextCoherence second.context third.context
          secondThird.contextExact).forwardRespects firstSecondExact)
        secondThirdExact)
  let firstFinal := sameFormedTypeTransitive firstThird thirdFinal
  let firstFinalExact :
      (interpretation.ContextEnvironment final.context).Agreement
        ((interpretation.contextCoherence first.context final.context
          firstFinal.contextExact).forward firstEnvironment)
        finalEnvironment :=
    (interpretation.ContextEnvironment final.context).transitive
      ((interpretation.ContextEnvironment final.context).symmetric
        (interpretation.contextCoherenceTrans firstThird.contextExact
          thirdFinal.contextExact firstEnvironment))
      ((interpretation.ContextEnvironment final.context).transitive
        ((interpretation.contextCoherence third.context final.context
          thirdFinal.contextExact).forwardRespects firstThirdExact)
        thirdFinalExact)
  let firstPair :=
    interpretation.typeCoherenceAtEnvironmentTrans firstSecond secondThird
      firstEnvironment secondEnvironment thirdEnvironment firstSecondExact
      secondThirdExact value
  let mappedFirstPair :=
    (interpretation.typeCoherenceAtEnvironment thirdFinal thirdEnvironment
      finalEnvironment thirdFinalExact).forwardRespects firstPair
  let secondPair :=
    interpretation.typeCoherenceAtEnvironmentTrans firstThird thirdFinal
      firstEnvironment thirdEnvironment finalEnvironment firstThirdExact
      thirdFinalExact value
  let parallel :=
    interpretation.typeCoherenceAtEnvironmentParallel firstFinal direct
      firstEnvironment finalEnvironment firstFinalExact directExact value
  exact
    (interpretation.TypeMeaning final finalEnvironment).transitive
      mappedFirstPair
      ((interpretation.TypeMeaning final finalEnvironment).transitive
        secondPair parallel)

end InterpretationData

structure InterpretationStructuralLaws
    {presentation : ContextualPresentation}
    (core : InterpretationData.{v} presentation) : Type v where
  renameTypeExact :
    (typedRename : TypedRenamingData presentation) →
    (data : RenamedFormedTypeData typedRename) →
    (sourceEnvironment :
      (core.ContextEnvironment
        typedRename.substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (core.ContextEnvironment
        typedRename.substitution.targetContext).Carrier) →
    core.SubstitutionRealization typedRename.substitution
      sourceEnvironment targetEnvironment →
      let targetEnvironmentAtData :=
        (core.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
      ExactSemanticTransport
        (core.TypeMeaning data.target targetEnvironmentAtData)
        (core.TypeMeaning data.result sourceEnvironment)
  renameTypeRespectsSameData :
    (leftRename rightRename : TypedRenamingData presentation) →
    (sameRename : SameTypedRenamingData leftRename rightRename) →
    (leftData : RenamedFormedTypeData leftRename) →
    (rightData : RenamedFormedTypeData rightRename) →
    (sameData : SameRenamedFormedTypeData leftData rightData) →
    (leftSourceEnvironment :
      (core.ContextEnvironment leftRename.substitution.sourceContext).Carrier) →
    (rightSourceEnvironment :
      (core.ContextEnvironment rightRename.substitution.sourceContext).Carrier) →
    (sourceEnvironmentExact :
      (core.ContextEnvironment rightData.result.context).Agreement
        ((core.contextCoherence leftData.result.context
          rightData.result.context sameData.resultExact.contextExact).forward
          leftSourceEnvironment)
        rightSourceEnvironment) →
    (leftTargetEnvironment :
      (core.ContextEnvironment leftRename.substitution.targetContext).Carrier) →
    (rightTargetEnvironment :
      (core.ContextEnvironment rightRename.substitution.targetContext).Carrier) →
    (targetEnvironmentExact :
      (core.ContextEnvironment rightRename.substitution.targetContext).Agreement
        ((core.contextCoherence leftRename.substitution.targetContext
          rightRename.substitution.targetContext
          sameRename.substitutionExact.targetExact).forward
          leftTargetEnvironment)
        rightTargetEnvironment) →
    (leftRealizes : core.SubstitutionRealization leftRename.substitution
      leftSourceEnvironment leftTargetEnvironment) →
    (rightRealizes : core.SubstitutionRealization rightRename.substitution
      rightSourceEnvironment rightTargetEnvironment) →
    (leftValue :
      (core.TypeMeaning leftData.target
        ((core.contextCoherence leftRename.substitution.targetContext
          leftData.target.context leftData.targetContextExact).forward
          leftTargetEnvironment)).Carrier) →
      let leftTargetAtData :=
        (core.contextCoherence leftRename.substitution.targetContext
          leftData.target.context leftData.targetContextExact).forward
          leftTargetEnvironment
      let rightTargetAtData :=
        (core.contextCoherence rightRename.substitution.targetContext
          rightData.target.context rightData.targetContextExact).forward
          rightTargetEnvironment
      let targetDataEnvironmentExact :=
        core.contextCoherencePathAgreement
          sameRename.substitutionExact.targetExact
          rightData.targetContextExact
          leftData.targetContextExact
          sameData.targetExact.contextExact
          leftTargetEnvironment rightTargetEnvironment targetEnvironmentExact
      let targetTransport :=
        core.typeCoherenceAtEnvironment sameData.targetExact
          leftTargetAtData rightTargetAtData targetDataEnvironmentExact
      let resultTransport :=
        core.typeCoherenceAtEnvironment sameData.resultExact
          leftSourceEnvironment rightSourceEnvironment
          sourceEnvironmentExact
      (core.TypeMeaning rightData.result rightSourceEnvironment).Agreement
        (resultTransport.forward
          ((renameTypeExact leftRename leftData leftSourceEnvironment
            leftTargetEnvironment leftRealizes).forward leftValue))
        ((renameTypeExact rightRename rightData rightSourceEnvironment
          rightTargetEnvironment rightRealizes).forward
          (targetTransport.forward leftValue))
  renameTermExact :
    (typedRename : TypedRenamingData presentation) →
    (data : RenamedTypedTermData typedRename) →
    (sourceEnvironment :
      (core.ContextEnvironment
        typedRename.substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (core.ContextEnvironment
        typedRename.substitution.targetContext).Carrier) →
    (realizesSubstitution :
      core.SubstitutionRealization typedRename.substitution
        sourceEnvironment targetEnvironment) →
    let targetEnvironmentAtData :=
      (core.contextCoherence typedRename.substitution.targetContext
        data.target.context data.targetContextExact).forward targetEnvironment
    {targetValue :
      (core.TypeMeaning data.target.type targetEnvironmentAtData).Carrier} →
    core.TermRealization data.target targetEnvironmentAtData targetValue →
      Σ typeTransport :
          ExactSemanticTransport
            (core.TypeMeaning data.target.type targetEnvironmentAtData)
            (core.TypeMeaning data.result.type sourceEnvironment),
        Σ resultValue :
            (core.TypeMeaning data.result.type sourceEnvironment).Carrier,
          core.TermRealization data.result sourceEnvironment resultValue ×
          (core.TypeMeaning data.result.type sourceEnvironment).Agreement
            (typeTransport.forward targetValue) resultValue
  substituteTypeExact :
    (substitution : TypedSubstitution presentation) →
    (data : SubstitutedFormedTypeData substitution) →
    (sourceEnvironment :
      (core.ContextEnvironment substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (core.ContextEnvironment substitution.targetContext).Carrier) →
    core.SubstitutionRealization substitution
      sourceEnvironment targetEnvironment →
      let targetEnvironmentAtData :=
        (core.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
      ExactSemanticTransport
        (core.TypeMeaning data.target targetEnvironmentAtData)
        (core.TypeMeaning data.result sourceEnvironment)
  substituteTypeRespectsSameData :
    (leftSubstitution rightSubstitution : TypedSubstitution presentation) →
    (sameSubstitution :
      SameTypedSubstitution leftSubstitution rightSubstitution) →
    (leftData : SubstitutedFormedTypeData leftSubstitution) →
    (rightData : SubstitutedFormedTypeData rightSubstitution) →
    (sameData : SameSubstitutedFormedTypeData leftData rightData) →
    (leftSourceEnvironment :
      (core.ContextEnvironment leftSubstitution.sourceContext).Carrier) →
    (rightSourceEnvironment :
      (core.ContextEnvironment rightSubstitution.sourceContext).Carrier) →
    (sourceEnvironmentExact :
      (core.ContextEnvironment rightData.result.context).Agreement
        ((core.contextCoherence leftData.result.context
          rightData.result.context sameData.resultExact.contextExact).forward
          leftSourceEnvironment)
        rightSourceEnvironment) →
    (leftTargetEnvironment :
      (core.ContextEnvironment leftSubstitution.targetContext).Carrier) →
    (rightTargetEnvironment :
      (core.ContextEnvironment rightSubstitution.targetContext).Carrier) →
    (targetEnvironmentExact :
      (core.ContextEnvironment rightSubstitution.targetContext).Agreement
        ((core.contextCoherence leftSubstitution.targetContext
          rightSubstitution.targetContext sameSubstitution.targetExact).forward
          leftTargetEnvironment)
        rightTargetEnvironment) →
    (leftRealizes : core.SubstitutionRealization leftSubstitution
      leftSourceEnvironment leftTargetEnvironment) →
    (rightRealizes : core.SubstitutionRealization rightSubstitution
      rightSourceEnvironment rightTargetEnvironment) →
    (leftValue :
      (core.TypeMeaning leftData.target
        ((core.contextCoherence leftSubstitution.targetContext
          leftData.target.context leftData.targetContextExact).forward
          leftTargetEnvironment)).Carrier) →
      let leftTargetAtData :=
        (core.contextCoherence leftSubstitution.targetContext
          leftData.target.context leftData.targetContextExact).forward
          leftTargetEnvironment
      let rightTargetAtData :=
        (core.contextCoherence rightSubstitution.targetContext
          rightData.target.context rightData.targetContextExact).forward
          rightTargetEnvironment
      let targetDataEnvironmentExact :=
        core.contextCoherencePathAgreement sameSubstitution.targetExact
          rightData.targetContextExact leftData.targetContextExact
          sameData.targetExact.contextExact leftTargetEnvironment
          rightTargetEnvironment targetEnvironmentExact
      let targetTransport :=
        core.typeCoherenceAtEnvironment sameData.targetExact
          leftTargetAtData rightTargetAtData targetDataEnvironmentExact
      let resultTransport :=
        core.typeCoherenceAtEnvironment sameData.resultExact
          leftSourceEnvironment rightSourceEnvironment
          sourceEnvironmentExact
      (core.TypeMeaning rightData.result rightSourceEnvironment).Agreement
        (resultTransport.forward
          ((substituteTypeExact leftSubstitution leftData leftSourceEnvironment
            leftTargetEnvironment leftRealizes).forward leftValue))
        ((substituteTypeExact rightSubstitution rightData
          rightSourceEnvironment rightTargetEnvironment rightRealizes).forward
          (targetTransport.forward leftValue))
  substituteTermExact :
    (substitution : TypedSubstitution presentation) →
    (data : SubstitutedTypedTermData substitution) →
    (sourceEnvironment :
      (core.ContextEnvironment substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (core.ContextEnvironment substitution.targetContext).Carrier) →
    (realizesSubstitution :
      core.SubstitutionRealization substitution
        sourceEnvironment targetEnvironment) →
    let targetEnvironmentAtData :=
      (core.contextCoherence substitution.targetContext
        data.target.context data.targetContextExact).forward targetEnvironment
    {targetValue :
      (core.TypeMeaning data.target.type targetEnvironmentAtData).Carrier} →
    core.TermRealization data.target targetEnvironmentAtData targetValue →
      Σ typeTransport :
          ExactSemanticTransport
            (core.TypeMeaning data.target.type targetEnvironmentAtData)
            (core.TypeMeaning data.result.type sourceEnvironment),
        Σ resultValue :
            (core.TypeMeaning data.result.type sourceEnvironment).Carrier,
          core.TermRealization data.result sourceEnvironment resultValue ×
          (core.TypeMeaning data.result.type sourceEnvironment).Agreement
            (typeTransport.forward targetValue) resultValue
  substitutionCompositionExact :
    (data : ComposedTypedSubstitutionData presentation) →
    (sourceEnvironment :
      (core.ContextEnvironment data.first.sourceContext).Carrier) →
    (middleEnvironment :
      (core.ContextEnvironment data.first.targetContext).Carrier) →
    (sequentialTarget :
      (core.ContextEnvironment data.second.targetContext).Carrier) →
    (composedTarget :
      (core.ContextEnvironment data.composed.targetContext).Carrier) →
    core.SubstitutionRealization data.first
      sourceEnvironment middleEnvironment →
    core.SubstitutionRealization data.second
      ((core.contextCoherence data.first.targetContext
        data.second.sourceContext data.middleExact).forward middleEnvironment)
      sequentialTarget →
    core.SubstitutionRealization data.composed
      ((core.contextCoherence data.first.sourceContext
        data.composed.sourceContext data.sourceExact).forward sourceEnvironment)
      composedTarget →
      (core.ContextEnvironment data.second.targetContext).Agreement
        ((core.contextCoherence data.composed.targetContext
          data.second.targetContext data.targetExact).forward composedTarget)
        sequentialTarget

structure Interpretation
    (presentation : ContextualPresentation)
    extends InterpretationData.{v} presentation where
  structuralLaws : InterpretationStructuralLaws toInterpretationData

namespace Interpretation

abbrev TypeMeaning {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    (formed : FormedType presentation)
    (environment :
      (interpretation.ContextEnvironment formed.context).Carrier) :
    SemanticObject.{v} :=
  (interpretation.TypeMeaningFamily formed).object environment

end Interpretation


/- AXIOM_AUDIT_BEGIN -/
#print axioms InterpretationData
#print axioms InterpretationData.TypeMeaning
#print axioms InterpretationData.typeCoherenceRefl
#print axioms InterpretationData.typeCoherenceSquare
#print axioms InterpretationData.typeCoherenceEnvironmentNatural
#print axioms InterpretationData.typeCoherenceInverse
#print axioms InterpretationData.termRealizationRespectsValue
#print axioms InterpretationData.substitutionRealizationRespectsTarget
#print axioms InterpretationData.contextCoherenceParallelPath
#print axioms InterpretationData.contextCoherencePathAgreement
#print axioms InterpretationData.typeCoherenceAtEnvironment
#print axioms InterpretationData.typeCoherenceAtEnvironmentTrans
#print axioms InterpretationData.typeCoherenceAtEnvironmentParallel
#print axioms InterpretationData.typeCoherenceAtEnvironmentThree
#print axioms InterpretationData.typeCoherenceAtEnvironmentSquare
#print axioms InterpretationStructuralLaws
#print axioms Interpretation
#print axioms Interpretation.TypeMeaning
/- AXIOM_AUDIT_END -/
