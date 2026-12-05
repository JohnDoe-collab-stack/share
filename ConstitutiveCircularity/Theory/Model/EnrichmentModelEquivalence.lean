import ConstitutiveCircularity.Theory.Construction.ConstitutiveEnrichment
import ConstitutiveCircularity.Theory.Model.ModelReduct

/-!
# Exact model comparison for the constitutive enrichment

The two model operations are the contravariant reducts along the canonical
encoding and decoding morphisms.  The object-level round trips below retain
the exact formed and typed indices needed by their model-level comparison.
-/

universe v

def extendModel
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation) :
    Model.{v} (constitute theory).presentation :=
  modelReduct (constitutiveDecodeContextualMorphism theory) model

def reductModel
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation) :
    Model.{v} theory.toPresentation :=
  modelReduct (constitutiveContextualMorphism theory) model

theorem sourceFormedContextRoundTrip
    (theory : FinitaryContextualTheory)
    (formed : FormedContext theory.toPresentation) :
    (constitutiveDecodeContextualMorphism theory).mapFormedContext
        ((constitutiveContextualMorphism theory).mapFormedContext formed) =
      formed := by
  cases formed with
  | mk code formation =>
      have exact := constitutiveSourceDerivationRoundTrip formation
      unfold ContextualTheoryMorphism.mapFormedContext
      simp only [constitutiveContextualMorphism,
        constitutiveDecodeContextualMorphism,
        TheoryMorphism.transportDerivation, id]
      change
        FormedContext.mk code
            ((constitutiveDecodeMorphism theory).mapDerivation
              ((constitutiveEncodeMorphism theory).mapDerivation formation)) =
          FormedContext.mk code formation
      exact congrArg (fun received => FormedContext.mk code received) exact

theorem targetFormedContextRoundTrip
    (theory : FinitaryContextualTheory)
    (formed : FormedContext (constitute theory).presentation) :
    (constitutiveContextualMorphism theory).mapFormedContext
        ((constitutiveDecodeContextualMorphism theory).mapFormedContext formed) =
      formed := by
  cases formed with
  | mk code formation =>
      have exact := constitutiveDerivationRoundTrip formation
      change
        (constitutiveEncodeMorphism theory).mapDerivation
            ((constitutiveDecodeMorphism theory).mapDerivation formation) =
          formation at exact
      unfold ContextualTheoryMorphism.mapFormedContext
      simp only [constitutiveContextualMorphism,
        constitutiveDecodeContextualMorphism,
        TheoryMorphism.transportDerivation, id]
      change
        FormedContext.mk code
            ((constitutiveEncodeMorphism theory).mapDerivation
              ((constitutiveDecodeMorphism theory).mapDerivation formation)) =
          FormedContext.mk code formation
      exact congrArg (fun received => FormedContext.mk code received) exact

theorem sourceFormedTypeRoundTrip
    (theory : FinitaryContextualTheory)
    (formed : FormedType theory.toPresentation) :
    (constitutiveDecodeContextualMorphism theory).mapFormedType
        ((constitutiveContextualMorphism theory).mapFormedType formed) =
      formed := by
  cases formed with
  | mk context code formation =>
      cases context with
      | mk contextCode contextFormation =>
          have contextFormationExact :=
            constitutiveSourceDerivationRoundTrip contextFormation
          have typeFormationExact :=
            constitutiveSourceDerivationRoundTrip formation
          unfold ContextualTheoryMorphism.mapFormedType
          simp only [constitutiveContextualMorphism,
            constitutiveDecodeContextualMorphism,
            TheoryMorphism.transportDerivation, id]
          change
            FormedType.mk
                (FormedContext.mk contextCode
                  ((constitutiveDecodeMorphism theory).mapDerivation
                    ((constitutiveEncodeMorphism theory).mapDerivation
                      contextFormation)))
                code
                ((constitutiveDecodeMorphism theory).mapDerivation
                  ((constitutiveEncodeMorphism theory).mapDerivation formation)) =
              FormedType.mk (FormedContext.mk contextCode contextFormation)
                code formation
          exact
            (congrArg
              (fun received =>
                FormedType.mk (FormedContext.mk contextCode received) code
                  ((constitutiveDecodeMorphism theory).mapDerivation
                    ((constitutiveEncodeMorphism theory).mapDerivation
                      formation)))
              contextFormationExact).trans
            (congrArg
              (fun received =>
                FormedType.mk (FormedContext.mk contextCode contextFormation)
                  code received)
              typeFormationExact)

theorem targetFormedTypeRoundTrip
    (theory : FinitaryContextualTheory)
    (formed : FormedType (constitute theory).presentation) :
    (constitutiveContextualMorphism theory).mapFormedType
        ((constitutiveDecodeContextualMorphism theory).mapFormedType formed) =
      formed := by
  cases formed with
  | mk context code formation =>
      cases context with
      | mk contextCode contextFormation =>
          have contextFormationExact :=
            constitutiveDerivationRoundTrip contextFormation
          change
            (constitutiveEncodeMorphism theory).mapDerivation
                ((constitutiveDecodeMorphism theory).mapDerivation
                  contextFormation) = contextFormation at contextFormationExact
          have typeFormationExact := constitutiveDerivationRoundTrip formation
          change
            (constitutiveEncodeMorphism theory).mapDerivation
                ((constitutiveDecodeMorphism theory).mapDerivation formation) =
              formation at typeFormationExact
          unfold ContextualTheoryMorphism.mapFormedType
          simp only [constitutiveContextualMorphism,
            constitutiveDecodeContextualMorphism,
            TheoryMorphism.transportDerivation, id]
          change
            FormedType.mk
                (FormedContext.mk contextCode
                  ((constitutiveEncodeMorphism theory).mapDerivation
                    ((constitutiveDecodeMorphism theory).mapDerivation
                      contextFormation)))
                code
                ((constitutiveEncodeMorphism theory).mapDerivation
                  ((constitutiveDecodeMorphism theory).mapDerivation formation)) =
              FormedType.mk (FormedContext.mk contextCode contextFormation)
                code formation
          exact
            (congrArg
              (fun received =>
                FormedType.mk (FormedContext.mk contextCode received) code
                  ((constitutiveEncodeMorphism theory).mapDerivation
                    ((constitutiveDecodeMorphism theory).mapDerivation
                      formation)))
              contextFormationExact).trans
            (congrArg
              (fun received =>
                FormedType.mk (FormedContext.mk contextCode contextFormation)
                  code received)
              typeFormationExact)

theorem sourceTypedTermRoundTrip
    (theory : FinitaryContextualTheory)
    (typed : TypedTerm theory.toPresentation) :
    (constitutiveDecodeContextualMorphism theory).mapTypedTerm
        ((constitutiveContextualMorphism theory).mapTypedTerm typed) = typed := by
  cases typed with
  | mk context typeCode typeFormation termCode typing =>
      cases context with
      | mk contextCode contextFormation =>
          have contextFormationExact :=
            constitutiveSourceDerivationRoundTrip contextFormation
          have typeFormationExact :=
            constitutiveSourceDerivationRoundTrip typeFormation
          have typingExact := constitutiveSourceDerivationRoundTrip typing
          unfold ContextualTheoryMorphism.mapTypedTerm
          simp only [constitutiveContextualMorphism,
            constitutiveDecodeContextualMorphism,
            TheoryMorphism.transportDerivation, id]
          change
            TypedTerm.mk
                (FormedContext.mk contextCode
                  ((constitutiveDecodeMorphism theory).mapDerivation
                    ((constitutiveEncodeMorphism theory).mapDerivation
                      contextFormation)))
                typeCode
                ((constitutiveDecodeMorphism theory).mapDerivation
                  ((constitutiveEncodeMorphism theory).mapDerivation
                    typeFormation))
                termCode
                ((constitutiveDecodeMorphism theory).mapDerivation
                  ((constitutiveEncodeMorphism theory).mapDerivation typing)) =
              TypedTerm.mk (FormedContext.mk contextCode contextFormation)
                typeCode typeFormation termCode typing
          exact
            ((congrArg
              (fun received =>
                TypedTerm.mk (FormedContext.mk contextCode received) typeCode
                  ((constitutiveDecodeMorphism theory).mapDerivation
                    ((constitutiveEncodeMorphism theory).mapDerivation
                      typeFormation))
                  termCode
                  ((constitutiveDecodeMorphism theory).mapDerivation
                    ((constitutiveEncodeMorphism theory).mapDerivation typing)))
              contextFormationExact).trans
            (congrArg
              (fun received =>
                TypedTerm.mk (FormedContext.mk contextCode contextFormation)
                  typeCode received termCode
                  ((constitutiveDecodeMorphism theory).mapDerivation
                    ((constitutiveEncodeMorphism theory).mapDerivation typing)))
              typeFormationExact)).trans
            (congrArg
              (fun received =>
                TypedTerm.mk (FormedContext.mk contextCode contextFormation)
                  typeCode typeFormation termCode received)
              typingExact)

theorem targetTypedTermRoundTrip
    (theory : FinitaryContextualTheory)
    (typed : TypedTerm (constitute theory).presentation) :
    (constitutiveContextualMorphism theory).mapTypedTerm
        ((constitutiveDecodeContextualMorphism theory).mapTypedTerm typed) =
      typed := by
  cases typed with
  | mk context typeCode typeFormation termCode typing =>
      cases context with
      | mk contextCode contextFormation =>
          have contextFormationExact :=
            constitutiveDerivationRoundTrip contextFormation
          change
            (constitutiveEncodeMorphism theory).mapDerivation
                ((constitutiveDecodeMorphism theory).mapDerivation
                  contextFormation) = contextFormation at contextFormationExact
          have typeFormationExact := constitutiveDerivationRoundTrip typeFormation
          change
            (constitutiveEncodeMorphism theory).mapDerivation
                ((constitutiveDecodeMorphism theory).mapDerivation
                  typeFormation) = typeFormation at typeFormationExact
          have typingExact := constitutiveDerivationRoundTrip typing
          change
            (constitutiveEncodeMorphism theory).mapDerivation
                ((constitutiveDecodeMorphism theory).mapDerivation typing) =
              typing at typingExact
          unfold ContextualTheoryMorphism.mapTypedTerm
          simp only [constitutiveContextualMorphism,
            constitutiveDecodeContextualMorphism,
            TheoryMorphism.transportDerivation, id]
          change
            TypedTerm.mk
                (FormedContext.mk contextCode
                  ((constitutiveEncodeMorphism theory).mapDerivation
                    ((constitutiveDecodeMorphism theory).mapDerivation
                      contextFormation)))
                typeCode
                ((constitutiveEncodeMorphism theory).mapDerivation
                  ((constitutiveDecodeMorphism theory).mapDerivation
                    typeFormation))
                termCode
                ((constitutiveEncodeMorphism theory).mapDerivation
                  ((constitutiveDecodeMorphism theory).mapDerivation typing)) =
              TypedTerm.mk (FormedContext.mk contextCode contextFormation)
                typeCode typeFormation termCode typing
          exact
            ((congrArg
              (fun received =>
                TypedTerm.mk (FormedContext.mk contextCode received) typeCode
                  ((constitutiveEncodeMorphism theory).mapDerivation
                    ((constitutiveDecodeMorphism theory).mapDerivation
                      typeFormation))
                  termCode
                  ((constitutiveEncodeMorphism theory).mapDerivation
                    ((constitutiveDecodeMorphism theory).mapDerivation typing)))
              contextFormationExact).trans
            (congrArg
              (fun received =>
                TypedTerm.mk (FormedContext.mk contextCode contextFormation)
                  typeCode received termCode
                  ((constitutiveEncodeMorphism theory).mapDerivation
                    ((constitutiveDecodeMorphism theory).mapDerivation typing)))
              typeFormationExact)).trans
            (congrArg
              (fun received =>
                TypedTerm.mk (FormedContext.mk contextCode contextFormation)
                  typeCode typeFormation termCode received)
              typingExact)

def sourceFormedTypeRoundTripSame
    (theory : FinitaryContextualTheory)
    (formed : FormedType theory.toPresentation) :
    SameFormedType
      ((constitutiveDecodeContextualMorphism theory).mapFormedType
        ((constitutiveContextualMorphism theory).mapFormedType formed))
      formed :=
  ⟨⟨rfl⟩, .rfl⟩

def targetFormedTypeRoundTripSame
    (theory : FinitaryContextualTheory)
    (formed : FormedType (constitute theory).presentation) :
    SameFormedType
      ((constitutiveContextualMorphism theory).mapFormedType
        ((constitutiveDecodeContextualMorphism theory).mapFormedType formed))
      formed :=
  ⟨⟨rfl⟩, .rfl⟩

def sourceTypedSubstitutionRoundTripSame
    (theory : FinitaryContextualTheory)
    (typed : TypedSubstitution theory.toPresentation) :
    SameTypedSubstitution
      ((constitutiveDecodeContextualMorphism theory).mapTypedSubstitution
        ((constitutiveContextualMorphism theory).mapTypedSubstitution typed))
      typed :=
  ⟨⟨rfl⟩,
    ⟨((constitutiveDecodeContextualMorphism theory).mapTypedSubstitution
        ((constitutiveContextualMorphism theory).mapTypedSubstitution typed))
      |>.spine.targetContextCodeExact.trans
        typed.spine.targetContextCodeExact.symm⟩,
    .rfl⟩

def targetTypedSubstitutionRoundTripSame
    (theory : FinitaryContextualTheory)
    (typed : TypedSubstitution (constitute theory).presentation) :
    SameTypedSubstitution
      ((constitutiveContextualMorphism theory).mapTypedSubstitution
        ((constitutiveDecodeContextualMorphism theory).mapTypedSubstitution
          typed))
      typed :=
  ⟨⟨rfl⟩,
    ⟨((constitutiveContextualMorphism theory).mapTypedSubstitution
        ((constitutiveDecodeContextualMorphism theory).mapTypedSubstitution
          typed)) |>.spine.targetContextCodeExact.trans
        typed.spine.targetContextCodeExact.symm⟩,
    .rfl⟩

def sourceTypedRenamingRoundTripSame
    (theory : FinitaryContextualTheory)
    (typed : TypedRenamingData theory.toPresentation) :
    SameTypedRenamingData
      ((constitutiveDecodeContextualMorphism theory).mapTypedRenamingData
        ((constitutiveContextualMorphism theory).mapTypedRenamingData typed))
      typed :=
  ⟨sourceTypedSubstitutionRoundTripSame theory typed.substitution, .rfl⟩

def targetTypedRenamingRoundTripSame
    (theory : FinitaryContextualTheory)
    (typed : TypedRenamingData (constitute theory).presentation) :
    SameTypedRenamingData
      ((constitutiveContextualMorphism theory).mapTypedRenamingData
        ((constitutiveDecodeContextualMorphism theory).mapTypedRenamingData
          typed))
      typed :=
  ⟨targetTypedSubstitutionRoundTripSame theory typed.substitution, .rfl⟩

def sourceRenamedFormedTypeDataRoundTripSame
    (theory : FinitaryContextualTheory)
    {typed : TypedRenamingData theory.toPresentation}
    (data : RenamedFormedTypeData typed) :
    SameRenamedFormedTypeData
      ((constitutiveDecodeContextualMorphism theory).mapRenamedFormedTypeData
        ((constitutiveContextualMorphism theory).mapRenamedFormedTypeData data))
      data :=
  let encode := constitutiveContextualMorphism theory
  let decode := constitutiveDecodeContextualMorphism theory
  let encodedData := encode.mapRenamedFormedTypeData data
  ⟨sameFormedTypeTransitive
      (decode.mapRenamedFormedTypeTargetSame encodedData)
      (sameFormedTypeTransitive
        (decode.mapSameFormedType
          (encode.mapRenamedFormedTypeTargetSame data))
        (sourceFormedTypeRoundTripSame theory data.target)),
    sameFormedTypeTransitive
      (decode.mapRenamedFormedTypeResultSame encodedData)
      (sameFormedTypeTransitive
        (decode.mapSameFormedType
          (encode.mapRenamedFormedTypeResultSame data))
        (sourceFormedTypeRoundTripSame theory data.result))⟩

def targetRenamedFormedTypeDataRoundTripSame
    (theory : FinitaryContextualTheory)
    {typed : TypedRenamingData (constitute theory).presentation}
    (data : RenamedFormedTypeData typed) :
    SameRenamedFormedTypeData
      ((constitutiveContextualMorphism theory).mapRenamedFormedTypeData
        ((constitutiveDecodeContextualMorphism theory).mapRenamedFormedTypeData
          data))
      data :=
  let encode := constitutiveContextualMorphism theory
  let decode := constitutiveDecodeContextualMorphism theory
  let decodedData := decode.mapRenamedFormedTypeData data
  ⟨sameFormedTypeTransitive
      (encode.mapRenamedFormedTypeTargetSame decodedData)
      (sameFormedTypeTransitive
        (encode.mapSameFormedType
          (decode.mapRenamedFormedTypeTargetSame data))
        (targetFormedTypeRoundTripSame theory data.target)),
    sameFormedTypeTransitive
      (encode.mapRenamedFormedTypeResultSame decodedData)
      (sameFormedTypeTransitive
        (encode.mapSameFormedType
          (decode.mapRenamedFormedTypeResultSame data))
        (targetFormedTypeRoundTripSame theory data.result))⟩

def sourceSubstitutedFormedTypeDataRoundTripSame
    (theory : FinitaryContextualTheory)
    {typed : TypedSubstitution theory.toPresentation}
    (data : SubstitutedFormedTypeData typed) :
    SameSubstitutedFormedTypeData
      ((constitutiveDecodeContextualMorphism theory).mapSubstitutedFormedTypeData
        ((constitutiveContextualMorphism theory).mapSubstitutedFormedTypeData
          data))
      data :=
  let encode := constitutiveContextualMorphism theory
  let decode := constitutiveDecodeContextualMorphism theory
  let encodedData := encode.mapSubstitutedFormedTypeData data
  ⟨sameFormedTypeTransitive
      (decode.mapSubstitutedFormedTypeTargetSame encodedData)
      (sameFormedTypeTransitive
        (decode.mapSameFormedType
          (encode.mapSubstitutedFormedTypeTargetSame data))
        (sourceFormedTypeRoundTripSame theory data.target)),
    sameFormedTypeTransitive
      (decode.mapSubstitutedFormedTypeResultSame encodedData)
      (sameFormedTypeTransitive
        (decode.mapSameFormedType
          (encode.mapSubstitutedFormedTypeResultSame data))
        (sourceFormedTypeRoundTripSame theory data.result))⟩

def targetSubstitutedFormedTypeDataRoundTripSame
    (theory : FinitaryContextualTheory)
    {typed : TypedSubstitution (constitute theory).presentation}
    (data : SubstitutedFormedTypeData typed) :
    SameSubstitutedFormedTypeData
      ((constitutiveContextualMorphism theory).mapSubstitutedFormedTypeData
        ((constitutiveDecodeContextualMorphism theory).mapSubstitutedFormedTypeData
          data))
      data :=
  let encode := constitutiveContextualMorphism theory
  let decode := constitutiveDecodeContextualMorphism theory
  let decodedData := decode.mapSubstitutedFormedTypeData data
  ⟨sameFormedTypeTransitive
      (encode.mapSubstitutedFormedTypeTargetSame decodedData)
      (sameFormedTypeTransitive
        (encode.mapSameFormedType
          (decode.mapSubstitutedFormedTypeTargetSame data))
        (targetFormedTypeRoundTripSame theory data.target)),
    sameFormedTypeTransitive
      (encode.mapSubstitutedFormedTypeResultSame decodedData)
      (sameFormedTypeTransitive
        (encode.mapSameFormedType
          (decode.mapSubstitutedFormedTypeResultSame data))
        (targetFormedTypeRoundTripSame theory data.result))⟩

def sourceEnvironmentTransport
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedContext theory.toPresentation) :
    ExactSemanticTransport
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment formed)
      (model.interpretation.ContextEnvironment formed) := by
  exact model.interpretation.contextCoherence
    ((constitutiveDecodeContextualMorphism theory).mapFormedContext
      ((constitutiveContextualMorphism theory).mapFormedContext formed))
    formed ⟨rfl⟩

def sourceContextFormationTransport
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedContext theory.toPresentation) :
    ExactTypeTransport
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextFormation formed)
      (model.interpretation.ContextFormation formed) := by
  exact ExactTypeTransport.ofEquality
    (congrArg model.interpretation.ContextFormation
      (sourceFormedContextRoundTrip theory formed))

def sourceTypeFormationTransport
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedType theory.toPresentation) :
    ExactTypeTransport
      ((reductModel theory (extendModel theory model)).interpretation
        |>.TypeFormation formed)
      (model.interpretation.TypeFormation formed) := by
  exact ExactTypeTransport.ofEquality
    (congrArg model.interpretation.TypeFormation
      (sourceFormedTypeRoundTrip theory formed))

def sourceTypeMeaningTransport
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedType theory.toPresentation)
    (environment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment formed.context).Carrier) :
    ExactSemanticTransport
      ((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaning formed environment)
      (model.interpretation.TypeMeaning formed
        ((sourceEnvironmentTransport theory model formed.context).forward
          environment)) :=
  typeCoherenceAtEnvironment model.interpretation
    (sourceFormedTypeRoundTripSame theory formed)
    environment
    ((sourceEnvironmentTransport theory model formed.context).forward
      environment)
    ((model.interpretation.ContextEnvironment formed.context).reflexive _)

def sourceTypeMeaningTransportBackward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedType theory.toPresentation)
    (environment :
      (model.interpretation.ContextEnvironment formed.context).Carrier) :
    ExactSemanticTransport
      (model.interpretation.TypeMeaning formed environment)
      ((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaning formed
          ((sourceEnvironmentTransport theory model formed.context).backward
            environment)) :=
  typeCoherenceAtEnvironment model.interpretation
    (sameFormedTypeSymmetric (sourceFormedTypeRoundTripSame theory formed))
    environment
    ((sourceEnvironmentTransport theory model formed.context).backward
      environment)
    (contextCoherenceReverseReceivedAgreement model.interpretation
      (sourceFormedTypeRoundTripSame theory formed).contextExact
      ((sourceEnvironmentTransport theory model formed.context).backward
        environment)
      environment
      ((sourceEnvironmentTransport theory model formed.context).backwardForward
        environment))

def sourceTypedTermRoundTripSame
    (theory : FinitaryContextualTheory)
    (typed : TypedTerm theory.toPresentation) :
    SameTypedTerm
      ((constitutiveDecodeContextualMorphism theory).mapTypedTerm
        ((constitutiveContextualMorphism theory).mapTypedTerm typed))
      typed :=
  ⟨⟨rfl⟩, .rfl, .rfl⟩

def sourceTermRealizationForward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (typed : TypedTerm theory.toPresentation)
    (environment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment typed.context).Carrier)
    {value :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaning typed.type environment).Carrier}
    (realizes :
      (reductModel theory (extendModel theory model)).interpretation
        |>.TermRealization typed environment value) :
    model.interpretation.TermRealization typed
      ((sourceEnvironmentTransport theory model typed.context).forward
        environment)
      ((sourceTypeMeaningTransport theory model typed.type environment).forward
        value) := by
  let reindexed :=
    termRealizationReindexAtEnvironment model.interpretation
      (sourceTypedTermRoundTripSame theory typed)
      environment
      ((sourceEnvironmentTransport theory model typed.context).forward
        environment)
      ((model.interpretation.ContextEnvironment typed.context).reflexive _)
      realizes
  exact model.interpretation.termRealizationRespectsValue typed
    ((sourceEnvironmentTransport theory model typed.context).forward
      environment)
    ((model.interpretation.TypeMeaning typed.type
      ((sourceEnvironmentTransport theory model typed.context).forward
        environment)).symmetric reindexed.2.2.2)
    reindexed.2.2.1

def sourceTermRealizationBackward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (typed : TypedTerm theory.toPresentation)
    (environment :
      (model.interpretation.ContextEnvironment typed.context).Carrier)
    {value : (model.interpretation.TypeMeaning typed.type environment).Carrier}
    (realizes : model.interpretation.TermRealization typed environment value) :
    (reductModel theory (extendModel theory model)).interpretation
      |>.TermRealization typed
        ((sourceEnvironmentTransport theory model typed.context).backward
          environment)
        ((sourceTypeMeaningTransportBackward theory model typed.type
          environment).forward value) := by
  let reindexed :=
    termRealizationReindexAtEnvironment model.interpretation
      (sameTypedTermSymmetric (sourceTypedTermRoundTripSame theory typed))
      environment
      ((sourceEnvironmentTransport theory model typed.context).backward
        environment)
      (contextCoherenceReverseReceivedAgreement model.interpretation
        (sourceTypedTermRoundTripSame theory typed).contextExact
        ((sourceEnvironmentTransport theory model typed.context).backward
          environment)
        environment
        ((sourceEnvironmentTransport theory model typed.context).backwardForward
          environment))
      realizes
  exact model.interpretation.termRealizationRespectsValue
    ((constitutiveDecodeContextualMorphism theory).mapTypedTerm
      ((constitutiveContextualMorphism theory).mapTypedTerm typed))
    ((sourceEnvironmentTransport theory model typed.context).backward
      environment)
    ((model.interpretation.TypeMeaning
      ((constitutiveDecodeContextualMorphism theory).mapFormedType
        ((constitutiveContextualMorphism theory).mapFormedType typed.type))
      ((sourceEnvironmentTransport theory model typed.context).backward
        environment)).symmetric reindexed.2.2.2)
    reindexed.2.2.1

def composeContextAgreement
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation)
    {first middle final : FormedContext presentation}
    (firstMiddle : SameFormedContext first middle)
    (middleFinal : SameFormedContext middle final)
    (firstEnvironment :
      (interpretation.ContextEnvironment first).Carrier)
    (middleEnvironment :
      (interpretation.ContextEnvironment middle).Carrier)
    (finalEnvironment :
      (interpretation.ContextEnvironment final).Carrier)
    (firstExact :
      (interpretation.ContextEnvironment middle).Agreement
        ((interpretation.contextCoherence first middle firstMiddle).forward
          firstEnvironment)
        middleEnvironment)
    (secondExact :
      (interpretation.ContextEnvironment final).Agreement
        ((interpretation.contextCoherence middle final middleFinal).forward
          middleEnvironment)
        finalEnvironment) :
    (interpretation.ContextEnvironment final).Agreement
      ((interpretation.contextCoherence first final
        ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩).forward
        firstEnvironment)
      finalEnvironment :=
  (interpretation.ContextEnvironment final).transitive
    ((interpretation.ContextEnvironment final).symmetric
      (interpretation.contextCoherenceTrans firstMiddle middleFinal
        firstEnvironment))
    ((interpretation.ContextEnvironment final).transitive
      ((interpretation.contextCoherence middle final middleFinal).forwardRespects
        firstExact)
      secondExact)

def sourceSubstitutionRealizationForward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (typed : TypedSubstitution theory.toPresentation)
    (environment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment typed.sourceContext).Carrier)
    {targetEnvironment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment typed.targetContext).Carrier}
    (realizes :
      (reductModel theory (extendModel theory model)).interpretation
        |>.SubstitutionRealization typed environment targetEnvironment) :
    model.interpretation.SubstitutionRealization typed
      ((sourceEnvironmentTransport theory model typed.sourceContext).forward
        environment)
      ((sourceEnvironmentTransport theory model typed.targetContext).forward
        targetEnvironment) := by
  rcases realizes with ⟨middleTarget, innerRealizes, outerExact⟩
  rcases innerRealizes with ⟨rawTarget, rawRealizes, innerExact⟩
  let encode := constitutiveContextualMorphism theory
  let decode := constitutiveDecodeContextualMorphism theory
  let mapped := encode.mapTypedSubstitution typed
  let remapped := decode.mapTypedSubstitution mapped
  let firstMiddle := decode.mapTypedSubstitutionTargetContextExact mapped
  let middleFinal :=
    decode.mapSameFormedContext
      (encode.mapTypedSubstitutionTargetContextExact typed)
  have rawToReceived :=
    composeContextAgreement model.interpretation firstMiddle middleFinal
      rawTarget middleTarget targetEnvironment innerExact outerExact
  let finalToTarget :
      SameFormedContext
        (decode.mapFormedContext (encode.mapFormedContext typed.targetContext))
        typed.targetContext := ⟨rfl⟩
  have rawToExposed :=
    composeContextAgreement model.interpretation
      ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩
      finalToTarget rawTarget targetEnvironment
      ((sourceEnvironmentTransport theory model typed.targetContext).forward
        targetEnvironment)
      rawToReceived
      ((model.interpretation.ContextEnvironment typed.targetContext).reflexive _)
  let reindexed :=
    model.interpretation.substitutionRealizationReindex remapped typed
      (sourceTypedSubstitutionRoundTripSame theory typed)
      environment rawRealizes
  exact model.interpretation.substitutionRealizationRespectsTarget typed
    ((sourceEnvironmentTransport theory model typed.sourceContext).forward
      environment)
    ((model.interpretation.ContextEnvironment typed.targetContext).transitive
      ((model.interpretation.ContextEnvironment typed.targetContext).symmetric
        reindexed.2.2)
      rawToExposed)
    reindexed.2.1

def sourceSubstitutionRealizationBackward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (typed : TypedSubstitution theory.toPresentation)
    (environment :
      (model.interpretation.ContextEnvironment typed.sourceContext).Carrier)
    {targetEnvironment :
      (model.interpretation.ContextEnvironment typed.targetContext).Carrier}
    (realizes :
      model.interpretation.SubstitutionRealization typed environment
        targetEnvironment) :
    (reductModel theory (extendModel theory model)).interpretation
      |>.SubstitutionRealization typed
        ((sourceEnvironmentTransport theory model typed.sourceContext).backward
          environment)
        ((sourceEnvironmentTransport theory model typed.targetContext).backward
          targetEnvironment) := by
  let encode := constitutiveContextualMorphism theory
  let decode := constitutiveDecodeContextualMorphism theory
  let mapped := encode.mapTypedSubstitution typed
  let remapped := decode.mapTypedSubstitution mapped
  let same := sourceTypedSubstitutionRoundTripSame theory typed
  let reindexed :=
    model.interpretation.substitutionRealizationReindex typed remapped
      ⟨sameFormedContextSymmetric same.sourceExact,
        sameFormedContextSymmetric same.targetExact,
        same.substitutionCodeExact.symm⟩
      environment realizes
  have sourceExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      same.sourceExact
      ((sourceEnvironmentTransport theory model typed.sourceContext).backward
        environment)
      environment
      ((sourceEnvironmentTransport theory model typed.sourceContext).backwardForward
        environment)
  let adjusted :=
    model.interpretation.substitutionRealizationRespectsEnvironment remapped
      sourceExact reindexed.2.1
  let firstMiddle := decode.mapTypedSubstitutionTargetContextExact mapped
  let middleFinal :=
    decode.mapSameFormedContext
      (encode.mapTypedSubstitutionTargetContextExact typed)
  let firstFinal : SameFormedContext remapped.targetContext
      (decode.mapFormedContext (encode.mapFormedContext typed.targetContext)) :=
    ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩
  let finalToTarget :
      SameFormedContext
        (decode.mapFormedContext (encode.mapFormedContext typed.targetContext))
        typed.targetContext := ⟨rfl⟩
  have adjustedToReverse :
      (model.interpretation.ContextEnvironment remapped.targetContext).Agreement
        adjusted.1
        ((model.interpretation.contextCoherence typed.targetContext
          remapped.targetContext
          (sameFormedContextSymmetric same.targetExact)).forward
          targetEnvironment) :=
    (model.interpretation.ContextEnvironment remapped.targetContext).transitive
      ((model.interpretation.ContextEnvironment remapped.targetContext).symmetric
        adjusted.2.2)
      ((model.interpretation.ContextEnvironment remapped.targetContext).symmetric
        reindexed.2.2)
  have mappedAdjustedToComposite :=
    (model.interpretation.contextCoherence remapped.targetContext
      (decode.mapFormedContext (encode.mapFormedContext typed.targetContext))
      firstFinal).forwardRespects adjustedToReverse
  have reverseThenForward :=
    model.interpretation.contextCoherenceTrans
      (sameFormedContextSymmetric same.targetExact) firstFinal
      targetEnvironment
  have reverseToReceived :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      finalToTarget
      ((sourceEnvironmentTransport theory model typed.targetContext).backward
        targetEnvironment)
      targetEnvironment
      ((sourceEnvironmentTransport theory model typed.targetContext).backwardForward
        targetEnvironment)
  have directToReceived :
      (model.interpretation.ContextEnvironment
        (decode.mapFormedContext
          (encode.mapFormedContext typed.targetContext))).Agreement
        ((model.interpretation.contextCoherence remapped.targetContext
          (decode.mapFormedContext
            (encode.mapFormedContext typed.targetContext)) firstFinal).forward
          adjusted.1)
        ((sourceEnvironmentTransport theory model typed.targetContext).backward
          targetEnvironment) :=
    (model.interpretation.ContextEnvironment
      (decode.mapFormedContext
        (encode.mapFormedContext typed.targetContext))).transitive
      mappedAdjustedToComposite
      ((model.interpretation.ContextEnvironment
        (decode.mapFormedContext
          (encode.mapFormedContext typed.targetContext))).transitive
        reverseThenForward reverseToReceived)
  let middleTarget :=
    (model.interpretation.contextCoherence remapped.targetContext
      (decode.mapFormedContext mapped.targetContext) firstMiddle).forward
      adjusted.1
  have outerExact :
      (model.interpretation.ContextEnvironment
        (decode.mapFormedContext
          (encode.mapFormedContext typed.targetContext))).Agreement
        ((model.interpretation.contextCoherence
          (decode.mapFormedContext mapped.targetContext)
          (decode.mapFormedContext
            (encode.mapFormedContext typed.targetContext)) middleFinal).forward
          middleTarget)
        ((sourceEnvironmentTransport theory model typed.targetContext).backward
          targetEnvironment) :=
    (model.interpretation.ContextEnvironment
      (decode.mapFormedContext
        (encode.mapFormedContext typed.targetContext))).transitive
      (model.interpretation.contextCoherenceTrans firstMiddle middleFinal
        adjusted.1)
      directToReceived
  exact
    ⟨middleTarget,
      ⟨adjusted.1, adjusted.2.1,
        (model.interpretation.ContextEnvironment
          (decode.mapFormedContext mapped.targetContext)).reflexive middleTarget⟩,
      outerExact⟩

def sourceContextCoherenceNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (left right : FormedContext theory.toPresentation)
    (same : SameFormedContext left right)
    (environment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment left).Carrier) :
    (model.interpretation.ContextEnvironment right).Agreement
      ((sourceEnvironmentTransport theory model right).forward
        (((reductModel theory (extendModel theory model)).interpretation
          |>.contextCoherence left right same).forward environment))
      ((model.interpretation.contextCoherence left right same).forward
        ((sourceEnvironmentTransport theory model left).forward
          environment)) := by
  exact contextCoherencePathAgreement
    (first :=
      (constitutiveDecodeContextualMorphism theory).mapFormedContext
        ((constitutiveContextualMorphism theory).mapFormedContext left))
    (second :=
      (constitutiveDecodeContextualMorphism theory).mapFormedContext
        ((constitutiveContextualMorphism theory).mapFormedContext right))
    (third := left) (fourth := right)
    model.interpretation
    ((constitutiveDecodeContextualMorphism theory).mapSameFormedContext
      ((constitutiveContextualMorphism theory).mapSameFormedContext same))
    ⟨rfl⟩ ⟨rfl⟩ same environment

def sourceTypeCoherenceNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (left right : FormedType theory.toPresentation)
    (same : SameFormedType left right)
    (environment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment left.context).Carrier)
    (value :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaning left environment).Carrier) :
    (model.interpretation.TypeMeaning right
      ((model.interpretation.contextCoherence left.context right.context
        same.contextExact).forward
        ((sourceEnvironmentTransport theory model left.context).forward
          environment))).Agreement
      (((model.interpretation.TypeMeaningFamily right).transport
        (sourceContextCoherenceNatural theory model left.context right.context
          same.contextExact environment)).forward
        ((sourceTypeMeaningTransport theory model right
          (((reductModel theory (extendModel theory model)).interpretation
            |>.contextCoherence left.context right.context
              same.contextExact).forward environment)).forward
          (((reductModel theory (extendModel theory model)).interpretation
            |>.typeCoherence left right same environment).forward value)))
      ((model.interpretation.typeCoherence left right same
        ((sourceEnvironmentTransport theory model left.context).forward
          environment)).forward
        ((sourceTypeMeaningTransport theory model left environment).forward
          value)) := by
  let encode := constitutiveContextualMorphism theory
  let decode := constitutiveDecodeContextualMorphism theory
  let mappedSame := decode.mapSameFormedType (encode.mapSameFormedType same)
  let leftRound := sourceFormedTypeRoundTripSame theory left
  let rightRound := sourceFormedTypeRoundTripSame theory right
  let sourceRightEnvironment :=
    ((reductModel theory (extendModel theory model)).interpretation
      |>.contextCoherence left.context right.context same.contextExact).forward
      environment
  let leftEnvironment :=
    (sourceEnvironmentTransport theory model right.context).forward
      sourceRightEnvironment
  let rightEnvironment :=
    (model.interpretation.contextCoherence left.context right.context
      same.contextExact).forward
      ((sourceEnvironmentTransport theory model left.context).forward
        environment)
  let leftCore :=
    (model.interpretation.typeCoherence
      (decode.mapFormedType (encode.mapFormedType right)) right rightRound
      sourceRightEnvironment).forward
      (((reductModel theory (extendModel theory model)).interpretation
        |>.typeCoherence left right same environment).forward value)
  let rightCore :=
    (model.interpretation.typeCoherence
      (decode.mapFormedType (encode.mapFormedType left)) left leftRound
      environment).forward value
  let environmentSquare :=
    sourceContextCoherenceNatural theory model left.context right.context
      same.contextExact environment
  have leftRefl :
      (model.interpretation.TypeMeaning right leftEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily right).transport
          ((model.interpretation.ContextEnvironment right.context).reflexive
            leftEnvironment)).forward leftCore)
        leftCore :=
    (model.interpretation.TypeMeaningFamily right).forwardAtReflexiveProof
      leftEnvironment
      ((model.interpretation.ContextEnvironment right.context).reflexive
        leftEnvironment)
      leftCore
  have leftAdjustment :
      (model.interpretation.TypeMeaning right rightEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily right).transport
          environmentSquare).forward
          (((model.interpretation.TypeMeaningFamily right).transport
            ((model.interpretation.ContextEnvironment right.context).reflexive
              leftEnvironment)).forward leftCore))
        (((model.interpretation.TypeMeaningFamily right).transport
          environmentSquare).forward leftCore) :=
    ((model.interpretation.TypeMeaningFamily right).transport
      environmentSquare).forwardRespects leftRefl
  have square :
      (model.interpretation.TypeMeaning right rightEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily right).transport
          environmentSquare).forward leftCore)
        ((model.interpretation.typeCoherence left right same
          ((sourceEnvironmentTransport theory model left.context).forward
            environment)).forward rightCore) :=
    model.interpretation.typeCoherenceSquare mappedSame rightRound leftRound same
      environment value
  have rightRefl :
      (model.interpretation.TypeMeaning left
        ((sourceEnvironmentTransport theory model left.context).forward
          environment)).Agreement
        (((model.interpretation.TypeMeaningFamily left).transport
          ((model.interpretation.ContextEnvironment left.context).reflexive
            ((sourceEnvironmentTransport theory model left.context).forward
              environment))).forward rightCore)
        rightCore :=
    (model.interpretation.TypeMeaningFamily left).forwardAtReflexiveProof
      ((sourceEnvironmentTransport theory model left.context).forward
        environment)
      ((model.interpretation.ContextEnvironment left.context).reflexive _)
      rightCore
  have rightAdjustment :
      (model.interpretation.TypeMeaning right rightEnvironment).Agreement
        ((model.interpretation.typeCoherence left right same
          ((sourceEnvironmentTransport theory model left.context).forward
            environment)).forward rightCore)
        ((model.interpretation.typeCoherence left right same
          ((sourceEnvironmentTransport theory model left.context).forward
            environment)).forward
          (((model.interpretation.TypeMeaningFamily left).transport
            ((model.interpretation.ContextEnvironment left.context).reflexive
              ((sourceEnvironmentTransport theory model left.context).forward
                environment))).forward rightCore)) :=
    (model.interpretation.typeCoherence left right same
      ((sourceEnvironmentTransport theory model left.context).forward
        environment)).forwardRespects
      ((model.interpretation.TypeMeaning left
        ((sourceEnvironmentTransport theory model left.context).forward
          environment)).symmetric rightRefl)
  exact
    (model.interpretation.TypeMeaning right rightEnvironment).transitive
      leftAdjustment
      ((model.interpretation.TypeMeaning right rightEnvironment).transitive
        square rightAdjustment)

def sourceTermRealizationReindexNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (left right : TypedTerm theory.toPresentation)
    (same : SameTypedTerm left right)
    (environment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment left.context).Carrier)
    {value :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaning left.type environment).Carrier}
    (realizes :
      (reductModel theory (extendModel theory model)).interpretation
        |>.TermRealization left environment value) :
    let source := (reductModel theory (extendModel theory model)).interpretation
    let target := model.interpretation
    let sourceReindexed :=
      source.termRealizationReindex left right same environment realizes
    let sourceRightEnvironment :=
      (source.contextCoherence left.context right.context
        same.contextExact).forward environment
    let mappedSourceReindexed :=
      sourceTermRealizationForward theory model right sourceRightEnvironment
        sourceReindexed.2.1
    let rightEnvironmentAgreement :=
      sourceContextCoherenceNatural theory model left.context right.context
        same.contextExact environment
    let adjustedSourceReindexed :=
      target.termRealizationRespectsEnvironment right
        rightEnvironmentAgreement mappedSourceReindexed
    let mappedLeft :=
      sourceTermRealizationForward theory model left environment realizes
    let targetReindexed :=
      target.termRealizationReindex left right same
        ((sourceEnvironmentTransport theory model left.context).forward
          environment)
        mappedLeft
    (target.TypeMeaning right.type
      ((target.contextCoherence left.context right.context
        same.contextExact).forward
        ((sourceEnvironmentTransport theory model left.context).forward
          environment))).Agreement
      adjustedSourceReindexed.1 targetReindexed.1 := by
  let sourceReindexed :=
    (reductModel theory (extendModel theory model)).interpretation
      |>.termRealizationReindex left right same environment realizes
  let sourceRightEnvironment :=
    ((reductModel theory (extendModel theory model)).interpretation
      |>.contextCoherence left.context right.context
        same.contextExact).forward environment
  let mappedSourceReindexed :=
    sourceTermRealizationForward theory model right sourceRightEnvironment
      sourceReindexed.2.1
  let rightEnvironmentAgreement :=
    sourceContextCoherenceNatural theory model left.context right.context
      same.contextExact environment
  let adjustedSourceReindexed :=
    model.interpretation.termRealizationRespectsEnvironment right
      rightEnvironmentAgreement mappedSourceReindexed
  let mappedLeft :=
    sourceTermRealizationForward theory model left environment realizes
  let targetReindexed :=
    model.interpretation.termRealizationReindex left right same
      ((sourceEnvironmentTransport theory model left.context).forward
        environment)
      mappedLeft
  exact model.interpretation.termRealizationFunctional right
    ((model.interpretation.contextCoherence left.context right.context
      same.contextExact).forward
      ((sourceEnvironmentTransport theory model left.context).forward
        environment))
    adjustedSourceReindexed.2.1 targetReindexed.2.1

def sourceSubstitutionCoherenceNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (left right : TypedSubstitution theory.toPresentation)
    (same : SameTypedSubstitution left right)
    (environment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment left.sourceContext).Carrier)
    {leftEnvironment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment left.targetContext).Carrier}
    {rightEnvironment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment right.targetContext).Carrier}
    (realizesLeft :
      (reductModel theory (extendModel theory model)).interpretation
        |>.SubstitutionRealization left environment leftEnvironment)
    (realizesRight :
      (reductModel theory (extendModel theory model)).interpretation
        |>.SubstitutionRealization right
          (((reductModel theory (extendModel theory model)).interpretation
            |>.contextCoherence left.sourceContext right.sourceContext
              same.sourceExact).forward environment)
          rightEnvironment) :
    let source := (reductModel theory (extendModel theory model)).interpretation
    let target := model.interpretation
    let mappedRight :=
      sourceSubstitutionRealizationForward theory model right
        ((source.contextCoherence left.sourceContext right.sourceContext
          same.sourceExact).forward environment)
        realizesRight
    let sourceContextNaturality :=
      sourceContextCoherenceNatural theory model left.sourceContext
        right.sourceContext same.sourceExact environment
    let adjustedRight :=
      target.substitutionRealizationRespectsEnvironment right
        sourceContextNaturality mappedRight
    SemanticAgreementSquare
      (target.ContextEnvironment right.targetContext)
      ((sourceEnvironmentTransport theory model right.targetContext).forward
        ((source.contextCoherence left.targetContext right.targetContext
          same.targetExact).forward leftEnvironment))
      ((sourceEnvironmentTransport theory model right.targetContext).forward
        rightEnvironment)
      ((target.contextCoherence left.targetContext right.targetContext
        same.targetExact).forward
        ((sourceEnvironmentTransport theory model left.targetContext).forward
          leftEnvironment))
      adjustedRight.1 := by
  dsimp
  let mappedLeft :=
    sourceSubstitutionRealizationForward theory model left environment
      realizesLeft
  let mappedRight :=
    sourceSubstitutionRealizationForward theory model right
      (((reductModel theory (extendModel theory model)).interpretation
        |>.contextCoherence left.sourceContext right.sourceContext
          same.sourceExact).forward environment)
      realizesRight
  let sourceContextNaturality :=
    sourceContextCoherenceNatural theory model left.sourceContext
      right.sourceContext same.sourceExact environment
  let adjustedRight :=
    model.interpretation.substitutionRealizationRespectsEnvironment right
      sourceContextNaturality mappedRight
  exact {
    sourceEdge :=
      (sourceEnvironmentTransport theory model right.targetContext).forwardRespects
        ((reductModel theory (extendModel theory model)).interpretation
          |>.substitutionCoherence left right same environment
            realizesLeft realizesRight)
    leftEdge :=
      sourceContextCoherenceNatural theory model left.targetContext
        right.targetContext same.targetExact leftEnvironment
    targetEdge :=
      model.interpretation.substitutionCoherence left right same
        ((sourceEnvironmentTransport theory model left.sourceContext).forward
          environment)
        mappedLeft adjustedRight.2.1
    rightEdge := adjustedRight.2.2 }

def sourceTypeMeaningEnvironmentForwardNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedType theory.toPresentation)
    {leftEnvironment rightEnvironment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment formed.context).Carrier}
    (same :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment formed.context).Agreement
        leftEnvironment rightEnvironment)
    (value :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaning formed leftEnvironment).Carrier) :
    (model.interpretation.TypeMeaning formed
      ((sourceEnvironmentTransport theory model formed.context).forward
        rightEnvironment)).Agreement
      (((model.interpretation.TypeMeaningFamily formed).transport
        ((sourceEnvironmentTransport theory model
          formed.context).forwardRespects same)).forward
        ((sourceTypeMeaningTransport theory model formed
          leftEnvironment).forward value))
      ((sourceTypeMeaningTransport theory model formed
        rightEnvironment).forward
        (((reductModel theory (extendModel theory model)).interpretation
          |>.TypeMeaningFamily formed).transport same |>.forward value)) := by
  let remapped :=
    (constitutiveDecodeContextualMorphism theory).mapFormedType
      ((constitutiveContextualMorphism theory).mapFormedType formed)
  let round := sourceFormedTypeRoundTripSame theory formed
  let leftTargetEnvironment :=
    (sourceEnvironmentTransport theory model formed.context).forward
      leftEnvironment
  let rightTargetEnvironment :=
    (sourceEnvironmentTransport theory model formed.context).forward
      rightEnvironment
  let leftCore :=
    (model.interpretation.typeCoherence remapped formed round
      leftEnvironment).forward value
  let rightSourceValue :=
    (((reductModel theory (extendModel theory model)).interpretation
      |>.TypeMeaningFamily formed).transport same |>.forward value)
  let rightCore :=
    (model.interpretation.typeCoherence remapped formed round
      rightEnvironment).forward rightSourceValue
  let mappedEnvironmentExact :=
    (sourceEnvironmentTransport theory model formed.context).forwardRespects same
  have leftRefl :
      (model.interpretation.TypeMeaning formed leftTargetEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          ((model.interpretation.ContextEnvironment formed.context).reflexive
            leftTargetEnvironment)).forward leftCore)
        leftCore :=
    (model.interpretation.TypeMeaningFamily formed).forwardAtReflexiveProof
      leftTargetEnvironment
      ((model.interpretation.ContextEnvironment formed.context).reflexive
        leftTargetEnvironment)
      leftCore
  have leftAdjustment :
      (model.interpretation.TypeMeaning formed rightTargetEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          mappedEnvironmentExact).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            ((model.interpretation.ContextEnvironment formed.context).reflexive
              leftTargetEnvironment)).forward leftCore))
        (((model.interpretation.TypeMeaningFamily formed).transport
          mappedEnvironmentExact).forward leftCore) :=
    ((model.interpretation.TypeMeaningFamily formed).transport
      mappedEnvironmentExact).forwardRespects leftRefl
  have middle :
      (model.interpretation.TypeMeaning formed rightTargetEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          mappedEnvironmentExact).forward leftCore)
        rightCore :=
    model.interpretation.typeCoherenceEnvironmentNatural remapped formed round
      same value
  have rightRefl :
      (model.interpretation.TypeMeaning formed rightTargetEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          ((model.interpretation.ContextEnvironment formed.context).reflexive
            rightTargetEnvironment)).forward rightCore)
        rightCore :=
    (model.interpretation.TypeMeaningFamily formed).forwardAtReflexiveProof
      rightTargetEnvironment
      ((model.interpretation.ContextEnvironment formed.context).reflexive
        rightTargetEnvironment)
      rightCore
  exact
    (model.interpretation.TypeMeaning formed rightTargetEnvironment).transitive
      leftAdjustment
      ((model.interpretation.TypeMeaning formed
        rightTargetEnvironment).transitive middle
          ((model.interpretation.TypeMeaning formed
            rightTargetEnvironment).symmetric rightRefl))

def sourceTypeMeaningEnvironmentBackwardNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedType theory.toPresentation)
    {leftEnvironment rightEnvironment :
      (model.interpretation.ContextEnvironment formed.context).Carrier}
    (same :
      (model.interpretation.ContextEnvironment formed.context).Agreement
        leftEnvironment rightEnvironment)
    (value : (model.interpretation.TypeMeaning formed leftEnvironment).Carrier) :
    ((reductModel theory (extendModel theory model)).interpretation
      |>.TypeMeaning formed
        ((sourceEnvironmentTransport theory model formed.context).backward
          rightEnvironment)).Agreement
      ((((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaningFamily formed).transport
          ((sourceEnvironmentTransport theory model
            formed.context).backwardRespects same)).forward
        ((sourceTypeMeaningTransportBackward theory model formed
          leftEnvironment).forward value))
      ((sourceTypeMeaningTransportBackward theory model formed
        rightEnvironment).forward
        (((model.interpretation.TypeMeaningFamily formed).transport same).forward
          value)) := by
  let remapped :=
    (constitutiveDecodeContextualMorphism theory).mapFormedType
      ((constitutiveContextualMorphism theory).mapFormedType formed)
  let round := sourceFormedTypeRoundTripSame theory formed
  let reverseRound := sameFormedTypeSymmetric round
  let leftSourceEnvironment :=
    (sourceEnvironmentTransport theory model formed.context).backward
      leftEnvironment
  let rightSourceEnvironment :=
    (sourceEnvironmentTransport theory model formed.context).backward
      rightEnvironment
  let leftReverseEnvironment :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forward leftEnvironment
  let rightReverseEnvironment :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forward rightEnvironment
  let leftReceivedExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      round.contextExact leftSourceEnvironment leftEnvironment
      ((sourceEnvironmentTransport theory model
        formed.context).backwardForward leftEnvironment)
  let rightReceivedExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      round.contextExact rightSourceEnvironment rightEnvironment
      ((sourceEnvironmentTransport theory model
        formed.context).backwardForward rightEnvironment)
  let backwardEnvironmentExact :=
    (sourceEnvironmentTransport theory model formed.context).backwardRespects
      same
  let reverseEnvironmentExact :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forwardRespects same
  let leftCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      leftEnvironment).forward value
  let rightCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      rightEnvironment).forward
      (((model.interpretation.TypeMeaningFamily formed).transport same).forward
        value)
  let leftPath :=
    (model.interpretation.ContextEnvironment remapped.context).transitive
      leftReceivedExact backwardEnvironmentExact
  let rightPath :=
    (model.interpretation.ContextEnvironment remapped.context).transitive
      reverseEnvironmentExact rightReceivedExact
  have first :
      (model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          backwardEnvironmentExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            leftReceivedExact).forward leftCore))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          leftPath).forward leftCore) :=
    (model.interpretation.TypeMeaningFamily remapped).transportTrans
      leftReceivedExact backwardEnvironmentExact leftCore
  have second :
      (model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          leftPath).forward leftCore)
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightPath).forward leftCore) :=
    (model.interpretation.TypeMeaningFamily remapped).transportParallel
      leftPath rightPath leftCore
  have third :
      (model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightPath).forward leftCore)
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightReceivedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseEnvironmentExact).forward leftCore)) :=
    (model.interpretation.TypeMeaning remapped
      rightSourceEnvironment).symmetric
      ((model.interpretation.TypeMeaningFamily remapped).transportTrans
        reverseEnvironmentExact rightReceivedExact leftCore)
  have middle :
      (model.interpretation.TypeMeaning remapped
        rightReverseEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          reverseEnvironmentExact).forward leftCore)
        rightCore :=
    model.interpretation.typeCoherenceEnvironmentNatural formed remapped
      reverseRound same value
  have fourth :
      (model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightReceivedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseEnvironmentExact).forward leftCore))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightReceivedExact).forward rightCore) :=
    ((model.interpretation.TypeMeaningFamily remapped).transport
      rightReceivedExact).forwardRespects middle
  exact
    (model.interpretation.TypeMeaning remapped
      rightSourceEnvironment).transitive first
      ((model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).transitive second
        ((model.interpretation.TypeMeaning remapped
          rightSourceEnvironment).transitive third fourth))

def sourceTypeMeaningForwardBackwardExact
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedType theory.toPresentation)
    (environment :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.ContextEnvironment formed.context).Carrier)
    (value :
      ((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaning formed environment).Carrier) :
    ((reductModel theory (extendModel theory model)).interpretation
      |>.TypeMeaning formed environment).Agreement
      ((((reductModel theory (extendModel theory model)).interpretation
        |>.TypeMeaningFamily formed).transport
          ((sourceEnvironmentTransport theory model
            formed.context).forwardBackward environment)).forward
        ((sourceTypeMeaningTransportBackward theory model formed
          ((sourceEnvironmentTransport theory model
            formed.context).forward environment)).forward
          ((sourceTypeMeaningTransport theory model formed
            environment).forward value)))
      value := by
  let remapped :=
    (constitutiveDecodeContextualMorphism theory).mapFormedType
      ((constitutiveContextualMorphism theory).mapFormedType formed)
  let round := sourceFormedTypeRoundTripSame theory formed
  let reverseRound := sameFormedTypeSymmetric round
  let rightEnvironment :=
    (sourceEnvironmentTransport theory model formed.context).forward environment
  let returnedEnvironment :=
    (sourceEnvironmentTransport theory model formed.context).backward
      rightEnvironment
  let reverseEnvironment :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forward rightEnvironment
  let reverseReceivedExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      round.contextExact returnedEnvironment rightEnvironment
      ((sourceEnvironmentTransport theory model
        formed.context).backwardForward rightEnvironment)
  let returnedExact :=
    (sourceEnvironmentTransport theory model
      formed.context).forwardBackward environment
  let actualReturn :=
    (model.interpretation.ContextEnvironment remapped.context).transitive
      reverseReceivedExact returnedExact
  let direct : SameFormedContext remapped.context remapped.context :=
    ⟨round.contextExact.contextCodeExact.trans
      reverseRound.contextExact.contextCodeExact⟩
  let canonicalReturn :
      (model.interpretation.ContextEnvironment remapped.context).Agreement
        reverseEnvironment environment :=
    (model.interpretation.ContextEnvironment remapped.context).transitive
      (model.interpretation.contextCoherenceTrans round.contextExact
        reverseRound.contextExact environment)
      ((model.interpretation.ContextEnvironment remapped.context).transitive
        (model.interpretation.contextCoherenceParallel direct ⟨rfl⟩ environment)
        (model.interpretation.contextCoherenceRefl remapped.context environment))
  let forwardCore :=
    (model.interpretation.typeCoherence remapped formed round
      environment).forward value
  let reverseCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      rightEnvironment).forward forwardCore
  have forwardRefl :
      (model.interpretation.TypeMeaning formed rightEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          ((model.interpretation.ContextEnvironment formed.context).reflexive
            rightEnvironment)).forward forwardCore)
        forwardCore :=
    (model.interpretation.TypeMeaningFamily formed).forwardAtReflexiveProof
      rightEnvironment
      ((model.interpretation.ContextEnvironment formed.context).reflexive
        rightEnvironment)
      forwardCore
  have reverseAdjustment :
      (model.interpretation.TypeMeaning remapped reverseEnvironment).Agreement
        ((model.interpretation.typeCoherence formed remapped reverseRound
          rightEnvironment).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            ((model.interpretation.ContextEnvironment formed.context).reflexive
              rightEnvironment)).forward forwardCore))
        reverseCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      rightEnvironment).forwardRespects forwardRefl
  have receivedAdjustment :
      (model.interpretation.TypeMeaning remapped
        returnedEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          reverseReceivedExact).forward
          ((model.interpretation.typeCoherence formed remapped reverseRound
            rightEnvironment).forward
            (((model.interpretation.TypeMeaningFamily formed).transport
              ((model.interpretation.ContextEnvironment
                formed.context).reflexive rightEnvironment)).forward
              forwardCore)))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          reverseReceivedExact).forward reverseCore) :=
    ((model.interpretation.TypeMeaningFamily remapped).transport
      reverseReceivedExact).forwardRespects reverseAdjustment
  have returnedAdjustment :
      (model.interpretation.TypeMeaning remapped environment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseReceivedExact).forward
            ((model.interpretation.typeCoherence formed remapped reverseRound
              rightEnvironment).forward
              (((model.interpretation.TypeMeaningFamily formed).transport
                ((model.interpretation.ContextEnvironment
                  formed.context).reflexive rightEnvironment)).forward
                forwardCore))))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseReceivedExact).forward reverseCore)) :=
    ((model.interpretation.TypeMeaningFamily remapped).transport
      returnedExact).forwardRespects receivedAdjustment
  have collapseActual :
      (model.interpretation.TypeMeaning remapped environment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseReceivedExact).forward reverseCore))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          actualReturn).forward reverseCore) :=
    (model.interpretation.TypeMeaningFamily remapped).transportTrans
      reverseReceivedExact returnedExact reverseCore
  have comparePaths :
      (model.interpretation.TypeMeaning remapped environment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          actualReturn).forward reverseCore)
        (((model.interpretation.TypeMeaningFamily remapped).transport
          canonicalReturn).forward reverseCore) :=
    (model.interpretation.TypeMeaningFamily remapped).transportParallel
      actualReturn canonicalReturn reverseCore
  have inverse :
      (model.interpretation.TypeMeaning remapped environment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          canonicalReturn).forward reverseCore)
        value :=
    model.interpretation.typeCoherenceInverse remapped formed round
      environment value
  exact
    (model.interpretation.TypeMeaning remapped environment).transitive
      returnedAdjustment
      ((model.interpretation.TypeMeaning remapped environment).transitive
        collapseActual
        ((model.interpretation.TypeMeaning remapped environment).transitive
          comparePaths inverse))

def sourceTypeMeaningBackwardForwardExact
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    (formed : FormedType theory.toPresentation)
    (environment :
      (model.interpretation.ContextEnvironment formed.context).Carrier)
    (value : (model.interpretation.TypeMeaning formed environment).Carrier) :
    (model.interpretation.TypeMeaning formed environment).Agreement
      (((model.interpretation.TypeMeaningFamily formed).transport
        ((sourceEnvironmentTransport theory model
          formed.context).backwardForward environment)).forward
        ((sourceTypeMeaningTransport theory model formed
          ((sourceEnvironmentTransport theory model
            formed.context).backward environment)).forward
          ((sourceTypeMeaningTransportBackward theory model formed
            environment).forward value)))
      value := by
  let remapped :=
    (constitutiveDecodeContextualMorphism theory).mapFormedType
      ((constitutiveContextualMorphism theory).mapFormedType formed)
  let round := sourceFormedTypeRoundTripSame theory formed
  let reverseRound := sameFormedTypeSymmetric round
  let sourceEnvironment :=
    (sourceEnvironmentTransport theory model formed.context).backward
      environment
  let reverseEnvironment :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forward environment
  let reverseReceivedExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      round.contextExact sourceEnvironment environment
      ((sourceEnvironmentTransport theory model
        formed.context).backwardForward environment)
  let returnedEnvironment :=
    (sourceEnvironmentTransport theory model formed.context).forward
      sourceEnvironment
  let returnedExact :=
    (sourceEnvironmentTransport theory model
      formed.context).backwardForward environment
  let reverseCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      environment).forward value
  let sourceValue :=
    ((model.interpretation.TypeMeaningFamily remapped).transport
      reverseReceivedExact).forward reverseCore
  let forwardCore :=
    (model.interpretation.typeCoherence remapped formed round
      sourceEnvironment).forward sourceValue
  let reverseForwardEnvironmentExact :=
    (model.interpretation.contextCoherence remapped.context formed.context
      round.contextExact).forwardRespects reverseReceivedExact
  let canonicalCore :=
    (model.interpretation.typeCoherence remapped formed round
      reverseEnvironment).forward reverseCore
  let actualReturn :=
    (model.interpretation.ContextEnvironment formed.context).transitive
      reverseForwardEnvironmentExact returnedExact
  let doubleReverse := sameFormedTypeSymmetric reverseRound
  let direct : SameFormedContext formed.context formed.context :=
    ⟨reverseRound.contextExact.contextCodeExact.trans
      doubleReverse.contextExact.contextCodeExact⟩
  let canonicalReturn :
      (model.interpretation.ContextEnvironment formed.context).Agreement
        ((model.interpretation.contextCoherence remapped.context formed.context
          doubleReverse.contextExact).forward reverseEnvironment)
        environment :=
    (model.interpretation.ContextEnvironment formed.context).transitive
      (model.interpretation.contextCoherenceTrans reverseRound.contextExact
        doubleReverse.contextExact environment)
      ((model.interpretation.ContextEnvironment formed.context).transitive
        (model.interpretation.contextCoherenceParallel direct ⟨rfl⟩ environment)
        (model.interpretation.contextCoherenceRefl formed.context environment))
  have forwardRefl :
      (model.interpretation.TypeMeaning formed returnedEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          ((model.interpretation.ContextEnvironment formed.context).reflexive
            returnedEnvironment)).forward forwardCore)
        forwardCore :=
    (model.interpretation.TypeMeaningFamily formed).forwardAtReflexiveProof
      returnedEnvironment
      ((model.interpretation.ContextEnvironment formed.context).reflexive
        returnedEnvironment)
      forwardCore
  have returnedAdjustment :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            ((model.interpretation.ContextEnvironment formed.context).reflexive
              returnedEnvironment)).forward forwardCore))
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward forwardCore) :=
    ((model.interpretation.TypeMeaningFamily formed).transport
      returnedExact).forwardRespects forwardRefl
  have environmentNatural :
      (model.interpretation.TypeMeaning formed returnedEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          reverseForwardEnvironmentExact).forward canonicalCore)
        forwardCore :=
    model.interpretation.typeCoherenceEnvironmentNatural remapped formed round
      reverseReceivedExact reverseCore
  have mappedNatural :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward forwardCore)
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            reverseForwardEnvironmentExact).forward canonicalCore)) :=
    ((model.interpretation.TypeMeaningFamily formed).transport
      returnedExact).forwardRespects
      ((model.interpretation.TypeMeaning formed
        returnedEnvironment).symmetric environmentNatural)
  have collapseActual :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            reverseForwardEnvironmentExact).forward canonicalCore))
        (((model.interpretation.TypeMeaningFamily formed).transport
          actualReturn).forward canonicalCore) :=
    (model.interpretation.TypeMeaningFamily formed).transportTrans
      reverseForwardEnvironmentExact returnedExact canonicalCore
  have comparePaths :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          actualReturn).forward canonicalCore)
        (((model.interpretation.TypeMeaningFamily formed).transport
          canonicalReturn).forward canonicalCore) :=
    (model.interpretation.TypeMeaningFamily formed).transportParallel
      actualReturn canonicalReturn canonicalCore
  have inverse :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          canonicalReturn).forward canonicalCore)
        value :=
    model.interpretation.typeCoherenceInverse formed remapped reverseRound
      environment value
  exact
    (model.interpretation.TypeMeaning formed environment).transitive
      returnedAdjustment
      ((model.interpretation.TypeMeaning formed environment).transitive
        mappedNatural
        ((model.interpretation.TypeMeaning formed environment).transitive
          collapseActual
          ((model.interpretation.TypeMeaning formed environment).transitive
            comparePaths inverse)))

def sourceRenameNaturality
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation) :
    ExactRenameNaturality
      (reductModel theory (extendModel theory model)).interpretation
      model.interpretation
      (sourceEnvironmentTransport theory model)
      (sourceTypeMeaningTransport theory model)
      (sourceTermRealizationForward theory model)
      (sourceSubstitutionRealizationForward theory model)
      (sourceContextCoherenceNatural theory model) where
  typeNatural := by
    intro typedRename data sourceEnvironment targetEnvironment
      realizesSubstitution value
    rcases realizesSubstitution with
      ⟨middleTarget, innerRealizes, outerExact⟩
    rcases innerRealizes with ⟨rawTarget, rawRealizes, innerExact⟩
    let encode := constitutiveContextualMorphism theory
    let decode := constitutiveDecodeContextualMorphism theory
    let innerModel := extendModel theory model
    let inner := innerModel.interpretation
    let encodedRename := encode.mapTypedRenamingData typedRename
    let remappedRename := decode.mapTypedRenamingData encodedRename
    let encodedData := encode.mapRenamedFormedTypeData data
    let remappedData := decode.mapRenamedFormedTypeData encodedData
    let outerTargetSame := encode.mapRenamedFormedTypeTargetSame data
    let innerTargetSame := decode.mapRenamedFormedTypeTargetSame encodedData
    let outerResultSame := encode.mapRenamedFormedTypeResultSame data
    let innerResultSame := decode.mapRenamedFormedTypeResultSame encodedData
    let sameRename := sourceTypedRenamingRoundTripSame theory typedRename
    let sameData := sourceRenamedFormedTypeDataRoundTripSame theory data
    let sourceTargetEnvironment :=
      ((reductModel theory (extendModel theory model)).interpretation
        |>.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward targetEnvironment
    let outerTargetActionEnvironment :=
      (inner.contextCoherence encodedRename.substitution.targetContext
        encodedData.target.context encodedData.targetContextExact).forward
        middleTarget
    let outerTargetEnvironmentExact :=
      contextPathToReceivedEnvironmentAgreement inner
        (encode.mapTypedSubstitutionTargetContextExact
          typedRename.substitution)
        (encode.mapSameFormedContext data.targetContextExact)
        encodedData.targetContextExact outerTargetSame.contextExact
        middleTarget targetEnvironment outerExact
    let outerReverseTargetEnvironmentExact :=
      contextCoherenceReverseReceivedAgreement inner
        outerTargetSame.contextExact outerTargetActionEnvironment
        sourceTargetEnvironment outerTargetEnvironmentExact
    let outerPreTransport :=
      inner.typeCoherenceAtEnvironment
        (sameFormedTypeSymmetric outerTargetSame)
        sourceTargetEnvironment outerTargetActionEnvironment
        outerReverseTargetEnvironmentExact
    let innerTargetActionEnvironment :=
      (model.interpretation.contextCoherence
        remappedRename.substitution.targetContext
        remappedData.target.context remappedData.targetContextExact).forward
        rawTarget
    let innerTargetEnvironmentExact :=
      contextPathToReceivedEnvironmentAgreement model.interpretation
        (decode.mapTypedSubstitutionTargetContextExact
          encodedRename.substitution)
        (decode.mapSameFormedContext encodedData.targetContextExact)
        remappedData.targetContextExact innerTargetSame.contextExact
        rawTarget middleTarget innerExact
    let innerReverseTargetEnvironmentExact :=
      contextCoherenceReverseReceivedAgreement model.interpretation
        innerTargetSame.contextExact innerTargetActionEnvironment
        outerTargetActionEnvironment innerTargetEnvironmentExact
    let innerPreTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        (sameFormedTypeSymmetric innerTargetSame)
        outerTargetActionEnvironment innerTargetActionEnvironment
        innerReverseTargetEnvironmentExact
    let leftValue :=
      innerPreTransport.forward (outerPreTransport.forward value)
    let rightSourceEnvironment :=
      (sourceEnvironmentTransport theory model
        typedRename.substitution.sourceContext).forward sourceEnvironment
    let rightTargetEnvironment :=
      (sourceEnvironmentTransport theory model
        typedRename.substitution.targetContext).forward targetEnvironment
    let rightTargetAtData :=
      (model.interpretation.contextCoherence
        typedRename.substitution.targetContext data.target.context
        data.targetContextExact).forward rightTargetEnvironment
    let targetEnvironmentAgreement :=
      sourceContextCoherenceNatural theory model
        typedRename.substitution.targetContext data.target.context
        data.targetContextExact targetEnvironment
    let firstMiddle :=
      decode.mapTypedSubstitutionTargetContextExact encodedRename.substitution
    let middleFinal :=
      decode.mapSameFormedContext
        (encode.mapTypedSubstitutionTargetContextExact
          typedRename.substitution)
    let rawToReceived :=
      composeContextAgreement model.interpretation firstMiddle middleFinal
        rawTarget middleTarget targetEnvironment innerExact outerExact
    let finalToTarget :
        SameFormedContext
          (decode.mapFormedContext
            (encode.mapFormedContext
              typedRename.substitution.targetContext))
          typedRename.substitution.targetContext := ⟨rfl⟩
    let rawToExposed :=
      composeContextAgreement model.interpretation
        ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩
        finalToTarget rawTarget targetEnvironment rightTargetEnvironment
        rawToReceived
        ((model.interpretation.ContextEnvironment
          typedRename.substitution.targetContext).reflexive _)
    let sourceEnvironmentExact :=
      model.interpretation.contextCoherenceParallel
        sameData.resultExact.contextExact
        (sourceFormedTypeRoundTripSame theory data.result).contextExact
        sourceEnvironment
    let targetDataEnvironmentExact :=
      model.interpretation.contextCoherencePathAgreement
        sameRename.substitutionExact.targetExact
        data.targetContextExact remappedData.targetContextExact
        sameData.targetExact.contextExact rawTarget rightTargetEnvironment
        rawToExposed
    let targetTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        sameData.targetExact innerTargetActionEnvironment rightTargetAtData
        targetDataEnvironmentExact
    let resultTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        sameData.resultExact sourceEnvironment rightSourceEnvironment
        sourceEnvironmentExact
    let inputPath :=
      model.interpretation.typeCoherenceAtEnvironmentThree
        (decode.mapSameFormedType
          (sameFormedTypeSymmetric outerTargetSame))
        (sameFormedTypeSymmetric innerTargetSame) sameData.targetExact
        (sourceFormedTypeRoundTripSame theory data.target)
        sourceTargetEnvironment outerTargetActionEnvironment
        innerTargetActionEnvironment rightTargetAtData
        outerReverseTargetEnvironmentExact innerReverseTargetEnvironmentExact
        targetDataEnvironmentExact targetEnvironmentAgreement value
    let directCore :=
      (model.interpretation.typeCoherence
        (decode.mapFormedType (encode.mapFormedType data.target)) data.target
        (sourceFormedTypeRoundTripSame theory data.target)
        sourceTargetEnvironment).forward value
    let directReflexive :=
      (model.interpretation.TypeMeaningFamily data.target)
        |>.forwardAtReflexiveProof
          ((sourceEnvironmentTransport theory model
            data.target.context).forward sourceTargetEnvironment)
          ((model.interpretation.ContextEnvironment data.target.context)
            |>.reflexive _)
          directCore
    let inputAdjustment :=
      ((model.interpretation.TypeMeaningFamily data.target).transport
        targetEnvironmentAgreement).forwardRespects directReflexive
    let inputNormalization :=
      (model.interpretation.TypeMeaning data.target rightTargetAtData).transitive
        inputPath
        ((model.interpretation.TypeMeaning data.target
          rightTargetAtData).symmetric inputAdjustment)
    let innerAction :=
      model.interpretation.structuralLaws.renameTypeExact
        remappedRename remappedData sourceEnvironment rawTarget rawRealizes
    let rightRealizes :=
      sourceSubstitutionRealizationForward theory model
        typedRename.substitution sourceEnvironment
        ⟨middleTarget, ⟨rawTarget, rawRealizes, innerExact⟩, outerExact⟩
    let rightAction :=
      model.interpretation.structuralLaws.renameTypeExact
        typedRename data rightSourceEnvironment rightTargetEnvironment
        rightRealizes
    let actionAgreement :=
      model.interpretation.structuralLaws.renameTypeRespectsSameData
        remappedRename typedRename sameRename remappedData data sameData
        sourceEnvironment rightSourceEnvironment sourceEnvironmentExact
        rawTarget rightTargetEnvironment rawToExposed rawRealizes
        rightRealizes leftValue
    let innerResultEnvironmentExact :=
      (model.interpretation.ContextEnvironment
        (decode.mapFormedType encodedData.result).context).transitive
        (model.interpretation.contextCoherenceParallel
          innerResultSame.contextExact ⟨rfl⟩ sourceEnvironment)
        (model.interpretation.contextCoherenceRefl
          (decode.mapFormedType encodedData.result).context sourceEnvironment)
    let outerResultEnvironmentExact :=
      (inner.ContextEnvironment
        (encode.mapFormedType data.result).context).transitive
        (inner.contextCoherenceParallel outerResultSame.contextExact ⟨rfl⟩
          sourceEnvironment)
        (inner.contextCoherenceRefl
          (encode.mapFormedType data.result).context sourceEnvironment)
    let finalResultEnvironmentExact :=
      (model.interpretation.ContextEnvironment data.result.context).reflexive
        rightSourceEnvironment
    let outputNormalization :=
      model.interpretation.typeCoherenceAtEnvironmentThree
        innerResultSame (decode.mapSameFormedType outerResultSame)
        (sourceFormedTypeRoundTripSame theory data.result)
        sameData.resultExact sourceEnvironment sourceEnvironment
        sourceEnvironment rightSourceEnvironment innerResultEnvironmentExact
        outerResultEnvironmentExact finalResultEnvironmentExact
        sourceEnvironmentExact (innerAction.forward leftValue)
    exact
      (model.interpretation.TypeMeaning data.result
        rightSourceEnvironment).transitive outputNormalization
        ((model.interpretation.TypeMeaning data.result
          rightSourceEnvironment).transitive actionAgreement
          (rightAction.forwardRespects inputNormalization))
  termNatural := by
    intro typedRename data sourceEnvironment targetEnvironment
      realizesSubstitution targetValue realizesTarget
    let sourceTargetEnvironment :=
      ((reductModel theory (extendModel theory model)).interpretation
        |>.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
    let sourceExact :=
      (reductModel theory (extendModel theory model)).interpretation
        |>.structuralLaws.renameTermExact typedRename data sourceEnvironment
          targetEnvironment realizesSubstitution realizesTarget
    let targetSourceEnvironment :=
      (sourceEnvironmentTransport theory model
        typedRename.substitution.sourceContext).forward sourceEnvironment
    let targetTargetEnvironment :=
      (sourceEnvironmentTransport theory model
        typedRename.substitution.targetContext).forward targetEnvironment
    let targetEnvironmentAgreement :=
      sourceContextCoherenceNatural theory model
        typedRename.substitution.targetContext data.target.context
        data.targetContextExact targetEnvironment
    let mappedTarget :=
      sourceTermRealizationForward theory model data.target
        sourceTargetEnvironment realizesTarget
    let adjustedTarget :=
      model.interpretation.termRealizationRespectsEnvironment data.target
        targetEnvironmentAgreement mappedTarget
    let targetExact :=
      model.interpretation.structuralLaws.renameTermExact typedRename data
        targetSourceEnvironment targetTargetEnvironment
        (sourceSubstitutionRealizationForward theory model
          typedRename.substitution sourceEnvironment realizesSubstitution)
        adjustedTarget.2.1
    exact
      model.interpretation.termRealizationFunctional data.result
        targetSourceEnvironment
        (sourceTermRealizationForward theory model data.result
          sourceEnvironment sourceExact.2.2.1)
        targetExact.2.2.1

def sourceSubstituteNaturality
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation) :
    ExactSubstituteNaturality
      (reductModel theory (extendModel theory model)).interpretation
      model.interpretation
      (sourceEnvironmentTransport theory model)
      (sourceTypeMeaningTransport theory model)
      (sourceTermRealizationForward theory model)
      (sourceSubstitutionRealizationForward theory model)
      (sourceContextCoherenceNatural theory model) where
  typeNatural := by
    intro substitution data sourceEnvironment targetEnvironment
      realizesSubstitution value
    rcases realizesSubstitution with
      ⟨middleTarget, innerRealizes, outerExact⟩
    rcases innerRealizes with ⟨rawTarget, rawRealizes, innerExact⟩
    let encode := constitutiveContextualMorphism theory
    let decode := constitutiveDecodeContextualMorphism theory
    let innerModel := extendModel theory model
    let inner := innerModel.interpretation
    let encodedSubstitution := encode.mapTypedSubstitution substitution
    let remappedSubstitution := decode.mapTypedSubstitution encodedSubstitution
    let encodedData := encode.mapSubstitutedFormedTypeData data
    let remappedData := decode.mapSubstitutedFormedTypeData encodedData
    let outerTargetSame := encode.mapSubstitutedFormedTypeTargetSame data
    let innerTargetSame := decode.mapSubstitutedFormedTypeTargetSame encodedData
    let outerResultSame := encode.mapSubstitutedFormedTypeResultSame data
    let innerResultSame := decode.mapSubstitutedFormedTypeResultSame encodedData
    let sameSubstitution := sourceTypedSubstitutionRoundTripSame theory substitution
    let sameData := sourceSubstitutedFormedTypeDataRoundTripSame theory data
    let sourceTargetEnvironment :=
      ((reductModel theory (extendModel theory model)).interpretation
        |>.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward targetEnvironment
    let outerTargetActionEnvironment :=
      (inner.contextCoherence encodedSubstitution.targetContext
        encodedData.target.context encodedData.targetContextExact).forward
        middleTarget
    let outerTargetEnvironmentExact :=
      contextPathToReceivedEnvironmentAgreement inner
        (encode.mapTypedSubstitutionTargetContextExact
          substitution)
        (encode.mapSameFormedContext data.targetContextExact)
        encodedData.targetContextExact outerTargetSame.contextExact
        middleTarget targetEnvironment outerExact
    let outerReverseTargetEnvironmentExact :=
      contextCoherenceReverseReceivedAgreement inner
        outerTargetSame.contextExact outerTargetActionEnvironment
        sourceTargetEnvironment outerTargetEnvironmentExact
    let outerPreTransport :=
      inner.typeCoherenceAtEnvironment
        (sameFormedTypeSymmetric outerTargetSame)
        sourceTargetEnvironment outerTargetActionEnvironment
        outerReverseTargetEnvironmentExact
    let innerTargetActionEnvironment :=
      (model.interpretation.contextCoherence
        remappedSubstitution.targetContext
        remappedData.target.context remappedData.targetContextExact).forward
        rawTarget
    let innerTargetEnvironmentExact :=
      contextPathToReceivedEnvironmentAgreement model.interpretation
        (decode.mapTypedSubstitutionTargetContextExact
          encodedSubstitution)
        (decode.mapSameFormedContext encodedData.targetContextExact)
        remappedData.targetContextExact innerTargetSame.contextExact
        rawTarget middleTarget innerExact
    let innerReverseTargetEnvironmentExact :=
      contextCoherenceReverseReceivedAgreement model.interpretation
        innerTargetSame.contextExact innerTargetActionEnvironment
        outerTargetActionEnvironment innerTargetEnvironmentExact
    let innerPreTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        (sameFormedTypeSymmetric innerTargetSame)
        outerTargetActionEnvironment innerTargetActionEnvironment
        innerReverseTargetEnvironmentExact
    let leftValue :=
      innerPreTransport.forward (outerPreTransport.forward value)
    let rightSourceEnvironment :=
      (sourceEnvironmentTransport theory model
        substitution.sourceContext).forward sourceEnvironment
    let rightTargetEnvironment :=
      (sourceEnvironmentTransport theory model
        substitution.targetContext).forward targetEnvironment
    let rightTargetAtData :=
      (model.interpretation.contextCoherence
        substitution.targetContext data.target.context
        data.targetContextExact).forward rightTargetEnvironment
    let targetEnvironmentAgreement :=
      sourceContextCoherenceNatural theory model
        substitution.targetContext data.target.context
        data.targetContextExact targetEnvironment
    let firstMiddle :=
      decode.mapTypedSubstitutionTargetContextExact encodedSubstitution
    let middleFinal :=
      decode.mapSameFormedContext
        (encode.mapTypedSubstitutionTargetContextExact
          substitution)
    let rawToReceived :=
      composeContextAgreement model.interpretation firstMiddle middleFinal
        rawTarget middleTarget targetEnvironment innerExact outerExact
    let finalToTarget :
        SameFormedContext
          (decode.mapFormedContext
            (encode.mapFormedContext
              substitution.targetContext))
          substitution.targetContext := ⟨rfl⟩
    let rawToExposed :=
      composeContextAgreement model.interpretation
        ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩
        finalToTarget rawTarget targetEnvironment rightTargetEnvironment
        rawToReceived
        ((model.interpretation.ContextEnvironment
          substitution.targetContext).reflexive _)
    let sourceEnvironmentExact :=
      model.interpretation.contextCoherenceParallel
        sameData.resultExact.contextExact
        (sourceFormedTypeRoundTripSame theory data.result).contextExact
        sourceEnvironment
    let targetDataEnvironmentExact :=
      model.interpretation.contextCoherencePathAgreement
        sameSubstitution.targetExact
        data.targetContextExact remappedData.targetContextExact
        sameData.targetExact.contextExact rawTarget rightTargetEnvironment
        rawToExposed
    let targetTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        sameData.targetExact innerTargetActionEnvironment rightTargetAtData
        targetDataEnvironmentExact
    let resultTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        sameData.resultExact sourceEnvironment rightSourceEnvironment
        sourceEnvironmentExact
    let inputPath :=
      model.interpretation.typeCoherenceAtEnvironmentThree
        (decode.mapSameFormedType
          (sameFormedTypeSymmetric outerTargetSame))
        (sameFormedTypeSymmetric innerTargetSame) sameData.targetExact
        (sourceFormedTypeRoundTripSame theory data.target)
        sourceTargetEnvironment outerTargetActionEnvironment
        innerTargetActionEnvironment rightTargetAtData
        outerReverseTargetEnvironmentExact innerReverseTargetEnvironmentExact
        targetDataEnvironmentExact targetEnvironmentAgreement value
    let directCore :=
      (model.interpretation.typeCoherence
        (decode.mapFormedType (encode.mapFormedType data.target)) data.target
        (sourceFormedTypeRoundTripSame theory data.target)
        sourceTargetEnvironment).forward value
    let directReflexive :=
      (model.interpretation.TypeMeaningFamily data.target)
        |>.forwardAtReflexiveProof
          ((sourceEnvironmentTransport theory model
            data.target.context).forward sourceTargetEnvironment)
          ((model.interpretation.ContextEnvironment data.target.context)
            |>.reflexive _)
          directCore
    let inputAdjustment :=
      ((model.interpretation.TypeMeaningFamily data.target).transport
        targetEnvironmentAgreement).forwardRespects directReflexive
    let inputNormalization :=
      (model.interpretation.TypeMeaning data.target rightTargetAtData).transitive
        inputPath
        ((model.interpretation.TypeMeaning data.target
          rightTargetAtData).symmetric inputAdjustment)
    let innerAction :=
      model.interpretation.structuralLaws.substituteTypeExact
        remappedSubstitution remappedData sourceEnvironment rawTarget rawRealizes
    let rightRealizes :=
      sourceSubstitutionRealizationForward theory model
        substitution sourceEnvironment
        ⟨middleTarget, ⟨rawTarget, rawRealizes, innerExact⟩, outerExact⟩
    let rightAction :=
      model.interpretation.structuralLaws.substituteTypeExact
        substitution data rightSourceEnvironment rightTargetEnvironment
        rightRealizes
    let actionAgreement :=
      model.interpretation.structuralLaws.substituteTypeRespectsSameData
        remappedSubstitution substitution sameSubstitution remappedData data sameData
        sourceEnvironment rightSourceEnvironment sourceEnvironmentExact
        rawTarget rightTargetEnvironment rawToExposed rawRealizes
        rightRealizes leftValue
    let innerResultEnvironmentExact :=
      (model.interpretation.ContextEnvironment
        (decode.mapFormedType encodedData.result).context).transitive
        (model.interpretation.contextCoherenceParallel
          innerResultSame.contextExact ⟨rfl⟩ sourceEnvironment)
        (model.interpretation.contextCoherenceRefl
          (decode.mapFormedType encodedData.result).context sourceEnvironment)
    let outerResultEnvironmentExact :=
      (inner.ContextEnvironment
        (encode.mapFormedType data.result).context).transitive
        (inner.contextCoherenceParallel outerResultSame.contextExact ⟨rfl⟩
          sourceEnvironment)
        (inner.contextCoherenceRefl
          (encode.mapFormedType data.result).context sourceEnvironment)
    let finalResultEnvironmentExact :=
      (model.interpretation.ContextEnvironment data.result.context).reflexive
        rightSourceEnvironment
    let outputNormalization :=
      model.interpretation.typeCoherenceAtEnvironmentThree
        innerResultSame (decode.mapSameFormedType outerResultSame)
        (sourceFormedTypeRoundTripSame theory data.result)
        sameData.resultExact sourceEnvironment sourceEnvironment
        sourceEnvironment rightSourceEnvironment innerResultEnvironmentExact
        outerResultEnvironmentExact finalResultEnvironmentExact
        sourceEnvironmentExact (innerAction.forward leftValue)
    exact
      (model.interpretation.TypeMeaning data.result
        rightSourceEnvironment).transitive outputNormalization
        ((model.interpretation.TypeMeaning data.result
          rightSourceEnvironment).transitive actionAgreement
          (rightAction.forwardRespects inputNormalization))
  termNatural := by
    intro substitution data sourceEnvironment targetEnvironment
      realizesSubstitution targetValue realizesTarget
    let sourceTargetEnvironment :=
      ((reductModel theory (extendModel theory model)).interpretation
        |>.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
    let sourceExact :=
      (reductModel theory (extendModel theory model)).interpretation
        |>.structuralLaws.substituteTermExact substitution data sourceEnvironment
          targetEnvironment realizesSubstitution realizesTarget
    let targetSourceEnvironment :=
      (sourceEnvironmentTransport theory model
        substitution.sourceContext).forward sourceEnvironment
    let targetTargetEnvironment :=
      (sourceEnvironmentTransport theory model
        substitution.targetContext).forward targetEnvironment
    let targetEnvironmentAgreement :=
      sourceContextCoherenceNatural theory model
        substitution.targetContext data.target.context
        data.targetContextExact targetEnvironment
    let mappedTarget :=
      sourceTermRealizationForward theory model data.target
        sourceTargetEnvironment realizesTarget
    let adjustedTarget :=
      model.interpretation.termRealizationRespectsEnvironment data.target
        targetEnvironmentAgreement mappedTarget
    let targetExact :=
      model.interpretation.structuralLaws.substituteTermExact substitution data
        targetSourceEnvironment targetTargetEnvironment
        (sourceSubstitutionRealizationForward theory model
          substitution sourceEnvironment realizesSubstitution)
        adjustedTarget.2.1
    exact
      model.interpretation.termRealizationFunctional data.result
        targetSourceEnvironment
        (sourceTermRealizationForward theory model data.result
          sourceEnvironment sourceExact.2.2.1)
        targetExact.2.2.1



def sourceInterpretationRoundTrip
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation) :
    ExactInterpretationTransport
      (reductModel theory (extendModel theory model)).interpretation
      model.interpretation where
  environmentTransport := sourceEnvironmentTransport theory model
  contextFormationTransport := sourceContextFormationTransport theory model
  typeFormationTransport := sourceTypeFormationTransport theory model
  typeMeaningTransport := sourceTypeMeaningTransport theory model
  typeMeaningTransportBackward :=
    sourceTypeMeaningTransportBackward theory model
  termRealizationForward := sourceTermRealizationForward theory model
  termRealizationBackward := sourceTermRealizationBackward theory model
  substitutionRealizationForward :=
    sourceSubstitutionRealizationForward theory model
  substitutionRealizationBackward :=
    sourceSubstitutionRealizationBackward theory model
  naturality := {
    contextCoherenceNatural := sourceContextCoherenceNatural theory model
    typeCoherenceNatural := sourceTypeCoherenceNatural theory model
    termRealizationReindexNatural :=
      sourceTermRealizationReindexNatural theory model
    substitutionCoherenceNatural :=
      sourceSubstitutionCoherenceNatural theory model
    typeMeaningEnvironmentForwardNatural :=
      sourceTypeMeaningEnvironmentForwardNatural theory model
    typeMeaningEnvironmentBackwardNatural :=
      sourceTypeMeaningEnvironmentBackwardNatural theory model
    typeMeaningForwardBackwardExact :=
      sourceTypeMeaningForwardBackwardExact theory model
    typeMeaningBackwardForwardExact :=
      sourceTypeMeaningBackwardForwardExact theory model
    renameNatural := sourceRenameNaturality theory model
    substituteNatural := sourceSubstituteNaturality theory model }

def targetEnvironmentTransport
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedContext (constitute theory).presentation) :
    ExactSemanticTransport
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment formed)
      (model.interpretation.ContextEnvironment formed) := by
  exact model.interpretation.contextCoherence
    ((constitutiveContextualMorphism theory).mapFormedContext
      ((constitutiveDecodeContextualMorphism theory).mapFormedContext formed))
    formed ⟨rfl⟩

def targetContextFormationTransport
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedContext (constitute theory).presentation) :
    ExactTypeTransport
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextFormation formed)
      (model.interpretation.ContextFormation formed) := by
  exact ExactTypeTransport.ofEquality
    (congrArg model.interpretation.ContextFormation
      (targetFormedContextRoundTrip theory formed))

def targetTypeFormationTransport
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedType (constitute theory).presentation) :
    ExactTypeTransport
      ((extendModel theory (reductModel theory model)).interpretation
        |>.TypeFormation formed)
      (model.interpretation.TypeFormation formed) := by
  exact ExactTypeTransport.ofEquality
    (congrArg model.interpretation.TypeFormation
      (targetFormedTypeRoundTrip theory formed))

def targetTypeMeaningTransport
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedType (constitute theory).presentation)
    (environment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment formed.context).Carrier) :
    ExactSemanticTransport
      ((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaning formed environment)
      (model.interpretation.TypeMeaning formed
        ((targetEnvironmentTransport theory model formed.context).forward
          environment)) :=
  typeCoherenceAtEnvironment model.interpretation
    (targetFormedTypeRoundTripSame theory formed)
    environment
    ((targetEnvironmentTransport theory model formed.context).forward
      environment)
    ((model.interpretation.ContextEnvironment formed.context).reflexive _)

def targetTypeMeaningTransportBackward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedType (constitute theory).presentation)
    (environment :
      (model.interpretation.ContextEnvironment formed.context).Carrier) :
    ExactSemanticTransport
      (model.interpretation.TypeMeaning formed environment)
      ((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaning formed
          ((targetEnvironmentTransport theory model formed.context).backward
            environment)) :=
  typeCoherenceAtEnvironment model.interpretation
    (sameFormedTypeSymmetric (targetFormedTypeRoundTripSame theory formed))
    environment
    ((targetEnvironmentTransport theory model formed.context).backward
      environment)
    (contextCoherenceReverseReceivedAgreement model.interpretation
      (targetFormedTypeRoundTripSame theory formed).contextExact
      ((targetEnvironmentTransport theory model formed.context).backward
        environment)
      environment
      ((targetEnvironmentTransport theory model formed.context).backwardForward
        environment))

def targetTypedTermRoundTripSame
    (theory : FinitaryContextualTheory)
    (typed : TypedTerm (constitute theory).presentation) :
    SameTypedTerm
      ((constitutiveContextualMorphism theory).mapTypedTerm
        ((constitutiveDecodeContextualMorphism theory).mapTypedTerm typed))
      typed :=
  ⟨⟨rfl⟩, .rfl, .rfl⟩

def targetTermRealizationForward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (typed : TypedTerm (constitute theory).presentation)
    (environment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment typed.context).Carrier)
    {value :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaning typed.type environment).Carrier}
    (realizes :
      (extendModel theory (reductModel theory model)).interpretation
        |>.TermRealization typed environment value) :
    model.interpretation.TermRealization typed
      ((targetEnvironmentTransport theory model typed.context).forward
        environment)
      ((targetTypeMeaningTransport theory model typed.type environment).forward
        value) := by
  let reindexed :=
    termRealizationReindexAtEnvironment model.interpretation
      (targetTypedTermRoundTripSame theory typed)
      environment
      ((targetEnvironmentTransport theory model typed.context).forward
        environment)
      ((model.interpretation.ContextEnvironment typed.context).reflexive _)
      realizes
  exact model.interpretation.termRealizationRespectsValue typed
    ((targetEnvironmentTransport theory model typed.context).forward
      environment)
    ((model.interpretation.TypeMeaning typed.type
      ((targetEnvironmentTransport theory model typed.context).forward
        environment)).symmetric reindexed.2.2.2)
    reindexed.2.2.1

def targetTermRealizationBackward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (typed : TypedTerm (constitute theory).presentation)
    (environment :
      (model.interpretation.ContextEnvironment typed.context).Carrier)
    {value : (model.interpretation.TypeMeaning typed.type environment).Carrier}
    (realizes : model.interpretation.TermRealization typed environment value) :
    (extendModel theory (reductModel theory model)).interpretation
      |>.TermRealization typed
        ((targetEnvironmentTransport theory model typed.context).backward
          environment)
        ((targetTypeMeaningTransportBackward theory model typed.type
          environment).forward value) := by
  let reindexed :=
    termRealizationReindexAtEnvironment model.interpretation
      (sameTypedTermSymmetric (targetTypedTermRoundTripSame theory typed))
      environment
      ((targetEnvironmentTransport theory model typed.context).backward
        environment)
      (contextCoherenceReverseReceivedAgreement model.interpretation
        (targetTypedTermRoundTripSame theory typed).contextExact
        ((targetEnvironmentTransport theory model typed.context).backward
          environment)
        environment
        ((targetEnvironmentTransport theory model typed.context).backwardForward
          environment))
      realizes
  exact model.interpretation.termRealizationRespectsValue
    ((constitutiveContextualMorphism theory).mapTypedTerm
      ((constitutiveDecodeContextualMorphism theory).mapTypedTerm typed))
    ((targetEnvironmentTransport theory model typed.context).backward
      environment)
    ((model.interpretation.TypeMeaning
      ((constitutiveContextualMorphism theory).mapFormedType
        ((constitutiveDecodeContextualMorphism theory).mapFormedType typed.type))
      ((targetEnvironmentTransport theory model typed.context).backward
        environment)).symmetric reindexed.2.2.2)
    reindexed.2.2.1



def targetSubstitutionRealizationForward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (typed : TypedSubstitution (constitute theory).presentation)
    (environment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment typed.sourceContext).Carrier)
    {targetEnvironment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment typed.targetContext).Carrier}
    (realizes :
      (extendModel theory (reductModel theory model)).interpretation
        |>.SubstitutionRealization typed environment targetEnvironment) :
    model.interpretation.SubstitutionRealization typed
      ((targetEnvironmentTransport theory model typed.sourceContext).forward
        environment)
      ((targetEnvironmentTransport theory model typed.targetContext).forward
        targetEnvironment) := by
  rcases realizes with ⟨middleTarget, innerRealizes, outerExact⟩
  rcases innerRealizes with ⟨rawTarget, rawRealizes, innerExact⟩
  let encode := constitutiveDecodeContextualMorphism theory
  let decode := constitutiveContextualMorphism theory
  let mapped := encode.mapTypedSubstitution typed
  let remapped := decode.mapTypedSubstitution mapped
  let firstMiddle := decode.mapTypedSubstitutionTargetContextExact mapped
  let middleFinal :=
    decode.mapSameFormedContext
      (encode.mapTypedSubstitutionTargetContextExact typed)
  have rawToReceived :=
    composeContextAgreement model.interpretation firstMiddle middleFinal
      rawTarget middleTarget targetEnvironment innerExact outerExact
  let finalToTarget :
      SameFormedContext
        (decode.mapFormedContext (encode.mapFormedContext typed.targetContext))
        typed.targetContext := ⟨rfl⟩
  have rawToExposed :=
    composeContextAgreement model.interpretation
      ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩
      finalToTarget rawTarget targetEnvironment
      ((targetEnvironmentTransport theory model typed.targetContext).forward
        targetEnvironment)
      rawToReceived
      ((model.interpretation.ContextEnvironment typed.targetContext).reflexive _)
  let reindexed :=
    model.interpretation.substitutionRealizationReindex remapped typed
      (targetTypedSubstitutionRoundTripSame theory typed)
      environment rawRealizes
  exact model.interpretation.substitutionRealizationRespectsTarget typed
    ((targetEnvironmentTransport theory model typed.sourceContext).forward
      environment)
    ((model.interpretation.ContextEnvironment typed.targetContext).transitive
      ((model.interpretation.ContextEnvironment typed.targetContext).symmetric
        reindexed.2.2)
      rawToExposed)
    reindexed.2.1

def targetSubstitutionRealizationBackward
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (typed : TypedSubstitution (constitute theory).presentation)
    (environment :
      (model.interpretation.ContextEnvironment typed.sourceContext).Carrier)
    {targetEnvironment :
      (model.interpretation.ContextEnvironment typed.targetContext).Carrier}
    (realizes :
      model.interpretation.SubstitutionRealization typed environment
        targetEnvironment) :
    (extendModel theory (reductModel theory model)).interpretation
      |>.SubstitutionRealization typed
        ((targetEnvironmentTransport theory model typed.sourceContext).backward
          environment)
        ((targetEnvironmentTransport theory model typed.targetContext).backward
          targetEnvironment) := by
  let encode := constitutiveDecodeContextualMorphism theory
  let decode := constitutiveContextualMorphism theory
  let mapped := encode.mapTypedSubstitution typed
  let remapped := decode.mapTypedSubstitution mapped
  let same := targetTypedSubstitutionRoundTripSame theory typed
  let reindexed :=
    model.interpretation.substitutionRealizationReindex typed remapped
      ⟨sameFormedContextSymmetric same.sourceExact,
        sameFormedContextSymmetric same.targetExact,
        same.substitutionCodeExact.symm⟩
      environment realizes
  have sourceExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      same.sourceExact
      ((targetEnvironmentTransport theory model typed.sourceContext).backward
        environment)
      environment
      ((targetEnvironmentTransport theory model typed.sourceContext).backwardForward
        environment)
  let adjusted :=
    model.interpretation.substitutionRealizationRespectsEnvironment remapped
      sourceExact reindexed.2.1
  let firstMiddle := decode.mapTypedSubstitutionTargetContextExact mapped
  let middleFinal :=
    decode.mapSameFormedContext
      (encode.mapTypedSubstitutionTargetContextExact typed)
  let firstFinal : SameFormedContext remapped.targetContext
      (decode.mapFormedContext (encode.mapFormedContext typed.targetContext)) :=
    ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩
  let finalToTarget :
      SameFormedContext
        (decode.mapFormedContext (encode.mapFormedContext typed.targetContext))
        typed.targetContext := ⟨rfl⟩
  have adjustedToReverse :
      (model.interpretation.ContextEnvironment remapped.targetContext).Agreement
        adjusted.1
        ((model.interpretation.contextCoherence typed.targetContext
          remapped.targetContext
          (sameFormedContextSymmetric same.targetExact)).forward
          targetEnvironment) :=
    (model.interpretation.ContextEnvironment remapped.targetContext).transitive
      ((model.interpretation.ContextEnvironment remapped.targetContext).symmetric
        adjusted.2.2)
      ((model.interpretation.ContextEnvironment remapped.targetContext).symmetric
        reindexed.2.2)
  have mappedAdjustedToComposite :=
    (model.interpretation.contextCoherence remapped.targetContext
      (decode.mapFormedContext (encode.mapFormedContext typed.targetContext))
      firstFinal).forwardRespects adjustedToReverse
  have reverseThenForward :=
    model.interpretation.contextCoherenceTrans
      (sameFormedContextSymmetric same.targetExact) firstFinal
      targetEnvironment
  have reverseToReceived :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      finalToTarget
      ((targetEnvironmentTransport theory model typed.targetContext).backward
        targetEnvironment)
      targetEnvironment
      ((targetEnvironmentTransport theory model typed.targetContext).backwardForward
        targetEnvironment)
  have directToReceived :
      (model.interpretation.ContextEnvironment
        (decode.mapFormedContext
          (encode.mapFormedContext typed.targetContext))).Agreement
        ((model.interpretation.contextCoherence remapped.targetContext
          (decode.mapFormedContext
            (encode.mapFormedContext typed.targetContext)) firstFinal).forward
          adjusted.1)
        ((targetEnvironmentTransport theory model typed.targetContext).backward
          targetEnvironment) :=
    (model.interpretation.ContextEnvironment
      (decode.mapFormedContext
        (encode.mapFormedContext typed.targetContext))).transitive
      mappedAdjustedToComposite
      ((model.interpretation.ContextEnvironment
        (decode.mapFormedContext
          (encode.mapFormedContext typed.targetContext))).transitive
        reverseThenForward reverseToReceived)
  let middleTarget :=
    (model.interpretation.contextCoherence remapped.targetContext
      (decode.mapFormedContext mapped.targetContext) firstMiddle).forward
      adjusted.1
  have outerExact :
      (model.interpretation.ContextEnvironment
        (decode.mapFormedContext
          (encode.mapFormedContext typed.targetContext))).Agreement
        ((model.interpretation.contextCoherence
          (decode.mapFormedContext mapped.targetContext)
          (decode.mapFormedContext
            (encode.mapFormedContext typed.targetContext)) middleFinal).forward
          middleTarget)
        ((targetEnvironmentTransport theory model typed.targetContext).backward
          targetEnvironment) :=
    (model.interpretation.ContextEnvironment
      (decode.mapFormedContext
        (encode.mapFormedContext typed.targetContext))).transitive
      (model.interpretation.contextCoherenceTrans firstMiddle middleFinal
        adjusted.1)
      directToReceived
  exact
    ⟨middleTarget,
      ⟨adjusted.1, adjusted.2.1,
        (model.interpretation.ContextEnvironment
          (decode.mapFormedContext mapped.targetContext)).reflexive middleTarget⟩,
      outerExact⟩

def targetContextCoherenceNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (left right : FormedContext (constitute theory).presentation)
    (same : SameFormedContext left right)
    (environment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment left).Carrier) :
    (model.interpretation.ContextEnvironment right).Agreement
      ((targetEnvironmentTransport theory model right).forward
        (((extendModel theory (reductModel theory model)).interpretation
          |>.contextCoherence left right same).forward environment))
      ((model.interpretation.contextCoherence left right same).forward
        ((targetEnvironmentTransport theory model left).forward
          environment)) := by
  exact contextCoherencePathAgreement
    (first :=
      (constitutiveContextualMorphism theory).mapFormedContext
        ((constitutiveDecodeContextualMorphism theory).mapFormedContext left))
    (second :=
      (constitutiveContextualMorphism theory).mapFormedContext
        ((constitutiveDecodeContextualMorphism theory).mapFormedContext right))
    (third := left) (fourth := right)
    model.interpretation
    ((constitutiveContextualMorphism theory).mapSameFormedContext
      ((constitutiveDecodeContextualMorphism theory).mapSameFormedContext same))
    ⟨rfl⟩ ⟨rfl⟩ same environment

def targetTypeCoherenceNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (left right : FormedType (constitute theory).presentation)
    (same : SameFormedType left right)
    (environment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment left.context).Carrier)
    (value :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaning left environment).Carrier) :
    (model.interpretation.TypeMeaning right
      ((model.interpretation.contextCoherence left.context right.context
        same.contextExact).forward
        ((targetEnvironmentTransport theory model left.context).forward
          environment))).Agreement
      (((model.interpretation.TypeMeaningFamily right).transport
        (targetContextCoherenceNatural theory model left.context right.context
          same.contextExact environment)).forward
        ((targetTypeMeaningTransport theory model right
          (((extendModel theory (reductModel theory model)).interpretation
            |>.contextCoherence left.context right.context
              same.contextExact).forward environment)).forward
          (((extendModel theory (reductModel theory model)).interpretation
            |>.typeCoherence left right same environment).forward value)))
      ((model.interpretation.typeCoherence left right same
        ((targetEnvironmentTransport theory model left.context).forward
          environment)).forward
        ((targetTypeMeaningTransport theory model left environment).forward
          value)) := by
  let encode := constitutiveDecodeContextualMorphism theory
  let decode := constitutiveContextualMorphism theory
  let mappedSame := decode.mapSameFormedType (encode.mapSameFormedType same)
  let leftRound := targetFormedTypeRoundTripSame theory left
  let rightRound := targetFormedTypeRoundTripSame theory right
  let sourceRightEnvironment :=
    ((extendModel theory (reductModel theory model)).interpretation
      |>.contextCoherence left.context right.context same.contextExact).forward
      environment
  let leftEnvironment :=
    (targetEnvironmentTransport theory model right.context).forward
      sourceRightEnvironment
  let rightEnvironment :=
    (model.interpretation.contextCoherence left.context right.context
      same.contextExact).forward
      ((targetEnvironmentTransport theory model left.context).forward
        environment)
  let leftCore :=
    (model.interpretation.typeCoherence
      (decode.mapFormedType (encode.mapFormedType right)) right rightRound
      sourceRightEnvironment).forward
      (((extendModel theory (reductModel theory model)).interpretation
        |>.typeCoherence left right same environment).forward value)
  let rightCore :=
    (model.interpretation.typeCoherence
      (decode.mapFormedType (encode.mapFormedType left)) left leftRound
      environment).forward value
  let environmentSquare :=
    targetContextCoherenceNatural theory model left.context right.context
      same.contextExact environment
  have leftRefl :
      (model.interpretation.TypeMeaning right leftEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily right).transport
          ((model.interpretation.ContextEnvironment right.context).reflexive
            leftEnvironment)).forward leftCore)
        leftCore :=
    (model.interpretation.TypeMeaningFamily right).forwardAtReflexiveProof
      leftEnvironment
      ((model.interpretation.ContextEnvironment right.context).reflexive
        leftEnvironment)
      leftCore
  have leftAdjustment :
      (model.interpretation.TypeMeaning right rightEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily right).transport
          environmentSquare).forward
          (((model.interpretation.TypeMeaningFamily right).transport
            ((model.interpretation.ContextEnvironment right.context).reflexive
              leftEnvironment)).forward leftCore))
        (((model.interpretation.TypeMeaningFamily right).transport
          environmentSquare).forward leftCore) :=
    ((model.interpretation.TypeMeaningFamily right).transport
      environmentSquare).forwardRespects leftRefl
  have square :
      (model.interpretation.TypeMeaning right rightEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily right).transport
          environmentSquare).forward leftCore)
        ((model.interpretation.typeCoherence left right same
          ((targetEnvironmentTransport theory model left.context).forward
            environment)).forward rightCore) :=
    model.interpretation.typeCoherenceSquare mappedSame rightRound leftRound same
      environment value
  have rightRefl :
      (model.interpretation.TypeMeaning left
        ((targetEnvironmentTransport theory model left.context).forward
          environment)).Agreement
        (((model.interpretation.TypeMeaningFamily left).transport
          ((model.interpretation.ContextEnvironment left.context).reflexive
            ((targetEnvironmentTransport theory model left.context).forward
              environment))).forward rightCore)
        rightCore :=
    (model.interpretation.TypeMeaningFamily left).forwardAtReflexiveProof
      ((targetEnvironmentTransport theory model left.context).forward
        environment)
      ((model.interpretation.ContextEnvironment left.context).reflexive _)
      rightCore
  have rightAdjustment :
      (model.interpretation.TypeMeaning right rightEnvironment).Agreement
        ((model.interpretation.typeCoherence left right same
          ((targetEnvironmentTransport theory model left.context).forward
            environment)).forward rightCore)
        ((model.interpretation.typeCoherence left right same
          ((targetEnvironmentTransport theory model left.context).forward
            environment)).forward
          (((model.interpretation.TypeMeaningFamily left).transport
            ((model.interpretation.ContextEnvironment left.context).reflexive
              ((targetEnvironmentTransport theory model left.context).forward
                environment))).forward rightCore)) :=
    (model.interpretation.typeCoherence left right same
      ((targetEnvironmentTransport theory model left.context).forward
        environment)).forwardRespects
      ((model.interpretation.TypeMeaning left
        ((targetEnvironmentTransport theory model left.context).forward
          environment)).symmetric rightRefl)
  exact
    (model.interpretation.TypeMeaning right rightEnvironment).transitive
      leftAdjustment
      ((model.interpretation.TypeMeaning right rightEnvironment).transitive
        square rightAdjustment)

def targetTermRealizationReindexNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (left right : TypedTerm (constitute theory).presentation)
    (same : SameTypedTerm left right)
    (environment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment left.context).Carrier)
    {value :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaning left.type environment).Carrier}
    (realizes :
      (extendModel theory (reductModel theory model)).interpretation
        |>.TermRealization left environment value) :
    let source := (extendModel theory (reductModel theory model)).interpretation
    let target := model.interpretation
    let sourceReindexed :=
      source.termRealizationReindex left right same environment realizes
    let sourceRightEnvironment :=
      (source.contextCoherence left.context right.context
        same.contextExact).forward environment
    let mappedSourceReindexed :=
      targetTermRealizationForward theory model right sourceRightEnvironment
        sourceReindexed.2.1
    let rightEnvironmentAgreement :=
      targetContextCoherenceNatural theory model left.context right.context
        same.contextExact environment
    let adjustedSourceReindexed :=
      target.termRealizationRespectsEnvironment right
        rightEnvironmentAgreement mappedSourceReindexed
    let mappedLeft :=
      targetTermRealizationForward theory model left environment realizes
    let targetReindexed :=
      target.termRealizationReindex left right same
        ((targetEnvironmentTransport theory model left.context).forward
          environment)
        mappedLeft
    (target.TypeMeaning right.type
      ((target.contextCoherence left.context right.context
        same.contextExact).forward
        ((targetEnvironmentTransport theory model left.context).forward
          environment))).Agreement
      adjustedSourceReindexed.1 targetReindexed.1 := by
  let sourceReindexed :=
    (extendModel theory (reductModel theory model)).interpretation
      |>.termRealizationReindex left right same environment realizes
  let sourceRightEnvironment :=
    ((extendModel theory (reductModel theory model)).interpretation
      |>.contextCoherence left.context right.context
        same.contextExact).forward environment
  let mappedSourceReindexed :=
    targetTermRealizationForward theory model right sourceRightEnvironment
      sourceReindexed.2.1
  let rightEnvironmentAgreement :=
    targetContextCoherenceNatural theory model left.context right.context
      same.contextExact environment
  let adjustedSourceReindexed :=
    model.interpretation.termRealizationRespectsEnvironment right
      rightEnvironmentAgreement mappedSourceReindexed
  let mappedLeft :=
    targetTermRealizationForward theory model left environment realizes
  let targetReindexed :=
    model.interpretation.termRealizationReindex left right same
      ((targetEnvironmentTransport theory model left.context).forward
        environment)
      mappedLeft
  exact model.interpretation.termRealizationFunctional right
    ((model.interpretation.contextCoherence left.context right.context
      same.contextExact).forward
      ((targetEnvironmentTransport theory model left.context).forward
        environment))
    adjustedSourceReindexed.2.1 targetReindexed.2.1

def targetSubstitutionCoherenceNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (left right : TypedSubstitution (constitute theory).presentation)
    (same : SameTypedSubstitution left right)
    (environment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment left.sourceContext).Carrier)
    {leftEnvironment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment left.targetContext).Carrier}
    {rightEnvironment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment right.targetContext).Carrier}
    (realizesLeft :
      (extendModel theory (reductModel theory model)).interpretation
        |>.SubstitutionRealization left environment leftEnvironment)
    (realizesRight :
      (extendModel theory (reductModel theory model)).interpretation
        |>.SubstitutionRealization right
          (((extendModel theory (reductModel theory model)).interpretation
            |>.contextCoherence left.sourceContext right.sourceContext
              same.sourceExact).forward environment)
          rightEnvironment) :
    let source := (extendModel theory (reductModel theory model)).interpretation
    let target := model.interpretation
    let mappedRight :=
      targetSubstitutionRealizationForward theory model right
        ((source.contextCoherence left.sourceContext right.sourceContext
          same.sourceExact).forward environment)
        realizesRight
    let sourceContextNaturality :=
      targetContextCoherenceNatural theory model left.sourceContext
        right.sourceContext same.sourceExact environment
    let adjustedRight :=
      target.substitutionRealizationRespectsEnvironment right
        sourceContextNaturality mappedRight
    SemanticAgreementSquare
      (target.ContextEnvironment right.targetContext)
      ((targetEnvironmentTransport theory model right.targetContext).forward
        ((source.contextCoherence left.targetContext right.targetContext
          same.targetExact).forward leftEnvironment))
      ((targetEnvironmentTransport theory model right.targetContext).forward
        rightEnvironment)
      ((target.contextCoherence left.targetContext right.targetContext
        same.targetExact).forward
        ((targetEnvironmentTransport theory model left.targetContext).forward
          leftEnvironment))
      adjustedRight.1 := by
  dsimp
  let mappedLeft :=
    targetSubstitutionRealizationForward theory model left environment
      realizesLeft
  let mappedRight :=
    targetSubstitutionRealizationForward theory model right
      (((extendModel theory (reductModel theory model)).interpretation
        |>.contextCoherence left.sourceContext right.sourceContext
          same.sourceExact).forward environment)
      realizesRight
  let sourceContextNaturality :=
    targetContextCoherenceNatural theory model left.sourceContext
      right.sourceContext same.sourceExact environment
  let adjustedRight :=
    model.interpretation.substitutionRealizationRespectsEnvironment right
      sourceContextNaturality mappedRight
  exact {
    sourceEdge :=
      (targetEnvironmentTransport theory model right.targetContext).forwardRespects
        ((extendModel theory (reductModel theory model)).interpretation
          |>.substitutionCoherence left right same environment
            realizesLeft realizesRight)
    leftEdge :=
      targetContextCoherenceNatural theory model left.targetContext
        right.targetContext same.targetExact leftEnvironment
    targetEdge :=
      model.interpretation.substitutionCoherence left right same
        ((targetEnvironmentTransport theory model left.sourceContext).forward
          environment)
        mappedLeft adjustedRight.2.1
    rightEdge := adjustedRight.2.2 }

def targetTypeMeaningEnvironmentForwardNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedType (constitute theory).presentation)
    {leftEnvironment rightEnvironment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment formed.context).Carrier}
    (same :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment formed.context).Agreement
        leftEnvironment rightEnvironment)
    (value :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaning formed leftEnvironment).Carrier) :
    (model.interpretation.TypeMeaning formed
      ((targetEnvironmentTransport theory model formed.context).forward
        rightEnvironment)).Agreement
      (((model.interpretation.TypeMeaningFamily formed).transport
        ((targetEnvironmentTransport theory model
          formed.context).forwardRespects same)).forward
        ((targetTypeMeaningTransport theory model formed
          leftEnvironment).forward value))
      ((targetTypeMeaningTransport theory model formed
        rightEnvironment).forward
        (((extendModel theory (reductModel theory model)).interpretation
          |>.TypeMeaningFamily formed).transport same |>.forward value)) := by
  let remapped :=
    (constitutiveContextualMorphism theory).mapFormedType
      ((constitutiveDecodeContextualMorphism theory).mapFormedType formed)
  let round := targetFormedTypeRoundTripSame theory formed
  let leftTargetEnvironment :=
    (targetEnvironmentTransport theory model formed.context).forward
      leftEnvironment
  let rightTargetEnvironment :=
    (targetEnvironmentTransport theory model formed.context).forward
      rightEnvironment
  let leftCore :=
    (model.interpretation.typeCoherence remapped formed round
      leftEnvironment).forward value
  let rightSourceValue :=
    (((extendModel theory (reductModel theory model)).interpretation
      |>.TypeMeaningFamily formed).transport same |>.forward value)
  let rightCore :=
    (model.interpretation.typeCoherence remapped formed round
      rightEnvironment).forward rightSourceValue
  let mappedEnvironmentExact :=
    (targetEnvironmentTransport theory model formed.context).forwardRespects same
  have leftRefl :
      (model.interpretation.TypeMeaning formed leftTargetEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          ((model.interpretation.ContextEnvironment formed.context).reflexive
            leftTargetEnvironment)).forward leftCore)
        leftCore :=
    (model.interpretation.TypeMeaningFamily formed).forwardAtReflexiveProof
      leftTargetEnvironment
      ((model.interpretation.ContextEnvironment formed.context).reflexive
        leftTargetEnvironment)
      leftCore
  have leftAdjustment :
      (model.interpretation.TypeMeaning formed rightTargetEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          mappedEnvironmentExact).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            ((model.interpretation.ContextEnvironment formed.context).reflexive
              leftTargetEnvironment)).forward leftCore))
        (((model.interpretation.TypeMeaningFamily formed).transport
          mappedEnvironmentExact).forward leftCore) :=
    ((model.interpretation.TypeMeaningFamily formed).transport
      mappedEnvironmentExact).forwardRespects leftRefl
  have middle :
      (model.interpretation.TypeMeaning formed rightTargetEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          mappedEnvironmentExact).forward leftCore)
        rightCore :=
    model.interpretation.typeCoherenceEnvironmentNatural remapped formed round
      same value
  have rightRefl :
      (model.interpretation.TypeMeaning formed rightTargetEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          ((model.interpretation.ContextEnvironment formed.context).reflexive
            rightTargetEnvironment)).forward rightCore)
        rightCore :=
    (model.interpretation.TypeMeaningFamily formed).forwardAtReflexiveProof
      rightTargetEnvironment
      ((model.interpretation.ContextEnvironment formed.context).reflexive
        rightTargetEnvironment)
      rightCore
  exact
    (model.interpretation.TypeMeaning formed rightTargetEnvironment).transitive
      leftAdjustment
      ((model.interpretation.TypeMeaning formed
        rightTargetEnvironment).transitive middle
          ((model.interpretation.TypeMeaning formed
            rightTargetEnvironment).symmetric rightRefl))

def targetTypeMeaningEnvironmentBackwardNatural
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedType (constitute theory).presentation)
    {leftEnvironment rightEnvironment :
      (model.interpretation.ContextEnvironment formed.context).Carrier}
    (same :
      (model.interpretation.ContextEnvironment formed.context).Agreement
        leftEnvironment rightEnvironment)
    (value : (model.interpretation.TypeMeaning formed leftEnvironment).Carrier) :
    ((extendModel theory (reductModel theory model)).interpretation
      |>.TypeMeaning formed
        ((targetEnvironmentTransport theory model formed.context).backward
          rightEnvironment)).Agreement
      ((((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaningFamily formed).transport
          ((targetEnvironmentTransport theory model
            formed.context).backwardRespects same)).forward
        ((targetTypeMeaningTransportBackward theory model formed
          leftEnvironment).forward value))
      ((targetTypeMeaningTransportBackward theory model formed
        rightEnvironment).forward
        (((model.interpretation.TypeMeaningFamily formed).transport same).forward
          value)) := by
  let remapped :=
    (constitutiveContextualMorphism theory).mapFormedType
      ((constitutiveDecodeContextualMorphism theory).mapFormedType formed)
  let round := targetFormedTypeRoundTripSame theory formed
  let reverseRound := sameFormedTypeSymmetric round
  let leftSourceEnvironment :=
    (targetEnvironmentTransport theory model formed.context).backward
      leftEnvironment
  let rightSourceEnvironment :=
    (targetEnvironmentTransport theory model formed.context).backward
      rightEnvironment
  let leftReverseEnvironment :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forward leftEnvironment
  let rightReverseEnvironment :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forward rightEnvironment
  let leftReceivedExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      round.contextExact leftSourceEnvironment leftEnvironment
      ((targetEnvironmentTransport theory model
        formed.context).backwardForward leftEnvironment)
  let rightReceivedExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      round.contextExact rightSourceEnvironment rightEnvironment
      ((targetEnvironmentTransport theory model
        formed.context).backwardForward rightEnvironment)
  let backwardEnvironmentExact :=
    (targetEnvironmentTransport theory model formed.context).backwardRespects
      same
  let reverseEnvironmentExact :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forwardRespects same
  let leftCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      leftEnvironment).forward value
  let rightCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      rightEnvironment).forward
      (((model.interpretation.TypeMeaningFamily formed).transport same).forward
        value)
  let leftPath :=
    (model.interpretation.ContextEnvironment remapped.context).transitive
      leftReceivedExact backwardEnvironmentExact
  let rightPath :=
    (model.interpretation.ContextEnvironment remapped.context).transitive
      reverseEnvironmentExact rightReceivedExact
  have first :
      (model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          backwardEnvironmentExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            leftReceivedExact).forward leftCore))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          leftPath).forward leftCore) :=
    (model.interpretation.TypeMeaningFamily remapped).transportTrans
      leftReceivedExact backwardEnvironmentExact leftCore
  have second :
      (model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          leftPath).forward leftCore)
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightPath).forward leftCore) :=
    (model.interpretation.TypeMeaningFamily remapped).transportParallel
      leftPath rightPath leftCore
  have third :
      (model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightPath).forward leftCore)
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightReceivedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseEnvironmentExact).forward leftCore)) :=
    (model.interpretation.TypeMeaning remapped
      rightSourceEnvironment).symmetric
      ((model.interpretation.TypeMeaningFamily remapped).transportTrans
        reverseEnvironmentExact rightReceivedExact leftCore)
  have middle :
      (model.interpretation.TypeMeaning remapped
        rightReverseEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          reverseEnvironmentExact).forward leftCore)
        rightCore :=
    model.interpretation.typeCoherenceEnvironmentNatural formed remapped
      reverseRound same value
  have fourth :
      (model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightReceivedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseEnvironmentExact).forward leftCore))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          rightReceivedExact).forward rightCore) :=
    ((model.interpretation.TypeMeaningFamily remapped).transport
      rightReceivedExact).forwardRespects middle
  exact
    (model.interpretation.TypeMeaning remapped
      rightSourceEnvironment).transitive first
      ((model.interpretation.TypeMeaning remapped
        rightSourceEnvironment).transitive second
        ((model.interpretation.TypeMeaning remapped
          rightSourceEnvironment).transitive third fourth))

def targetTypeMeaningForwardBackwardExact
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedType (constitute theory).presentation)
    (environment :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.ContextEnvironment formed.context).Carrier)
    (value :
      ((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaning formed environment).Carrier) :
    ((extendModel theory (reductModel theory model)).interpretation
      |>.TypeMeaning formed environment).Agreement
      ((((extendModel theory (reductModel theory model)).interpretation
        |>.TypeMeaningFamily formed).transport
          ((targetEnvironmentTransport theory model
            formed.context).forwardBackward environment)).forward
        ((targetTypeMeaningTransportBackward theory model formed
          ((targetEnvironmentTransport theory model
            formed.context).forward environment)).forward
          ((targetTypeMeaningTransport theory model formed
            environment).forward value)))
      value := by
  let remapped :=
    (constitutiveContextualMorphism theory).mapFormedType
      ((constitutiveDecodeContextualMorphism theory).mapFormedType formed)
  let round := targetFormedTypeRoundTripSame theory formed
  let reverseRound := sameFormedTypeSymmetric round
  let rightEnvironment :=
    (targetEnvironmentTransport theory model formed.context).forward environment
  let returnedEnvironment :=
    (targetEnvironmentTransport theory model formed.context).backward
      rightEnvironment
  let reverseEnvironment :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forward rightEnvironment
  let reverseReceivedExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      round.contextExact returnedEnvironment rightEnvironment
      ((targetEnvironmentTransport theory model
        formed.context).backwardForward rightEnvironment)
  let returnedExact :=
    (targetEnvironmentTransport theory model
      formed.context).forwardBackward environment
  let actualReturn :=
    (model.interpretation.ContextEnvironment remapped.context).transitive
      reverseReceivedExact returnedExact
  let direct : SameFormedContext remapped.context remapped.context :=
    ⟨round.contextExact.contextCodeExact.trans
      reverseRound.contextExact.contextCodeExact⟩
  let canonicalReturn :
      (model.interpretation.ContextEnvironment remapped.context).Agreement
        reverseEnvironment environment :=
    (model.interpretation.ContextEnvironment remapped.context).transitive
      (model.interpretation.contextCoherenceTrans round.contextExact
        reverseRound.contextExact environment)
      ((model.interpretation.ContextEnvironment remapped.context).transitive
        (model.interpretation.contextCoherenceParallel direct ⟨rfl⟩ environment)
        (model.interpretation.contextCoherenceRefl remapped.context environment))
  let forwardCore :=
    (model.interpretation.typeCoherence remapped formed round
      environment).forward value
  let reverseCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      rightEnvironment).forward forwardCore
  have forwardRefl :
      (model.interpretation.TypeMeaning formed rightEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          ((model.interpretation.ContextEnvironment formed.context).reflexive
            rightEnvironment)).forward forwardCore)
        forwardCore :=
    (model.interpretation.TypeMeaningFamily formed).forwardAtReflexiveProof
      rightEnvironment
      ((model.interpretation.ContextEnvironment formed.context).reflexive
        rightEnvironment)
      forwardCore
  have reverseAdjustment :
      (model.interpretation.TypeMeaning remapped reverseEnvironment).Agreement
        ((model.interpretation.typeCoherence formed remapped reverseRound
          rightEnvironment).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            ((model.interpretation.ContextEnvironment formed.context).reflexive
              rightEnvironment)).forward forwardCore))
        reverseCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      rightEnvironment).forwardRespects forwardRefl
  have receivedAdjustment :
      (model.interpretation.TypeMeaning remapped
        returnedEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          reverseReceivedExact).forward
          ((model.interpretation.typeCoherence formed remapped reverseRound
            rightEnvironment).forward
            (((model.interpretation.TypeMeaningFamily formed).transport
              ((model.interpretation.ContextEnvironment
                formed.context).reflexive rightEnvironment)).forward
              forwardCore)))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          reverseReceivedExact).forward reverseCore) :=
    ((model.interpretation.TypeMeaningFamily remapped).transport
      reverseReceivedExact).forwardRespects reverseAdjustment
  have returnedAdjustment :
      (model.interpretation.TypeMeaning remapped environment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseReceivedExact).forward
            ((model.interpretation.typeCoherence formed remapped reverseRound
              rightEnvironment).forward
              (((model.interpretation.TypeMeaningFamily formed).transport
                ((model.interpretation.ContextEnvironment
                  formed.context).reflexive rightEnvironment)).forward
                forwardCore))))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseReceivedExact).forward reverseCore)) :=
    ((model.interpretation.TypeMeaningFamily remapped).transport
      returnedExact).forwardRespects receivedAdjustment
  have collapseActual :
      (model.interpretation.TypeMeaning remapped environment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily remapped).transport
            reverseReceivedExact).forward reverseCore))
        (((model.interpretation.TypeMeaningFamily remapped).transport
          actualReturn).forward reverseCore) :=
    (model.interpretation.TypeMeaningFamily remapped).transportTrans
      reverseReceivedExact returnedExact reverseCore
  have comparePaths :
      (model.interpretation.TypeMeaning remapped environment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          actualReturn).forward reverseCore)
        (((model.interpretation.TypeMeaningFamily remapped).transport
          canonicalReturn).forward reverseCore) :=
    (model.interpretation.TypeMeaningFamily remapped).transportParallel
      actualReturn canonicalReturn reverseCore
  have inverse :
      (model.interpretation.TypeMeaning remapped environment).Agreement
        (((model.interpretation.TypeMeaningFamily remapped).transport
          canonicalReturn).forward reverseCore)
        value :=
    model.interpretation.typeCoherenceInverse remapped formed round
      environment value
  exact
    (model.interpretation.TypeMeaning remapped environment).transitive
      returnedAdjustment
      ((model.interpretation.TypeMeaning remapped environment).transitive
        collapseActual
        ((model.interpretation.TypeMeaning remapped environment).transitive
          comparePaths inverse))

def targetTypeMeaningBackwardForwardExact
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    (formed : FormedType (constitute theory).presentation)
    (environment :
      (model.interpretation.ContextEnvironment formed.context).Carrier)
    (value : (model.interpretation.TypeMeaning formed environment).Carrier) :
    (model.interpretation.TypeMeaning formed environment).Agreement
      (((model.interpretation.TypeMeaningFamily formed).transport
        ((targetEnvironmentTransport theory model
          formed.context).backwardForward environment)).forward
        ((targetTypeMeaningTransport theory model formed
          ((targetEnvironmentTransport theory model
            formed.context).backward environment)).forward
          ((targetTypeMeaningTransportBackward theory model formed
            environment).forward value)))
      value := by
  let remapped :=
    (constitutiveContextualMorphism theory).mapFormedType
      ((constitutiveDecodeContextualMorphism theory).mapFormedType formed)
  let round := targetFormedTypeRoundTripSame theory formed
  let reverseRound := sameFormedTypeSymmetric round
  let sourceEnvironment :=
    (targetEnvironmentTransport theory model formed.context).backward
      environment
  let reverseEnvironment :=
    (model.interpretation.contextCoherence formed.context remapped.context
      reverseRound.contextExact).forward environment
  let reverseReceivedExact :=
    contextCoherenceReverseReceivedAgreement model.interpretation
      round.contextExact sourceEnvironment environment
      ((targetEnvironmentTransport theory model
        formed.context).backwardForward environment)
  let returnedEnvironment :=
    (targetEnvironmentTransport theory model formed.context).forward
      sourceEnvironment
  let returnedExact :=
    (targetEnvironmentTransport theory model
      formed.context).backwardForward environment
  let reverseCore :=
    (model.interpretation.typeCoherence formed remapped reverseRound
      environment).forward value
  let sourceValue :=
    ((model.interpretation.TypeMeaningFamily remapped).transport
      reverseReceivedExact).forward reverseCore
  let forwardCore :=
    (model.interpretation.typeCoherence remapped formed round
      sourceEnvironment).forward sourceValue
  let reverseForwardEnvironmentExact :=
    (model.interpretation.contextCoherence remapped.context formed.context
      round.contextExact).forwardRespects reverseReceivedExact
  let canonicalCore :=
    (model.interpretation.typeCoherence remapped formed round
      reverseEnvironment).forward reverseCore
  let actualReturn :=
    (model.interpretation.ContextEnvironment formed.context).transitive
      reverseForwardEnvironmentExact returnedExact
  let doubleReverse := sameFormedTypeSymmetric reverseRound
  let direct : SameFormedContext formed.context formed.context :=
    ⟨reverseRound.contextExact.contextCodeExact.trans
      doubleReverse.contextExact.contextCodeExact⟩
  let canonicalReturn :
      (model.interpretation.ContextEnvironment formed.context).Agreement
        ((model.interpretation.contextCoherence remapped.context formed.context
          doubleReverse.contextExact).forward reverseEnvironment)
        environment :=
    (model.interpretation.ContextEnvironment formed.context).transitive
      (model.interpretation.contextCoherenceTrans reverseRound.contextExact
        doubleReverse.contextExact environment)
      ((model.interpretation.ContextEnvironment formed.context).transitive
        (model.interpretation.contextCoherenceParallel direct ⟨rfl⟩ environment)
        (model.interpretation.contextCoherenceRefl formed.context environment))
  have forwardRefl :
      (model.interpretation.TypeMeaning formed returnedEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          ((model.interpretation.ContextEnvironment formed.context).reflexive
            returnedEnvironment)).forward forwardCore)
        forwardCore :=
    (model.interpretation.TypeMeaningFamily formed).forwardAtReflexiveProof
      returnedEnvironment
      ((model.interpretation.ContextEnvironment formed.context).reflexive
        returnedEnvironment)
      forwardCore
  have returnedAdjustment :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            ((model.interpretation.ContextEnvironment formed.context).reflexive
              returnedEnvironment)).forward forwardCore))
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward forwardCore) :=
    ((model.interpretation.TypeMeaningFamily formed).transport
      returnedExact).forwardRespects forwardRefl
  have environmentNatural :
      (model.interpretation.TypeMeaning formed returnedEnvironment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          reverseForwardEnvironmentExact).forward canonicalCore)
        forwardCore :=
    model.interpretation.typeCoherenceEnvironmentNatural remapped formed round
      reverseReceivedExact reverseCore
  have mappedNatural :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward forwardCore)
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            reverseForwardEnvironmentExact).forward canonicalCore)) :=
    ((model.interpretation.TypeMeaningFamily formed).transport
      returnedExact).forwardRespects
      ((model.interpretation.TypeMeaning formed
        returnedEnvironment).symmetric environmentNatural)
  have collapseActual :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          returnedExact).forward
          (((model.interpretation.TypeMeaningFamily formed).transport
            reverseForwardEnvironmentExact).forward canonicalCore))
        (((model.interpretation.TypeMeaningFamily formed).transport
          actualReturn).forward canonicalCore) :=
    (model.interpretation.TypeMeaningFamily formed).transportTrans
      reverseForwardEnvironmentExact returnedExact canonicalCore
  have comparePaths :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          actualReturn).forward canonicalCore)
        (((model.interpretation.TypeMeaningFamily formed).transport
          canonicalReturn).forward canonicalCore) :=
    (model.interpretation.TypeMeaningFamily formed).transportParallel
      actualReturn canonicalReturn canonicalCore
  have inverse :
      (model.interpretation.TypeMeaning formed environment).Agreement
        (((model.interpretation.TypeMeaningFamily formed).transport
          canonicalReturn).forward canonicalCore)
        value :=
    model.interpretation.typeCoherenceInverse formed remapped reverseRound
      environment value
  exact
    (model.interpretation.TypeMeaning formed environment).transitive
      returnedAdjustment
      ((model.interpretation.TypeMeaning formed environment).transitive
        mappedNatural
        ((model.interpretation.TypeMeaning formed environment).transitive
          collapseActual
          ((model.interpretation.TypeMeaning formed environment).transitive
            comparePaths inverse)))

def targetRenameNaturality
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation) :
    ExactRenameNaturality
      (extendModel theory (reductModel theory model)).interpretation
      model.interpretation
      (targetEnvironmentTransport theory model)
      (targetTypeMeaningTransport theory model)
      (targetTermRealizationForward theory model)
      (targetSubstitutionRealizationForward theory model)
      (targetContextCoherenceNatural theory model) where
  typeNatural := by
    intro typedRename data sourceEnvironment targetEnvironment
      realizesSubstitution value
    rcases realizesSubstitution with
      ⟨middleTarget, innerRealizes, outerExact⟩
    rcases innerRealizes with ⟨rawTarget, rawRealizes, innerExact⟩
    let encode := constitutiveDecodeContextualMorphism theory
    let decode := constitutiveContextualMorphism theory
    let innerModel := reductModel theory model
    let inner := innerModel.interpretation
    let encodedRename := encode.mapTypedRenamingData typedRename
    let remappedRename := decode.mapTypedRenamingData encodedRename
    let encodedData := encode.mapRenamedFormedTypeData data
    let remappedData := decode.mapRenamedFormedTypeData encodedData
    let outerTargetSame := encode.mapRenamedFormedTypeTargetSame data
    let innerTargetSame := decode.mapRenamedFormedTypeTargetSame encodedData
    let outerResultSame := encode.mapRenamedFormedTypeResultSame data
    let innerResultSame := decode.mapRenamedFormedTypeResultSame encodedData
    let sameRename := targetTypedRenamingRoundTripSame theory typedRename
    let sameData := targetRenamedFormedTypeDataRoundTripSame theory data
    let sourceTargetEnvironment :=
      ((extendModel theory (reductModel theory model)).interpretation
        |>.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward targetEnvironment
    let outerTargetActionEnvironment :=
      (inner.contextCoherence encodedRename.substitution.targetContext
        encodedData.target.context encodedData.targetContextExact).forward
        middleTarget
    let outerTargetEnvironmentExact :=
      contextPathToReceivedEnvironmentAgreement inner
        (encode.mapTypedSubstitutionTargetContextExact
          typedRename.substitution)
        (encode.mapSameFormedContext data.targetContextExact)
        encodedData.targetContextExact outerTargetSame.contextExact
        middleTarget targetEnvironment outerExact
    let outerReverseTargetEnvironmentExact :=
      contextCoherenceReverseReceivedAgreement inner
        outerTargetSame.contextExact outerTargetActionEnvironment
        sourceTargetEnvironment outerTargetEnvironmentExact
    let outerPreTransport :=
      inner.typeCoherenceAtEnvironment
        (sameFormedTypeSymmetric outerTargetSame)
        sourceTargetEnvironment outerTargetActionEnvironment
        outerReverseTargetEnvironmentExact
    let innerTargetActionEnvironment :=
      (model.interpretation.contextCoherence
        remappedRename.substitution.targetContext
        remappedData.target.context remappedData.targetContextExact).forward
        rawTarget
    let innerTargetEnvironmentExact :=
      contextPathToReceivedEnvironmentAgreement model.interpretation
        (decode.mapTypedSubstitutionTargetContextExact
          encodedRename.substitution)
        (decode.mapSameFormedContext encodedData.targetContextExact)
        remappedData.targetContextExact innerTargetSame.contextExact
        rawTarget middleTarget innerExact
    let innerReverseTargetEnvironmentExact :=
      contextCoherenceReverseReceivedAgreement model.interpretation
        innerTargetSame.contextExact innerTargetActionEnvironment
        outerTargetActionEnvironment innerTargetEnvironmentExact
    let innerPreTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        (sameFormedTypeSymmetric innerTargetSame)
        outerTargetActionEnvironment innerTargetActionEnvironment
        innerReverseTargetEnvironmentExact
    let leftValue :=
      innerPreTransport.forward (outerPreTransport.forward value)
    let rightSourceEnvironment :=
      (targetEnvironmentTransport theory model
        typedRename.substitution.sourceContext).forward sourceEnvironment
    let rightTargetEnvironment :=
      (targetEnvironmentTransport theory model
        typedRename.substitution.targetContext).forward targetEnvironment
    let rightTargetAtData :=
      (model.interpretation.contextCoherence
        typedRename.substitution.targetContext data.target.context
        data.targetContextExact).forward rightTargetEnvironment
    let targetEnvironmentAgreement :=
      targetContextCoherenceNatural theory model
        typedRename.substitution.targetContext data.target.context
        data.targetContextExact targetEnvironment
    let firstMiddle :=
      decode.mapTypedSubstitutionTargetContextExact encodedRename.substitution
    let middleFinal :=
      decode.mapSameFormedContext
        (encode.mapTypedSubstitutionTargetContextExact
          typedRename.substitution)
    let rawToReceived :=
      composeContextAgreement model.interpretation firstMiddle middleFinal
        rawTarget middleTarget targetEnvironment innerExact outerExact
    let finalToTarget :
        SameFormedContext
          (decode.mapFormedContext
            (encode.mapFormedContext
              typedRename.substitution.targetContext))
          typedRename.substitution.targetContext := ⟨rfl⟩
    let rawToExposed :=
      composeContextAgreement model.interpretation
        ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩
        finalToTarget rawTarget targetEnvironment rightTargetEnvironment
        rawToReceived
        ((model.interpretation.ContextEnvironment
          typedRename.substitution.targetContext).reflexive _)
    let sourceEnvironmentExact :=
      model.interpretation.contextCoherenceParallel
        sameData.resultExact.contextExact
        (targetFormedTypeRoundTripSame theory data.result).contextExact
        sourceEnvironment
    let targetDataEnvironmentExact :=
      model.interpretation.contextCoherencePathAgreement
        sameRename.substitutionExact.targetExact
        data.targetContextExact remappedData.targetContextExact
        sameData.targetExact.contextExact rawTarget rightTargetEnvironment
        rawToExposed
    let targetTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        sameData.targetExact innerTargetActionEnvironment rightTargetAtData
        targetDataEnvironmentExact
    let resultTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        sameData.resultExact sourceEnvironment rightSourceEnvironment
        sourceEnvironmentExact
    let inputPath :=
      model.interpretation.typeCoherenceAtEnvironmentThree
        (decode.mapSameFormedType
          (sameFormedTypeSymmetric outerTargetSame))
        (sameFormedTypeSymmetric innerTargetSame) sameData.targetExact
        (targetFormedTypeRoundTripSame theory data.target)
        sourceTargetEnvironment outerTargetActionEnvironment
        innerTargetActionEnvironment rightTargetAtData
        outerReverseTargetEnvironmentExact innerReverseTargetEnvironmentExact
        targetDataEnvironmentExact targetEnvironmentAgreement value
    let directCore :=
      (model.interpretation.typeCoherence
        (decode.mapFormedType (encode.mapFormedType data.target)) data.target
        (targetFormedTypeRoundTripSame theory data.target)
        sourceTargetEnvironment).forward value
    let directReflexive :=
      (model.interpretation.TypeMeaningFamily data.target)
        |>.forwardAtReflexiveProof
          ((targetEnvironmentTransport theory model
            data.target.context).forward sourceTargetEnvironment)
          ((model.interpretation.ContextEnvironment data.target.context)
            |>.reflexive _)
          directCore
    let inputAdjustment :=
      ((model.interpretation.TypeMeaningFamily data.target).transport
        targetEnvironmentAgreement).forwardRespects directReflexive
    let inputNormalization :=
      (model.interpretation.TypeMeaning data.target rightTargetAtData).transitive
        inputPath
        ((model.interpretation.TypeMeaning data.target
          rightTargetAtData).symmetric inputAdjustment)
    let innerAction :=
      model.interpretation.structuralLaws.renameTypeExact
        remappedRename remappedData sourceEnvironment rawTarget rawRealizes
    let rightRealizes :=
      targetSubstitutionRealizationForward theory model
        typedRename.substitution sourceEnvironment
        ⟨middleTarget, ⟨rawTarget, rawRealizes, innerExact⟩, outerExact⟩
    let rightAction :=
      model.interpretation.structuralLaws.renameTypeExact
        typedRename data rightSourceEnvironment rightTargetEnvironment
        rightRealizes
    let actionAgreement :=
      model.interpretation.structuralLaws.renameTypeRespectsSameData
        remappedRename typedRename sameRename remappedData data sameData
        sourceEnvironment rightSourceEnvironment sourceEnvironmentExact
        rawTarget rightTargetEnvironment rawToExposed rawRealizes
        rightRealizes leftValue
    let innerResultEnvironmentExact :=
      (model.interpretation.ContextEnvironment
        (decode.mapFormedType encodedData.result).context).transitive
        (model.interpretation.contextCoherenceParallel
          innerResultSame.contextExact ⟨rfl⟩ sourceEnvironment)
        (model.interpretation.contextCoherenceRefl
          (decode.mapFormedType encodedData.result).context sourceEnvironment)
    let outerResultEnvironmentExact :=
      (inner.ContextEnvironment
        (encode.mapFormedType data.result).context).transitive
        (inner.contextCoherenceParallel outerResultSame.contextExact ⟨rfl⟩
          sourceEnvironment)
        (inner.contextCoherenceRefl
          (encode.mapFormedType data.result).context sourceEnvironment)
    let finalResultEnvironmentExact :=
      (model.interpretation.ContextEnvironment data.result.context).reflexive
        rightSourceEnvironment
    let outputNormalization :=
      model.interpretation.typeCoherenceAtEnvironmentThree
        innerResultSame (decode.mapSameFormedType outerResultSame)
        (targetFormedTypeRoundTripSame theory data.result)
        sameData.resultExact sourceEnvironment sourceEnvironment
        sourceEnvironment rightSourceEnvironment innerResultEnvironmentExact
        outerResultEnvironmentExact finalResultEnvironmentExact
        sourceEnvironmentExact (innerAction.forward leftValue)
    exact
      (model.interpretation.TypeMeaning data.result
        rightSourceEnvironment).transitive outputNormalization
        ((model.interpretation.TypeMeaning data.result
          rightSourceEnvironment).transitive actionAgreement
          (rightAction.forwardRespects inputNormalization))
  termNatural := by
    intro typedRename data sourceEnvironment targetEnvironment
      realizesSubstitution targetValue realizesTarget
    let sourceTargetEnvironment :=
      ((extendModel theory (reductModel theory model)).interpretation
        |>.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
    let sourceExact :=
      (extendModel theory (reductModel theory model)).interpretation
        |>.structuralLaws.renameTermExact typedRename data sourceEnvironment
          targetEnvironment realizesSubstitution realizesTarget
    let targetSourceEnvironment :=
      (targetEnvironmentTransport theory model
        typedRename.substitution.sourceContext).forward sourceEnvironment
    let targetTargetEnvironment :=
      (targetEnvironmentTransport theory model
        typedRename.substitution.targetContext).forward targetEnvironment
    let targetEnvironmentAgreement :=
      targetContextCoherenceNatural theory model
        typedRename.substitution.targetContext data.target.context
        data.targetContextExact targetEnvironment
    let mappedTarget :=
      targetTermRealizationForward theory model data.target
        sourceTargetEnvironment realizesTarget
    let adjustedTarget :=
      model.interpretation.termRealizationRespectsEnvironment data.target
        targetEnvironmentAgreement mappedTarget
    let targetExact :=
      model.interpretation.structuralLaws.renameTermExact typedRename data
        targetSourceEnvironment targetTargetEnvironment
        (targetSubstitutionRealizationForward theory model
          typedRename.substitution sourceEnvironment realizesSubstitution)
        adjustedTarget.2.1
    exact
      model.interpretation.termRealizationFunctional data.result
        targetSourceEnvironment
        (targetTermRealizationForward theory model data.result
          sourceEnvironment sourceExact.2.2.1)
        targetExact.2.2.1

def targetSubstituteNaturality
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation) :
    ExactSubstituteNaturality
      (extendModel theory (reductModel theory model)).interpretation
      model.interpretation
      (targetEnvironmentTransport theory model)
      (targetTypeMeaningTransport theory model)
      (targetTermRealizationForward theory model)
      (targetSubstitutionRealizationForward theory model)
      (targetContextCoherenceNatural theory model) where
  typeNatural := by
    intro substitution data sourceEnvironment targetEnvironment
      realizesSubstitution value
    rcases realizesSubstitution with
      ⟨middleTarget, innerRealizes, outerExact⟩
    rcases innerRealizes with ⟨rawTarget, rawRealizes, innerExact⟩
    let encode := constitutiveDecodeContextualMorphism theory
    let decode := constitutiveContextualMorphism theory
    let innerModel := reductModel theory model
    let inner := innerModel.interpretation
    let encodedSubstitution := encode.mapTypedSubstitution substitution
    let remappedSubstitution := decode.mapTypedSubstitution encodedSubstitution
    let encodedData := encode.mapSubstitutedFormedTypeData data
    let remappedData := decode.mapSubstitutedFormedTypeData encodedData
    let outerTargetSame := encode.mapSubstitutedFormedTypeTargetSame data
    let innerTargetSame := decode.mapSubstitutedFormedTypeTargetSame encodedData
    let outerResultSame := encode.mapSubstitutedFormedTypeResultSame data
    let innerResultSame := decode.mapSubstitutedFormedTypeResultSame encodedData
    let sameSubstitution := targetTypedSubstitutionRoundTripSame theory substitution
    let sameData := targetSubstitutedFormedTypeDataRoundTripSame theory data
    let sourceTargetEnvironment :=
      ((extendModel theory (reductModel theory model)).interpretation
        |>.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward targetEnvironment
    let outerTargetActionEnvironment :=
      (inner.contextCoherence encodedSubstitution.targetContext
        encodedData.target.context encodedData.targetContextExact).forward
        middleTarget
    let outerTargetEnvironmentExact :=
      contextPathToReceivedEnvironmentAgreement inner
        (encode.mapTypedSubstitutionTargetContextExact
          substitution)
        (encode.mapSameFormedContext data.targetContextExact)
        encodedData.targetContextExact outerTargetSame.contextExact
        middleTarget targetEnvironment outerExact
    let outerReverseTargetEnvironmentExact :=
      contextCoherenceReverseReceivedAgreement inner
        outerTargetSame.contextExact outerTargetActionEnvironment
        sourceTargetEnvironment outerTargetEnvironmentExact
    let outerPreTransport :=
      inner.typeCoherenceAtEnvironment
        (sameFormedTypeSymmetric outerTargetSame)
        sourceTargetEnvironment outerTargetActionEnvironment
        outerReverseTargetEnvironmentExact
    let innerTargetActionEnvironment :=
      (model.interpretation.contextCoherence
        remappedSubstitution.targetContext
        remappedData.target.context remappedData.targetContextExact).forward
        rawTarget
    let innerTargetEnvironmentExact :=
      contextPathToReceivedEnvironmentAgreement model.interpretation
        (decode.mapTypedSubstitutionTargetContextExact
          encodedSubstitution)
        (decode.mapSameFormedContext encodedData.targetContextExact)
        remappedData.targetContextExact innerTargetSame.contextExact
        rawTarget middleTarget innerExact
    let innerReverseTargetEnvironmentExact :=
      contextCoherenceReverseReceivedAgreement model.interpretation
        innerTargetSame.contextExact innerTargetActionEnvironment
        outerTargetActionEnvironment innerTargetEnvironmentExact
    let innerPreTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        (sameFormedTypeSymmetric innerTargetSame)
        outerTargetActionEnvironment innerTargetActionEnvironment
        innerReverseTargetEnvironmentExact
    let leftValue :=
      innerPreTransport.forward (outerPreTransport.forward value)
    let rightSourceEnvironment :=
      (targetEnvironmentTransport theory model
        substitution.sourceContext).forward sourceEnvironment
    let rightTargetEnvironment :=
      (targetEnvironmentTransport theory model
        substitution.targetContext).forward targetEnvironment
    let rightTargetAtData :=
      (model.interpretation.contextCoherence
        substitution.targetContext data.target.context
        data.targetContextExact).forward rightTargetEnvironment
    let targetEnvironmentAgreement :=
      targetContextCoherenceNatural theory model
        substitution.targetContext data.target.context
        data.targetContextExact targetEnvironment
    let firstMiddle :=
      decode.mapTypedSubstitutionTargetContextExact encodedSubstitution
    let middleFinal :=
      decode.mapSameFormedContext
        (encode.mapTypedSubstitutionTargetContextExact
          substitution)
    let rawToReceived :=
      composeContextAgreement model.interpretation firstMiddle middleFinal
        rawTarget middleTarget targetEnvironment innerExact outerExact
    let finalToTarget :
        SameFormedContext
          (decode.mapFormedContext
            (encode.mapFormedContext
              substitution.targetContext))
          substitution.targetContext := ⟨rfl⟩
    let rawToExposed :=
      composeContextAgreement model.interpretation
        ⟨firstMiddle.contextCodeExact.trans middleFinal.contextCodeExact⟩
        finalToTarget rawTarget targetEnvironment rightTargetEnvironment
        rawToReceived
        ((model.interpretation.ContextEnvironment
          substitution.targetContext).reflexive _)
    let sourceEnvironmentExact :=
      model.interpretation.contextCoherenceParallel
        sameData.resultExact.contextExact
        (targetFormedTypeRoundTripSame theory data.result).contextExact
        sourceEnvironment
    let targetDataEnvironmentExact :=
      model.interpretation.contextCoherencePathAgreement
        sameSubstitution.targetExact
        data.targetContextExact remappedData.targetContextExact
        sameData.targetExact.contextExact rawTarget rightTargetEnvironment
        rawToExposed
    let targetTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        sameData.targetExact innerTargetActionEnvironment rightTargetAtData
        targetDataEnvironmentExact
    let resultTransport :=
      model.interpretation.typeCoherenceAtEnvironment
        sameData.resultExact sourceEnvironment rightSourceEnvironment
        sourceEnvironmentExact
    let inputPath :=
      model.interpretation.typeCoherenceAtEnvironmentThree
        (decode.mapSameFormedType
          (sameFormedTypeSymmetric outerTargetSame))
        (sameFormedTypeSymmetric innerTargetSame) sameData.targetExact
        (targetFormedTypeRoundTripSame theory data.target)
        sourceTargetEnvironment outerTargetActionEnvironment
        innerTargetActionEnvironment rightTargetAtData
        outerReverseTargetEnvironmentExact innerReverseTargetEnvironmentExact
        targetDataEnvironmentExact targetEnvironmentAgreement value
    let directCore :=
      (model.interpretation.typeCoherence
        (decode.mapFormedType (encode.mapFormedType data.target)) data.target
        (targetFormedTypeRoundTripSame theory data.target)
        sourceTargetEnvironment).forward value
    let directReflexive :=
      (model.interpretation.TypeMeaningFamily data.target)
        |>.forwardAtReflexiveProof
          ((targetEnvironmentTransport theory model
            data.target.context).forward sourceTargetEnvironment)
          ((model.interpretation.ContextEnvironment data.target.context)
            |>.reflexive _)
          directCore
    let inputAdjustment :=
      ((model.interpretation.TypeMeaningFamily data.target).transport
        targetEnvironmentAgreement).forwardRespects directReflexive
    let inputNormalization :=
      (model.interpretation.TypeMeaning data.target rightTargetAtData).transitive
        inputPath
        ((model.interpretation.TypeMeaning data.target
          rightTargetAtData).symmetric inputAdjustment)
    let innerAction :=
      model.interpretation.structuralLaws.substituteTypeExact
        remappedSubstitution remappedData sourceEnvironment rawTarget rawRealizes
    let rightRealizes :=
      targetSubstitutionRealizationForward theory model
        substitution sourceEnvironment
        ⟨middleTarget, ⟨rawTarget, rawRealizes, innerExact⟩, outerExact⟩
    let rightAction :=
      model.interpretation.structuralLaws.substituteTypeExact
        substitution data rightSourceEnvironment rightTargetEnvironment
        rightRealizes
    let actionAgreement :=
      model.interpretation.structuralLaws.substituteTypeRespectsSameData
        remappedSubstitution substitution sameSubstitution remappedData data sameData
        sourceEnvironment rightSourceEnvironment sourceEnvironmentExact
        rawTarget rightTargetEnvironment rawToExposed rawRealizes
        rightRealizes leftValue
    let innerResultEnvironmentExact :=
      (model.interpretation.ContextEnvironment
        (decode.mapFormedType encodedData.result).context).transitive
        (model.interpretation.contextCoherenceParallel
          innerResultSame.contextExact ⟨rfl⟩ sourceEnvironment)
        (model.interpretation.contextCoherenceRefl
          (decode.mapFormedType encodedData.result).context sourceEnvironment)
    let outerResultEnvironmentExact :=
      (inner.ContextEnvironment
        (encode.mapFormedType data.result).context).transitive
        (inner.contextCoherenceParallel outerResultSame.contextExact ⟨rfl⟩
          sourceEnvironment)
        (inner.contextCoherenceRefl
          (encode.mapFormedType data.result).context sourceEnvironment)
    let finalResultEnvironmentExact :=
      (model.interpretation.ContextEnvironment data.result.context).reflexive
        rightSourceEnvironment
    let outputNormalization :=
      model.interpretation.typeCoherenceAtEnvironmentThree
        innerResultSame (decode.mapSameFormedType outerResultSame)
        (targetFormedTypeRoundTripSame theory data.result)
        sameData.resultExact sourceEnvironment sourceEnvironment
        sourceEnvironment rightSourceEnvironment innerResultEnvironmentExact
        outerResultEnvironmentExact finalResultEnvironmentExact
        sourceEnvironmentExact (innerAction.forward leftValue)
    exact
      (model.interpretation.TypeMeaning data.result
        rightSourceEnvironment).transitive outputNormalization
        ((model.interpretation.TypeMeaning data.result
          rightSourceEnvironment).transitive actionAgreement
          (rightAction.forwardRespects inputNormalization))
  termNatural := by
    intro substitution data sourceEnvironment targetEnvironment
      realizesSubstitution targetValue realizesTarget
    let sourceTargetEnvironment :=
      ((extendModel theory (reductModel theory model)).interpretation
        |>.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
    let sourceExact :=
      (extendModel theory (reductModel theory model)).interpretation
        |>.structuralLaws.substituteTermExact substitution data sourceEnvironment
          targetEnvironment realizesSubstitution realizesTarget
    let targetSourceEnvironment :=
      (targetEnvironmentTransport theory model
        substitution.sourceContext).forward sourceEnvironment
    let targetTargetEnvironment :=
      (targetEnvironmentTransport theory model
        substitution.targetContext).forward targetEnvironment
    let targetEnvironmentAgreement :=
      targetContextCoherenceNatural theory model
        substitution.targetContext data.target.context
        data.targetContextExact targetEnvironment
    let mappedTarget :=
      targetTermRealizationForward theory model data.target
        sourceTargetEnvironment realizesTarget
    let adjustedTarget :=
      model.interpretation.termRealizationRespectsEnvironment data.target
        targetEnvironmentAgreement mappedTarget
    let targetExact :=
      model.interpretation.structuralLaws.substituteTermExact substitution data
        targetSourceEnvironment targetTargetEnvironment
        (targetSubstitutionRealizationForward theory model
          substitution sourceEnvironment realizesSubstitution)
        adjustedTarget.2.1
    exact
      model.interpretation.termRealizationFunctional data.result
        targetSourceEnvironment
        (targetTermRealizationForward theory model data.result
          sourceEnvironment sourceExact.2.2.1)
        targetExact.2.2.1



def targetInterpretationRoundTrip
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation) :
    ExactInterpretationTransport
      (extendModel theory (reductModel theory model)).interpretation
      model.interpretation where
  environmentTransport := targetEnvironmentTransport theory model
  contextFormationTransport := targetContextFormationTransport theory model
  typeFormationTransport := targetTypeFormationTransport theory model
  typeMeaningTransport := targetTypeMeaningTransport theory model
  typeMeaningTransportBackward :=
    targetTypeMeaningTransportBackward theory model
  termRealizationForward := targetTermRealizationForward theory model
  termRealizationBackward := targetTermRealizationBackward theory model
  substitutionRealizationForward :=
    targetSubstitutionRealizationForward theory model
  substitutionRealizationBackward :=
    targetSubstitutionRealizationBackward theory model
  naturality := {
    contextCoherenceNatural := targetContextCoherenceNatural theory model
    typeCoherenceNatural := targetTypeCoherenceNatural theory model
    termRealizationReindexNatural :=
      targetTermRealizationReindexNatural theory model
    substitutionCoherenceNatural :=
      targetSubstitutionCoherenceNatural theory model
    typeMeaningEnvironmentForwardNatural :=
      targetTypeMeaningEnvironmentForwardNatural theory model
    typeMeaningEnvironmentBackwardNatural :=
      targetTypeMeaningEnvironmentBackwardNatural theory model
    typeMeaningForwardBackwardExact :=
      targetTypeMeaningForwardBackwardExact theory model
    typeMeaningBackwardForwardExact :=
      targetTypeMeaningBackwardForwardExact theory model
    renameNatural := targetRenameNaturality theory model
    substituteNatural := targetSubstituteNaturality theory model }

def sourceCanonicalRuleAgreement
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    {judgment : theory.toPresentation.Judgment}
    (derivation : theory.toPresentation.Derivation judgment) :
    DerivationSatisfactionRuleAgreement
      (reductModel theory (extendModel theory model)).interpretation derivation
      (reductDerivationSatisfactionOfMapped
        (constitutiveContextualMorphism theory) (extendModel theory model)
        derivation
        (reductDerivationSatisfaction
          (constitutiveDecodeContextualMorphism theory) model
          ((constitutiveContextualMorphism theory).toTheoryMorphism
            |>.mapDerivation derivation)))
      (derivationSatisfaction
        (reductModel theory (extendModel theory model)) derivation) := by
  let encode := constitutiveContextualMorphism theory
  let decode := constitutiveDecodeContextualMorphism theory
  let extended := extendModel theory model
  let innerAgreement :=
    modelReductCanonicalRuleAgreement decode model
      (encode.toTheoryMorphism.mapDerivation derivation)
  let reducedInnerAgreement :=
    reductDerivationSatisfactionRuleAgreementOfMapped encode extended derivation
      (reductDerivationSatisfaction decode model
        (encode.toTheoryMorphism.mapDerivation derivation))
      (derivationSatisfaction extended
        (encode.toTheoryMorphism.mapDerivation derivation))
      innerAgreement
  let outerAgreement :=
    modelReductCanonicalRuleAgreement encode extended derivation
  exact
    derivationSatisfactionRuleAgreementTransitive
      (reductModel theory extended).interpretation derivation _ _ _
      reducedInnerAgreement outerAgreement

def targetCanonicalRuleAgreement
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    {judgment : (constitute theory).presentation.Judgment}
    (derivation : (constitute theory).presentation.Derivation judgment) :
    DerivationSatisfactionRuleAgreement
      (extendModel theory (reductModel theory model)).interpretation derivation
      (reductDerivationSatisfactionOfMapped
        (constitutiveDecodeContextualMorphism theory) (reductModel theory model)
        derivation
        (reductDerivationSatisfaction
          (constitutiveContextualMorphism theory) model
          ((constitutiveDecodeContextualMorphism theory).toTheoryMorphism
            |>.mapDerivation derivation)))
      (derivationSatisfaction
        (extendModel theory (reductModel theory model)) derivation) := by
  let decode := constitutiveDecodeContextualMorphism theory
  let encode := constitutiveContextualMorphism theory
  let reduced := reductModel theory model
  let innerAgreement :=
    modelReductCanonicalRuleAgreement encode model
      (decode.toTheoryMorphism.mapDerivation derivation)
  let reducedInnerAgreement :=
    reductDerivationSatisfactionRuleAgreementOfMapped decode reduced derivation
      (reductDerivationSatisfaction encode model
        (decode.toTheoryMorphism.mapDerivation derivation))
      (derivationSatisfaction reduced
        (decode.toTheoryMorphism.mapDerivation derivation))
      innerAgreement
  let outerAgreement :=
    modelReductCanonicalRuleAgreement decode reduced derivation
  exact
    derivationSatisfactionRuleAgreementTransitive
      (extendModel theory reduced).interpretation derivation _ _ _
      reducedInnerAgreement outerAgreement

def sourceBackwardNestedSelfAgreementAtView
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    {judgment : theory.toPresentation.Judgment}
    (view : ContextualJudgmentView theory.toPresentation.judgments judgment)
    (derivation : theory.toPresentation.Derivation judgment)
    (targetSatisfaction :
      DerivationSatisfactionAtView model.interpretation view derivation) :
    DerivationSatisfactionSelfAgreementAtView
      (reductModel theory (extendModel theory model)).interpretation view
      derivation
      (transportDerivationSatisfactionBackwardAtView
        (sourceInterpretationRoundTrip theory model) view derivation
        targetSatisfaction)
      (reductDerivationSatisfactionOfMappedAtView
        (constitutiveContextualMorphism theory) (extendModel theory model)
        derivation view
        (reductDerivationSatisfaction
          (constitutiveDecodeContextualMorphism theory) model
          ((constitutiveContextualMorphism theory).toTheoryMorphism
            |>.mapDerivation derivation))) := by
  cases view with
  | wellFormedContext _ => exact ULift.up ()
  | wellFormedType _ _ => exact ULift.up ()
  | hasType _ _ _ =>
      intro environment
      exact
        (reductModel theory (extendModel theory model)).interpretation
          |>.termRealizationFunctional (typedTerm derivation) environment
            ((transportDerivationSatisfactionBackwardAtView
              (sourceInterpretationRoundTrip theory model)
              (.hasType _ _ _) derivation targetSatisfaction) environment).2
            ((reductDerivationSatisfactionOfMappedAtView
              (constitutiveContextualMorphism theory) (extendModel theory model)
              derivation (.hasType _ _ _)
              (reductDerivationSatisfaction
                (constitutiveDecodeContextualMorphism theory) model
                ((constitutiveContextualMorphism theory).toTheoryMorphism
                  |>.mapDerivation derivation))) environment).2
  | equalType _ _ _ => exact ULift.up ()
  | equalTerm _ _ _ _ =>
      intro environment
      let backward :=
        transportDerivationSatisfactionBackwardAtView
          (sourceInterpretationRoundTrip theory model)
          (.equalTerm _ _ _ _) derivation targetSatisfaction
      let nested :=
        reductDerivationSatisfactionOfMappedAtView
          (constitutiveContextualMorphism theory) (extendModel theory model)
          derivation (.equalTerm _ _ _ _)
          (reductDerivationSatisfaction
            (constitutiveDecodeContextualMorphism theory) model
            ((constitutiveContextualMorphism theory).toTheoryMorphism
              |>.mapDerivation derivation))
      exact
        ((reductModel theory (extendModel theory model)).interpretation
            |>.termRealizationFunctional (equalTerms derivation).left
              environment (backward environment).2.2.1
              (nested environment).2.2.1,
          (reductModel theory (extendModel theory model)).interpretation
            |>.termRealizationFunctional (equalTerms derivation).right
              environment (backward environment).2.2.2.1
              (nested environment).2.2.2.1)

def targetBackwardNestedSelfAgreementAtView
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    {judgment : (constitute theory).presentation.Judgment}
    (view : ContextualJudgmentView
      (constitute theory).presentation.judgments judgment)
    (derivation : (constitute theory).presentation.Derivation judgment)
    (targetSatisfaction :
      DerivationSatisfactionAtView model.interpretation view derivation) :
    DerivationSatisfactionSelfAgreementAtView
      (extendModel theory (reductModel theory model)).interpretation view
      derivation
      (transportDerivationSatisfactionBackwardAtView
        (targetInterpretationRoundTrip theory model) view derivation
        targetSatisfaction)
      (reductDerivationSatisfactionOfMappedAtView
        (constitutiveDecodeContextualMorphism theory) (reductModel theory model)
        derivation view
        (reductDerivationSatisfaction
          (constitutiveContextualMorphism theory) model
          ((constitutiveDecodeContextualMorphism theory).toTheoryMorphism
            |>.mapDerivation derivation))) := by
  cases view with
  | wellFormedContext _ => exact ULift.up ()
  | wellFormedType _ _ => exact ULift.up ()
  | hasType _ _ _ =>
      intro environment
      exact
        (extendModel theory (reductModel theory model)).interpretation
          |>.termRealizationFunctional (typedTerm derivation) environment
            ((transportDerivationSatisfactionBackwardAtView
              (targetInterpretationRoundTrip theory model)
              (.hasType _ _ _) derivation targetSatisfaction) environment).2
            ((reductDerivationSatisfactionOfMappedAtView
              (constitutiveDecodeContextualMorphism theory)
              (reductModel theory model) derivation (.hasType _ _ _)
              (reductDerivationSatisfaction
                (constitutiveContextualMorphism theory) model
                ((constitutiveDecodeContextualMorphism theory).toTheoryMorphism
                  |>.mapDerivation derivation))) environment).2
  | equalType _ _ _ => exact ULift.up ()
  | equalTerm _ _ _ _ =>
      intro environment
      let backward :=
        transportDerivationSatisfactionBackwardAtView
          (targetInterpretationRoundTrip theory model)
          (.equalTerm _ _ _ _) derivation targetSatisfaction
      let nested :=
        reductDerivationSatisfactionOfMappedAtView
          (constitutiveDecodeContextualMorphism theory)
          (reductModel theory model) derivation (.equalTerm _ _ _ _)
          (reductDerivationSatisfaction
            (constitutiveContextualMorphism theory) model
            ((constitutiveDecodeContextualMorphism theory).toTheoryMorphism
              |>.mapDerivation derivation))
      exact
        ((extendModel theory (reductModel theory model)).interpretation
            |>.termRealizationFunctional (equalTerms derivation).left
              environment (backward environment).2.2.1
              (nested environment).2.2.1,
          (extendModel theory (reductModel theory model)).interpretation
            |>.termRealizationFunctional (equalTerms derivation).right
              environment (backward environment).2.2.2.1
              (nested environment).2.2.2.1)

def sourceRoundTripBackwardSelfAgreement
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    {judgment : theory.toPresentation.Judgment}
    (derivation : theory.toPresentation.Derivation judgment) :
    DerivationSatisfactionSelfAgreement
      (reductModel theory (extendModel theory model)).interpretation derivation
      (transportDerivationSatisfactionBackward
        (sourceInterpretationRoundTrip theory model) derivation
        (derivationSatisfaction model derivation))
      (derivationSatisfaction
        (reductModel theory (extendModel theory model)) derivation) := by
  let roundTrip := reductModel theory (extendModel theory model)
  let backward :=
    transportDerivationSatisfactionBackward
      (sourceInterpretationRoundTrip theory model) derivation
      (derivationSatisfaction model derivation)
  let nested :=
    reductDerivationSatisfactionOfMapped
      (constitutiveContextualMorphism theory) (extendModel theory model)
      derivation
      (reductDerivationSatisfaction
        (constitutiveDecodeContextualMorphism theory) model
        ((constitutiveContextualMorphism theory).toTheoryMorphism
          |>.mapDerivation derivation))
  have bridge :
      DerivationSatisfactionSelfAgreement roundTrip.interpretation derivation
        backward nested := by
    exact
      sourceBackwardNestedSelfAgreementAtView theory model
        (theory.toPresentation.judgmentClassification.classifyJudgment judgment)
        derivation (derivationSatisfaction model derivation)
  have canonical :
      DerivationSatisfactionSelfAgreement roundTrip.interpretation derivation
        nested (derivationSatisfaction roundTrip derivation) :=
    derivationSatisfactionRuleAgreementToSelfAgreement
      roundTrip.interpretation derivation nested
      (derivationSatisfaction roundTrip derivation) (by
        simpa [roundTrip] using
          sourceCanonicalRuleAgreement theory model derivation)
  exact
    derivationSatisfactionSelfAgreementTransitive roundTrip.interpretation
      derivation backward nested
      (derivationSatisfaction roundTrip derivation) bridge canonical

def targetRoundTripBackwardSelfAgreement
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation)
    {judgment : (constitute theory).presentation.Judgment}
    (derivation : (constitute theory).presentation.Derivation judgment) :
    DerivationSatisfactionSelfAgreement
      (extendModel theory (reductModel theory model)).interpretation derivation
      (transportDerivationSatisfactionBackward
        (targetInterpretationRoundTrip theory model) derivation
        (derivationSatisfaction model derivation))
      (derivationSatisfaction
        (extendModel theory (reductModel theory model)) derivation) := by
  let roundTrip := extendModel theory (reductModel theory model)
  let backward :=
    transportDerivationSatisfactionBackward
      (targetInterpretationRoundTrip theory model) derivation
      (derivationSatisfaction model derivation)
  let nested :=
    reductDerivationSatisfactionOfMapped
      (constitutiveDecodeContextualMorphism theory) (reductModel theory model)
      derivation
      (reductDerivationSatisfaction
        (constitutiveContextualMorphism theory) model
        ((constitutiveDecodeContextualMorphism theory).toTheoryMorphism
          |>.mapDerivation derivation))
  have bridge :
      DerivationSatisfactionSelfAgreement roundTrip.interpretation derivation
        backward nested := by
    exact
      targetBackwardNestedSelfAgreementAtView theory model
        ((constitute theory).presentation.judgmentClassification
          |>.classifyJudgment judgment)
        derivation (derivationSatisfaction model derivation)
  have canonical :
      DerivationSatisfactionSelfAgreement roundTrip.interpretation derivation
        nested (derivationSatisfaction roundTrip derivation) :=
    derivationSatisfactionRuleAgreementToSelfAgreement
      roundTrip.interpretation derivation nested
      (derivationSatisfaction roundTrip derivation) (by
        simpa [roundTrip] using
          targetCanonicalRuleAgreement theory model derivation)
  exact
    derivationSatisfactionSelfAgreementTransitive roundTrip.interpretation
      derivation backward nested
      (derivationSatisfaction roundTrip derivation) bridge canonical


def sourceRoundTrip
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation) :
    ExactModelTransport
      (reductModel theory (extendModel theory model)) model where
  interpretation := sourceInterpretationRoundTrip theory model
  typeEqualityExactness :=
    TypeEqualitySatisfactionTransportExactness.ofTransport
      (sourceInterpretationRoundTrip theory model)
  soundnessForwardExact := by
    intro judgment derivation
    exact
      forwardSelfAgreementOfBackwardSelfAgreement
        (sourceInterpretationRoundTrip theory model)
        (TypeEqualitySatisfactionTransportExactness.ofTransport
          (sourceInterpretationRoundTrip theory model)) derivation
        (derivationSatisfaction
          (reductModel theory (extendModel theory model)) derivation)
        (derivationSatisfaction model derivation)
        (sourceRoundTripBackwardSelfAgreement theory model derivation)
  soundnessBackwardExact := by
    intro judgment derivation
    exact sourceRoundTripBackwardSelfAgreement theory model derivation


def targetRoundTrip
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation) :
    ExactModelTransport
      (extendModel theory (reductModel theory model)) model where
  interpretation := targetInterpretationRoundTrip theory model
  typeEqualityExactness :=
    TypeEqualitySatisfactionTransportExactness.ofTransport
      (targetInterpretationRoundTrip theory model)
  soundnessForwardExact := by
    intro judgment derivation
    exact
      forwardSelfAgreementOfBackwardSelfAgreement
        (targetInterpretationRoundTrip theory model)
        (TypeEqualitySatisfactionTransportExactness.ofTransport
          (targetInterpretationRoundTrip theory model)) derivation
        (derivationSatisfaction
          (extendModel theory (reductModel theory model)) derivation)
        (derivationSatisfaction model derivation)
        (targetRoundTripBackwardSelfAgreement theory model derivation)
  soundnessBackwardExact := by
    intro judgment derivation
    exact targetRoundTripBackwardSelfAgreement theory model derivation



/- AXIOM_AUDIT_BEGIN -/
#print axioms extendModel
#print axioms reductModel
#print axioms sourceFormedContextRoundTrip
#print axioms targetFormedContextRoundTrip
#print axioms sourceFormedTypeRoundTrip
#print axioms targetFormedTypeRoundTrip
#print axioms sourceTypedTermRoundTrip
#print axioms targetTypedTermRoundTrip
#print axioms sourceFormedTypeRoundTripSame
#print axioms targetFormedTypeRoundTripSame
#print axioms sourceTypedSubstitutionRoundTripSame
#print axioms targetTypedSubstitutionRoundTripSame
#print axioms sourceTypedRenamingRoundTripSame
#print axioms targetTypedRenamingRoundTripSame
#print axioms sourceRenamedFormedTypeDataRoundTripSame
#print axioms targetRenamedFormedTypeDataRoundTripSame
#print axioms sourceSubstitutedFormedTypeDataRoundTripSame
#print axioms targetSubstitutedFormedTypeDataRoundTripSame
#print axioms sourceEnvironmentTransport
#print axioms sourceContextFormationTransport
#print axioms sourceTypeFormationTransport
#print axioms sourceTypeMeaningTransport
#print axioms sourceTypeMeaningTransportBackward
#print axioms sourceTypedTermRoundTripSame
#print axioms sourceTermRealizationForward
#print axioms sourceTermRealizationBackward
#print axioms composeContextAgreement
#print axioms sourceSubstitutionRealizationForward
#print axioms sourceSubstitutionRealizationBackward
#print axioms sourceContextCoherenceNatural
#print axioms sourceTypeCoherenceNatural
#print axioms sourceTermRealizationReindexNatural
#print axioms sourceSubstitutionCoherenceNatural
#print axioms sourceTypeMeaningEnvironmentForwardNatural
#print axioms sourceTypeMeaningEnvironmentBackwardNatural
#print axioms sourceTypeMeaningForwardBackwardExact
#print axioms sourceTypeMeaningBackwardForwardExact
#print axioms sourceRenameNaturality
#print axioms sourceSubstituteNaturality
#print axioms sourceInterpretationRoundTrip
#print axioms targetEnvironmentTransport
#print axioms targetContextFormationTransport
#print axioms targetTypeFormationTransport
#print axioms targetTypeMeaningTransport
#print axioms targetTypeMeaningTransportBackward
#print axioms targetTypedTermRoundTripSame
#print axioms targetTermRealizationForward
#print axioms targetTermRealizationBackward
#print axioms targetSubstitutionRealizationForward
#print axioms targetSubstitutionRealizationBackward
#print axioms targetContextCoherenceNatural
#print axioms targetTypeCoherenceNatural
#print axioms targetTermRealizationReindexNatural
#print axioms targetSubstitutionCoherenceNatural
#print axioms targetTypeMeaningEnvironmentForwardNatural
#print axioms targetTypeMeaningEnvironmentBackwardNatural
#print axioms targetTypeMeaningForwardBackwardExact
#print axioms targetTypeMeaningBackwardForwardExact
#print axioms targetRenameNaturality
#print axioms targetSubstituteNaturality
#print axioms targetInterpretationRoundTrip
#print axioms sourceCanonicalRuleAgreement
#print axioms targetCanonicalRuleAgreement
#print axioms sourceBackwardNestedSelfAgreementAtView
#print axioms targetBackwardNestedSelfAgreementAtView
#print axioms sourceRoundTripBackwardSelfAgreement
#print axioms targetRoundTripBackwardSelfAgreement
#print axioms sourceRoundTrip
#print axioms targetRoundTrip
/- AXIOM_AUDIT_END -/
