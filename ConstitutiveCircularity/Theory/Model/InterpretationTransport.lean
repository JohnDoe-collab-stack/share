import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Theory.Model.Interpretation

/-!
# Morphisms and exact transports of contextual interpretations

This module constructs directed model maps first, then bidirectional exact
interpretation transports.  Every naturality law consumes the formed and typed
receipts already carried by the contextual interpretation.
-/

universe v

structure ModelMapNaturalityCore
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation)
    (environmentMap :
      (formed : FormedContext presentation) →
        SemanticMap
          (source.ContextEnvironment formed)
          (target.ContextEnvironment formed))
    (typeMeaningMap :
      (formed : FormedType presentation) →
      (environment : (source.ContextEnvironment formed.context).Carrier) →
        SemanticMap
          (source.TypeMeaning formed environment)
          (target.TypeMeaning formed
            ((environmentMap formed.context).map environment)))
    (termRealizationMap :
      (typed : TypedTerm presentation) →
      (environment : (source.ContextEnvironment typed.context).Carrier) →
      {value : (source.TypeMeaning typed.type environment).Carrier} →
      source.TermRealization typed environment value →
        target.TermRealization typed
          ((environmentMap typed.context).map environment)
          ((typeMeaningMap typed.type environment).map value))
    (substitutionRealizationMap :
      (typed : TypedSubstitution presentation) →
      (environment :
        (source.ContextEnvironment typed.sourceContext).Carrier) →
      {targetEnvironment :
        (source.ContextEnvironment typed.targetContext).Carrier} →
      source.SubstitutionRealization typed environment targetEnvironment →
        target.SubstitutionRealization typed
          ((environmentMap typed.sourceContext).map environment)
          ((environmentMap typed.targetContext).map targetEnvironment)) : Type v where
  contextCoherenceNatural :
    (left right : FormedContext presentation) →
    (same : SameFormedContext left right) →
    (environment : (source.ContextEnvironment left).Carrier) →
      (target.ContextEnvironment right).Agreement
        ((environmentMap right).map
          ((source.contextCoherence left right same).forward environment))
        ((target.contextCoherence left right same).forward
          ((environmentMap left).map environment))
  typeCoherenceNatural :
    (left right : FormedType presentation) →
    (same : SameFormedType left right) →
    (environment : (source.ContextEnvironment left.context).Carrier) →
    (value : (source.TypeMeaning left environment).Carrier) →
      (target.TypeMeaning right
        ((target.contextCoherence left.context right.context
          same.contextExact).forward
          ((environmentMap left.context).map environment))).Agreement
        (((target.TypeMeaningFamily right).transport
          (contextCoherenceNatural left.context right.context
            same.contextExact environment)).forward
          ((typeMeaningMap right
            ((source.contextCoherence left.context right.context
              same.contextExact).forward environment)).map
            ((source.typeCoherence left right same environment).forward value)))
        ((target.typeCoherence left right same
          ((environmentMap left.context).map environment)).forward
          ((typeMeaningMap left environment).map value))
  termRealizationReindexNatural :
    (left right : TypedTerm presentation) →
    (same : SameTypedTerm left right) →
    (environment : (source.ContextEnvironment left.context).Carrier) →
    {value : (source.TypeMeaning left.type environment).Carrier} →
    (realizes : source.TermRealization left environment value) →
      let sourceReindexed :=
        source.termRealizationReindex left right same environment realizes
      let sourceRightEnvironment :=
        (source.contextCoherence left.context right.context
          same.contextExact).forward environment
      let mappedSourceReindexed :=
        termRealizationMap right sourceRightEnvironment sourceReindexed.2.1
      let rightEnvironmentAgreement :=
        contextCoherenceNatural left.context right.context
          same.contextExact environment
      let adjustedSourceReindexed :=
        target.termRealizationRespectsEnvironment right
          rightEnvironmentAgreement mappedSourceReindexed
      let mappedLeft := termRealizationMap left environment realizes
      let targetReindexed :=
        target.termRealizationReindex left right same
          ((environmentMap left.context).map environment) mappedLeft
      (target.TypeMeaning right.type
        ((target.contextCoherence left.context right.context
          same.contextExact).forward
          ((environmentMap left.context).map environment))).Agreement
        adjustedSourceReindexed.1 targetReindexed.1
  substitutionCoherenceNatural :
    (left right : TypedSubstitution presentation) →
    (same : SameTypedSubstitution left right) →
    (environment :
      (source.ContextEnvironment left.sourceContext).Carrier) →
    {leftEnvironment :
      (source.ContextEnvironment left.targetContext).Carrier} →
    {rightEnvironment :
      (source.ContextEnvironment right.targetContext).Carrier} →
    (realizesLeft :
      source.SubstitutionRealization left environment leftEnvironment) →
    (realizesRight :
      source.SubstitutionRealization right
        ((source.contextCoherence left.sourceContext right.sourceContext
          same.sourceExact).forward environment)
        rightEnvironment) →
      let mappedRight :=
        substitutionRealizationMap right
          ((source.contextCoherence left.sourceContext right.sourceContext
            same.sourceExact).forward environment)
          realizesRight
      let sourceEnvironmentAgreement :=
        contextCoherenceNatural left.sourceContext right.sourceContext
          same.sourceExact environment
      let adjustedRight :=
        target.substitutionRealizationRespectsEnvironment right
          sourceEnvironmentAgreement mappedRight
      SemanticAgreementSquare
        (target.ContextEnvironment right.targetContext)
        ((environmentMap right.targetContext).map
          ((source.contextCoherence left.targetContext right.targetContext
            same.targetExact).forward leftEnvironment))
        ((environmentMap right.targetContext).map rightEnvironment)
        ((target.contextCoherence left.targetContext right.targetContext
          same.targetExact).forward
          ((environmentMap left.targetContext).map leftEnvironment))
        adjustedRight.1
  typeMeaningEnvironmentNatural :
    (formed : FormedType presentation) →
    {leftEnvironment rightEnvironment :
      (source.ContextEnvironment formed.context).Carrier} →
    (same :
      (source.ContextEnvironment formed.context).Agreement
        leftEnvironment rightEnvironment) →
    (value : (source.TypeMeaning formed leftEnvironment).Carrier) →
      (target.TypeMeaning formed
        ((environmentMap formed.context).map rightEnvironment)).Agreement
        (((target.TypeMeaningFamily formed).transport
          ((environmentMap formed.context).respects same)).forward
            ((typeMeaningMap formed leftEnvironment).map value))
        ((typeMeaningMap formed rightEnvironment).map
          (((source.TypeMeaningFamily formed).transport same).forward value))

structure ModelMapData
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation) : Type v where
  environmentMap :
    (formed : FormedContext presentation) →
      SemanticMap
        (source.ContextEnvironment formed)
        (target.ContextEnvironment formed)
  contextFormationMap :
    (formed : FormedContext presentation) →
      source.ContextFormation formed → target.ContextFormation formed
  typeMeaningMap :
    (formed : FormedType presentation) →
    (environment : (source.ContextEnvironment formed.context).Carrier) →
      SemanticMap
        (source.TypeMeaning formed environment)
        (target.TypeMeaning formed
          ((environmentMap formed.context).map environment))
  typeFormationMap :
    (formed : FormedType presentation) →
      source.TypeFormation formed → target.TypeFormation formed
  termRealizationMap :
    (typed : TypedTerm presentation) →
    (environment : (source.ContextEnvironment typed.context).Carrier) →
    {value : (source.TypeMeaning typed.type environment).Carrier} →
    source.TermRealization typed environment value →
      target.TermRealization typed
        ((environmentMap typed.context).map environment)
        ((typeMeaningMap typed.type environment).map value)
  substitutionRealizationMap :
    (typed : TypedSubstitution presentation) →
    (environment :
      (source.ContextEnvironment typed.sourceContext).Carrier) →
    {targetEnvironment :
      (source.ContextEnvironment typed.targetContext).Carrier} →
    source.SubstitutionRealization typed environment targetEnvironment →
      target.SubstitutionRealization typed
        ((environmentMap typed.sourceContext).map environment)
        ((environmentMap typed.targetContext).map targetEnvironment)

structure MapRenameNaturality
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation)
    (environmentMap :
      (formed : FormedContext presentation) →
        SemanticMap
          (source.ContextEnvironment formed)
          (target.ContextEnvironment formed))
    (typeMeaningMap :
      (formed : FormedType presentation) →
      (environment : (source.ContextEnvironment formed.context).Carrier) →
        SemanticMap
          (source.TypeMeaning formed environment)
          (target.TypeMeaning formed
            ((environmentMap formed.context).map environment)))
    (termRealizationMap :
      (typed : TypedTerm presentation) →
      (environment : (source.ContextEnvironment typed.context).Carrier) →
      {value : (source.TypeMeaning typed.type environment).Carrier} →
      source.TermRealization typed environment value →
        target.TermRealization typed
          ((environmentMap typed.context).map environment)
          ((typeMeaningMap typed.type environment).map value))
    (substitutionRealizationMap :
      (typed : TypedSubstitution presentation) →
      (environment :
        (source.ContextEnvironment typed.sourceContext).Carrier) →
      {targetEnvironment :
        (source.ContextEnvironment typed.targetContext).Carrier} →
      source.SubstitutionRealization typed environment targetEnvironment →
        target.SubstitutionRealization typed
          ((environmentMap typed.sourceContext).map environment)
          ((environmentMap typed.targetContext).map targetEnvironment))
    (contextCoherenceNatural :
      (left right : FormedContext presentation) →
      (same : SameFormedContext left right) →
      (environment : (source.ContextEnvironment left).Carrier) →
        (target.ContextEnvironment right).Agreement
          ((environmentMap right).map
            ((source.contextCoherence left right same).forward environment))
          ((target.contextCoherence left right same).forward
            ((environmentMap left).map environment))) : Type v where
  typeNatural :
    (typedRename : TypedRenamingData presentation) →
    (data : RenamedFormedTypeData typedRename) →
    (sourceEnvironment :
      (source.ContextEnvironment
        typedRename.substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (source.ContextEnvironment
        typedRename.substitution.targetContext).Carrier) →
    (realizesSubstitution :
      source.SubstitutionRealization typedRename.substitution
        sourceEnvironment targetEnvironment) →
    (value :
      (source.TypeMeaning data.target
        ((source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)).Carrier) →
      let sourceTargetEnvironment :=
        (source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
      let targetSourceEnvironment :=
        (environmentMap typedRename.substitution.sourceContext).map
          sourceEnvironment
      let targetTargetEnvironment :=
        (environmentMap typedRename.substitution.targetContext).map
          targetEnvironment
      let targetEnvironmentAgreement :=
        contextCoherenceNatural typedRename.substitution.targetContext
          data.target.context data.targetContextExact targetEnvironment
      let sourceExact :=
        source.structuralLaws.renameTypeExact typedRename data
          sourceEnvironment targetEnvironment realizesSubstitution
      let targetExact :=
        target.structuralLaws.renameTypeExact typedRename data
          targetSourceEnvironment targetTargetEnvironment
          (substitutionRealizationMap typedRename.substitution
            sourceEnvironment realizesSubstitution)
      (target.TypeMeaning data.result targetSourceEnvironment).Agreement
        ((typeMeaningMap data.result sourceEnvironment).map
          (sourceExact.forward value))
        (targetExact.forward
          (((target.TypeMeaningFamily data.target).transport
            targetEnvironmentAgreement).forward
            ((typeMeaningMap data.target sourceTargetEnvironment).map value)))
  termNatural :
    (typedRename : TypedRenamingData presentation) →
    (data : RenamedTypedTermData typedRename) →
    (sourceEnvironment :
      (source.ContextEnvironment
        typedRename.substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (source.ContextEnvironment
        typedRename.substitution.targetContext).Carrier) →
    (realizesSubstitution :
      source.SubstitutionRealization typedRename.substitution
        sourceEnvironment targetEnvironment) →
    {targetValue :
      (source.TypeMeaning data.target.type
        ((source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)).Carrier} →
    (realizesTarget :
      source.TermRealization data.target
        ((source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)
        targetValue) →
      let sourceTargetEnvironment :=
        (source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
      let targetSourceEnvironment :=
        (environmentMap typedRename.substitution.sourceContext).map
          sourceEnvironment
      let targetTargetEnvironment :=
        (environmentMap typedRename.substitution.targetContext).map
          targetEnvironment
      let targetEnvironmentAgreement :=
        contextCoherenceNatural typedRename.substitution.targetContext
          data.target.context data.targetContextExact targetEnvironment
      let sourceExact :=
        source.structuralLaws.renameTermExact typedRename data
          sourceEnvironment targetEnvironment realizesSubstitution realizesTarget
      let mappedTarget :=
        termRealizationMap data.target sourceTargetEnvironment realizesTarget
      let adjustedTarget :=
        target.termRealizationRespectsEnvironment data.target
          targetEnvironmentAgreement mappedTarget
      let targetExact :=
        target.structuralLaws.renameTermExact typedRename data
          targetSourceEnvironment targetTargetEnvironment
          (substitutionRealizationMap typedRename.substitution
            sourceEnvironment realizesSubstitution)
          adjustedTarget.2.1
      (target.TypeMeaning data.result.type targetSourceEnvironment).Agreement
        ((typeMeaningMap data.result.type sourceEnvironment).map
          sourceExact.2.1)
        targetExact.2.1

structure MapSubstituteNaturality
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation)
    (environmentMap :
      (formed : FormedContext presentation) →
        SemanticMap
          (source.ContextEnvironment formed)
          (target.ContextEnvironment formed))
    (typeMeaningMap :
      (formed : FormedType presentation) →
      (environment : (source.ContextEnvironment formed.context).Carrier) →
        SemanticMap
          (source.TypeMeaning formed environment)
          (target.TypeMeaning formed
            ((environmentMap formed.context).map environment)))
    (termRealizationMap :
      (typed : TypedTerm presentation) →
      (environment : (source.ContextEnvironment typed.context).Carrier) →
      {value : (source.TypeMeaning typed.type environment).Carrier} →
      source.TermRealization typed environment value →
        target.TermRealization typed
          ((environmentMap typed.context).map environment)
          ((typeMeaningMap typed.type environment).map value))
    (substitutionRealizationMap :
      (typed : TypedSubstitution presentation) →
      (environment :
        (source.ContextEnvironment typed.sourceContext).Carrier) →
      {targetEnvironment :
        (source.ContextEnvironment typed.targetContext).Carrier} →
      source.SubstitutionRealization typed environment targetEnvironment →
        target.SubstitutionRealization typed
          ((environmentMap typed.sourceContext).map environment)
          ((environmentMap typed.targetContext).map targetEnvironment))
    (contextCoherenceNatural :
      (left right : FormedContext presentation) →
      (same : SameFormedContext left right) →
      (environment : (source.ContextEnvironment left).Carrier) →
        (target.ContextEnvironment right).Agreement
          ((environmentMap right).map
            ((source.contextCoherence left right same).forward environment))
          ((target.contextCoherence left right same).forward
            ((environmentMap left).map environment))) : Type v where
  typeNatural :
    (substitution : TypedSubstitution presentation) →
    (data : SubstitutedFormedTypeData substitution) →
    (sourceEnvironment :
      (source.ContextEnvironment substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (source.ContextEnvironment substitution.targetContext).Carrier) →
    (realizesSubstitution :
      source.SubstitutionRealization substitution
        sourceEnvironment targetEnvironment) →
    (value :
      (source.TypeMeaning data.target
        ((source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)).Carrier) →
      let sourceTargetEnvironment :=
        (source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward targetEnvironment
      let targetSourceEnvironment :=
        (environmentMap substitution.sourceContext).map sourceEnvironment
      let targetTargetEnvironment :=
        (environmentMap substitution.targetContext).map targetEnvironment
      let targetEnvironmentAgreement :=
        contextCoherenceNatural substitution.targetContext data.target.context
          data.targetContextExact targetEnvironment
      let sourceExact :=
        source.structuralLaws.substituteTypeExact substitution data
          sourceEnvironment targetEnvironment realizesSubstitution
      let targetExact :=
        target.structuralLaws.substituteTypeExact substitution data
          targetSourceEnvironment targetTargetEnvironment
          (substitutionRealizationMap substitution sourceEnvironment
            realizesSubstitution)
      (target.TypeMeaning data.result targetSourceEnvironment).Agreement
        ((typeMeaningMap data.result sourceEnvironment).map
          (sourceExact.forward value))
        (targetExact.forward
          (((target.TypeMeaningFamily data.target).transport
            targetEnvironmentAgreement).forward
            ((typeMeaningMap data.target sourceTargetEnvironment).map value)))
  termNatural :
    (substitution : TypedSubstitution presentation) →
    (data : SubstitutedTypedTermData substitution) →
    (sourceEnvironment :
      (source.ContextEnvironment substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (source.ContextEnvironment substitution.targetContext).Carrier) →
    (realizesSubstitution :
      source.SubstitutionRealization substitution
        sourceEnvironment targetEnvironment) →
    {targetValue :
      (source.TypeMeaning data.target.type
        ((source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)).Carrier} →
    (realizesTarget :
      source.TermRealization data.target
        ((source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)
        targetValue) →
      let sourceTargetEnvironment :=
        (source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward targetEnvironment
      let targetSourceEnvironment :=
        (environmentMap substitution.sourceContext).map sourceEnvironment
      let targetTargetEnvironment :=
        (environmentMap substitution.targetContext).map targetEnvironment
      let targetEnvironmentAgreement :=
        contextCoherenceNatural substitution.targetContext data.target.context
          data.targetContextExact targetEnvironment
      let sourceExact :=
        source.structuralLaws.substituteTermExact substitution data
          sourceEnvironment targetEnvironment realizesSubstitution realizesTarget
      let mappedTarget :=
        termRealizationMap data.target sourceTargetEnvironment realizesTarget
      let adjustedTarget :=
        target.termRealizationRespectsEnvironment data.target
          targetEnvironmentAgreement mappedTarget
      let targetExact :=
        target.structuralLaws.substituteTermExact substitution data
          targetSourceEnvironment targetTargetEnvironment
          (substitutionRealizationMap substitution sourceEnvironment
            realizesSubstitution)
          adjustedTarget.2.1
      (target.TypeMeaning data.result.type targetSourceEnvironment).Agreement
        ((typeMeaningMap data.result.type sourceEnvironment).map
          sourceExact.2.1)
        targetExact.2.1

structure ModelMapNaturality
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation)
    (environmentMap :
      (formed : FormedContext presentation) →
        SemanticMap
          (source.ContextEnvironment formed)
          (target.ContextEnvironment formed))
    (typeMeaningMap :
      (formed : FormedType presentation) →
      (environment : (source.ContextEnvironment formed.context).Carrier) →
        SemanticMap
          (source.TypeMeaning formed environment)
          (target.TypeMeaning formed
            ((environmentMap formed.context).map environment)))
    (termRealizationMap :
      (typed : TypedTerm presentation) →
      (environment : (source.ContextEnvironment typed.context).Carrier) →
      {value : (source.TypeMeaning typed.type environment).Carrier} →
      source.TermRealization typed environment value →
        target.TermRealization typed
          ((environmentMap typed.context).map environment)
          ((typeMeaningMap typed.type environment).map value))
    (substitutionRealizationMap :
      (typed : TypedSubstitution presentation) →
      (environment :
        (source.ContextEnvironment typed.sourceContext).Carrier) →
      {targetEnvironment :
        (source.ContextEnvironment typed.targetContext).Carrier} →
      source.SubstitutionRealization typed environment targetEnvironment →
        target.SubstitutionRealization typed
          ((environmentMap typed.sourceContext).map environment)
          ((environmentMap typed.targetContext).map targetEnvironment))
    extends ModelMapNaturalityCore source target
      environmentMap typeMeaningMap
      termRealizationMap substitutionRealizationMap where
  renameNatural :
    MapRenameNaturality source target
      environmentMap typeMeaningMap
      termRealizationMap substitutionRealizationMap
      contextCoherenceNatural
  substituteNatural :
    MapSubstituteNaturality source target
      environmentMap typeMeaningMap
      termRealizationMap substitutionRealizationMap
      contextCoherenceNatural

structure ModelMap
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation)
    extends ModelMapData source target where
  naturality :
    ModelMapNaturality source target
      environmentMap typeMeaningMap
      termRealizationMap substitutionRealizationMap

structure ExactRenameNaturality
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation)
    (environmentTransport :
      (formed : FormedContext presentation) →
        ExactSemanticTransport
          (source.ContextEnvironment formed)
          (target.ContextEnvironment formed))
    (typeMeaningTransport :
      (formed : FormedType presentation) →
      (environment : (source.ContextEnvironment formed.context).Carrier) →
        ExactSemanticTransport
          (source.TypeMeaning formed environment)
          (target.TypeMeaning formed
            ((environmentTransport formed.context).forward environment)))
    (termRealizationForward :
      (typed : TypedTerm presentation) →
      (environment : (source.ContextEnvironment typed.context).Carrier) →
      {value : (source.TypeMeaning typed.type environment).Carrier} →
      source.TermRealization typed environment value →
        target.TermRealization typed
          ((environmentTransport typed.context).forward environment)
          ((typeMeaningTransport typed.type environment).forward value))
    (substitutionRealizationForward :
      (typed : TypedSubstitution presentation) →
      (environment :
        (source.ContextEnvironment typed.sourceContext).Carrier) →
      {targetEnvironment :
        (source.ContextEnvironment typed.targetContext).Carrier} →
      source.SubstitutionRealization typed environment targetEnvironment →
        target.SubstitutionRealization typed
          ((environmentTransport typed.sourceContext).forward environment)
          ((environmentTransport typed.targetContext).forward targetEnvironment))
    (contextCoherenceNatural :
      (left right : FormedContext presentation) →
      (same : SameFormedContext left right) →
      (environment : (source.ContextEnvironment left).Carrier) →
        (target.ContextEnvironment right).Agreement
          ((environmentTransport right).forward
            ((source.contextCoherence left right same).forward environment))
          ((target.contextCoherence left right same).forward
            ((environmentTransport left).forward environment))) : Type v where
  typeNatural :
    (typedRename : TypedRenamingData presentation) →
    (data : RenamedFormedTypeData typedRename) →
    (sourceEnvironment :
      (source.ContextEnvironment
        typedRename.substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (source.ContextEnvironment
        typedRename.substitution.targetContext).Carrier) →
    (realizesSubstitution :
      source.SubstitutionRealization typedRename.substitution
        sourceEnvironment targetEnvironment) →
    (value :
      (source.TypeMeaning data.target
        ((source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)).Carrier) →
      let sourceTargetEnvironment :=
        (source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
      let targetSourceEnvironment :=
        (environmentTransport
          typedRename.substitution.sourceContext).forward sourceEnvironment
      let targetTargetEnvironment :=
        (environmentTransport
          typedRename.substitution.targetContext).forward targetEnvironment
      let targetEnvironmentAgreement :=
        contextCoherenceNatural typedRename.substitution.targetContext
          data.target.context data.targetContextExact targetEnvironment
      let sourceExact :=
        source.structuralLaws.renameTypeExact typedRename data
          sourceEnvironment targetEnvironment realizesSubstitution
      let targetExact :=
        target.structuralLaws.renameTypeExact typedRename data
          targetSourceEnvironment targetTargetEnvironment
          (substitutionRealizationForward typedRename.substitution
            sourceEnvironment realizesSubstitution)
      (target.TypeMeaning data.result targetSourceEnvironment).Agreement
        ((typeMeaningTransport data.result sourceEnvironment).forward
          (sourceExact.forward value))
        (targetExact.forward
          (((target.TypeMeaningFamily data.target).transport
            targetEnvironmentAgreement).forward
            ((typeMeaningTransport data.target sourceTargetEnvironment).forward
              value)))
  termNatural :
    (typedRename : TypedRenamingData presentation) →
    (data : RenamedTypedTermData typedRename) →
    (sourceEnvironment :
      (source.ContextEnvironment
        typedRename.substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (source.ContextEnvironment
        typedRename.substitution.targetContext).Carrier) →
    (realizesSubstitution :
      source.SubstitutionRealization typedRename.substitution
        sourceEnvironment targetEnvironment) →
    {targetValue :
      (source.TypeMeaning data.target.type
        ((source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)).Carrier} →
    (realizesTarget :
      source.TermRealization data.target
        ((source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)
        targetValue) →
      let sourceTargetEnvironment :=
        (source.contextCoherence typedRename.substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment
      let targetSourceEnvironment :=
        (environmentTransport
          typedRename.substitution.sourceContext).forward sourceEnvironment
      let targetTargetEnvironment :=
        (environmentTransport
          typedRename.substitution.targetContext).forward targetEnvironment
      let targetEnvironmentAgreement :=
        contextCoherenceNatural typedRename.substitution.targetContext
          data.target.context data.targetContextExact targetEnvironment
      let sourceExact :=
        source.structuralLaws.renameTermExact typedRename data
          sourceEnvironment targetEnvironment realizesSubstitution realizesTarget
      let mappedTarget :=
        termRealizationForward data.target sourceTargetEnvironment realizesTarget
      let adjustedTarget :=
        target.termRealizationRespectsEnvironment data.target
          targetEnvironmentAgreement mappedTarget
      let targetExact :=
        target.structuralLaws.renameTermExact typedRename data
          targetSourceEnvironment targetTargetEnvironment
          (substitutionRealizationForward typedRename.substitution
            sourceEnvironment realizesSubstitution)
          adjustedTarget.2.1
      (target.TypeMeaning data.result.type targetSourceEnvironment).Agreement
        ((typeMeaningTransport data.result.type sourceEnvironment).forward
          sourceExact.2.1)
        targetExact.2.1

structure ExactSubstituteNaturality
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation)
    (environmentTransport :
      (formed : FormedContext presentation) →
        ExactSemanticTransport
          (source.ContextEnvironment formed)
          (target.ContextEnvironment formed))
    (typeMeaningTransport :
      (formed : FormedType presentation) →
      (environment : (source.ContextEnvironment formed.context).Carrier) →
        ExactSemanticTransport
          (source.TypeMeaning formed environment)
          (target.TypeMeaning formed
            ((environmentTransport formed.context).forward environment)))
    (termRealizationForward :
      (typed : TypedTerm presentation) →
      (environment : (source.ContextEnvironment typed.context).Carrier) →
      {value : (source.TypeMeaning typed.type environment).Carrier} →
      source.TermRealization typed environment value →
        target.TermRealization typed
          ((environmentTransport typed.context).forward environment)
          ((typeMeaningTransport typed.type environment).forward value))
    (substitutionRealizationForward :
      (typed : TypedSubstitution presentation) →
      (environment :
        (source.ContextEnvironment typed.sourceContext).Carrier) →
      {targetEnvironment :
        (source.ContextEnvironment typed.targetContext).Carrier} →
      source.SubstitutionRealization typed environment targetEnvironment →
        target.SubstitutionRealization typed
          ((environmentTransport typed.sourceContext).forward environment)
          ((environmentTransport typed.targetContext).forward targetEnvironment))
    (contextCoherenceNatural :
      (left right : FormedContext presentation) →
      (same : SameFormedContext left right) →
      (environment : (source.ContextEnvironment left).Carrier) →
        (target.ContextEnvironment right).Agreement
          ((environmentTransport right).forward
            ((source.contextCoherence left right same).forward environment))
          ((target.contextCoherence left right same).forward
            ((environmentTransport left).forward environment))) : Type v where
  typeNatural :
    (substitution : TypedSubstitution presentation) →
    (data : SubstitutedFormedTypeData substitution) →
    (sourceEnvironment :
      (source.ContextEnvironment substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (source.ContextEnvironment substitution.targetContext).Carrier) →
    (realizesSubstitution :
      source.SubstitutionRealization substitution
        sourceEnvironment targetEnvironment) →
    (value :
      (source.TypeMeaning data.target
        ((source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)).Carrier) →
      let sourceTargetEnvironment :=
        (source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward targetEnvironment
      let targetSourceEnvironment :=
        (environmentTransport substitution.sourceContext).forward
          sourceEnvironment
      let targetTargetEnvironment :=
        (environmentTransport substitution.targetContext).forward
          targetEnvironment
      let targetEnvironmentAgreement :=
        contextCoherenceNatural substitution.targetContext data.target.context
          data.targetContextExact targetEnvironment
      let sourceExact :=
        source.structuralLaws.substituteTypeExact substitution data
          sourceEnvironment targetEnvironment realizesSubstitution
      let targetExact :=
        target.structuralLaws.substituteTypeExact substitution data
          targetSourceEnvironment targetTargetEnvironment
          (substitutionRealizationForward substitution sourceEnvironment
            realizesSubstitution)
      (target.TypeMeaning data.result targetSourceEnvironment).Agreement
        ((typeMeaningTransport data.result sourceEnvironment).forward
          (sourceExact.forward value))
        (targetExact.forward
          (((target.TypeMeaningFamily data.target).transport
            targetEnvironmentAgreement).forward
            ((typeMeaningTransport data.target sourceTargetEnvironment).forward
              value)))
  termNatural :
    (substitution : TypedSubstitution presentation) →
    (data : SubstitutedTypedTermData substitution) →
    (sourceEnvironment :
      (source.ContextEnvironment substitution.sourceContext).Carrier) →
    (targetEnvironment :
      (source.ContextEnvironment substitution.targetContext).Carrier) →
    (realizesSubstitution :
      source.SubstitutionRealization substitution
        sourceEnvironment targetEnvironment) →
    {targetValue :
      (source.TypeMeaning data.target.type
        ((source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)).Carrier} →
    (realizesTarget :
      source.TermRealization data.target
        ((source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward
          targetEnvironment)
        targetValue) →
      let sourceTargetEnvironment :=
        (source.contextCoherence substitution.targetContext
          data.target.context data.targetContextExact).forward targetEnvironment
      let targetSourceEnvironment :=
        (environmentTransport substitution.sourceContext).forward
          sourceEnvironment
      let targetTargetEnvironment :=
        (environmentTransport substitution.targetContext).forward
          targetEnvironment
      let targetEnvironmentAgreement :=
        contextCoherenceNatural substitution.targetContext data.target.context
          data.targetContextExact targetEnvironment
      let sourceExact :=
        source.structuralLaws.substituteTermExact substitution data
          sourceEnvironment targetEnvironment realizesSubstitution realizesTarget
      let mappedTarget :=
        termRealizationForward data.target sourceTargetEnvironment realizesTarget
      let adjustedTarget :=
        target.termRealizationRespectsEnvironment data.target
          targetEnvironmentAgreement mappedTarget
      let targetExact :=
        target.structuralLaws.substituteTermExact substitution data
          targetSourceEnvironment targetTargetEnvironment
          (substitutionRealizationForward substitution sourceEnvironment
            realizesSubstitution)
          adjustedTarget.2.1
      (target.TypeMeaning data.result.type targetSourceEnvironment).Agreement
        ((typeMeaningTransport data.result.type sourceEnvironment).forward
          sourceExact.2.1)
        targetExact.2.1

structure ExactInterpretationTransportNaturality
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation)
    (environmentTransport :
      (formed : FormedContext presentation) →
        ExactSemanticTransport
          (source.ContextEnvironment formed)
          (target.ContextEnvironment formed))
    (typeMeaningTransport :
      (formed : FormedType presentation) →
      (environment : (source.ContextEnvironment formed.context).Carrier) →
        ExactSemanticTransport
          (source.TypeMeaning formed environment)
          (target.TypeMeaning formed
            ((environmentTransport formed.context).forward environment)))
    (typeMeaningTransportBackward :
      (formed : FormedType presentation) →
      (environment : (target.ContextEnvironment formed.context).Carrier) →
        ExactSemanticTransport
          (target.TypeMeaning formed environment)
          (source.TypeMeaning formed
            ((environmentTransport formed.context).backward environment)))
    (termRealizationForward :
      (typed : TypedTerm presentation) →
      (environment : (source.ContextEnvironment typed.context).Carrier) →
      {value : (source.TypeMeaning typed.type environment).Carrier} →
      source.TermRealization typed environment value →
        target.TermRealization typed
          ((environmentTransport typed.context).forward environment)
          ((typeMeaningTransport typed.type environment).forward value))
    (termRealizationBackward :
      (typed : TypedTerm presentation) →
      (environment : (target.ContextEnvironment typed.context).Carrier) →
      {value : (target.TypeMeaning typed.type environment).Carrier} →
      target.TermRealization typed environment value →
        source.TermRealization typed
          ((environmentTransport typed.context).backward environment)
          ((typeMeaningTransportBackward typed.type environment).forward value))
    (substitutionRealizationForward :
      (typed : TypedSubstitution presentation) →
      (environment :
        (source.ContextEnvironment typed.sourceContext).Carrier) →
      {targetEnvironment :
        (source.ContextEnvironment typed.targetContext).Carrier} →
      source.SubstitutionRealization typed environment targetEnvironment →
        target.SubstitutionRealization typed
          ((environmentTransport typed.sourceContext).forward environment)
          ((environmentTransport typed.targetContext).forward targetEnvironment))
    (substitutionRealizationBackward :
      (typed : TypedSubstitution presentation) →
      (environment :
        (target.ContextEnvironment typed.sourceContext).Carrier) →
      {targetEnvironment :
        (target.ContextEnvironment typed.targetContext).Carrier} →
      target.SubstitutionRealization typed environment targetEnvironment →
        source.SubstitutionRealization typed
          ((environmentTransport typed.sourceContext).backward environment)
          ((environmentTransport typed.targetContext).backward targetEnvironment)) :
    Type v where
  contextCoherenceNatural :
    (left right : FormedContext presentation) →
    (same : SameFormedContext left right) →
    (environment : (source.ContextEnvironment left).Carrier) →
      (target.ContextEnvironment right).Agreement
        ((environmentTransport right).forward
          ((source.contextCoherence left right same).forward environment))
        ((target.contextCoherence left right same).forward
          ((environmentTransport left).forward environment))
  typeCoherenceNatural :
    (left right : FormedType presentation) →
    (same : SameFormedType left right) →
    (environment : (source.ContextEnvironment left.context).Carrier) →
    (value : (source.TypeMeaning left environment).Carrier) →
      (target.TypeMeaning right
        ((target.contextCoherence left.context right.context
          same.contextExact).forward
          ((environmentTransport left.context).forward environment))).Agreement
        (((target.TypeMeaningFamily right).transport
          (contextCoherenceNatural left.context right.context
            same.contextExact environment)).forward
          ((typeMeaningTransport right
            ((source.contextCoherence left.context right.context
              same.contextExact).forward environment)).forward
            ((source.typeCoherence left right same environment).forward value)))
        ((target.typeCoherence left right same
          ((environmentTransport left.context).forward environment)).forward
          ((typeMeaningTransport left environment).forward value))
  termRealizationReindexNatural :
    (left right : TypedTerm presentation) →
    (same : SameTypedTerm left right) →
    (environment : (source.ContextEnvironment left.context).Carrier) →
    {value : (source.TypeMeaning left.type environment).Carrier} →
    (realizes : source.TermRealization left environment value) →
      let sourceReindexed :=
        source.termRealizationReindex left right same environment realizes
      let sourceRightEnvironment :=
        (source.contextCoherence left.context right.context
          same.contextExact).forward environment
      let mappedSourceReindexed :=
        termRealizationForward right sourceRightEnvironment
          sourceReindexed.2.1
      let rightEnvironmentAgreement :=
        contextCoherenceNatural left.context right.context
          same.contextExact environment
      let adjustedSourceReindexed :=
        target.termRealizationRespectsEnvironment right
          rightEnvironmentAgreement mappedSourceReindexed
      let mappedLeft :=
        termRealizationForward left environment realizes
      let targetReindexed :=
        target.termRealizationReindex left right same
          ((environmentTransport left.context).forward environment)
          mappedLeft
      (target.TypeMeaning right.type
        ((target.contextCoherence left.context right.context
          same.contextExact).forward
          ((environmentTransport left.context).forward environment))).Agreement
        adjustedSourceReindexed.1 targetReindexed.1
  substitutionCoherenceNatural :
    (left right : TypedSubstitution presentation) →
    (same : SameTypedSubstitution left right) →
    (environment :
      (source.ContextEnvironment left.sourceContext).Carrier) →
    {leftEnvironment :
      (source.ContextEnvironment left.targetContext).Carrier} →
    {rightEnvironment :
      (source.ContextEnvironment right.targetContext).Carrier} →
    (realizesLeft :
      source.SubstitutionRealization left environment leftEnvironment) →
    (realizesRight :
      source.SubstitutionRealization right
        ((source.contextCoherence left.sourceContext right.sourceContext
          same.sourceExact).forward environment)
        rightEnvironment) →
      let mappedRight :=
        substitutionRealizationForward right
          ((source.contextCoherence left.sourceContext right.sourceContext
            same.sourceExact).forward environment)
          realizesRight
      let sourceContextNaturality :=
        contextCoherenceNatural left.sourceContext right.sourceContext
          same.sourceExact environment
      let adjustedRight :=
        target.substitutionRealizationRespectsEnvironment right
          sourceContextNaturality mappedRight
      SemanticAgreementSquare
        (target.ContextEnvironment right.targetContext)
        ((environmentTransport right.targetContext).forward
          ((source.contextCoherence left.targetContext right.targetContext
            same.targetExact).forward leftEnvironment))
        ((environmentTransport right.targetContext).forward rightEnvironment)
        ((target.contextCoherence left.targetContext right.targetContext
          same.targetExact).forward
          ((environmentTransport left.targetContext).forward leftEnvironment))
        adjustedRight.1
  typeMeaningEnvironmentForwardNatural :
    (formed : FormedType presentation) →
    {leftEnvironment rightEnvironment :
      (source.ContextEnvironment formed.context).Carrier} →
    (same :
      (source.ContextEnvironment formed.context).Agreement
        leftEnvironment rightEnvironment) →
    (value : (source.TypeMeaning formed leftEnvironment).Carrier) →
      (target.TypeMeaning formed
        ((environmentTransport formed.context).forward
          rightEnvironment)).Agreement
        (((target.TypeMeaningFamily formed).transport
          ((environmentTransport formed.context).forwardRespects same)).forward
            ((typeMeaningTransport formed leftEnvironment).forward value))
        ((typeMeaningTransport formed rightEnvironment).forward
          (((source.TypeMeaningFamily formed).transport same).forward value))
  typeMeaningEnvironmentBackwardNatural :
    (formed : FormedType presentation) →
    {leftEnvironment rightEnvironment :
      (target.ContextEnvironment formed.context).Carrier} →
    (same :
      (target.ContextEnvironment formed.context).Agreement
        leftEnvironment rightEnvironment) →
    (value : (target.TypeMeaning formed leftEnvironment).Carrier) →
      (source.TypeMeaning formed
        ((environmentTransport formed.context).backward
          rightEnvironment)).Agreement
        (((source.TypeMeaningFamily formed).transport
          ((environmentTransport formed.context).backwardRespects same)).forward
            ((typeMeaningTransportBackward formed leftEnvironment).forward
              value))
        ((typeMeaningTransportBackward formed rightEnvironment).forward
          (((target.TypeMeaningFamily formed).transport same).forward value))
  typeMeaningForwardBackwardExact :
    (formed : FormedType presentation) →
    (environment : (source.ContextEnvironment formed.context).Carrier) →
    (value : (source.TypeMeaning formed environment).Carrier) →
      (source.TypeMeaning formed environment).Agreement
        (((source.TypeMeaningFamily formed).transport
          ((environmentTransport formed.context).forwardBackward
            environment)).forward
          ((typeMeaningTransportBackward formed
            ((environmentTransport formed.context).forward environment)).forward
            ((typeMeaningTransport formed environment).forward value)))
        value
  typeMeaningBackwardForwardExact :
    (formed : FormedType presentation) →
    (environment : (target.ContextEnvironment formed.context).Carrier) →
    (value : (target.TypeMeaning formed environment).Carrier) →
      (target.TypeMeaning formed environment).Agreement
        (((target.TypeMeaningFamily formed).transport
          ((environmentTransport formed.context).backwardForward
            environment)).forward
          ((typeMeaningTransport formed
            ((environmentTransport formed.context).backward environment)).forward
            ((typeMeaningTransportBackward formed environment).forward value)))
        value
  renameNatural :
    ExactRenameNaturality source target
      environmentTransport typeMeaningTransport
      termRealizationForward substitutionRealizationForward
      contextCoherenceNatural
  substituteNatural :
    ExactSubstituteNaturality source target
      environmentTransport typeMeaningTransport
      termRealizationForward substitutionRealizationForward
      contextCoherenceNatural

structure ExactInterpretationTransport
    {presentation : ContextualPresentation}
    (source target : Interpretation.{v} presentation) : Type v where
  environmentTransport :
    (formed : FormedContext presentation) →
      ExactSemanticTransport
        (source.ContextEnvironment formed)
        (target.ContextEnvironment formed)
  contextFormationTransport :
    (formed : FormedContext presentation) →
      ExactTypeTransport
        (source.ContextFormation formed)
        (target.ContextFormation formed)
  typeFormationTransport :
    (formed : FormedType presentation) →
      ExactTypeTransport
        (source.TypeFormation formed)
        (target.TypeFormation formed)
  typeMeaningTransport :
    (formed : FormedType presentation) →
    (environment : (source.ContextEnvironment formed.context).Carrier) →
      ExactSemanticTransport
        (source.TypeMeaning formed environment)
        (target.TypeMeaning formed
          ((environmentTransport formed.context).forward environment))
  typeMeaningTransportBackward :
    (formed : FormedType presentation) →
    (environment : (target.ContextEnvironment formed.context).Carrier) →
      ExactSemanticTransport
        (target.TypeMeaning formed environment)
        (source.TypeMeaning formed
          ((environmentTransport formed.context).backward environment))
  termRealizationForward :
    (typed : TypedTerm presentation) →
    (environment : (source.ContextEnvironment typed.context).Carrier) →
    {value : (source.TypeMeaning typed.type environment).Carrier} →
    source.TermRealization typed environment value →
      target.TermRealization typed
        ((environmentTransport typed.context).forward environment)
        ((typeMeaningTransport typed.type environment).forward value)
  termRealizationBackward :
    (typed : TypedTerm presentation) →
    (environment : (target.ContextEnvironment typed.context).Carrier) →
    {value : (target.TypeMeaning typed.type environment).Carrier} →
    target.TermRealization typed environment value →
      source.TermRealization typed
        ((environmentTransport typed.context).backward environment)
        ((typeMeaningTransportBackward typed.type environment).forward value)
  substitutionRealizationForward :
    (typed : TypedSubstitution presentation) →
    (environment :
      (source.ContextEnvironment typed.sourceContext).Carrier) →
    {targetEnvironment :
      (source.ContextEnvironment typed.targetContext).Carrier} →
    source.SubstitutionRealization typed environment targetEnvironment →
      target.SubstitutionRealization typed
        ((environmentTransport typed.sourceContext).forward environment)
        ((environmentTransport typed.targetContext).forward targetEnvironment)
  substitutionRealizationBackward :
    (typed : TypedSubstitution presentation) →
    (environment :
      (target.ContextEnvironment typed.sourceContext).Carrier) →
    {targetEnvironment :
      (target.ContextEnvironment typed.targetContext).Carrier} →
    target.SubstitutionRealization typed environment targetEnvironment →
      source.SubstitutionRealization typed
        ((environmentTransport typed.sourceContext).backward environment)
        ((environmentTransport typed.targetContext).backward targetEnvironment)
  naturality :
    ExactInterpretationTransportNaturality source target
      environmentTransport typeMeaningTransport typeMeaningTransportBackward
      termRealizationForward termRealizationBackward
      substitutionRealizationForward substitutionRealizationBackward

namespace ExactInterpretationTransport

def reflexive
    {presentation : ContextualPresentation}
    (interpretation : Interpretation.{v} presentation) :
    ExactInterpretationTransport interpretation interpretation where
  environmentTransport := fun formed =>
    ExactSemanticTransport.reflexive (interpretation.ContextEnvironment formed)
  contextFormationTransport := fun formed =>
    ExactTypeTransport.reflexive (interpretation.ContextFormation formed)
  typeFormationTransport := fun formed =>
    ExactTypeTransport.reflexive (interpretation.TypeFormation formed)
  typeMeaningTransport := fun formed environment =>
    ExactSemanticTransport.reflexive
      (interpretation.TypeMeaning formed environment)
  typeMeaningTransportBackward := fun formed environment =>
    ExactSemanticTransport.reflexive
      (interpretation.TypeMeaning formed environment)
  termRealizationForward := fun _ _ _ realizes => realizes
  termRealizationBackward := fun _ _ _ realizes => realizes
  substitutionRealizationForward := fun _ _ _ realizes => realizes
  substitutionRealizationBackward := fun _ _ _ realizes => realizes
  naturality := {
    contextCoherenceNatural := fun _ right _ environment =>
      (interpretation.ContextEnvironment right).reflexive
        ((interpretation.contextCoherence _ _ _).forward environment)
    typeCoherenceNatural := fun _ right _ environment value =>
      (interpretation.TypeMeaningFamily right).transportRefl
        ((interpretation.contextCoherence _ _ _).forward environment)
        ((interpretation.typeCoherence _ _ _ environment).forward value)
    termRealizationReindexNatural := by
      intro left right same environment value realizes
      let sourceReindexed :=
        interpretation.termRealizationReindex left right same environment realizes
      let adjustedSourceReindexed :=
        interpretation.termRealizationRespectsEnvironment right
          ((interpretation.ContextEnvironment right.context).reflexive
            ((interpretation.contextCoherence left.context right.context
              same.contextExact).forward environment))
          sourceReindexed.2.1
      let targetReindexed :=
        interpretation.termRealizationReindex left right same environment realizes
      change
        (interpretation.TypeMeaning right.type
          ((interpretation.contextCoherence left.context right.context
            same.contextExact).forward environment)).Agreement
          adjustedSourceReindexed.1 targetReindexed.1
      exact interpretation.termRealizationFunctional right
        ((interpretation.contextCoherence left.context right.context
          same.contextExact).forward environment)
        adjustedSourceReindexed.2.1 targetReindexed.2.1
    substitutionCoherenceNatural := by
      intro left right same environment leftEnvironment rightEnvironment
        realizesLeft realizesRight
      dsimp
      let sourceEdge := interpretation.substitutionCoherence left right same
        environment realizesLeft realizesRight
      let mappedRight := realizesRight
      let adjustedRight :=
        interpretation.substitutionRealizationRespectsEnvironment right
          ((interpretation.ContextEnvironment right.sourceContext).reflexive
            ((interpretation.contextCoherence left.sourceContext
              right.sourceContext same.sourceExact).forward environment))
          mappedRight
      let targetEdge := interpretation.substitutionCoherence left right same
        environment realizesLeft adjustedRight.2.1
      exact {
        sourceEdge := sourceEdge
        leftEdge :=
          (interpretation.ContextEnvironment right.targetContext).reflexive _
        targetEdge := targetEdge
        rightEdge := adjustedRight.2.2 }
    typeMeaningEnvironmentForwardNatural := by
      intro formed leftEnvironment rightEnvironment same value
      exact (interpretation.TypeMeaning formed rightEnvironment).reflexive _
    typeMeaningEnvironmentBackwardNatural := by
      intro formed leftEnvironment rightEnvironment same value
      exact (interpretation.TypeMeaning formed rightEnvironment).reflexive _
    typeMeaningForwardBackwardExact := fun formed environment value =>
      (interpretation.TypeMeaningFamily formed).transportRefl environment value
    typeMeaningBackwardForwardExact := fun formed environment value =>
      (interpretation.TypeMeaningFamily formed).transportRefl environment value
    renameNatural := {
      typeNatural := by
        intro typedRename data sourceEnvironment targetEnvironment
          realizesSubstitution value
        dsimp
        let exactTransport :=
          interpretation.structuralLaws.renameTypeExact typedRename data
            sourceEnvironment targetEnvironment realizesSubstitution
        exact
          (interpretation.TypeMeaning data.result sourceEnvironment).symmetric
            (exactTransport.forwardRespects
              ((interpretation.TypeMeaningFamily data.target).transportRefl _
                value))
      termNatural := by
        intro typedRename data sourceEnvironment targetEnvironment
          realizesSubstitution targetValue realizesTarget
        let sourceExact :=
          interpretation.structuralLaws.renameTermExact typedRename data
            sourceEnvironment targetEnvironment realizesSubstitution realizesTarget
        let adjustedTarget :=
          interpretation.termRealizationRespectsEnvironment data.target
            ((interpretation.ContextEnvironment data.target.context).reflexive
              ((interpretation.contextCoherence
                typedRename.substitution.targetContext data.target.context
                data.targetContextExact).forward targetEnvironment))
            realizesTarget
        let targetExact :=
          interpretation.structuralLaws.renameTermExact typedRename data
            sourceEnvironment targetEnvironment realizesSubstitution
            adjustedTarget.2.1
        change
          (interpretation.TypeMeaning data.result.type sourceEnvironment).Agreement
            sourceExact.2.1 targetExact.2.1
        exact interpretation.termRealizationFunctional data.result
          sourceEnvironment sourceExact.2.2.1 targetExact.2.2.1
    }
    substituteNatural := {
      typeNatural := by
        intro substitution data sourceEnvironment targetEnvironment
          realizesSubstitution value
        dsimp
        let exactTransport :=
          interpretation.structuralLaws.substituteTypeExact substitution data
            sourceEnvironment targetEnvironment realizesSubstitution
        exact
          (interpretation.TypeMeaning data.result sourceEnvironment).symmetric
            (exactTransport.forwardRespects
              ((interpretation.TypeMeaningFamily data.target).transportRefl _
                value))
      termNatural := by
        intro substitution data sourceEnvironment targetEnvironment
          realizesSubstitution targetValue realizesTarget
        let sourceExact :=
          interpretation.structuralLaws.substituteTermExact substitution data
            sourceEnvironment targetEnvironment realizesSubstitution realizesTarget
        let adjustedTarget :=
          interpretation.termRealizationRespectsEnvironment data.target
            ((interpretation.ContextEnvironment data.target.context).reflexive
              ((interpretation.contextCoherence substitution.targetContext
                data.target.context data.targetContextExact).forward
                targetEnvironment))
            realizesTarget
        let targetExact :=
          interpretation.structuralLaws.substituteTermExact substitution data
            sourceEnvironment targetEnvironment realizesSubstitution
            adjustedTarget.2.1
        change
          (interpretation.TypeMeaning data.result.type sourceEnvironment).Agreement
            sourceExact.2.1 targetExact.2.1
        exact interpretation.termRealizationFunctional data.result
          sourceEnvironment sourceExact.2.2.1 targetExact.2.2.1
    }
  }

end ExactInterpretationTransport


/- AXIOM_AUDIT_BEGIN -/
#print axioms ModelMapNaturalityCore
#print axioms ModelMapData
#print axioms MapRenameNaturality
#print axioms MapSubstituteNaturality
#print axioms ModelMapNaturality
#print axioms ModelMap
#print axioms ExactRenameNaturality
#print axioms ExactSubstituteNaturality
#print axioms ExactInterpretationTransportNaturality
#print axioms ExactInterpretationTransport
#print axioms ExactInterpretationTransport.reflexive
/- AXIOM_AUDIT_END -/
