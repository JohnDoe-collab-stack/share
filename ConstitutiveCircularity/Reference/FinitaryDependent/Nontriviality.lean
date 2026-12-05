import ConstitutiveCircularity.Reference.FinitaryDependent.Comparison
import ConstitutiveCircularity.Theory.Model.RelativeNontriviality

/-!
# Logical model and relative non-triviality of the Πβ reference

The interpretation is constant on contexts and depends on a type only through
its constructor shape. The distinguished base type has the empty carrier, the
family type has the unit carrier, and a dependent product is interpreted by
the corresponding function space. Every agreement remains positive data.
-/

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def totalSemanticObject (Carrier : Type) : SemanticObject where
  Carrier := Carrier
  Agreement := fun _ _ => Unit
  reflexive := fun _ => ()
  symmetric := fun _ => ()
  transitive := fun _ _ => ()

def constantTotalSemanticFamily (domain : SemanticObject)
    (Carrier : Type) : SemanticFamily domain where
  object := fun _ => totalSemanticObject Carrier
  transport := fun _ => ExactSemanticTransport.reflexive
    (totalSemanticObject Carrier)
  transportRefl := fun _ _ => ()
  transportTrans := fun _ _ _ => ()
  transportParallel := fun _ _ _ => ()
  transportSymmetric := fun _ _ => ()

inductive ReferenceTypeShape : Type
  | base
  | family
  | pi : ReferenceTypeShape → ReferenceTypeShape → ReferenceTypeShape
  deriving DecidableEq, Repr

def referenceTypeShape {scope : Nat} :
    RawType referenceSignature scope → ReferenceTypeShape
  | .base _ => .base
  | .family _ _ => .family
  | .pi domain codomain =>
      .pi (referenceTypeShape domain) (referenceTypeShape codomain)

def referenceShapeCarrier : ReferenceTypeShape → Type
  | .base => Empty
  | .family => Unit
  | .pi domain codomain =>
      referenceShapeCarrier domain → referenceShapeCarrier codomain

def referenceShapeMeaning (shape : ReferenceTypeShape) : SemanticObject :=
  totalSemanticObject (referenceShapeCarrier shape)

def referenceTypeMeaning {scope : Nat}
    (type : RawType referenceSignature scope) : SemanticObject :=
  referenceShapeMeaning (referenceTypeShape type)

theorem referenceTypeShape_rename
    {sourceScope targetScope : Nat}
    (rho : Fin sourceScope → Fin targetScope) :
    (type : RawType referenceSignature sourceScope) →
      referenceTypeShape (_root_.renameType rho type) =
        referenceTypeShape type
  | .base _ => rfl
  | .family _ _ => rfl
  | .pi domain codomain =>
      twoArgumentCongruence ReferenceTypeShape.pi
        (referenceTypeShape_rename rho domain)
        (referenceTypeShape_rename (liftRenaming rho) codomain)

theorem referenceTypeShape_substitute
    {sourceScope targetScope : Nat}
    (sigma : Fin sourceScope → RawTerm referenceSignature targetScope) :
    (type : RawType referenceSignature sourceScope) →
      referenceTypeShape (_root_.substituteType sigma type) =
        referenceTypeShape type
  | .base _ => rfl
  | .family _ _ => rfl
  | .pi domain codomain =>
      twoArgumentCongruence ReferenceTypeShape.pi
        (referenceTypeShape_substitute sigma domain)
        (referenceTypeShape_substitute (liftSubstitution sigma) codomain)

def referenceContextCarrier :
    {scope : Nat} → Context referenceSignature scope → Type
  | _, .empty => Unit
  | _, .extend initial type =>
      referenceContextCarrier initial ×
        referenceShapeCarrier (referenceTypeShape type)

def referenceEmptyContextSyntaxCode : RawContextSyntaxCode :=
  ⟨0, []⟩

theorem referenceEmptyContextSyntaxCodeExact :
    encodeRawContextCode
        (rawContextCode (Context.empty : Context referenceSignature 0)) =
      referenceEmptyContextSyntaxCode :=
  rfl

def referenceEmptyContextCarrier :
    (context : RawContextCode referenceSignature) →
    encodeRawContextCode context =
      referenceEmptyContextSyntaxCode →
    referenceContextCarrier context.context
  | ⟨_, .empty⟩, _ => ()
  | ⟨_, .extend _ type⟩, exact => by
      have entriesExact := congrArg RawContextSyntaxCode.entries exact
      cases entriesExact

def referenceContextMeaning (code : RawContextCode referenceSignature) :
    SemanticObject :=
  totalSemanticObject (referenceContextCarrier code.context)

def ReferencePackedType : Type :=
  (context : RawContextCode referenceSignature) ×'
    RawTypeCode referenceSignature context

def referencePackedTypeShape (packed : ReferencePackedType) :
    ReferenceTypeShape :=
  referenceTypeShape packed.2

theorem referenceTypeShape_transport
    {leftContext rightContext : RawContextCode referenceSignature}
    {left : RawTypeCode referenceSignature leftContext}
    {right : RawTypeCode referenceSignature rightContext}
    (contextExact : leftContext = rightContext)
    (typeExact : HEq left right) :
    referenceTypeShape left = referenceTypeShape right := by
  cases contextExact
  exact congrArg referenceTypeShape (eq_of_heq typeExact)

def referenceTypeCoherence
    (left right : FormedType referenceTheory.toPresentation)
    (same : SameFormedType left right)
    (_environment : (referenceContextMeaning left.context.code).Carrier) :
    ExactSemanticTransport
      (referenceTypeMeaning left.code)
      (referenceTypeMeaning right.code) :=
  ExactSemanticTransport.ofEquality
    (congrArg referenceShapeMeaning
      (referenceTypeShape_transport
        same.contextExact.contextCodeExact same.typeCodeExact))

theorem referenceRenamedTargetShapeExact
    (typedRename : TypedRenamingData referenceTheory.toPresentation)
    (data : RenamedFormedTypeData typedRename) :
    referenceTypeShape data.target.code =
      referenceTypeShape data.targetCode :=
  referenceTypeShape_transport
    (data.targetContextExact.contextCodeExact.symm.trans
      typedRename.substitution.spine.targetContextCodeExact)
    (formedTypeAtContext_typeCodeExact
      typedRename.substitution.targetContext
      typedRename.substitution.spine.targetContextCodeExact
      data.targetCode data.targetFormation)

theorem referenceRenamedTermTargetShapeExact
    (typedRename : TypedRenamingData referenceTheory.toPresentation)
    (data : RenamedTypedTermData typedRename) :
    referenceTypeShape data.target.type.code =
      referenceTypeShape data.targetTypeCode :=
  referenceTypeShape_transport
    (data.targetContextExact.contextCodeExact.symm.trans
      typedRename.substitution.spine.targetContextCodeExact)
    (typedTermAtContext_typeCodeExact
      typedRename.substitution.targetContext
      typedRename.substitution.spine.targetContextCodeExact
      data.targetTypeCode data.targetTypeFormation
      data.targetTermCode data.targetTyping)

theorem referenceSubstitutedTargetShapeExact
    (substitution : TypedSubstitution referenceTheory.toPresentation)
    (data : SubstitutedFormedTypeData substitution) :
    referenceTypeShape data.target.code =
      referenceTypeShape data.targetCode :=
  referenceTypeShape_transport
    (data.targetContextExact.contextCodeExact.symm.trans
      substitution.spine.targetContextCodeExact)
    (formedTypeAtContext_typeCodeExact substitution.targetContext
      substitution.spine.targetContextCodeExact
      data.targetCode data.targetFormation)

theorem referenceSubstitutedTermTargetShapeExact
    (substitution : TypedSubstitution referenceTheory.toPresentation)
    (data : SubstitutedTypedTermData substitution) :
    referenceTypeShape data.target.type.code =
      referenceTypeShape data.targetTypeCode :=
  referenceTypeShape_transport
    (data.targetContextExact.contextCodeExact.symm.trans
      substitution.spine.targetContextCodeExact)
    (typedTermAtContext_typeCodeExact substitution.targetContext
      substitution.spine.targetContextCodeExact
      data.targetTypeCode data.targetTypeFormation
      data.targetTermCode data.targetTyping)

def referenceInterpretationData :
    InterpretationData referenceTheory.toPresentation where
  ContextEnvironment := fun formed => referenceContextMeaning formed.code
  ContextFormation := fun _ => Unit
  TypeMeaningFamily := fun formed =>
    constantTotalSemanticFamily (referenceContextMeaning formed.context.code)
      (referenceShapeCarrier (referenceTypeShape formed.code))
  TypeFormation := fun _ => Unit
  TermRealization := fun _ _ _ => Unit
  SubstitutionRealization := fun _ _ _ => Unit
  contextCoherence := fun _left _right same =>
    ExactSemanticTransport.ofEquality
      (congrArg referenceContextMeaning same.contextCodeExact)
  contextCoherenceRefl := fun _ _ => ()
  contextCoherenceTrans := fun _ _ _ => ()
  contextCoherenceParallel := fun _ _ _ => ()
  emptySubstitutionRealization := fun _ _ => ⟨(), ()⟩
  extendSubstitutionRealization :=
    fun initial typeCode _ _ _ _ initialTarget _ componentValue _ =>
      let prefixTransport := ExactSemanticTransport.ofEquality
        (congrArg referenceContextMeaning
          initial.spine.targetContextCodeExact)
      let componentTransport := ExactTypeTransport.ofEquality
        (congrArg referenceShapeCarrier
          (referenceTypeShape_substitute
            (fun index => initial.code.termAt index) typeCode))
      ⟨(prefixTransport.forward initialTarget,
          componentTransport.forward componentValue), ()⟩
  substitutionRealizationFunctional := fun _ _ _ _ _ _ => ()
  typeCoherence := referenceTypeCoherence
  typeCoherenceRefl := fun _ _ _ => ()
  typeCoherenceSquare := fun _ _ _ _ _ _ => ()
  typeCoherenceEnvironmentNatural := fun _ _ _ _ _ _ _ => ()
  typeCoherenceInverse := fun _ _ _ _ _ => ()
  termRealizationFunctional := fun _ _ _ _ _ _ => ()
  termRealizationReindex := fun left right same environment leftValue _ =>
    let transport := referenceTypeCoherence left.type right.type
      ⟨same.contextExact, same.typeCodeExact⟩ environment
    ⟨transport.forward leftValue, (), ()⟩
  substitutionCoherence := fun _ _ _ _ _ _ _ _ => ()
  substitutionRealizationReindex :=
    fun _ _ same _ leftTarget _ =>
      let transport := ExactSemanticTransport.ofEquality
        (congrArg referenceContextMeaning
          same.targetExact.contextCodeExact)
      ⟨transport.forward leftTarget, (), ()⟩
  termRealizationRespectsEnvironment :=
    fun _ _ _ _ value _ => ⟨value, (), ()⟩
  termRealizationRespectsValue := fun _ _ _ _ _ _ => ()
  substitutionRealizationRespectsEnvironment :=
    fun _ _ _ _ target _ => ⟨target, (), ()⟩
  substitutionRealizationRespectsTarget := fun _ _ _ _ _ _ => ()

def referenceInterpretationStructuralLaws :
    InterpretationStructuralLaws referenceInterpretationData where
  renameTypeExact := fun typedRename data _ _ _ =>
    ExactSemanticTransport.ofEquality
      (congrArg referenceShapeMeaning
        ((referenceRenamedTargetShapeExact typedRename data).trans
          (referenceTypeShape_rename
            (fun index => typedRename.code.termAt index)
            data.targetCode).symm))
  renameTypeRespectsSameData :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ()
  renameTermExact := fun typedRename data _ _ _ targetValue _ =>
    let transport := ExactSemanticTransport.ofEquality
      (congrArg referenceShapeMeaning
        ((referenceRenamedTermTargetShapeExact typedRename data).trans
          (referenceTypeShape_rename
            (fun index => typedRename.code.termAt index)
            data.targetTypeCode).symm))
    ⟨transport, transport.forward targetValue, (), ()⟩
  substituteTypeExact := fun substitution data _ _ _ =>
    ExactSemanticTransport.ofEquality
      (congrArg referenceShapeMeaning
        ((referenceSubstitutedTargetShapeExact substitution data).trans
          (referenceTypeShape_substitute
            (fun index => substitution.code.termAt index)
            data.targetCode).symm))
  substituteTypeRespectsSameData :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ()
  substituteTermExact := fun substitution data _ _ _ targetValue _ =>
    let transport := ExactSemanticTransport.ofEquality
      (congrArg referenceShapeMeaning
        ((referenceSubstitutedTermTargetShapeExact substitution data).trans
          (referenceTypeShape_substitute
            (fun index => substitution.code.termAt index)
            data.targetTypeCode).symm))
    ⟨transport, transport.forward targetValue, (), ()⟩
  substitutionCompositionExact := fun _ _ _ _ _ _ _ _ => ()

def referenceInterpretation : Interpretation referenceTheory.toPresentation where
  toInterpretationData := referenceInterpretationData
  structuralLaws := referenceInterpretationStructuralLaws

def referenceLookupValue :
    {scope : Nat} →
    (context : Context referenceSignature scope) →
    referenceContextCarrier context →
    (index : Fin scope) →
      referenceShapeCarrier
        (referenceTypeShape (context.lookupType index))
  | _, .empty, _, index => Fin.elim0 index
  | _, .extend _initial latest, environment, ⟨0, _⟩ =>
      let transport := ExactTypeTransport.ofEquality
        (congrArg referenceShapeCarrier
          (referenceTypeShape_rename weakenRenaming latest).symm)
      transport.forward environment.2
  | _, .extend initial _latest, environment, ⟨index + 1, bound⟩ =>
      let priorIndex : Fin _ :=
        ⟨index, Nat.lt_of_succ_lt_succ bound⟩
      let priorValue :=
        referenceLookupValue initial environment.1 priorIndex
      let transport := ExactTypeTransport.ofEquality
        (congrArg referenceShapeCarrier
          (referenceTypeShape_rename weakenRenaming
            (initial.lookupType priorIndex)).symm)
      transport.forward priorValue

def ReferenceTypeShapeValidity
    (judgment : RawJudgment referenceSignature) : Prop :=
  ∀ (context : RawContextCode referenceSignature)
      (left right : RawTypeCode referenceSignature context),
    judgment = .equalType context left right →
      referenceTypeShape left = referenceTypeShape right

def ReferenceTypeShapeValidities :
    List (RawJudgment referenceSignature) → Prop
  | [] => True
  | judgment :: remaining =>
      ReferenceTypeShapeValidity judgment ∧
        ReferenceTypeShapeValidities remaining

theorem referenceTypeShapeValidityOfRule
    (rule : referenceTheory.toPresentation.Rule) :
    ReferenceTypeShapeValidities
        (referenceTheory.toPresentation.ruleSystem.premises rule) →
      ReferenceTypeShapeValidity
        (referenceTheory.toPresentation.ruleSystem.conclusion rule) :=
  match rule with
  | ⟨RawRuleCode.beta _, _⟩ => fun _ _ _ _ exact => by cases exact
  | ⟨RawRuleCode.nonBeta code, _⟩ =>
      match code with
      | .emptyContextFormation => fun _ _ _ _ exact => by cases exact
      | .extendContextFormation _ _ => fun _ _ _ _ exact => by cases exact
      | .baseTypeFormation _ _ => fun _ _ _ _ exact => by cases exact
      | .familyTypeFormation _ _ _ => fun _ _ _ _ exact => by cases exact
      | .piTypeFormation _ _ _ => fun _ _ _ _ exact => by cases exact
      | .variableTyping _ _ => fun _ _ _ _ exact => by cases exact
      | .abstractionTyping _ _ _ _ => fun _ _ _ _ exact => by cases exact
      | .applicationTyping _ _ _ _ _ => fun _ _ _ _ exact => by cases exact
      | .substitutionTyping _ _ _ _ _ => fun _ _ _ _ exact => by cases exact
      | .piCongruence _ domain _ _ => fun consequences _ _ _ exact => by
          cases exact
          exact congrArg (ReferenceTypeShape.pi (referenceTypeShape domain))
            (consequences.2.2.2.1 _ _ _ rfl)
      | .abstractionCongruence _ _ _ _ _ =>
          fun _ _ _ _ exact => by cases exact
      | .applicationCongruence _ _ _ _ _ _ =>
          fun _ _ _ _ exact => by cases exact
      | .typeReflexivity _ _ => fun _ _ _ _ exact => by cases exact; rfl
      | .termReflexivity _ _ _ => fun _ _ _ _ exact => by cases exact
      | .typeSymmetry _ _ _ => fun consequences _ _ _ exact => by
          cases exact
          exact (consequences.2.2.1 _ _ _ rfl).symm
      | .termSymmetry _ _ _ _ => fun _ _ _ _ exact => by cases exact
      | .typeTransitivity _ _ _ _ => fun consequences _ _ _ exact => by
          cases exact
          exact (consequences.2.2.1 _ _ _ rfl).trans
            (consequences.2.2.2.1 _ _ _ rfl)
      | .termTransitivity _ _ _ _ _ => fun _ _ _ _ exact => by cases exact
      | .conversion _ _ _ _ => fun _ _ _ _ exact => by cases exact

theorem referenceTypeShapeValidityOfDerivation
    {judgment : RawJudgment referenceSignature}
    (derivation : referenceTheory.toPresentation.Derivation judgment) :
    ReferenceTypeShapeValidity judgment :=
  CheckedRuleSystem.Derivation.rec
    (motive_1 := fun judgments _ => ReferenceTypeShapeValidities judgments)
    (motive_2 := fun conclusion _ => ReferenceTypeShapeValidity conclusion)
    True.intro
    (fun _ _ headValidity tailValidities =>
      And.intro headValidity tailValidities)
    (fun rule _ premiseValidities =>
      referenceTypeShapeValidityOfRule rule premiseValidities)
    derivation

theorem referenceEqualTypeShapeExact
    {context : RawContextCode referenceSignature}
    {left right : RawTypeCode referenceSignature context}
    (derivation : referenceTheory.toPresentation.Derivation
      (.equalType context left right)) :
    referenceTypeShape left = referenceTypeShape right :=
  referenceTypeShapeValidityOfDerivation derivation context left right rfl

def referenceTypeEqualitySatisfaction
    {context : RawContextCode referenceSignature}
    {left right : RawTypeCode referenceSignature context}
    (derivation : referenceTheory.toPresentation.Derivation
      (.equalType context left right)) :
    TypeEqualitySatisfaction referenceInterpretation
      (equalTypes derivation) :=
  typeEqualitySatisfactionOfForwardNatural referenceInterpretation
    (equalTypes derivation)
    (fun _ => ExactSemanticTransport.ofEquality
      (congrArg referenceShapeMeaning
        (referenceEqualTypeShapeExact derivation)))
    (fun _ _ => ())

def referenceEqualTypeDerivationSatisfaction
    {context : RawContextCode referenceSignature}
    {left right : RawTypeCode referenceSignature context}
    (derivation : referenceTheory.toPresentation.Derivation
      (.equalType context left right)) :
    DerivationSatisfaction referenceInterpretation derivation := by
  change TypeEqualitySatisfaction referenceInterpretation
    (equalTypes derivation)
  exact referenceTypeEqualitySatisfaction derivation

def referenceSatisfactionLeftOfAppend :
    {left right : List referenceTheory.toPresentation.Judgment} →
    (derivations : referenceTheory.toPresentation.DerivationList
      (left ++ right)) →
    SatisfactionDerivationList referenceInterpretation derivations →
      SatisfactionDerivationList referenceInterpretation
        (CheckedRuleSystem.DerivationList.leftOfAppend
          (system := referenceTheory.toPresentation.ruleSystem) derivations)
  | [], _, _, _ => ⟨()⟩
  | _ :: _, _, .cons _ tail, satisfaction =>
      (satisfaction.1,
        referenceSatisfactionLeftOfAppend tail satisfaction.2)

def referenceSatisfactionRightOfAppend :
    {left right : List referenceTheory.toPresentation.Judgment} →
    (derivations : referenceTheory.toPresentation.DerivationList
      (left ++ right)) →
    SatisfactionDerivationList referenceInterpretation derivations →
      SatisfactionDerivationList referenceInterpretation
        (CheckedRuleSystem.DerivationList.rightOfAppend
          (system := referenceTheory.toPresentation.ruleSystem) derivations)
  | [], _, _, satisfaction => satisfaction
  | _ :: _, _, .cons _ tail, satisfaction =>
      referenceSatisfactionRightOfAppend tail satisfaction.2

def referenceLastSatisfaction
    {initialJudgments : List referenceTheory.toPresentation.Judgment}
    {last : referenceTheory.toPresentation.Judgment}
    (derivations : referenceTheory.toPresentation.DerivationList
      (initialJudgments ++ [last])) :
    SatisfactionDerivationList referenceInterpretation derivations →
      Σ derivation : referenceTheory.toPresentation.Derivation last,
        DerivationSatisfaction referenceInterpretation derivation :=
  match initialJudgments, derivations with
  | [], .cons lastDerivation .nil => fun satisfaction =>
      ⟨lastDerivation, satisfaction.1⟩
  | _ :: tail, .cons _ remaining => fun satisfaction =>
      referenceLastSatisfaction remaining satisfaction.2

def referenceSubstitutionTarget
    {source target : RawContextCode referenceSignature}
    (substitution : RawSubstitutionCode referenceSignature source target)
    (derivations : referenceTheory.toPresentation.DerivationList
      (substitutionTypingPremises source substitution))
    (satisfaction :
      SatisfactionDerivationList referenceInterpretation derivations)
    (sourceEnvironment : (referenceContextMeaning source).Carrier) :
    (referenceContextMeaning target).Carrier :=
  match substitution with
  | .empty => ()
  | .extend initial type term =>
      let initialDerivations :=
        CheckedRuleSystem.DerivationList.leftOfAppend
          (system := referenceTheory.toPresentation.ruleSystem) derivations
      let initialSatisfaction :=
        referenceSatisfactionLeftOfAppend derivations satisfaction
      let componentReceipt :=
        referenceLastSatisfaction derivations satisfaction
      let initialTarget :=
        referenceSubstitutionTarget initial initialDerivations
          initialSatisfaction sourceEnvironment
      let componentValue := (componentReceipt.2 sourceEnvironment).1
      let componentTransport := ExactTypeTransport.ofEquality
        (congrArg referenceShapeCarrier
          (referenceTypeShape_substitute
            (fun index => initial.termAt index) type))
      (initialTarget, componentTransport.forward componentValue)

def referenceRuleSound
    (rule : referenceTheory.toPresentation.Rule)
    (premises : referenceTheory.toPresentation.DerivationList
      (referenceTheory.toPresentation.ruleSystem.premises rule)) :
    SatisfactionDerivationList referenceInterpretation premises →
      DerivationSatisfaction referenceInterpretation
        (CheckedRuleSystem.Derivation.apply rule premises) :=
  match rule, premises with
  | ⟨RawRuleCode.beta payload, accepted⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
      fun satisfaction environment =>
        let left := satisfaction.1 environment
        let right := satisfaction.2.1 environment
        ⟨left.1, right.1, (), (), ()⟩
  | ⟨RawRuleCode.nonBeta .emptyContextFormation, _⟩, .nil =>
      fun _ => ()
  | ⟨RawRuleCode.nonBeta (.extendContextFormation _ _), _⟩,
      .cons _ (.cons _ .nil) => fun _ => ()
  | ⟨RawRuleCode.nonBeta (.baseTypeFormation _ _), _⟩,
      .cons _ .nil => fun _ => ()
  | ⟨RawRuleCode.nonBeta (.familyTypeFormation _ _ _), _⟩, _ =>
      fun _ => ()
  | ⟨RawRuleCode.nonBeta (.piTypeFormation _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ .nil)) => fun _ => ()
  | ⟨RawRuleCode.nonBeta (.variableTyping context index), _⟩,
      .cons _ (.cons _ .nil) => fun _ environment =>
        ⟨referenceLookupValue context environment index, ()⟩
  | ⟨RawRuleCode.nonBeta (.abstractionTyping _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
      fun satisfaction environment =>
        let body := satisfaction.2.2.2.1
        ⟨fun argument => (body (environment, argument)).1, ()⟩
  | ⟨RawRuleCode.nonBeta
      (.applicationTyping _ _ argument _ codomain), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
      fun satisfaction environment =>
        let functionValue := (satisfaction.2.2.1 environment).1
        let argumentValue := (satisfaction.2.2.2.1 environment).1
        let rawResult := functionValue argumentValue
        let resultTransport := ExactTypeTransport.ofEquality
          (congrArg referenceShapeCarrier
            (referenceTypeShape_substitute
              (instantiateTop argument) codomain).symm)
        ⟨resultTransport.forward rawResult, ()⟩
  | ⟨RawRuleCode.nonBeta
      (.substitutionTyping _ _ substitution _ type), _⟩,
      .cons _ (.cons _ (.cons _ substitutionPremises)) =>
      fun satisfaction sourceEnvironment =>
        let targetTerm := satisfaction.2.2.1
        let targetEnvironment :=
          referenceSubstitutionTarget substitution substitutionPremises
            satisfaction.2.2.2 sourceEnvironment
        let targetValue := (targetTerm targetEnvironment).1
        let valueTransport := ExactTypeTransport.ofEquality
          (congrArg referenceShapeCarrier
            (referenceTypeShape_substitute
              (fun index => substitution.termAt index) type).symm)
        ⟨valueTransport.forward targetValue, ()⟩
  | ⟨RawRuleCode.nonBeta
      (.piCongruence context domain left right), accepted⟩,
      .cons first (.cons second (.cons third (.cons fourth .nil))) =>
      fun _ =>
        let derivation : referenceTheory.toPresentation.Derivation
            (.equalType (rawContextCode context)
              (.pi domain left) (.pi domain right)) :=
          CheckedRuleSystem.Derivation.apply
            (system := referenceTheory.toPresentation.ruleSystem)
            ⟨RawRuleCode.nonBeta
            (.piCongruence context domain left right), accepted⟩
            (.cons first (.cons second (.cons third (.cons fourth .nil))))
        by
          simpa only [derivation, referenceTheory,
            FinitaryContextualTheory.ofSignature,
            FinitaryContextualTheory.toPresentation,
            FinitaryContextualTheory.ruleSystem, rawRuleSystem,
            CheckedRuleSystem.conclusion, rawRuleConclusion,
            rawNonBetaRuleConclusion] using
            referenceEqualTypeDerivationSatisfaction derivation
  | ⟨RawRuleCode.nonBeta (.abstractionCongruence _ _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ .nil)) => fun satisfaction environment =>
        let left := satisfaction.1 environment
        let right := satisfaction.2.1 environment
        ⟨left.1, right.1, (), (), ()⟩
  | ⟨RawRuleCode.nonBeta (.applicationCongruence _ _ _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
      fun satisfaction environment =>
        let left := satisfaction.1 environment
        let right := satisfaction.2.1 environment
        ⟨left.1, right.1, (), (), ()⟩
  | ⟨RawRuleCode.nonBeta (.typeReflexivity context type), accepted⟩,
      .cons premise .nil => fun _ =>
        let derivation : referenceTheory.toPresentation.Derivation
            (.equalType (rawContextCode context) type type) :=
          CheckedRuleSystem.Derivation.apply
            (system := referenceTheory.toPresentation.ruleSystem)
            ⟨RawRuleCode.nonBeta (.typeReflexivity context type), accepted⟩
            (.cons premise .nil)
        by
          simpa only [derivation, referenceTheory,
            FinitaryContextualTheory.ofSignature,
            FinitaryContextualTheory.toPresentation,
            FinitaryContextualTheory.ruleSystem, rawRuleSystem,
            CheckedRuleSystem.conclusion, rawRuleConclusion,
            rawNonBetaRuleConclusion] using
            referenceEqualTypeDerivationSatisfaction derivation
  | ⟨RawRuleCode.nonBeta (.termReflexivity _ _ _), _⟩,
      .cons _ .nil => fun satisfaction environment =>
        let value := satisfaction.1 environment
        ⟨value.1, value.1, (), (), ()⟩
  | ⟨RawRuleCode.nonBeta (.typeSymmetry context left right), accepted⟩,
      .cons first (.cons second (.cons exact .nil)) => fun _ =>
        let derivation : referenceTheory.toPresentation.Derivation
            (.equalType (rawContextCode context) right left) :=
          CheckedRuleSystem.Derivation.apply
            (system := referenceTheory.toPresentation.ruleSystem)
            ⟨RawRuleCode.nonBeta (.typeSymmetry context left right), accepted⟩
            (.cons first (.cons second (.cons exact .nil)))
        by
          simpa only [derivation, referenceTheory,
            FinitaryContextualTheory.ofSignature,
            FinitaryContextualTheory.toPresentation,
            FinitaryContextualTheory.ruleSystem, rawRuleSystem,
            CheckedRuleSystem.conclusion, rawRuleConclusion,
            rawNonBetaRuleConclusion] using
            referenceEqualTypeDerivationSatisfaction derivation
  | ⟨RawRuleCode.nonBeta (.termSymmetry _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ .nil)) => fun satisfaction environment =>
        let exact := satisfaction.2.2.1 environment
        ⟨exact.2.1, exact.1, (), (), ()⟩
  | ⟨RawRuleCode.nonBeta
      (.typeTransitivity context left middle right), accepted⟩,
      .cons first (.cons second (.cons third (.cons fourth .nil))) => fun _ => by
        let derivation :=
          CheckedRuleSystem.Derivation.apply
            (system := referenceTheory.toPresentation.ruleSystem)
            ⟨RawRuleCode.nonBeta
            (.typeTransitivity context left middle right), accepted⟩
            (.cons first (.cons second (.cons third (.cons fourth .nil))))
        simpa only [derivation, referenceTheory,
          FinitaryContextualTheory.ofSignature,
          FinitaryContextualTheory.toPresentation,
          FinitaryContextualTheory.ruleSystem, rawRuleSystem,
          CheckedRuleSystem.conclusion, rawRuleConclusion,
          rawNonBetaRuleConclusion] using
          referenceEqualTypeDerivationSatisfaction derivation
  | ⟨RawRuleCode.nonBeta (.termTransitivity _ _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
      fun satisfaction environment =>
        let first := satisfaction.2.2.1 environment
        let second := satisfaction.2.2.2.1 environment
        ⟨first.1, second.2.1, (), (), ()⟩
  | ⟨RawRuleCode.nonBeta (.conversion _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
      fun satisfaction environment =>
        let source := satisfaction.2.2.1 environment
        let equality := satisfaction.2.2.2.1
        let transported := (equality.transportAt environment).forward source.1
        ⟨transported, ()⟩

def referenceRuleSoundRespectsAgreement
    (rule : referenceTheory.toPresentation.Rule)
    (premises : referenceTheory.toPresentation.DerivationList
      (referenceTheory.toPresentation.ruleSystem.premises rule))
    (first second :
      SatisfactionDerivationList referenceInterpretation premises) :
    DerivationSatisfactionRuleAgreement referenceInterpretation
      (CheckedRuleSystem.Derivation.apply rule premises)
      (referenceRuleSound rule premises first)
      (referenceRuleSound rule premises second) :=
  match rule, premises with
  | ⟨RawRuleCode.beta _, _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
        fun _ => ⟨(), ()⟩
  | ⟨RawRuleCode.nonBeta .emptyContextFormation, _⟩, .nil =>
      .reflexive
  | ⟨RawRuleCode.nonBeta (.extendContextFormation _ _), _⟩,
      .cons _ (.cons _ .nil) => .reflexive
  | ⟨RawRuleCode.nonBeta (.baseTypeFormation _ _), _⟩,
      .cons _ .nil => .reflexive
  | ⟨RawRuleCode.nonBeta (.familyTypeFormation _ _ _), _⟩, _ =>
      .reflexive
  | ⟨RawRuleCode.nonBeta (.piTypeFormation _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ .nil)) => .reflexive
  | ⟨RawRuleCode.nonBeta (.variableTyping _ _), _⟩,
      .cons _ (.cons _ .nil) => fun _ => ()
  | ⟨RawRuleCode.nonBeta (.abstractionTyping _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => fun _ => ()
  | ⟨RawRuleCode.nonBeta (.applicationTyping _ _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => fun _ => ()
  | ⟨RawRuleCode.nonBeta (.substitutionTyping _ _ _ _ _), _⟩, _ =>
      fun _ => ()
  | ⟨RawRuleCode.nonBeta (.piCongruence _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => .reflexive
  | ⟨RawRuleCode.nonBeta (.abstractionCongruence _ _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ .nil)) => fun _ => ⟨(), ()⟩
  | ⟨RawRuleCode.nonBeta (.applicationCongruence _ _ _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => fun _ => ⟨(), ()⟩
  | ⟨RawRuleCode.nonBeta (.typeReflexivity _ _), _⟩,
      .cons _ .nil => .reflexive
  | ⟨RawRuleCode.nonBeta (.termReflexivity _ _ _), _⟩,
      .cons _ .nil => fun _ => ⟨(), ()⟩
  | ⟨RawRuleCode.nonBeta (.typeSymmetry _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ .nil)) => .reflexive
  | ⟨RawRuleCode.nonBeta (.termSymmetry _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ .nil)) => fun _ => ⟨(), ()⟩
  | ⟨RawRuleCode.nonBeta (.typeTransitivity _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => .reflexive
  | ⟨RawRuleCode.nonBeta (.termTransitivity _ _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => fun _ => ⟨(), ()⟩
  | ⟨RawRuleCode.nonBeta (.conversion _ _ _ _), _⟩,
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => fun _ => ()

def referenceModelSatisfaction :
    ModelSatisfaction referenceInterpretation where
  ruleSound := referenceRuleSound
  ruleSoundRespectsAgreement := referenceRuleSoundRespectsAgreement

def referenceModel : Model referenceTheory.toPresentation where
  interpretation := referenceInterpretation
  satisfaction := referenceModelSatisfaction

def referenceClosedBaseType :
    RawType referenceSignature 0 :=
  .base referenceBaseSymbol

def referenceClosedIdentity :
    RawTerm referenceSignature 0 :=
  .abstraction referenceClosedBaseType (.var ⟨0, Nat.zero_lt_succ 0⟩)

def referenceImpossibleJudgment :
    referenceTheory.toPresentation.Judgment :=
  .hasType (rawContextCode (.empty : Context referenceSignature 0))
    referenceClosedIdentity referenceClosedBaseType

def referenceSemanticImpossibility :
    SemanticallyImpossible referenceModel referenceImpossibleJudgment :=
  fun _derivation satisfaction => (satisfaction ()).1.elim

def referenceRelativeNontriviality :=
  relativeNontriviality referenceTheory referenceModel
    referenceSemanticImpossibility

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.totalSemanticObject
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.constantTotalSemanticFamily
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.ReferenceTypeShape
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeShape
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceShapeCarrier
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceShapeMeaning
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeMeaning
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeShape_rename
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeShape_substitute
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextCarrier
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEmptyContextSyntaxCode
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEmptyContextSyntaxCodeExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEmptyContextCarrier
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextMeaning
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.ReferencePackedType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referencePackedTypeShape
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeShape_transport
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeCoherence
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRenamedTargetShapeExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRenamedTermTargetShapeExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSubstitutedTargetShapeExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSubstitutedTermTargetShapeExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceInterpretationData
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceInterpretationStructuralLaws
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceInterpretation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLookupValue
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.ReferenceTypeShapeValidity
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.ReferenceTypeShapeValidities
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeShapeValidityOfRule
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeShapeValidityOfDerivation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEqualTypeShapeExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTypeEqualitySatisfaction
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEqualTypeDerivationSatisfaction
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSatisfactionLeftOfAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSatisfactionRightOfAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLastSatisfaction
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSubstitutionTarget
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRuleSound
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRuleSoundRespectsAgreement
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceModelSatisfaction
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceModel
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceClosedBaseType
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceClosedIdentity
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceImpossibleJudgment
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSemanticImpossibility
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRelativeNontriviality
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
