import ConstitutiveCircularity.Theory.Construction.ConstitutiveTheory
import ConstitutiveCircularity.Theory.Contextual.ContextualTheoryMorphism

/-!
# Canonical constitutive enrichment

The enrichment maps a source presentation into its calculated constitutive
target.  The reverse contextual morphism exposes the exact source carried by
every target judgment and rule.  Functorial action between two constitutive
targets is then obtained only by composing those canonical maps with the
received source morphism.
-/

def encodeJudgment (theory : FinitaryContextualTheory) :
    theory.toPresentation.Judgment →
      (constitute theory).presentation.Judgment :=
  ConstitutiveJudgment.encoded

abbrev encodeMorphism (theory : FinitaryContextualTheory) :
    TheoryMorphism theory.toPresentation.ruleSystem
      (constitute theory).presentation.ruleSystem :=
  constitutiveEncodeMorphism theory

def encodeDerivation
    {theory : FinitaryContextualTheory}
    {judgment : theory.toPresentation.Judgment}
    (derivation : theory.toPresentation.Derivation judgment) :
    (constitute theory).presentation.Derivation
      (encodeJudgment theory judgment) :=
  (encodeMorphism theory).mapDerivation derivation

theorem constitutiveEncodeInversionNatural
    {theory : FinitaryContextualTheory}
    {input output : RawJudgment theory.signature}
    (inversion : theory.ruleSystem.Derivation input →
      theory.ruleSystem.Derivation output)
    (derivation : theory.ruleSystem.Derivation input) :
    (constitutiveEncodeMorphism theory).mapDerivation
        (inversion derivation) =
      (constitutiveEncodeMorphism theory).mapDerivation
        (inversion
          ((constitutiveDecodeMorphism theory).mapDerivation
            ((constitutiveEncodeMorphism theory).mapDerivation
              derivation))) := by
  exact congrArg (constitutiveEncodeMorphism theory).mapDerivation
    (congrArg inversion
      (constitutiveSourceDerivationRoundTrip derivation).symm)

theorem constitutiveDecodeInversionNatural
    {theory : FinitaryContextualTheory}
    {input output : RawJudgment theory.signature}
    (inversion : theory.ruleSystem.Derivation input →
      theory.ruleSystem.Derivation output)
    (derivation :
      (constitutiveRuleSystem theory).Derivation (.encoded input)) :
    (constitutiveDecodeMorphism theory).mapDerivation
        ((constitutiveEncodeMorphism theory).mapDerivation
          (inversion
            ((constitutiveDecodeMorphism theory).mapDerivation derivation))) =
      inversion
        ((constitutiveDecodeMorphism theory).mapDerivation derivation) :=
  constitutiveSourceDerivationRoundTrip
    (inversion ((constitutiveDecodeMorphism theory).mapDerivation derivation))

def constitutiveContextualMorphism (theory : FinitaryContextualTheory) :
    ContextualTheoryMorphism theory.toPresentation
      (constitute theory).presentation where
  mapContext := id
  mapType := id
  mapTerm := id
  mapRenaming := id
  mapSubstitution := id
  mapRawRuleCode := ConstitutiveRawRuleCode.formed
  toTheoryMorphism := constitutiveEncodeMorphism theory
  acceptedRuleCodeExact := fun _ => rfl
  contextualLaws := {
    emptyContextExact := rfl
    extendContextExact := fun _ _ => rfl
    renamingAsSubstitutionExact := fun _ => rfl
    emptySubstitutionExact := fun _ => .rfl
    identitySubstitutionExact := fun _ => rfl
    composeSubstitutionExact := fun _ _ => rfl
    extendSubstitutionExact := fun _ _ _ => .rfl
    renameTypeExact := fun _ _ => .rfl
    renameTermExact := fun _ _ => .rfl
    substituteTypeExact := fun _ _ => .rfl
    substituteTermExact := fun _ _ => .rfl
    substitutionViewNatural := fun _ view => view
    substitutionTypingNatural := fun _ => rfl
    judgmentViewNatural := fun _ view => by
      cases view <;> constructor
    wellFormedContextExact := fun _ => rfl
    wellFormedTypeExact := fun _ _ => rfl
    typingPreserved := fun _ _ _ => rfl
    typeEqualityPreserved := fun _ _ _ => rfl
    termEqualityPreserved := fun _ _ _ _ => rfl
    wellFormedContextOfTypeNatural := fun derivation =>
      constitutiveEncodeInversionNatural
        theory.formationInversion.wellFormedContextOfType derivation
    wellFormedContextOfTypingNatural := fun derivation =>
      constitutiveEncodeInversionNatural
        theory.formationInversion.wellFormedContextOfTyping derivation
    wellFormedTypeOfTypingNatural := fun derivation =>
      constitutiveEncodeInversionNatural
        theory.formationInversion.wellFormedTypeOfTyping derivation
    leftTypeFormationOfEqualityNatural := fun derivation =>
      constitutiveEncodeInversionNatural
        theory.formationInversion.leftTypeFormationOfEquality derivation
    rightTypeFormationOfEqualityNatural := fun derivation =>
      constitutiveEncodeInversionNatural
        theory.formationInversion.rightTypeFormationOfEquality derivation
    leftTypingOfTermEqualityNatural := fun derivation =>
      constitutiveEncodeInversionNatural
        theory.formationInversion.leftTypingOfTermEquality derivation
    rightTypingOfTermEqualityNatural := fun derivation =>
      constitutiveEncodeInversionNatural
        theory.formationInversion.rightTypingOfTermEquality derivation
    extensionTypeFormationOfContextNatural := fun derivation =>
      constitutiveEncodeInversionNatural
        theory.formationInversion.extensionTypeFormationOfContext derivation
  }

def constitutiveDecodeContextualMorphism
    (theory : FinitaryContextualTheory) :
    ContextualTheoryMorphism (constitute theory).presentation
      theory.toPresentation where
  mapContext := id
  mapType := id
  mapTerm := id
  mapRenaming := id
  mapSubstitution := id
  mapRawRuleCode := fun code => match code with
    | .formed source => source
  toTheoryMorphism := constitutiveDecodeMorphism theory
  acceptedRuleCodeExact := fun rule => by
    rcases rule with ⟨⟨code⟩, accepted⟩
    rfl
  contextualLaws := {
    emptyContextExact := rfl
    extendContextExact := fun _ _ => rfl
    renamingAsSubstitutionExact := fun _ => rfl
    emptySubstitutionExact := fun _ => .rfl
    identitySubstitutionExact := fun _ => rfl
    composeSubstitutionExact := fun _ _ => rfl
    extendSubstitutionExact := fun _ _ _ => .rfl
    renameTypeExact := fun _ _ => .rfl
    renameTermExact := fun _ _ => .rfl
    substituteTypeExact := fun _ _ => .rfl
    substituteTermExact := fun _ _ => .rfl
    substitutionViewNatural := fun _ view => view
    substitutionTypingNatural := fun substitution =>
      decodeEncodedConstitutiveJudgmentList
        (theory.substitutionTyping.expectedSubstitutionTypingPremises
          substitution)
    judgmentViewNatural := fun _ view => by
      cases view <;> constructor
    wellFormedContextExact := fun _ => rfl
    wellFormedTypeExact := fun _ _ => rfl
    typingPreserved := fun _ _ _ => rfl
    typeEqualityPreserved := fun _ _ _ => rfl
    termEqualityPreserved := fun _ _ _ _ => rfl
    wellFormedContextOfTypeNatural := fun derivation =>
      constitutiveDecodeInversionNatural
        theory.formationInversion.wellFormedContextOfType derivation
    wellFormedContextOfTypingNatural := fun derivation =>
      constitutiveDecodeInversionNatural
        theory.formationInversion.wellFormedContextOfTyping derivation
    wellFormedTypeOfTypingNatural := fun derivation =>
      constitutiveDecodeInversionNatural
        theory.formationInversion.wellFormedTypeOfTyping derivation
    leftTypeFormationOfEqualityNatural := fun derivation =>
      constitutiveDecodeInversionNatural
        theory.formationInversion.leftTypeFormationOfEquality derivation
    rightTypeFormationOfEqualityNatural := fun derivation =>
      constitutiveDecodeInversionNatural
        theory.formationInversion.rightTypeFormationOfEquality derivation
    leftTypingOfTermEqualityNatural := fun derivation =>
      constitutiveDecodeInversionNatural
        theory.formationInversion.leftTypingOfTermEquality derivation
    rightTypingOfTermEqualityNatural := fun derivation =>
      constitutiveDecodeInversionNatural
        theory.formationInversion.rightTypingOfTermEquality derivation
    extensionTypeFormationOfContextNatural := fun derivation =>
      constitutiveDecodeInversionNatural
        theory.formationInversion.extensionTypeFormationOfContext derivation
  }

mutual
  def liftConstitutiveRawDerivationCode
      {theory : FinitaryContextualTheory} :
      theory.ruleSystem.RawDerivationCode →
        (constitutiveRuleSystem theory).RawDerivationCode
    | .apply rule children =>
        .apply (.formed rule)
          (liftConstitutiveRawDerivationCodeList children)

  def liftConstitutiveRawDerivationCodeList
      {theory : FinitaryContextualTheory} :
      List theory.ruleSystem.RawDerivationCode →
        List (constitutiveRuleSystem theory).RawDerivationCode
    | [] => []
    | head :: tail =>
        liftConstitutiveRawDerivationCode head ::
          liftConstitutiveRawDerivationCodeList tail
end

mutual
  def stripConstitutiveRawDerivationCode
      {theory : FinitaryContextualTheory} :
      (constitutiveRuleSystem theory).RawDerivationCode →
        theory.ruleSystem.RawDerivationCode
    | .apply (.formed rule) children =>
        .apply rule (stripConstitutiveRawDerivationCodeList children)

  def stripConstitutiveRawDerivationCodeList
      {theory : FinitaryContextualTheory} :
      List (constitutiveRuleSystem theory).RawDerivationCode →
        List theory.ruleSystem.RawDerivationCode
    | [] => []
    | head :: tail =>
        stripConstitutiveRawDerivationCode head ::
          stripConstitutiveRawDerivationCodeList tail
end

theorem liftConstitutiveRawDerivationCodeListExact
    {theory : FinitaryContextualTheory}
    (codes : List theory.ruleSystem.RawDerivationCode) :
    liftConstitutiveRawDerivationCodeList codes =
      codes.map liftConstitutiveRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg
        (List.cons (liftConstitutiveRawDerivationCode head))
        inductionHypothesis

theorem stripLiftConstitutiveRawDerivationCode
    {theory : FinitaryContextualTheory}
    (code : theory.ruleSystem.RawDerivationCode) :
    stripConstitutiveRawDerivationCode
        (liftConstitutiveRawDerivationCode code) = code := by
  refine CheckedRuleSystem.RawDerivationCode.rec
    (motive_1 := fun oneCode =>
      stripConstitutiveRawDerivationCode
          (liftConstitutiveRawDerivationCode oneCode) = oneCode)
    (motive_2 := fun codes =>
      stripConstitutiveRawDerivationCodeList
          (liftConstitutiveRawDerivationCodeList codes) = codes)
    ?_ ?_ ?_ code
  · intro rule children childrenExact
    exact congrArg (CheckedRuleSystem.RawDerivationCode.apply rule)
      childrenExact
  · rfl
  · intro head tail headExact tailExact
    exact TheoryMorphism.listConsExact headExact tailExact

theorem liftStripConstitutiveRawDerivationCode
    {theory : FinitaryContextualTheory}
    (code : (constitutiveRuleSystem theory).RawDerivationCode) :
    liftConstitutiveRawDerivationCode
        (stripConstitutiveRawDerivationCode code) = code := by
  refine CheckedRuleSystem.RawDerivationCode.rec
    (motive_1 := fun oneCode =>
      liftConstitutiveRawDerivationCode
          (stripConstitutiveRawDerivationCode oneCode) = oneCode)
    (motive_2 := fun codes =>
      liftConstitutiveRawDerivationCodeList
          (stripConstitutiveRawDerivationCodeList codes) = codes)
    ?_ ?_ ?_ code
  · intro rule children childrenExact
    rcases rule with ⟨sourceRule⟩
    exact congrArg
      (CheckedRuleSystem.RawDerivationCode.apply
        (ConstitutiveRawRuleCode.formed sourceRule)) childrenExact
  · rfl
  · intro head tail headExact tailExact
    exact TheoryMorphism.listConsExact headExact tailExact

theorem encodeDerivationCode_transport
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    {left right : Judgment} (exact : left = right)
    (derivation : system.Derivation left) :
    system.encodeDerivationCode
        (TheoryMorphism.transportDerivation exact derivation) =
      system.encodeDerivationCode derivation := by
  cases exact
  rfl

theorem liftEncodeDerivationCode
    {theory : FinitaryContextualTheory}
    {judgment : RawJudgment theory.signature}
    (derivation : theory.ruleSystem.Derivation judgment) :
    (constitutiveRuleSystem theory).encodeDerivationCode
        ((constitutiveEncodeMorphism theory).mapDerivation derivation) =
      liftConstitutiveRawDerivationCode
        (theory.ruleSystem.encodeDerivationCode derivation) := by
  refine CheckedRuleSystem.Derivation.rec
    (motive_1 := fun judgments derivations =>
      (constitutiveRuleSystem theory).encodeDerivationListCodes
          ((constitutiveEncodeMorphism theory).mapDerivationList derivations) =
        liftConstitutiveRawDerivationCodeList
          (theory.ruleSystem.encodeDerivationListCodes derivations))
    (motive_2 := fun _ oneDerivation =>
      (constitutiveRuleSystem theory).encodeDerivationCode
          ((constitutiveEncodeMorphism theory).mapDerivation oneDerivation) =
        liftConstitutiveRawDerivationCode
          (theory.ruleSystem.encodeDerivationCode oneDerivation))
    ?_ ?_ ?_ derivation
  · rfl
  · intro _ _ head tail headExact tailExact
    exact TheoryMorphism.listConsExact headExact tailExact
  · intro rule premises premisesExact
    simp only [TheoryMorphism.mapDerivation]
    rw [encodeDerivationCode_transport]
    simp only [CheckedRuleSystem.encodeDerivationCode]
    rw [(constitutiveRuleSystem theory).encodeDerivationListCodes_transport]
    exact congrArg
      (CheckedRuleSystem.RawDerivationCode.apply
        (ConstitutiveRawRuleCode.formed
          (theory.ruleSystem.encodeRule rule))) premisesExact

theorem stripEncodeConstitutiveDerivationCode
    {theory : FinitaryContextualTheory}
    {judgment : ConstitutiveJudgment theory}
    (derivation : (constitutiveRuleSystem theory).Derivation judgment) :
    stripConstitutiveRawDerivationCode
        ((constitutiveRuleSystem theory).encodeDerivationCode derivation) =
      theory.ruleSystem.encodeDerivationCode
        ((constitutiveDecodeMorphism theory).mapDerivation derivation) := by
  have lifted := liftEncodeDerivationCode
    ((constitutiveDecodeMorphism theory).mapDerivation derivation)
  have transported := congrArg
    (constitutiveRuleSystem theory).encodeDerivationCode
    (constitutiveDerivationRoundTrip derivation)
  rw [encodeDerivationCode_transport] at transported
  have exactLift :
      liftConstitutiveRawDerivationCode
          (theory.ruleSystem.encodeDerivationCode
            ((constitutiveDecodeMorphism theory).mapDerivation derivation)) =
        (constitutiveRuleSystem theory).encodeDerivationCode derivation :=
    lifted.symm.trans transported
  have stripped := congrArg stripConstitutiveRawDerivationCode exactLift
  rw [stripLiftConstitutiveRawDerivationCode] at stripped
  exact stripped.symm

theorem constitutiveCheckRuleReflecting
    (theory : FinitaryContextualTheory)
    (code : theory.ruleSystem.RawRuleCode) :
    (constitutiveRuleSystem theory).checkRule (.formed code) =
      Option.map (constitutiveEncodeMorphism theory).mapRule
        (theory.ruleSystem.checkRule code) := by
  cases accepted : theory.ruleSystem.ruleWellFormed code with
  | false =>
      have targetRejected :
          (constitutiveRuleSystem theory).ruleWellFormed (.formed code) =
            false := accepted
      rw [(constitutiveRuleSystem theory).checkRule_rejected _ targetRejected,
        theory.ruleSystem.checkRule_rejected _ accepted]
      rfl
  | true =>
      let sourceRule : theory.ruleSystem.Rule := ⟨code, accepted⟩
      have sourceAccepted :
          theory.ruleSystem.checkRule code = some sourceRule := by
        unfold CheckedRuleSystem.checkRule
        rw [dif_pos accepted]
      have targetAccepted := (constitutiveRuleSystem theory).checkRule_encode
        ((constitutiveEncodeMorphism theory).mapRule sourceRule)
      rw [sourceAccepted]
      exact targetAccepted

theorem constitutiveCheckDerivationReflecting
    (theory : FinitaryContextualTheory)
    (code : theory.ruleSystem.RawDerivationCode) :
    (constitutiveRuleSystem theory).checkDerivation
        (liftConstitutiveRawDerivationCode code) =
      Option.map (constitutiveEncodeMorphism theory).mapCheckedDerivation
        (theory.ruleSystem.checkDerivation code) := by
  cases sourceExact : theory.ruleSystem.checkDerivation code with
  | some checked =>
      have codeExact := theory.ruleSystem.checkDerivation_some_encode
        code checked sourceExact
      rw [← codeExact]
      rw [← liftEncodeDerivationCode checked.derivation]
      rw [(constitutiveRuleSystem theory).checkDerivation_encode]
      rfl
  | none =>
      simp only [Option.map_none]
      cases targetExact : (constitutiveRuleSystem theory).checkDerivation
          (liftConstitutiveRawDerivationCode code) with
      | none => rfl
      | some checked =>
          have targetCodeExact :=
            (constitutiveRuleSystem theory).checkDerivation_some_encode
              (liftConstitutiveRawDerivationCode code) checked targetExact
          have stripped := congrArg stripConstitutiveRawDerivationCode
            targetCodeExact
          rw [stripEncodeConstitutiveDerivationCode,
            stripLiftConstitutiveRawDerivationCode] at stripped
          have sourceAccepted := theory.ruleSystem.checkDerivation_encode
            ((constitutiveDecodeMorphism theory).mapDerivation
              checked.derivation)
          rw [stripped, sourceExact] at sourceAccepted
          contradiction

theorem constitutiveCheckDerivation_encode
    {theory : FinitaryContextualTheory}
    {judgment : RawJudgment theory.signature}
    (derivation : theory.ruleSystem.Derivation judgment) :
    (constitutiveRuleSystem theory).checkDerivation
        (liftConstitutiveRawDerivationCode
          (theory.ruleSystem.encodeDerivationCode derivation)) =
      some
        ⟨ConstitutiveJudgment.encoded judgment,
          (constitutiveEncodeMorphism theory).mapDerivation derivation⟩ := by
  rw [← liftEncodeDerivationCode]
  exact (constitutiveRuleSystem theory).checkDerivation_encode
    ((constitutiveEncodeMorphism theory).mapDerivation derivation)

def constitutiveReflectingContextualMorphism
    (theory : FinitaryContextualTheory) :
    ReflectingContextualTheoryMorphism theory.toPresentation
      (constitute theory).presentation where
  toContextualTheoryMorphism := constitutiveContextualMorphism theory
  mapJudgmentInjective := by
    intro left right exact
    change ConstitutiveJudgment.encoded left =
      ConstitutiveJudgment.encoded right at exact
    cases exact
    rfl
  checkRuleReflecting := constitutiveCheckRuleReflecting theory
  mapRawDerivationCode := liftConstitutiveRawDerivationCode
  mapRawDerivationCodeApply := fun rule children => by
    exact congrArg
      (CheckedRuleSystem.RawDerivationCode.apply
        (ConstitutiveRawRuleCode.formed rule))
      (liftConstitutiveRawDerivationCodeListExact children)
  checkDerivationReflecting := constitutiveCheckDerivationReflecting theory

def constituteMap
    {source target : FinitaryContextualTheory}
    (morphism : ContextualTheoryMorphism
      source.toPresentation target.toPresentation) :
    ContextualTheoryMorphism
      (constitute source).presentation (constitute target).presentation :=
  ContextualTheoryMorphism.compose
    (ContextualTheoryMorphism.compose
      (constitutiveDecodeContextualMorphism source) morphism)
    (constitutiveContextualMorphism target)

theorem constituteMap_mapContext
    {source target : FinitaryContextualTheory}
    (morphism : ContextualTheoryMorphism
      source.toPresentation target.toPresentation)
    (context : (constitute source).presentation.ContextCode) :
    (constituteMap morphism).mapContext context =
      morphism.mapContext context := rfl

theorem constituteMap_mapJudgment
    {source target : FinitaryContextualTheory}
    (morphism : ContextualTheoryMorphism
      source.toPresentation target.toPresentation)
    (judgment : RawJudgment source.signature) :
    (constituteMap morphism).toTheoryMorphism.mapJudgment
        (.encoded judgment) =
      .encoded (morphism.toTheoryMorphism.mapJudgment judgment) := rfl

theorem constituteMap_encodeRule
    {source target : FinitaryContextualTheory}
    (morphism : ContextualTheoryMorphism
      source.toPresentation target.toPresentation)
    (rule : source.ruleSystem.Rule) :
    (constituteMap morphism).toTheoryMorphism.mapRule
        ((encodeMorphism source).mapRule rule) =
      (encodeMorphism target).mapRule
        (morphism.toTheoryMorphism.mapRule rule) := by
  rcases rule with ⟨code, accepted⟩
  rfl

theorem constituteMap_encodeDerivation
    {source target : FinitaryContextualTheory}
    (morphism : ContextualTheoryMorphism
      source.toPresentation target.toPresentation)
    {judgment : RawJudgment source.signature}
    (derivation : source.ruleSystem.Derivation judgment) :
    (constituteMap morphism).toTheoryMorphism.mapDerivation
        (encodeDerivation derivation) =
      encodeDerivation
        (morphism.toTheoryMorphism.mapDerivation derivation) := by
  let leftCombined := TheoryMorphism.composeMorphism
    (encodeMorphism source) (constituteMap morphism).toTheoryMorphism
  let rightCombined := TheoryMorphism.composeMorphism
    morphism.toTheoryMorphism (encodeMorphism target)
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    leftCombined rightCombined
    (fun _ => rfl)
    (constituteMap_encodeRule morphism)
    derivation
  have leftSequence := TheoryMorphism.mapDerivation_compose
    (encodeMorphism source) (constituteMap morphism).toTheoryMorphism derivation
  have rightSequence := TheoryMorphism.mapDerivation_compose
    morphism.toTheoryMorphism (encodeMorphism target) derivation
  exact eq_of_heq
    ((heq_of_eq leftSequence.symm).trans
      (compared.trans (heq_of_eq rightSequence)))

theorem constituteMap_encodeCheckedDerivation
    {source target : FinitaryContextualTheory}
    (morphism : ContextualTheoryMorphism
      source.toPresentation target.toPresentation)
    (checked : source.ruleSystem.CheckedDerivation) :
    (constituteMap morphism).toTheoryMorphism.mapCheckedDerivation
        ((encodeMorphism source).mapCheckedDerivation checked) =
      (encodeMorphism target).mapCheckedDerivation
        (morphism.toTheoryMorphism.mapCheckedDerivation checked) := by
  rcases checked with ⟨judgment, derivation⟩
  exact TheoryMorphism.checkedDerivation_eq_of_components rfl
    (heq_of_eq (constituteMap_encodeDerivation morphism derivation))

theorem constituteMap_identity_mapContext
    (theory : FinitaryContextualTheory)
    (context : (constitute theory).presentation.ContextCode) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).mapContext
        context = context := rfl

theorem constituteMap_identity_mapType
    (theory : FinitaryContextualTheory)
    {context : (constitute theory).presentation.ContextCode}
    (type : (constitute theory).presentation.TypeCode context) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).mapType type =
        type := rfl

theorem constituteMap_identity_mapTerm
    (theory : FinitaryContextualTheory)
    {context : (constitute theory).presentation.ContextCode}
    (term : (constitute theory).presentation.TermCode context) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).mapTerm term =
        term := rfl

theorem constituteMap_identity_mapRenaming
    (theory : FinitaryContextualTheory)
    {sourceContext targetContext :
      (constitute theory).presentation.ContextCode}
    (renamingCode :
      (constitute theory).presentation.contextualOperations.RenamingCode
        sourceContext targetContext) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).mapRenaming
        renamingCode = renamingCode := rfl

theorem constituteMap_identity_mapSubstitution
    (theory : FinitaryContextualTheory)
    {sourceContext targetContext :
      (constitute theory).presentation.ContextCode}
    (substitution :
      (constitute theory).presentation.SubstitutionCode
        sourceContext targetContext) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).mapSubstitution
        substitution = substitution := rfl

theorem constituteMap_identity_mapRawRuleCode
    (theory : FinitaryContextualTheory)
    (code : (constitute theory).presentation.ruleSystem.RawRuleCode) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).mapRawRuleCode
        code = code := by
  cases code
  rfl

theorem constituteMap_identity_mapJudgment
    (theory : FinitaryContextualTheory)
    (judgment : (constitute theory).presentation.Judgment) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).toTheoryMorphism.mapJudgment
        judgment = judgment := by
  cases judgment
  rfl

theorem constituteMap_identity_mapRule
    (theory : FinitaryContextualTheory)
    (rule : (constitute theory).presentation.Rule) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).toTheoryMorphism.mapRule
        rule = rule := by
  rcases rule with ⟨⟨code⟩, accepted⟩
  rfl

theorem constituteMap_identity_mapDerivation
    (theory : FinitaryContextualTheory)
    {judgment : (constitute theory).presentation.Judgment}
    (derivation : (constitute theory).presentation.Derivation judgment) :
    (constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).toTheoryMorphism.mapDerivation
        derivation = derivation := by
  let mapped := (constituteMap
    (ContextualTheoryMorphism.identity theory.toPresentation)).toTheoryMorphism
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    mapped
    (TheoryMorphism.identityMorphism
      (constitute theory).presentation.ruleSystem)
    (constituteMap_identity_mapJudgment theory)
    (constituteMap_identity_mapRule theory)
    derivation
  exact eq_of_heq
    (compared.trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation)))

theorem constituteMap_identity_mapCheckedDerivation
    (theory : FinitaryContextualTheory)
    (checked :
      (constitute theory).presentation.ruleSystem.CheckedDerivation) :
    ((constituteMap
      (ContextualTheoryMorphism.identity theory.toPresentation)).toTheoryMorphism
        ).mapCheckedDerivation checked = checked := by
  rcases checked with ⟨judgment, derivation⟩
  exact TheoryMorphism.checkedDerivation_eq_of_components
    (constituteMap_identity_mapJudgment theory judgment)
    (heq_of_eq (constituteMap_identity_mapDerivation theory derivation))

theorem constituteMap_compose_mapContext
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    (context : (constitute first).presentation.ContextCode) :
    (constituteMap (ContextualTheoryMorphism.compose left right)).mapContext
        context =
      (constituteMap right).mapContext ((constituteMap left).mapContext context) :=
  rfl

theorem constituteMap_compose_mapType
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    {context : (constitute first).presentation.ContextCode}
    (type : (constitute first).presentation.TypeCode context) :
    (constituteMap (ContextualTheoryMorphism.compose left right)).mapType type =
      (constituteMap right).mapType ((constituteMap left).mapType type) := rfl

theorem constituteMap_compose_mapTerm
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    {context : (constitute first).presentation.ContextCode}
    (term : (constitute first).presentation.TermCode context) :
    (constituteMap (ContextualTheoryMorphism.compose left right)).mapTerm term =
      (constituteMap right).mapTerm ((constituteMap left).mapTerm term) := rfl

theorem constituteMap_compose_mapRenaming
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    {sourceContext targetContext :
      (constitute first).presentation.ContextCode}
    (renamingCode :
      (constitute first).presentation.contextualOperations.RenamingCode
        sourceContext targetContext) :
    (constituteMap
      (ContextualTheoryMorphism.compose left right)).mapRenaming renamingCode =
      (constituteMap right).mapRenaming
        ((constituteMap left).mapRenaming renamingCode) := rfl

theorem constituteMap_compose_mapSubstitution
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    {sourceContext targetContext :
      (constitute first).presentation.ContextCode}
    (substitution :
      (constitute first).presentation.SubstitutionCode
        sourceContext targetContext) :
    (constituteMap
      (ContextualTheoryMorphism.compose left right)).mapSubstitution
        substitution =
      (constituteMap right).mapSubstitution
        ((constituteMap left).mapSubstitution substitution) := rfl

theorem constituteMap_compose_mapRawRuleCode
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    (code : (constitute first).presentation.ruleSystem.RawRuleCode) :
    (constituteMap
      (ContextualTheoryMorphism.compose left right)).mapRawRuleCode code =
      (constituteMap right).mapRawRuleCode
        ((constituteMap left).mapRawRuleCode code) := by
  cases code
  rfl

theorem constituteMap_compose_mapJudgment
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    (judgment : (constitute first).presentation.Judgment) :
    (constituteMap
      (ContextualTheoryMorphism.compose left right)).toTheoryMorphism.mapJudgment
        judgment =
      (constituteMap right).toTheoryMorphism.mapJudgment
        ((constituteMap left).toTheoryMorphism.mapJudgment judgment) := by
  cases judgment
  rfl

theorem constituteMap_compose_mapRule
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    (rule : (constitute first).presentation.Rule) :
    (constituteMap
      (ContextualTheoryMorphism.compose left right)).toTheoryMorphism.mapRule
        rule =
      (constituteMap right).toTheoryMorphism.mapRule
        ((constituteMap left).toTheoryMorphism.mapRule rule) := by
  rcases rule with ⟨⟨code⟩, accepted⟩
  rfl

theorem constituteMap_compose_mapDerivation
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    {judgment : (constitute first).presentation.Judgment}
    (derivation : (constitute first).presentation.Derivation judgment) :
    (constituteMap
      (ContextualTheoryMorphism.compose left right)).toTheoryMorphism.mapDerivation
        derivation =
      (constituteMap right).toTheoryMorphism.mapDerivation
        ((constituteMap left).toTheoryMorphism.mapDerivation derivation) := by
  let direct := (constituteMap
    (ContextualTheoryMorphism.compose left right)).toTheoryMorphism
  let sequential := TheoryMorphism.composeMorphism
    (constituteMap left).toTheoryMorphism
    (constituteMap right).toTheoryMorphism
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    direct sequential
    (constituteMap_compose_mapJudgment left right)
    (constituteMap_compose_mapRule left right)
    derivation
  exact eq_of_heq
    (compared.trans
      (heq_of_eq
        (TheoryMorphism.mapDerivation_compose
          (constituteMap left).toTheoryMorphism
          (constituteMap right).toTheoryMorphism derivation)))

theorem constituteMap_compose_mapCheckedDerivation
    {first middle last : FinitaryContextualTheory}
    (left : ContextualTheoryMorphism
      first.toPresentation middle.toPresentation)
    (right : ContextualTheoryMorphism
      middle.toPresentation last.toPresentation)
    (checked :
      (constitute first).presentation.ruleSystem.CheckedDerivation) :
    ((constituteMap
      (ContextualTheoryMorphism.compose left right)).toTheoryMorphism
        ).mapCheckedDerivation checked =
      (constituteMap right).toTheoryMorphism.mapCheckedDerivation
        ((constituteMap left).toTheoryMorphism.mapCheckedDerivation checked) := by
  rcases checked with ⟨judgment, derivation⟩
  exact TheoryMorphism.checkedDerivation_eq_of_components
    (constituteMap_compose_mapJudgment left right judgment)
    (heq_of_eq (constituteMap_compose_mapDerivation left right derivation))

/- AXIOM_AUDIT_BEGIN -/
#print axioms encodeJudgment
#print axioms encodeMorphism
#print axioms encodeDerivation
#print axioms constitutiveEncodeInversionNatural
#print axioms constitutiveDecodeInversionNatural
#print axioms constitutiveContextualMorphism
#print axioms constitutiveDecodeContextualMorphism
#print axioms liftConstitutiveRawDerivationCode
#print axioms liftConstitutiveRawDerivationCodeList
#print axioms stripConstitutiveRawDerivationCode
#print axioms stripConstitutiveRawDerivationCodeList
#print axioms liftConstitutiveRawDerivationCodeListExact
#print axioms stripLiftConstitutiveRawDerivationCode
#print axioms liftStripConstitutiveRawDerivationCode
#print axioms encodeDerivationCode_transport
#print axioms liftEncodeDerivationCode
#print axioms stripEncodeConstitutiveDerivationCode
#print axioms constitutiveCheckRuleReflecting
#print axioms constitutiveCheckDerivationReflecting
#print axioms constitutiveCheckDerivation_encode
#print axioms constitutiveReflectingContextualMorphism
#print axioms constituteMap
#print axioms constituteMap_mapContext
#print axioms constituteMap_mapJudgment
#print axioms constituteMap_encodeRule
#print axioms constituteMap_encodeDerivation
#print axioms constituteMap_encodeCheckedDerivation
#print axioms constituteMap_identity_mapContext
#print axioms constituteMap_identity_mapType
#print axioms constituteMap_identity_mapTerm
#print axioms constituteMap_identity_mapRenaming
#print axioms constituteMap_identity_mapSubstitution
#print axioms constituteMap_identity_mapRawRuleCode
#print axioms constituteMap_identity_mapJudgment
#print axioms constituteMap_identity_mapRule
#print axioms constituteMap_identity_mapDerivation
#print axioms constituteMap_identity_mapCheckedDerivation
#print axioms constituteMap_compose_mapContext
#print axioms constituteMap_compose_mapType
#print axioms constituteMap_compose_mapTerm
#print axioms constituteMap_compose_mapRenaming
#print axioms constituteMap_compose_mapSubstitution
#print axioms constituteMap_compose_mapRawRuleCode
#print axioms constituteMap_compose_mapJudgment
#print axioms constituteMap_compose_mapRule
#print axioms constituteMap_compose_mapDerivation
#print axioms constituteMap_compose_mapCheckedDerivation
/- AXIOM_AUDIT_END -/
