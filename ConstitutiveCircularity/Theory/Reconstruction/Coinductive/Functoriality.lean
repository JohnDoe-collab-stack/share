import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ConstitutedDerivationHistory

/-!
# Canonical functoriality and checker naturality

No category of signatures is postulated. The only composites are the canonical
encoding/reflection pair of one received reconstructible theory.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

def k1InfinitySourceComposite (theory : K1InfinityTheory) :
    TheoryMorphism theory.ruleSystem theory.ruleSystem :=
  TheoryMorphism.composeMorphism
    (k1InfinityEncodingMorphism theory) (k1InfinityReflectionMorphism theory)

def k1InfinityTargetComposite (theory : K1InfinityTheory) :
    TheoryMorphism (k1InfinityConstitutedRuleSystem theory.objectSignature)
      (k1InfinityConstitutedRuleSystem theory.objectSignature) :=
  TheoryMorphism.composeMorphism
    (k1InfinityReflectionMorphism theory) (k1InfinityEncodingMorphism theory)

theorem k1InfinitySourceComposite_judgment
    (theory : K1InfinityTheory)
    (judgment : K1InfinityJudgment theory.signature) :
    (k1InfinitySourceComposite theory).mapJudgment judgment = judgment :=
  @project_constituteK1InfinityJudgment theory.objectSignature judgment

theorem k1InfinitySourceComposite_rule
    (theory : K1InfinityTheory)
    (rule : theory.ruleSystem.Rule) :
    (k1InfinitySourceComposite theory).mapRule rule = rule :=
  @project_constituteK1InfinityAcceptedRule theory.objectSignature rule

theorem k1InfinityTargetComposite_judgment
    (theory : K1InfinityTheory)
    (judgment : K1InfinityConstitutedJudgment theory.objectSignature) :
    (k1InfinityTargetComposite theory).mapJudgment judgment = judgment :=
  @constitute_projectK1InfinityJudgment theory.objectSignature judgment

theorem k1InfinityTargetComposite_rule
    (theory : K1InfinityTheory)
    (rule : (k1InfinityConstitutedRuleSystem theory.objectSignature).Rule) :
    (k1InfinityTargetComposite theory).mapRule rule = rule :=
  @constitute_projectK1InfinityAcceptedRule theory.objectSignature rule

theorem k1InfinitySourceComposite_derivation
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    HEq ((k1InfinitySourceComposite theory).mapDerivation derivation) derivation :=
  (TheoryMorphism.mapDerivation_heq_of_pointwise
    (k1InfinitySourceComposite theory)
    (TheoryMorphism.identityMorphism theory.ruleSystem)
    (fun judgment =>
      @project_constituteK1InfinityJudgment theory.objectSignature judgment)
    (fun rule =>
      @project_constituteK1InfinityAcceptedRule theory.objectSignature rule)
    derivation).trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem k1InfinityTargetComposite_derivation
    {theory : K1InfinityTheory}
    {judgment : K1InfinityConstitutedJudgment theory.objectSignature}
    (derivation :
      K1InfinityConstitutedChecking.Derivation theory.objectSignature judgment) :
    HEq ((k1InfinityTargetComposite theory).mapDerivation derivation) derivation :=
  (TheoryMorphism.mapDerivation_heq_of_pointwise
    (k1InfinityTargetComposite theory)
    (TheoryMorphism.identityMorphism
      (k1InfinityConstitutedRuleSystem theory.objectSignature))
    (fun judgment =>
      @constitute_projectK1InfinityJudgment theory.objectSignature judgment)
    (fun rule =>
      @constitute_projectK1InfinityAcceptedRule theory.objectSignature rule)
    derivation).trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem k1InfinityEncodeDerivationCode_transport
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : Judgment} (exact : left = right)
    (derivation : system.Derivation left) :
    system.encodeDerivationCode
        (TheoryMorphism.transportDerivation exact derivation) =
      system.encodeDerivationCode derivation := by
  cases exact
  rfl

mutual
  theorem encode_constituteK1InfinityDerivation
      {theory : K1InfinityTheory}
      {judgment : K1InfinityJudgment theory.signature}
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
      (k1InfinityConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
          (constituteK1InfinityDerivation derivation) =
        constituteK1InfinityRawDerivationCode
          ((k1InfinityRuleSystem theory.signature).encodeDerivationCode
            derivation) := by
    unfold constituteK1InfinityDerivation
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun judgments derivations =>
        (k1InfinityConstitutedRuleSystem theory.objectSignature).encodeDerivationListCodes
            ((k1InfinityEncodingMorphism theory).mapDerivationList derivations) =
          constituteK1InfinityRawDerivationCodeList
            ((k1InfinityRuleSystem theory.signature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        (k1InfinityConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
            ((k1InfinityEncodingMorphism theory).mapDerivation oneDerivation) =
          constituteK1InfinityRawDerivationCode
            ((k1InfinityRuleSystem theory.signature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      simp only [TheoryMorphism.mapDerivation,
        CheckedRuleSystem.encodeDerivationCode,
        constituteK1InfinityRawDerivationCode]
      rw [k1InfinityEncodeDerivationCode_transport]
      simp only [CheckedRuleSystem.encodeDerivationCode]
      rw [CheckedRuleSystem.encodeDerivationListCodes_transport]
      rw [premisesExact]
      rfl
end

mutual
  theorem encode_reflectK1InfinityConstitutedDerivation
      {theory : K1InfinityTheory}
      {judgment : K1InfinityConstitutedJudgment theory.objectSignature}
      (derivation :
        K1InfinityConstitutedChecking.Derivation theory.objectSignature judgment) :
      theory.ruleSystem.encodeDerivationCode
          ((k1InfinityReflectionMorphism theory).mapDerivation derivation) =
        projectK1InfinityRawDerivationCode
          ((k1InfinityConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
            derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun judgments derivations =>
        theory.ruleSystem.encodeDerivationListCodes
            ((k1InfinityReflectionMorphism theory).mapDerivationList derivations) =
          projectK1InfinityRawDerivationCodeList
            ((k1InfinityConstitutedRuleSystem theory.objectSignature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        theory.ruleSystem.encodeDerivationCode
            ((k1InfinityReflectionMorphism theory).mapDerivation oneDerivation) =
          projectK1InfinityRawDerivationCode
            ((k1InfinityConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      simp only [TheoryMorphism.mapDerivation,
        CheckedRuleSystem.encodeDerivationCode,
        projectK1InfinityRawDerivationCode]
      rw [k1InfinityEncodeDerivationCode_transport]
      simp only [CheckedRuleSystem.encodeDerivationCode]
      rw [CheckedRuleSystem.encodeDerivationListCodes_transport]
      rw [premisesExact]
      rfl
end

theorem k1InfinityForwardCheckerNaturality
    (theory : K1InfinityTheory)
    (code : K1InfinityChecking.RawDerivationCode theory.signature) :
    (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation
        (constituteK1InfinityRawDerivationCode code) =
      Option.map (k1InfinityEncodingMorphism theory).mapCheckedDerivation
        ((k1InfinityRuleSystem theory.signature).checkDerivation code) := by
  cases sourceAccepted :
      (k1InfinityRuleSystem theory.signature).checkDerivation code with
  | some checked =>
      simp only [Option.map]
      have codeExact :=
        (k1InfinityRuleSystem theory.signature).checkDerivation_some_encode
          code checked sourceAccepted
      rw [← codeExact, ← encode_constituteK1InfinityDerivation]
      exact (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation_encode
        ((k1InfinityEncodingMorphism theory).mapDerivation checked.derivation)
  | none =>
      cases targetAccepted :
          (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation
            (constituteK1InfinityRawDerivationCode code) with
      | none => rfl
      | some checked =>
          simp only [Option.map]
          have encodedExact :=
            (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation_some_encode
              (constituteK1InfinityRawDerivationCode code)
              checked targetAccepted
          have projected := congrArg projectK1InfinityRawDerivationCode encodedExact
          rw [project_constituteK1InfinityRawDerivationCode] at projected
          rw [← encode_reflectK1InfinityConstitutedDerivation] at projected
          have accepted :=
            (k1InfinityRuleSystem theory.signature).checkDerivation_encode
              ((k1InfinityReflectionMorphism theory).mapDerivation
                checked.derivation)
          change
            (k1InfinityRuleSystem theory.signature).encodeDerivationCode
                ((k1InfinityReflectionMorphism theory).mapDerivation
                  checked.derivation) = code at projected
          rw [projected, sourceAccepted] at accepted
          contradiction

theorem k1InfinityBackwardCheckerNaturality
    (theory : K1InfinityTheory)
    (code :
      K1InfinityConstitutedChecking.RawDerivationCode theory.objectSignature) :
    (k1InfinityRuleSystem theory.signature).checkDerivation
        (projectK1InfinityRawDerivationCode code) =
      Option.map (k1InfinityReflectionMorphism theory).mapCheckedDerivation
        ((k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation
          code) := by
  cases targetAccepted :
      (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation code with
  | some checked =>
      simp only [Option.map]
      have codeExact :=
        (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation_some_encode
          code checked targetAccepted
      rw [← codeExact, ← encode_reflectK1InfinityConstitutedDerivation]
      exact (k1InfinityRuleSystem theory.signature).checkDerivation_encode
        ((k1InfinityReflectionMorphism theory).mapDerivation checked.derivation)
  | none =>
      cases sourceAccepted :
          (k1InfinityRuleSystem theory.signature).checkDerivation
            (projectK1InfinityRawDerivationCode code) with
      | none => rfl
      | some checked =>
          simp only [Option.map]
          have encodedExact :=
            (k1InfinityRuleSystem theory.signature).checkDerivation_some_encode
              (projectK1InfinityRawDerivationCode code)
              checked sourceAccepted
          have constituted := congrArg
            (@constituteK1InfinityRawDerivationCode theory.objectSignature)
            encodedExact
          rw [constitute_projectK1InfinityRawDerivationCode] at constituted
          rw [← encode_constituteK1InfinityDerivation] at constituted
          have accepted :=
            (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation_encode
                ((k1InfinityEncodingMorphism theory).mapDerivation
                  checked.derivation)
          unfold constituteK1InfinityDerivation at constituted
          have acceptedCode :=
            (congrArg
              (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation
              constituted).symm.trans accepted
          rw [targetAccepted] at acceptedCode
          contradiction

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceComposite
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetComposite
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceComposite_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceComposite_rule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetComposite_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetComposite_rule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceComposite_derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetComposite_derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityEncodeDerivationCode_transport
#print axioms ConstitutiveSearch.TheoryReconstruction.encode_constituteK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.encode_reflectK1InfinityConstitutedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityForwardCheckerNaturality
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityBackwardCheckerNaturality
/- AXIOM_AUDIT_END -/
