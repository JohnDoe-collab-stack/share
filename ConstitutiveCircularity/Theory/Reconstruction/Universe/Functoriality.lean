import ConstitutiveCircularity.Theory.Reconstruction.Universe.ConstitutedDerivationHistory

/-!
# Canonical functoriality and checker naturality

No category of signatures is postulated. The only composites are the canonical
encoding/reflection pair of one received reconstructible theory.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

def k1uSourceComposite (theory : K1uTheory) :
    TheoryMorphism theory.ruleSystem theory.ruleSystem :=
  TheoryMorphism.composeMorphism
    (k1uEncodingMorphism theory) (k1uReflectionMorphism theory)

def k1uTargetComposite (theory : K1uTheory) :
    TheoryMorphism (k1uConstitutedRuleSystem theory.objectSignature)
      (k1uConstitutedRuleSystem theory.objectSignature) :=
  TheoryMorphism.composeMorphism
    (k1uReflectionMorphism theory) (k1uEncodingMorphism theory)

theorem k1uSourceComposite_judgment
    (theory : K1uTheory)
    (judgment : K1uJudgment theory.signature) :
    (k1uSourceComposite theory).mapJudgment judgment = judgment :=
  @project_constituteK1uJudgment theory.objectSignature judgment

theorem k1uSourceComposite_rule
    (theory : K1uTheory)
    (rule : theory.ruleSystem.Rule) :
    (k1uSourceComposite theory).mapRule rule = rule :=
  @project_constituteK1uAcceptedRule theory.objectSignature rule

theorem k1uTargetComposite_judgment
    (theory : K1uTheory)
    (judgment : K1uConstitutedJudgment theory.objectSignature) :
    (k1uTargetComposite theory).mapJudgment judgment = judgment :=
  @constitute_projectK1uJudgment theory.objectSignature judgment

theorem k1uTargetComposite_rule
    (theory : K1uTheory)
    (rule : (k1uConstitutedRuleSystem theory.objectSignature).Rule) :
    (k1uTargetComposite theory).mapRule rule = rule :=
  @constitute_projectK1uAcceptedRule theory.objectSignature rule

theorem k1uSourceComposite_derivation
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    HEq ((k1uSourceComposite theory).mapDerivation derivation) derivation :=
  (TheoryMorphism.mapDerivation_heq_of_pointwise
    (k1uSourceComposite theory)
    (TheoryMorphism.identityMorphism theory.ruleSystem)
    (fun judgment =>
      @project_constituteK1uJudgment theory.objectSignature judgment)
    (fun rule =>
      @project_constituteK1uAcceptedRule theory.objectSignature rule)
    derivation).trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem k1uTargetComposite_derivation
    {theory : K1uTheory}
    {judgment : K1uConstitutedJudgment theory.objectSignature}
    (derivation :
      K1uConstitutedChecking.Derivation theory.objectSignature judgment) :
    HEq ((k1uTargetComposite theory).mapDerivation derivation) derivation :=
  (TheoryMorphism.mapDerivation_heq_of_pointwise
    (k1uTargetComposite theory)
    (TheoryMorphism.identityMorphism
      (k1uConstitutedRuleSystem theory.objectSignature))
    (fun judgment =>
      @constitute_projectK1uJudgment theory.objectSignature judgment)
    (fun rule =>
      @constitute_projectK1uAcceptedRule theory.objectSignature rule)
    derivation).trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem k1uEncodeDerivationCode_transport
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : Judgment} (exact : left = right)
    (derivation : system.Derivation left) :
    system.encodeDerivationCode
        (TheoryMorphism.transportDerivation exact derivation) =
      system.encodeDerivationCode derivation := by
  cases exact
  rfl

mutual
  theorem encode_constituteK1uDerivation
      {theory : K1uTheory}
      {judgment : K1uJudgment theory.signature}
      (derivation : K1uChecking.Derivation theory.signature judgment) :
      (k1uConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
          (constituteK1uDerivation derivation) =
        constituteK1uRawDerivationCode
          ((k1uRuleSystem theory.signature).encodeDerivationCode
            derivation) := by
    unfold constituteK1uDerivation
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun judgments derivations =>
        (k1uConstitutedRuleSystem theory.objectSignature).encodeDerivationListCodes
            ((k1uEncodingMorphism theory).mapDerivationList derivations) =
          constituteK1uRawDerivationCodeList
            ((k1uRuleSystem theory.signature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        (k1uConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
            ((k1uEncodingMorphism theory).mapDerivation oneDerivation) =
          constituteK1uRawDerivationCode
            ((k1uRuleSystem theory.signature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      simp only [TheoryMorphism.mapDerivation,
        CheckedRuleSystem.encodeDerivationCode,
        constituteK1uRawDerivationCode]
      rw [k1uEncodeDerivationCode_transport]
      simp only [CheckedRuleSystem.encodeDerivationCode]
      rw [CheckedRuleSystem.encodeDerivationListCodes_transport]
      rw [premisesExact]
      rfl
end

mutual
  theorem encode_reflectK1uConstitutedDerivation
      {theory : K1uTheory}
      {judgment : K1uConstitutedJudgment theory.objectSignature}
      (derivation :
        K1uConstitutedChecking.Derivation theory.objectSignature judgment) :
      theory.ruleSystem.encodeDerivationCode
          ((k1uReflectionMorphism theory).mapDerivation derivation) =
        projectK1uRawDerivationCode
          ((k1uConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
            derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun judgments derivations =>
        theory.ruleSystem.encodeDerivationListCodes
            ((k1uReflectionMorphism theory).mapDerivationList derivations) =
          projectK1uRawDerivationCodeList
            ((k1uConstitutedRuleSystem theory.objectSignature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        theory.ruleSystem.encodeDerivationCode
            ((k1uReflectionMorphism theory).mapDerivation oneDerivation) =
          projectK1uRawDerivationCode
            ((k1uConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      simp only [TheoryMorphism.mapDerivation,
        CheckedRuleSystem.encodeDerivationCode,
        projectK1uRawDerivationCode]
      rw [k1uEncodeDerivationCode_transport]
      simp only [CheckedRuleSystem.encodeDerivationCode]
      rw [CheckedRuleSystem.encodeDerivationListCodes_transport]
      rw [premisesExact]
      rfl
end

theorem k1uForwardCheckerNaturality
    (theory : K1uTheory)
    (code : K1uChecking.RawDerivationCode theory.signature) :
    (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation
        (constituteK1uRawDerivationCode code) =
      Option.map (k1uEncodingMorphism theory).mapCheckedDerivation
        ((k1uRuleSystem theory.signature).checkDerivation code) := by
  cases sourceAccepted :
      (k1uRuleSystem theory.signature).checkDerivation code with
  | some checked =>
      simp only [Option.map]
      have codeExact :=
        (k1uRuleSystem theory.signature).checkDerivation_some_encode
          code checked sourceAccepted
      rw [← codeExact, ← encode_constituteK1uDerivation]
      exact (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation_encode
        ((k1uEncodingMorphism theory).mapDerivation checked.derivation)
  | none =>
      cases targetAccepted :
          (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation
            (constituteK1uRawDerivationCode code) with
      | none => rfl
      | some checked =>
          simp only [Option.map]
          have encodedExact :=
            (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation_some_encode
              (constituteK1uRawDerivationCode code)
              checked targetAccepted
          have projected := congrArg projectK1uRawDerivationCode encodedExact
          rw [project_constituteK1uRawDerivationCode] at projected
          rw [← encode_reflectK1uConstitutedDerivation] at projected
          have accepted :=
            (k1uRuleSystem theory.signature).checkDerivation_encode
              ((k1uReflectionMorphism theory).mapDerivation
                checked.derivation)
          change
            (k1uRuleSystem theory.signature).encodeDerivationCode
                ((k1uReflectionMorphism theory).mapDerivation
                  checked.derivation) = code at projected
          rw [projected, sourceAccepted] at accepted
          contradiction

theorem k1uBackwardCheckerNaturality
    (theory : K1uTheory)
    (code :
      K1uConstitutedChecking.RawDerivationCode theory.objectSignature) :
    (k1uRuleSystem theory.signature).checkDerivation
        (projectK1uRawDerivationCode code) =
      Option.map (k1uReflectionMorphism theory).mapCheckedDerivation
        ((k1uConstitutedRuleSystem theory.objectSignature).checkDerivation
          code) := by
  cases targetAccepted :
      (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation code with
  | some checked =>
      simp only [Option.map]
      have codeExact :=
        (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation_some_encode
          code checked targetAccepted
      rw [← codeExact, ← encode_reflectK1uConstitutedDerivation]
      exact (k1uRuleSystem theory.signature).checkDerivation_encode
        ((k1uReflectionMorphism theory).mapDerivation checked.derivation)
  | none =>
      cases sourceAccepted :
          (k1uRuleSystem theory.signature).checkDerivation
            (projectK1uRawDerivationCode code) with
      | none => rfl
      | some checked =>
          simp only [Option.map]
          have encodedExact :=
            (k1uRuleSystem theory.signature).checkDerivation_some_encode
              (projectK1uRawDerivationCode code)
              checked sourceAccepted
          have constituted := congrArg
            (@constituteK1uRawDerivationCode theory.objectSignature)
            encodedExact
          rw [constitute_projectK1uRawDerivationCode] at constituted
          rw [← encode_constituteK1uDerivation] at constituted
          have accepted :=
            (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation_encode
                ((k1uEncodingMorphism theory).mapDerivation
                  checked.derivation)
          unfold constituteK1uDerivation at constituted
          have acceptedCode :=
            (congrArg
              (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation
              constituted).symm.trans accepted
          rw [targetAccepted] at acceptedCode
          contradiction

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceComposite
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTargetComposite
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceComposite_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceComposite_rule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTargetComposite_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTargetComposite_rule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceComposite_derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTargetComposite_derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uEncodeDerivationCode_transport
#print axioms ConstitutiveSearch.TheoryReconstruction.encode_constituteK1uDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.encode_reflectK1uConstitutedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uForwardCheckerNaturality
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uBackwardCheckerNaturality
/- AXIOM_AUDIT_END -/
