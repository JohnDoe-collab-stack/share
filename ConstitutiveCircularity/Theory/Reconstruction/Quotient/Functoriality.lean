import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ConstitutedDerivationHistory

/-!
# Canonical functoriality and checker naturality

No category of signatures is postulated. The only composites are the canonical
encoding/reflection pair of one received reconstructible theory.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

def k1qSourceComposite (theory : K1qTheory) :
    TheoryMorphism theory.ruleSystem theory.ruleSystem :=
  TheoryMorphism.composeMorphism
    (k1qEncodingMorphism theory) (k1qReflectionMorphism theory)

def k1qTargetComposite (theory : K1qTheory) :
    TheoryMorphism (k1qConstitutedRuleSystem theory.objectSignature)
      (k1qConstitutedRuleSystem theory.objectSignature) :=
  TheoryMorphism.composeMorphism
    (k1qReflectionMorphism theory) (k1qEncodingMorphism theory)

theorem k1qSourceComposite_judgment
    (theory : K1qTheory)
    (judgment : K1qJudgment theory.signature) :
    (k1qSourceComposite theory).mapJudgment judgment = judgment :=
  @project_constituteK1qJudgment theory.objectSignature judgment

theorem k1qSourceComposite_rule
    (theory : K1qTheory)
    (rule : theory.ruleSystem.Rule) :
    (k1qSourceComposite theory).mapRule rule = rule :=
  @project_constituteK1qAcceptedRule theory.objectSignature rule

theorem k1qTargetComposite_judgment
    (theory : K1qTheory)
    (judgment : K1qConstitutedJudgment theory.objectSignature) :
    (k1qTargetComposite theory).mapJudgment judgment = judgment :=
  @constitute_projectK1qJudgment theory.objectSignature judgment

theorem k1qTargetComposite_rule
    (theory : K1qTheory)
    (rule : (k1qConstitutedRuleSystem theory.objectSignature).Rule) :
    (k1qTargetComposite theory).mapRule rule = rule :=
  @constitute_projectK1qAcceptedRule theory.objectSignature rule

theorem k1qSourceComposite_derivation
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    HEq ((k1qSourceComposite theory).mapDerivation derivation) derivation :=
  (TheoryMorphism.mapDerivation_heq_of_pointwise
    (k1qSourceComposite theory)
    (TheoryMorphism.identityMorphism theory.ruleSystem)
    (fun judgment =>
      @project_constituteK1qJudgment theory.objectSignature judgment)
    (fun rule =>
      @project_constituteK1qAcceptedRule theory.objectSignature rule)
    derivation).trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem k1qTargetComposite_derivation
    {theory : K1qTheory}
    {judgment : K1qConstitutedJudgment theory.objectSignature}
    (derivation :
      K1qConstitutedChecking.Derivation theory.objectSignature judgment) :
    HEq ((k1qTargetComposite theory).mapDerivation derivation) derivation :=
  (TheoryMorphism.mapDerivation_heq_of_pointwise
    (k1qTargetComposite theory)
    (TheoryMorphism.identityMorphism
      (k1qConstitutedRuleSystem theory.objectSignature))
    (fun judgment =>
      @constitute_projectK1qJudgment theory.objectSignature judgment)
    (fun rule =>
      @constitute_projectK1qAcceptedRule theory.objectSignature rule)
    derivation).trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem k1qEncodeDerivationCode_transport
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : Judgment} (exact : left = right)
    (derivation : system.Derivation left) :
    system.encodeDerivationCode
        (TheoryMorphism.transportDerivation exact derivation) =
      system.encodeDerivationCode derivation := by
  cases exact
  rfl

mutual
  theorem encode_constituteK1qDerivation
      {theory : K1qTheory}
      {judgment : K1qJudgment theory.signature}
      (derivation : K1qChecking.Derivation theory.signature judgment) :
      (k1qConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
          (constituteK1qDerivation derivation) =
        constituteK1qRawDerivationCode
          ((k1qRuleSystem theory.signature).encodeDerivationCode
            derivation) := by
    unfold constituteK1qDerivation
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun judgments derivations =>
        (k1qConstitutedRuleSystem theory.objectSignature).encodeDerivationListCodes
            ((k1qEncodingMorphism theory).mapDerivationList derivations) =
          constituteK1qRawDerivationCodeList
            ((k1qRuleSystem theory.signature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        (k1qConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
            ((k1qEncodingMorphism theory).mapDerivation oneDerivation) =
          constituteK1qRawDerivationCode
            ((k1qRuleSystem theory.signature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      simp only [TheoryMorphism.mapDerivation,
        CheckedRuleSystem.encodeDerivationCode,
        constituteK1qRawDerivationCode]
      rw [k1qEncodeDerivationCode_transport]
      simp only [CheckedRuleSystem.encodeDerivationCode]
      rw [CheckedRuleSystem.encodeDerivationListCodes_transport]
      rw [premisesExact]
      rfl
end

mutual
  theorem encode_reflectK1qConstitutedDerivation
      {theory : K1qTheory}
      {judgment : K1qConstitutedJudgment theory.objectSignature}
      (derivation :
        K1qConstitutedChecking.Derivation theory.objectSignature judgment) :
      theory.ruleSystem.encodeDerivationCode
          ((k1qReflectionMorphism theory).mapDerivation derivation) =
        projectK1qRawDerivationCode
          ((k1qConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
            derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun judgments derivations =>
        theory.ruleSystem.encodeDerivationListCodes
            ((k1qReflectionMorphism theory).mapDerivationList derivations) =
          projectK1qRawDerivationCodeList
            ((k1qConstitutedRuleSystem theory.objectSignature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        theory.ruleSystem.encodeDerivationCode
            ((k1qReflectionMorphism theory).mapDerivation oneDerivation) =
          projectK1qRawDerivationCode
            ((k1qConstitutedRuleSystem theory.objectSignature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      simp only [TheoryMorphism.mapDerivation,
        CheckedRuleSystem.encodeDerivationCode,
        projectK1qRawDerivationCode]
      rw [k1qEncodeDerivationCode_transport]
      simp only [CheckedRuleSystem.encodeDerivationCode]
      rw [CheckedRuleSystem.encodeDerivationListCodes_transport]
      rw [premisesExact]
      rfl
end

theorem k1qForwardCheckerNaturality
    (theory : K1qTheory)
    (code : K1qChecking.RawDerivationCode theory.signature) :
    (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation
        (constituteK1qRawDerivationCode code) =
      Option.map (k1qEncodingMorphism theory).mapCheckedDerivation
        ((k1qRuleSystem theory.signature).checkDerivation code) := by
  cases sourceAccepted :
      (k1qRuleSystem theory.signature).checkDerivation code with
  | some checked =>
      simp only [Option.map]
      have codeExact :=
        (k1qRuleSystem theory.signature).checkDerivation_some_encode
          code checked sourceAccepted
      rw [← codeExact, ← encode_constituteK1qDerivation]
      exact (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation_encode
        ((k1qEncodingMorphism theory).mapDerivation checked.derivation)
  | none =>
      cases targetAccepted :
          (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation
            (constituteK1qRawDerivationCode code) with
      | none => rfl
      | some checked =>
          simp only [Option.map]
          have encodedExact :=
            (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation_some_encode
              (constituteK1qRawDerivationCode code)
              checked targetAccepted
          have projected := congrArg projectK1qRawDerivationCode encodedExact
          rw [project_constituteK1qRawDerivationCode] at projected
          rw [← encode_reflectK1qConstitutedDerivation] at projected
          have accepted :=
            (k1qRuleSystem theory.signature).checkDerivation_encode
              ((k1qReflectionMorphism theory).mapDerivation
                checked.derivation)
          change
            (k1qRuleSystem theory.signature).encodeDerivationCode
                ((k1qReflectionMorphism theory).mapDerivation
                  checked.derivation) = code at projected
          rw [projected, sourceAccepted] at accepted
          contradiction

theorem k1qBackwardCheckerNaturality
    (theory : K1qTheory)
    (code :
      K1qConstitutedChecking.RawDerivationCode theory.objectSignature) :
    (k1qRuleSystem theory.signature).checkDerivation
        (projectK1qRawDerivationCode code) =
      Option.map (k1qReflectionMorphism theory).mapCheckedDerivation
        ((k1qConstitutedRuleSystem theory.objectSignature).checkDerivation
          code) := by
  cases targetAccepted :
      (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation code with
  | some checked =>
      simp only [Option.map]
      have codeExact :=
        (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation_some_encode
          code checked targetAccepted
      rw [← codeExact, ← encode_reflectK1qConstitutedDerivation]
      exact (k1qRuleSystem theory.signature).checkDerivation_encode
        ((k1qReflectionMorphism theory).mapDerivation checked.derivation)
  | none =>
      cases sourceAccepted :
          (k1qRuleSystem theory.signature).checkDerivation
            (projectK1qRawDerivationCode code) with
      | none => rfl
      | some checked =>
          simp only [Option.map]
          have encodedExact :=
            (k1qRuleSystem theory.signature).checkDerivation_some_encode
              (projectK1qRawDerivationCode code)
              checked sourceAccepted
          have constituted := congrArg
            (@constituteK1qRawDerivationCode theory.objectSignature)
            encodedExact
          rw [constitute_projectK1qRawDerivationCode] at constituted
          rw [← encode_constituteK1qDerivation] at constituted
          have accepted :=
            (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation_encode
                ((k1qEncodingMorphism theory).mapDerivation
                  checked.derivation)
          unfold constituteK1qDerivation at constituted
          have acceptedCode :=
            (congrArg
              (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation
              constituted).symm.trans accepted
          rw [targetAccepted] at acceptedCode
          contradiction

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceComposite
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTargetComposite
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceComposite_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceComposite_rule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTargetComposite_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTargetComposite_rule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceComposite_derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTargetComposite_derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qEncodeDerivationCode_transport
#print axioms ConstitutiveSearch.TheoryReconstruction.encode_constituteK1qDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.encode_reflectK1qConstitutedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qForwardCheckerNaturality
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qBackwardCheckerNaturality
/- AXIOM_AUDIT_END -/
