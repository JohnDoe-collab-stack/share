import ConstitutiveCircularity.Theory.Reconstruction.ConstitutedDerivationHistory

/-!
# Canonical functoriality and checker naturality

No category of signatures is postulated. The only composites are the canonical
encoding/reflection pair of one received reconstructible theory.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

def sourceComposite (theory : ReconstructibleTheory) :
    TheoryMorphism theory.ruleSystem theory.ruleSystem :=
  TheoryMorphism.composeMorphism
    (k1pEncodingMorphism theory) (k1pReflectionMorphism theory)

def targetComposite (theory : ReconstructibleTheory) :
    TheoryMorphism (k1pConstitutedRuleSystem theory.signature)
      (k1pConstitutedRuleSystem theory.signature) :=
  TheoryMorphism.composeMorphism
    (k1pReflectionMorphism theory) (k1pEncodingMorphism theory)

theorem sourceComposite_judgment
    (theory : ReconstructibleTheory)
    (judgment : K1pJudgment theory.signature) :
    (sourceComposite theory).mapJudgment judgment = judgment :=
  project_constituteJudgment judgment

theorem sourceComposite_rule
    (theory : ReconstructibleTheory)
    (rule : theory.ruleSystem.Rule) :
    (sourceComposite theory).mapRule rule = rule :=
  project_constituteAcceptedRule rule

theorem targetComposite_judgment
    (theory : ReconstructibleTheory)
    (judgment : K1pConstitutedJudgment theory.signature) :
    (targetComposite theory).mapJudgment judgment = judgment :=
  constitute_projectJudgment judgment

theorem targetComposite_rule
    (theory : ReconstructibleTheory)
    (rule : (k1pConstitutedRuleSystem theory.signature).Rule) :
    (targetComposite theory).mapRule rule = rule :=
  constitute_projectAcceptedRule rule

theorem sourceComposite_derivation
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    HEq ((sourceComposite theory).mapDerivation derivation) derivation :=
  (TheoryMorphism.mapDerivation_heq_of_pointwise
    (sourceComposite theory)
    (TheoryMorphism.identityMorphism theory.ruleSystem)
    project_constituteJudgment project_constituteAcceptedRule derivation).trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem targetComposite_derivation
    {theory : ReconstructibleTheory}
    {judgment : K1pConstitutedJudgment theory.signature}
    (derivation :
      K1pConstitutedChecking.Derivation theory.signature judgment) :
    HEq ((targetComposite theory).mapDerivation derivation) derivation :=
  (TheoryMorphism.mapDerivation_heq_of_pointwise
    (targetComposite theory)
    (TheoryMorphism.identityMorphism
      (k1pConstitutedRuleSystem theory.signature))
    constitute_projectJudgment constitute_projectAcceptedRule derivation).trans
      (heq_of_eq (TheoryMorphism.mapDerivation_identity derivation))

theorem encodeDerivationCode_transport
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : Judgment} (exact : left = right)
    (derivation : system.Derivation left) :
    system.encodeDerivationCode
        (TheoryMorphism.transportDerivation exact derivation) =
      system.encodeDerivationCode derivation := by
  cases exact
  rfl

mutual
  theorem encode_constituteDerivation
      {theory : ReconstructibleTheory}
      {judgment : K1pJudgment theory.signature}
      (derivation : K1pChecking.Derivation theory.signature judgment) :
      (k1pConstitutedRuleSystem theory.signature).encodeDerivationCode
          (constituteDerivation derivation) =
        constituteRawDerivationCode
          ((k1pRuleSystem theory.signature).encodeDerivationCode
            derivation) := by
    unfold constituteDerivation
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun judgments derivations =>
        (k1pConstitutedRuleSystem theory.signature).encodeDerivationListCodes
            ((k1pEncodingMorphism theory).mapDerivationList derivations) =
          constituteRawDerivationCodeList
            ((k1pRuleSystem theory.signature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        (k1pConstitutedRuleSystem theory.signature).encodeDerivationCode
            ((k1pEncodingMorphism theory).mapDerivation oneDerivation) =
          constituteRawDerivationCode
            ((k1pRuleSystem theory.signature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      simp only [TheoryMorphism.mapDerivation,
        CheckedRuleSystem.encodeDerivationCode,
        constituteRawDerivationCode]
      rw [encodeDerivationCode_transport]
      simp only [CheckedRuleSystem.encodeDerivationCode]
      rw [CheckedRuleSystem.encodeDerivationListCodes_transport]
      rw [premisesExact]
      rfl
end

mutual
  theorem encode_reflectDerivation
      {theory : ReconstructibleTheory}
      {judgment : K1pConstitutedJudgment theory.signature}
      (derivation :
        K1pConstitutedChecking.Derivation theory.signature judgment) :
      theory.ruleSystem.encodeDerivationCode
          ((k1pReflectionMorphism theory).mapDerivation derivation) =
        projectRawDerivationCode
          ((k1pConstitutedRuleSystem theory.signature).encodeDerivationCode
            derivation) := by
    refine CheckedRuleSystem.Derivation.rec
      (motive_1 := fun judgments derivations =>
        theory.ruleSystem.encodeDerivationListCodes
            ((k1pReflectionMorphism theory).mapDerivationList derivations) =
          projectRawDerivationCodeList
            ((k1pConstitutedRuleSystem theory.signature).encodeDerivationListCodes
              derivations))
      (motive_2 := fun _ oneDerivation =>
        theory.ruleSystem.encodeDerivationCode
            ((k1pReflectionMorphism theory).mapDerivation oneDerivation) =
          projectRawDerivationCode
            ((k1pConstitutedRuleSystem theory.signature).encodeDerivationCode
              oneDerivation))
      ?_ ?_ ?_ derivation
    · rfl
    · intro _ _ head tail headExact tailExact
      change _ :: _ = _ :: _
      rw [headExact, tailExact]
    · intro rule premises premisesExact
      simp only [TheoryMorphism.mapDerivation,
        CheckedRuleSystem.encodeDerivationCode,
        projectRawDerivationCode]
      rw [encodeDerivationCode_transport]
      simp only [CheckedRuleSystem.encodeDerivationCode]
      rw [CheckedRuleSystem.encodeDerivationListCodes_transport]
      rw [premisesExact]
      rfl
end

theorem forwardCheckerNaturality
    (theory : ReconstructibleTheory)
    (code : K1pChecking.RawDerivationCode theory.signature) :
    (k1pConstitutedRuleSystem theory.signature).checkDerivation
        (constituteRawDerivationCode code) =
      Option.map (k1pEncodingMorphism theory).mapCheckedDerivation
        ((k1pRuleSystem theory.signature).checkDerivation code) := by
  cases sourceAccepted :
      (k1pRuleSystem theory.signature).checkDerivation code with
  | some checked =>
      simp only [Option.map]
      have codeExact :=
        (k1pRuleSystem theory.signature).checkDerivation_some_encode
          code checked sourceAccepted
      rw [← codeExact, ← encode_constituteDerivation]
      exact (k1pConstitutedRuleSystem theory.signature).checkDerivation_encode
        ((k1pEncodingMorphism theory).mapDerivation checked.derivation)
  | none =>
      cases targetAccepted :
          (k1pConstitutedRuleSystem theory.signature).checkDerivation
            (constituteRawDerivationCode code) with
      | none => rfl
      | some checked =>
          simp only [Option.map]
          have encodedExact :=
            (k1pConstitutedRuleSystem theory.signature).checkDerivation_some_encode
              (constituteRawDerivationCode code)
              checked targetAccepted
          have projected := congrArg projectRawDerivationCode encodedExact
          rw [project_constituteRawDerivationCode] at projected
          rw [← encode_reflectDerivation] at projected
          have accepted :=
            (k1pRuleSystem theory.signature).checkDerivation_encode
              ((k1pReflectionMorphism theory).mapDerivation
                checked.derivation)
          change
            (k1pRuleSystem theory.signature).encodeDerivationCode
                ((k1pReflectionMorphism theory).mapDerivation
                  checked.derivation) = code at projected
          rw [projected, sourceAccepted] at accepted
          contradiction

theorem backwardCheckerNaturality
    (theory : ReconstructibleTheory)
    (code :
      K1pConstitutedChecking.RawDerivationCode theory.signature) :
    (k1pRuleSystem theory.signature).checkDerivation
        (projectRawDerivationCode code) =
      Option.map (k1pReflectionMorphism theory).mapCheckedDerivation
        ((k1pConstitutedRuleSystem theory.signature).checkDerivation
          code) := by
  cases targetAccepted :
      (k1pConstitutedRuleSystem theory.signature).checkDerivation code with
  | some checked =>
      simp only [Option.map]
      have codeExact :=
        (k1pConstitutedRuleSystem theory.signature).checkDerivation_some_encode
          code checked targetAccepted
      rw [← codeExact, ← encode_reflectDerivation]
      exact (k1pRuleSystem theory.signature).checkDerivation_encode
        ((k1pReflectionMorphism theory).mapDerivation checked.derivation)
  | none =>
      cases sourceAccepted :
          (k1pRuleSystem theory.signature).checkDerivation
            (projectRawDerivationCode code) with
      | none => rfl
      | some checked =>
          simp only [Option.map]
          have encodedExact :=
            (k1pRuleSystem theory.signature).checkDerivation_some_encode
              (projectRawDerivationCode code)
              checked sourceAccepted
          have constituted := congrArg constituteRawDerivationCode encodedExact
          rw [constitute_projectRawDerivationCode] at constituted
          rw [← encode_constituteDerivation] at constituted
          have accepted :=
            (k1pConstitutedRuleSystem theory.signature).checkDerivation_encode
                ((k1pEncodingMorphism theory).mapDerivation
                  checked.derivation)
          unfold constituteDerivation at constituted
          have acceptedCode :=
            (congrArg
              (k1pConstitutedRuleSystem theory.signature).checkDerivation
              constituted).symm.trans accepted
          rw [targetAccepted] at acceptedCode
          contradiction

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceComposite
#print axioms ConstitutiveSearch.TheoryReconstruction.targetComposite
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceComposite_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceComposite_rule
#print axioms ConstitutiveSearch.TheoryReconstruction.targetComposite_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.targetComposite_rule
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceComposite_derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.targetComposite_derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeDerivationCode_transport
#print axioms ConstitutiveSearch.TheoryReconstruction.encode_constituteDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.encode_reflectDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.forwardCheckerNaturality
#print axioms ConstitutiveSearch.TheoryReconstruction.backwardCheckerNaturality
/- AXIOM_AUDIT_END -/
