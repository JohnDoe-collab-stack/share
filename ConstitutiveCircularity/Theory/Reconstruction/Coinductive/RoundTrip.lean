import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Reflection

/-!
# Exact round trips of the `K1Infinity` reconstruction

The canonical forward and backward morphisms form exact proof-relevant
retractions on judgments, rules and derivations.  Derivation equalities use
the explicit judgment transports forced by the dependent indices.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

theorem project_constituteK1InfinityAcceptedRule
    {signature : K1InfinityObjectSignature}
    (rule : (k1InfinityRuleSystem signature.extension).Rule) :
    projectK1InfinityAcceptedRule (constituteK1InfinityAcceptedRule rule) = rule := by
  apply Subtype.ext
  exact project_constituteK1InfinityRuleCode
    ((k1InfinityRuleSystem signature.extension).encodeRule rule)

theorem constitute_projectK1InfinityAcceptedRule
    {signature : K1InfinityObjectSignature}
    (rule : (k1InfinityConstitutedRuleSystem signature).Rule) :
    constituteK1InfinityAcceptedRule (projectK1InfinityAcceptedRule rule) = rule := by
  apply Subtype.ext
  exact constitute_projectK1InfinityConstitutedRuleCode
    ((k1InfinityConstitutedRuleSystem signature).encodeRule rule)

mutual
  theorem project_constituteK1InfinityRawDerivationCode
      {signature : K1InfinityObjectSignature}
      (code : K1InfinityChecking.RawDerivationCode signature.extension) :
      projectK1InfinityRawDerivationCode (constituteK1InfinityRawDerivationCode code) = code := by
    cases code with
    | apply rule children =>
        change K1InfinityRuleCode signature.extension at rule
        change CheckedRuleSystem.RawDerivationCode.apply
            (projectK1InfinityConstitutedRuleCode (constituteK1InfinityRuleCode rule))
            (projectK1InfinityRawDerivationCodeList
              (constituteK1InfinityRawDerivationCodeList children)) =
          CheckedRuleSystem.RawDerivationCode.apply rule children
        rw [project_constituteK1InfinityRuleCode,
          project_constituteK1InfinityRawDerivationCodeList]

  theorem project_constituteK1InfinityRawDerivationCodeList
      {signature : K1InfinityObjectSignature}
      (codes : List (K1InfinityChecking.RawDerivationCode signature.extension)) :
      projectK1InfinityRawDerivationCodeList
          (constituteK1InfinityRawDerivationCodeList codes) = codes := by
    cases codes with
    | nil => rfl
    | cons head tail =>
        change projectK1InfinityRawDerivationCode (constituteK1InfinityRawDerivationCode head) ::
            projectK1InfinityRawDerivationCodeList
              (constituteK1InfinityRawDerivationCodeList tail) =
          head :: tail
        rw [project_constituteK1InfinityRawDerivationCode,
          project_constituteK1InfinityRawDerivationCodeList]
end

mutual
  theorem constitute_projectK1InfinityRawDerivationCode
      {signature : K1InfinityObjectSignature}
      (code : K1InfinityConstitutedChecking.RawDerivationCode signature) :
      constituteK1InfinityRawDerivationCode (projectK1InfinityRawDerivationCode code) = code := by
    cases code with
    | apply rule children =>
        change K1InfinityConstitutedRuleCode signature at rule
        change CheckedRuleSystem.RawDerivationCode.apply
            (constituteK1InfinityRuleCode
              (projectK1InfinityConstitutedRuleCode rule))
            (constituteK1InfinityRawDerivationCodeList
              (projectK1InfinityRawDerivationCodeList children)) =
          CheckedRuleSystem.RawDerivationCode.apply rule children
        rw [constitute_projectK1InfinityConstitutedRuleCode,
          constitute_projectK1InfinityRawDerivationCodeList]

  theorem constitute_projectK1InfinityRawDerivationCodeList
      {signature : K1InfinityObjectSignature}
      (codes : List (K1InfinityConstitutedChecking.RawDerivationCode signature)) :
      constituteK1InfinityRawDerivationCodeList
          (projectK1InfinityRawDerivationCodeList codes) = codes := by
    cases codes with
    | nil => rfl
    | cons head tail =>
        change constituteK1InfinityRawDerivationCode (projectK1InfinityRawDerivationCode head) ::
            constituteK1InfinityRawDerivationCodeList
              (projectK1InfinityRawDerivationCodeList tail) =
          head :: tail
        rw [constitute_projectK1InfinityRawDerivationCode,
          constitute_projectK1InfinityRawDerivationCodeList]
end

theorem k1InfinityTransportedDerivation_eq_of_heq
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : Judgment}
    (judgmentExact : left = right)
    (leftDerivation : system.Derivation left)
    (rightDerivation : system.Derivation right)
    (derivationExact : HEq leftDerivation rightDerivation) :
    TheoryMorphism.transportDerivation judgmentExact leftDerivation =
      rightDerivation := by
  cases judgmentExact
  exact eq_of_heq derivationExact

/-- Mapping a source derivation forward and backward is heterogeneous-equal
to the received derivation before the forced judgment transport. -/
theorem k1InfinitySourceDerivationRoundTripHEq
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    HEq
      ((k1InfinityReflectionMorphism theory).mapDerivation
        ((k1InfinityEncodingMorphism theory).mapDerivation derivation))
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (k1InfinityEncodingMorphism theory) (k1InfinityReflectionMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (k1InfinityEncodingMorphism theory) (k1InfinityReflectionMorphism theory) derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite (TheoryMorphism.identityMorphism theory.ruleSystem)
    (fun judgment =>
      @project_constituteK1InfinityJudgment theory.objectSignature judgment)
    (fun rule =>
      @project_constituteK1InfinityAcceptedRule theory.objectSignature rule)
    derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact (heq_of_eq sequence.symm).trans
    (compared.trans (heq_of_eq identity))

theorem k1InfinitySourceDerivationRoundTrip
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    TheoryMorphism.transportDerivation
        (@project_constituteK1InfinityJudgment theory.objectSignature judgment)
        ((k1InfinityReflectionMorphism theory).mapDerivation
          ((k1InfinityEncodingMorphism theory).mapDerivation derivation)) =
      derivation := by
  exact k1InfinityTransportedDerivation_eq_of_heq
    (@project_constituteK1InfinityJudgment theory.objectSignature judgment) _ _
    (k1InfinitySourceDerivationRoundTripHEq derivation)

theorem reflect_constituteK1InfinityDerivation
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    reflectK1InfinityDerivation (constituteK1InfinityDerivation derivation) = derivation :=
  k1InfinitySourceDerivationRoundTrip derivation

/-- Mapping a target derivation backward and forward is heterogeneous-equal
to the received target derivation before the forced target transport. -/
theorem k1InfinityTargetDerivationRoundTripHEq
    {theory : K1InfinityTheory}
    {judgment : K1InfinityConstitutedJudgment theory.objectSignature}
    (derivation : K1InfinityConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    HEq
      ((k1InfinityEncodingMorphism theory).mapDerivation
        ((k1InfinityReflectionMorphism theory).mapDerivation derivation))
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (k1InfinityReflectionMorphism theory) (k1InfinityEncodingMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (k1InfinityReflectionMorphism theory) (k1InfinityEncodingMorphism theory) derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite
    (TheoryMorphism.identityMorphism
      (k1InfinityConstitutedRuleSystem theory.objectSignature))
    (fun judgment =>
      @constitute_projectK1InfinityJudgment theory.objectSignature judgment)
    (fun rule =>
      @constitute_projectK1InfinityAcceptedRule theory.objectSignature rule)
    derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact (heq_of_eq sequence.symm).trans
    (compared.trans (heq_of_eq identity))

theorem k1InfinityTargetDerivationRoundTrip
    {theory : K1InfinityTheory}
    {judgment : K1InfinityConstitutedJudgment theory.objectSignature}
    (derivation : K1InfinityConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    TheoryMorphism.transportDerivation
        (@constitute_projectK1InfinityJudgment theory.objectSignature judgment)
        ((k1InfinityEncodingMorphism theory).mapDerivation
          ((k1InfinityReflectionMorphism theory).mapDerivation derivation)) =
      derivation := by
  exact k1InfinityTransportedDerivation_eq_of_heq
    (@constitute_projectK1InfinityJudgment theory.objectSignature judgment) _ _
    (k1InfinityTargetDerivationRoundTripHEq derivation)

theorem constituteK1InfinityRuleCode_injective
    {signature : K1InfinityObjectSignature} :
    Function.Injective (@constituteK1InfinityRuleCode signature) := by
  intro left right exact
  have projected := congrArg projectK1InfinityConstitutedRuleCode exact
  simpa only [project_constituteK1InfinityRuleCode] using projected

theorem projectK1InfinityConstitutedRuleCode_injective
    {signature : K1InfinityObjectSignature} :
    Function.Injective (@projectK1InfinityConstitutedRuleCode signature) := by
  intro left right exact
  have constituted := congrArg constituteK1InfinityRuleCode exact
  simpa only [constitute_projectK1InfinityConstitutedRuleCode] using constituted

theorem constituteK1InfinityDerivation_injective
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature} :
    Function.Injective
      (@constituteK1InfinityDerivation theory judgment) := by
  intro left right exact
  have reflected := congrArg reflectK1InfinityDerivation exact
  simpa only [reflect_constituteK1InfinityDerivation] using reflected

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTransportedDerivation_eq_of_heq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceDerivationRoundTripHEq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceDerivationRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.reflect_constituteK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetDerivationRoundTripHEq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetDerivationRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityRuleCode_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityConstitutedRuleCode_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityDerivation_injective
/- AXIOM_AUDIT_END -/
