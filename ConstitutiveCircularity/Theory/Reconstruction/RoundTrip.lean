import ConstitutiveCircularity.Theory.Reconstruction.Reflection

/-!
# Exact round trips of the `K1p` reconstruction

The canonical forward and backward morphisms form exact proof-relevant
retractions on judgments, rules and derivations.  Derivation equalities use
the explicit judgment transports forced by the dependent indices.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

theorem project_constituteAcceptedRule
    {signature : K1pBindingSignature}
    (rule : (k1pRuleSystem signature).Rule) :
    projectAcceptedRule (constituteAcceptedRule rule) = rule := by
  apply Subtype.ext
  exact project_constituteRuleCode
    ((k1pRuleSystem signature).encodeRule rule)

theorem constitute_projectAcceptedRule
    {signature : K1pBindingSignature}
    (rule : (k1pConstitutedRuleSystem signature).Rule) :
    constituteAcceptedRule (projectAcceptedRule rule) = rule := by
  apply Subtype.ext
  exact constitute_projectRuleCode
    ((k1pConstitutedRuleSystem signature).encodeRule rule)

mutual
  theorem project_constituteRawDerivationCode
      {signature : K1pBindingSignature}
      (code : K1pChecking.RawDerivationCode signature) :
      projectRawDerivationCode (constituteRawDerivationCode code) = code := by
    cases code with
    | apply rule children =>
        change K1pRuleCode signature at rule
        change CheckedRuleSystem.RawDerivationCode.apply
            (projectRuleCode (constituteRuleCode rule))
            (projectRawDerivationCodeList
              (constituteRawDerivationCodeList children)) =
          CheckedRuleSystem.RawDerivationCode.apply rule children
        rw [project_constituteRuleCode,
          project_constituteRawDerivationCodeList]

  theorem project_constituteRawDerivationCodeList
      {signature : K1pBindingSignature}
      (codes : List (K1pChecking.RawDerivationCode signature)) :
      projectRawDerivationCodeList
          (constituteRawDerivationCodeList codes) = codes := by
    cases codes with
    | nil => rfl
    | cons head tail =>
        change projectRawDerivationCode (constituteRawDerivationCode head) ::
            projectRawDerivationCodeList
              (constituteRawDerivationCodeList tail) =
          head :: tail
        rw [project_constituteRawDerivationCode,
          project_constituteRawDerivationCodeList]
end

mutual
  theorem constitute_projectRawDerivationCode
      {signature : K1pBindingSignature}
      (code : K1pConstitutedChecking.RawDerivationCode signature) :
      constituteRawDerivationCode (projectRawDerivationCode code) = code := by
    cases code with
    | apply rule children =>
        change K1pConstitutedRuleCode signature at rule
        change CheckedRuleSystem.RawDerivationCode.apply
            (constituteRuleCode (projectRuleCode rule))
            (constituteRawDerivationCodeList
              (projectRawDerivationCodeList children)) =
          CheckedRuleSystem.RawDerivationCode.apply rule children
        rw [constitute_projectRuleCode,
          constitute_projectRawDerivationCodeList]

  theorem constitute_projectRawDerivationCodeList
      {signature : K1pBindingSignature}
      (codes : List (K1pConstitutedChecking.RawDerivationCode signature)) :
      constituteRawDerivationCodeList
          (projectRawDerivationCodeList codes) = codes := by
    cases codes with
    | nil => rfl
    | cons head tail =>
        change constituteRawDerivationCode (projectRawDerivationCode head) ::
            constituteRawDerivationCodeList
              (projectRawDerivationCodeList tail) =
          head :: tail
        rw [constitute_projectRawDerivationCode,
          constitute_projectRawDerivationCodeList]
end

theorem transportedDerivation_eq_of_heq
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
theorem sourceDerivationRoundTripHEq
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    HEq
      ((k1pReflectionMorphism theory).mapDerivation
        ((k1pEncodingMorphism theory).mapDerivation derivation))
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (k1pEncodingMorphism theory) (k1pReflectionMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (k1pEncodingMorphism theory) (k1pReflectionMorphism theory) derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite (TheoryMorphism.identityMorphism theory.ruleSystem)
    project_constituteJudgment project_constituteAcceptedRule derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact (heq_of_eq sequence.symm).trans
    (compared.trans (heq_of_eq identity))

theorem sourceDerivationRoundTrip
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    TheoryMorphism.transportDerivation
        (project_constituteJudgment judgment)
        ((k1pReflectionMorphism theory).mapDerivation
          ((k1pEncodingMorphism theory).mapDerivation derivation)) =
      derivation := by
  exact transportedDerivation_eq_of_heq
    (project_constituteJudgment judgment) _ _
    (sourceDerivationRoundTripHEq derivation)

theorem reflect_constituteDerivation
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    reflectDerivation (constituteDerivation derivation) = derivation :=
  sourceDerivationRoundTrip derivation

/-- Mapping a target derivation backward and forward is heterogeneous-equal
to the received target derivation before the forced target transport. -/
theorem targetDerivationRoundTripHEq
    {theory : ReconstructibleTheory}
    {judgment : K1pConstitutedJudgment theory.signature}
    (derivation : K1pConstitutedChecking.Derivation
      theory.signature judgment) :
    HEq
      ((k1pEncodingMorphism theory).mapDerivation
        ((k1pReflectionMorphism theory).mapDerivation derivation))
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (k1pReflectionMorphism theory) (k1pEncodingMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (k1pReflectionMorphism theory) (k1pEncodingMorphism theory) derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite
    (TheoryMorphism.identityMorphism
      (k1pConstitutedRuleSystem theory.signature))
    constitute_projectJudgment constitute_projectAcceptedRule derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact (heq_of_eq sequence.symm).trans
    (compared.trans (heq_of_eq identity))

theorem targetDerivationRoundTrip
    {theory : ReconstructibleTheory}
    {judgment : K1pConstitutedJudgment theory.signature}
    (derivation : K1pConstitutedChecking.Derivation
      theory.signature judgment) :
    TheoryMorphism.transportDerivation
        (constitute_projectJudgment judgment)
        ((k1pEncodingMorphism theory).mapDerivation
          ((k1pReflectionMorphism theory).mapDerivation derivation)) =
      derivation := by
  exact transportedDerivation_eq_of_heq
    (constitute_projectJudgment judgment) _ _
    (targetDerivationRoundTripHEq derivation)

theorem constituteRuleCode_injective
    {signature : K1pBindingSignature} :
    Function.Injective (@constituteRuleCode signature) := by
  intro left right exact
  have projected := congrArg projectRuleCode exact
  simpa only [project_constituteRuleCode] using projected

theorem projectRuleCode_injective
    {signature : K1pBindingSignature} :
    Function.Injective (@projectRuleCode signature) := by
  intro left right exact
  have constituted := congrArg constituteRuleCode exact
  simpa only [constitute_projectRuleCode] using constituted

theorem constituteDerivation_injective
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature} :
    Function.Injective
      (@constituteDerivation theory judgment) := by
  intro left right exact
  have reflected := congrArg reflectDerivation exact
  simpa only [reflect_constituteDerivation] using reflected

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.transportedDerivation_eq_of_heq
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceDerivationRoundTripHEq
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceDerivationRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.reflect_constituteDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.targetDerivationRoundTripHEq
#print axioms ConstitutiveSearch.TheoryReconstruction.targetDerivationRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteRuleCode_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.projectRuleCode_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteDerivation_injective
/- AXIOM_AUDIT_END -/
