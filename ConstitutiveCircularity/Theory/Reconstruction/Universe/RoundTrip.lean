import ConstitutiveCircularity.Theory.Reconstruction.Universe.Reflection

/-!
# Exact round trips of the `K1p` reconstruction

The canonical forward and backward morphisms form exact proof-relevant
retractions on judgments, rules and derivations.  Derivation equalities use
the explicit judgment transports forced by the dependent indices.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

theorem project_constituteK1uAcceptedRule
    {signature : K1uObjectSignature}
    (rule : (k1uRuleSystem signature.extension).Rule) :
    projectK1uAcceptedRule (constituteK1uAcceptedRule rule) = rule := by
  apply Subtype.ext
  exact project_constituteK1uRuleCode
    ((k1uRuleSystem signature.extension).encodeRule rule)

theorem constitute_projectK1uAcceptedRule
    {signature : K1uObjectSignature}
    (rule : (k1uConstitutedRuleSystem signature).Rule) :
    constituteK1uAcceptedRule (projectK1uAcceptedRule rule) = rule := by
  apply Subtype.ext
  exact constitute_projectK1uRuleCode
    ((k1uConstitutedRuleSystem signature).encodeRule rule)

mutual
  theorem project_constituteK1uRawDerivationCode
      {signature : K1uObjectSignature}
      (code : K1uChecking.RawDerivationCode signature.extension) :
      projectK1uRawDerivationCode (constituteK1uRawDerivationCode code) = code := by
    cases code with
    | apply rule children =>
        change K1uRuleCode signature.extension at rule
        change CheckedRuleSystem.RawDerivationCode.apply
            (projectK1uRuleCode (constituteK1uRuleCode rule))
            (projectK1uRawDerivationCodeList
              (constituteK1uRawDerivationCodeList children)) =
          CheckedRuleSystem.RawDerivationCode.apply rule children
        rw [project_constituteK1uRuleCode,
          project_constituteK1uRawDerivationCodeList]

  theorem project_constituteK1uRawDerivationCodeList
      {signature : K1uObjectSignature}
      (codes : List (K1uChecking.RawDerivationCode signature.extension)) :
      projectK1uRawDerivationCodeList
          (constituteK1uRawDerivationCodeList codes) = codes := by
    cases codes with
    | nil => rfl
    | cons head tail =>
        change projectK1uRawDerivationCode (constituteK1uRawDerivationCode head) ::
            projectK1uRawDerivationCodeList
              (constituteK1uRawDerivationCodeList tail) =
          head :: tail
        rw [project_constituteK1uRawDerivationCode,
          project_constituteK1uRawDerivationCodeList]
end

mutual
  theorem constitute_projectK1uRawDerivationCode
      {signature : K1uObjectSignature}
      (code : K1uConstitutedChecking.RawDerivationCode signature) :
      constituteK1uRawDerivationCode (projectK1uRawDerivationCode code) = code := by
    cases code with
    | apply rule children =>
        change K1uConstitutedRuleCode signature at rule
        change CheckedRuleSystem.RawDerivationCode.apply
            (constituteK1uRuleCode (projectK1uRuleCode rule))
            (constituteK1uRawDerivationCodeList
              (projectK1uRawDerivationCodeList children)) =
          CheckedRuleSystem.RawDerivationCode.apply rule children
        rw [constitute_projectK1uRuleCode,
          constitute_projectK1uRawDerivationCodeList]

  theorem constitute_projectK1uRawDerivationCodeList
      {signature : K1uObjectSignature}
      (codes : List (K1uConstitutedChecking.RawDerivationCode signature)) :
      constituteK1uRawDerivationCodeList
          (projectK1uRawDerivationCodeList codes) = codes := by
    cases codes with
    | nil => rfl
    | cons head tail =>
        change constituteK1uRawDerivationCode (projectK1uRawDerivationCode head) ::
            constituteK1uRawDerivationCodeList
              (projectK1uRawDerivationCodeList tail) =
          head :: tail
        rw [constitute_projectK1uRawDerivationCode,
          constitute_projectK1uRawDerivationCodeList]
end

theorem k1uTransportedDerivation_eq_of_heq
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
theorem k1uSourceDerivationRoundTripHEq
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    HEq
      ((k1uReflectionMorphism theory).mapDerivation
        ((k1uEncodingMorphism theory).mapDerivation derivation))
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (k1uEncodingMorphism theory) (k1uReflectionMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (k1uEncodingMorphism theory) (k1uReflectionMorphism theory) derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite (TheoryMorphism.identityMorphism theory.ruleSystem)
    (fun judgment =>
      @project_constituteK1uJudgment theory.objectSignature judgment)
    (fun rule =>
      @project_constituteK1uAcceptedRule theory.objectSignature rule)
    derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact (heq_of_eq sequence.symm).trans
    (compared.trans (heq_of_eq identity))

theorem k1uSourceDerivationRoundTrip
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    TheoryMorphism.transportDerivation
        (@project_constituteK1uJudgment theory.objectSignature judgment)
        ((k1uReflectionMorphism theory).mapDerivation
          ((k1uEncodingMorphism theory).mapDerivation derivation)) =
      derivation := by
  exact k1uTransportedDerivation_eq_of_heq
    (@project_constituteK1uJudgment theory.objectSignature judgment) _ _
    (k1uSourceDerivationRoundTripHEq derivation)

theorem reflect_constituteK1uDerivation
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    reflectK1uConstitutedDerivation (constituteK1uDerivation derivation) = derivation :=
  k1uSourceDerivationRoundTrip derivation

/-- Mapping a target derivation backward and forward is heterogeneous-equal
to the received target derivation before the forced target transport. -/
theorem k1uTargetDerivationRoundTripHEq
    {theory : K1uTheory}
    {judgment : K1uConstitutedJudgment theory.objectSignature}
    (derivation : K1uConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    HEq
      ((k1uEncodingMorphism theory).mapDerivation
        ((k1uReflectionMorphism theory).mapDerivation derivation))
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (k1uReflectionMorphism theory) (k1uEncodingMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (k1uReflectionMorphism theory) (k1uEncodingMorphism theory) derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite
    (TheoryMorphism.identityMorphism
      (k1uConstitutedRuleSystem theory.objectSignature))
    (fun judgment =>
      @constitute_projectK1uJudgment theory.objectSignature judgment)
    (fun rule =>
      @constitute_projectK1uAcceptedRule theory.objectSignature rule)
    derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact (heq_of_eq sequence.symm).trans
    (compared.trans (heq_of_eq identity))

theorem k1uTargetDerivationRoundTrip
    {theory : K1uTheory}
    {judgment : K1uConstitutedJudgment theory.objectSignature}
    (derivation : K1uConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    TheoryMorphism.transportDerivation
        (@constitute_projectK1uJudgment theory.objectSignature judgment)
        ((k1uEncodingMorphism theory).mapDerivation
          ((k1uReflectionMorphism theory).mapDerivation derivation)) =
      derivation := by
  exact k1uTransportedDerivation_eq_of_heq
    (@constitute_projectK1uJudgment theory.objectSignature judgment) _ _
    (k1uTargetDerivationRoundTripHEq derivation)

theorem constituteK1uRuleCode_injective
    {signature : K1uObjectSignature} :
    Function.Injective (@constituteK1uRuleCode signature) := by
  intro left right exact
  have projected := congrArg projectK1uRuleCode exact
  simpa only [project_constituteK1uRuleCode] using projected

theorem projectK1uRuleCode_injective
    {signature : K1uObjectSignature} :
    Function.Injective (@projectK1uRuleCode signature) := by
  intro left right exact
  have constituted := congrArg constituteK1uRuleCode exact
  simpa only [constitute_projectK1uRuleCode] using constituted

theorem constituteK1uDerivation_injective
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature} :
    Function.Injective
      (@constituteK1uDerivation theory judgment) := by
  intro left right exact
  have reflected := congrArg reflectK1uConstitutedDerivation exact
  simpa only [reflect_constituteK1uDerivation] using reflected

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTransportedDerivation_eq_of_heq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceDerivationRoundTripHEq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceDerivationRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.reflect_constituteK1uDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTargetDerivationRoundTripHEq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTargetDerivationRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uRuleCode_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uRuleCode_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uDerivation_injective
/- AXIOM_AUDIT_END -/
