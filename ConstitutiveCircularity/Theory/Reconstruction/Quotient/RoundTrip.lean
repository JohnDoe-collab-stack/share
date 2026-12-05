import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Reflection

/-!
# Exact round trips of the `K1p` reconstruction

The canonical forward and backward morphisms form exact proof-relevant
retractions on judgments, rules and derivations.  Derivation equalities use
the explicit judgment transports forced by the dependent indices.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

theorem project_constituteK1qAcceptedRule
    {signature : K1qObjectSignature}
    (rule : (k1qRuleSystem signature.extension).Rule) :
    projectK1qAcceptedRule (constituteK1qAcceptedRule rule) = rule := by
  apply Subtype.ext
  exact project_constituteK1qRuleCode
    ((k1qRuleSystem signature.extension).encodeRule rule)

theorem constitute_projectK1qAcceptedRule
    {signature : K1qObjectSignature}
    (rule : (k1qConstitutedRuleSystem signature).Rule) :
    constituteK1qAcceptedRule (projectK1qAcceptedRule rule) = rule := by
  apply Subtype.ext
  exact constitute_projectK1qRuleCode
    ((k1qConstitutedRuleSystem signature).encodeRule rule)

mutual
  theorem project_constituteK1qRawDerivationCode
      {signature : K1qObjectSignature}
      (code : K1qChecking.RawDerivationCode signature.extension) :
      projectK1qRawDerivationCode (constituteK1qRawDerivationCode code) = code := by
    cases code with
    | apply rule children =>
        change K1qRuleCode signature.extension at rule
        change CheckedRuleSystem.RawDerivationCode.apply
            (projectK1qRuleCode (constituteK1qRuleCode rule))
            (projectK1qRawDerivationCodeList
              (constituteK1qRawDerivationCodeList children)) =
          CheckedRuleSystem.RawDerivationCode.apply rule children
        rw [project_constituteK1qRuleCode,
          project_constituteK1qRawDerivationCodeList]

  theorem project_constituteK1qRawDerivationCodeList
      {signature : K1qObjectSignature}
      (codes : List (K1qChecking.RawDerivationCode signature.extension)) :
      projectK1qRawDerivationCodeList
          (constituteK1qRawDerivationCodeList codes) = codes := by
    cases codes with
    | nil => rfl
    | cons head tail =>
        change projectK1qRawDerivationCode (constituteK1qRawDerivationCode head) ::
            projectK1qRawDerivationCodeList
              (constituteK1qRawDerivationCodeList tail) =
          head :: tail
        rw [project_constituteK1qRawDerivationCode,
          project_constituteK1qRawDerivationCodeList]
end

mutual
  theorem constitute_projectK1qRawDerivationCode
      {signature : K1qObjectSignature}
      (code : K1qConstitutedChecking.RawDerivationCode signature) :
      constituteK1qRawDerivationCode (projectK1qRawDerivationCode code) = code := by
    cases code with
    | apply rule children =>
        change K1qConstitutedRuleCode signature at rule
        change CheckedRuleSystem.RawDerivationCode.apply
            (constituteK1qRuleCode (projectK1qRuleCode rule))
            (constituteK1qRawDerivationCodeList
              (projectK1qRawDerivationCodeList children)) =
          CheckedRuleSystem.RawDerivationCode.apply rule children
        rw [constitute_projectK1qRuleCode,
          constitute_projectK1qRawDerivationCodeList]

  theorem constitute_projectK1qRawDerivationCodeList
      {signature : K1qObjectSignature}
      (codes : List (K1qConstitutedChecking.RawDerivationCode signature)) :
      constituteK1qRawDerivationCodeList
          (projectK1qRawDerivationCodeList codes) = codes := by
    cases codes with
    | nil => rfl
    | cons head tail =>
        change constituteK1qRawDerivationCode (projectK1qRawDerivationCode head) ::
            constituteK1qRawDerivationCodeList
              (projectK1qRawDerivationCodeList tail) =
          head :: tail
        rw [constitute_projectK1qRawDerivationCode,
          constitute_projectK1qRawDerivationCodeList]
end

theorem k1qTransportedDerivation_eq_of_heq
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
theorem k1qSourceDerivationRoundTripHEq
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    HEq
      ((k1qReflectionMorphism theory).mapDerivation
        ((k1qEncodingMorphism theory).mapDerivation derivation))
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (k1qEncodingMorphism theory) (k1qReflectionMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (k1qEncodingMorphism theory) (k1qReflectionMorphism theory) derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite (TheoryMorphism.identityMorphism theory.ruleSystem)
    (fun judgment =>
      @project_constituteK1qJudgment theory.objectSignature judgment)
    (fun rule =>
      @project_constituteK1qAcceptedRule theory.objectSignature rule)
    derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact (heq_of_eq sequence.symm).trans
    (compared.trans (heq_of_eq identity))

theorem k1qSourceDerivationRoundTrip
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    TheoryMorphism.transportDerivation
        (@project_constituteK1qJudgment theory.objectSignature judgment)
        ((k1qReflectionMorphism theory).mapDerivation
          ((k1qEncodingMorphism theory).mapDerivation derivation)) =
      derivation := by
  exact k1qTransportedDerivation_eq_of_heq
    (@project_constituteK1qJudgment theory.objectSignature judgment) _ _
    (k1qSourceDerivationRoundTripHEq derivation)

theorem reflect_constituteK1qDerivation
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    reflectK1qConstitutedDerivation (constituteK1qDerivation derivation) = derivation :=
  k1qSourceDerivationRoundTrip derivation

/-- Mapping a target derivation backward and forward is heterogeneous-equal
to the received target derivation before the forced target transport. -/
theorem k1qTargetDerivationRoundTripHEq
    {theory : K1qTheory}
    {judgment : K1qConstitutedJudgment theory.objectSignature}
    (derivation : K1qConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    HEq
      ((k1qEncodingMorphism theory).mapDerivation
        ((k1qReflectionMorphism theory).mapDerivation derivation))
      derivation := by
  let composite := TheoryMorphism.composeMorphism
    (k1qReflectionMorphism theory) (k1qEncodingMorphism theory)
  have sequence := TheoryMorphism.mapDerivation_compose
    (k1qReflectionMorphism theory) (k1qEncodingMorphism theory) derivation
  have compared := TheoryMorphism.mapDerivation_heq_of_pointwise
    composite
    (TheoryMorphism.identityMorphism
      (k1qConstitutedRuleSystem theory.objectSignature))
    (fun judgment =>
      @constitute_projectK1qJudgment theory.objectSignature judgment)
    (fun rule =>
      @constitute_projectK1qAcceptedRule theory.objectSignature rule)
    derivation
  have identity := TheoryMorphism.mapDerivation_identity derivation
  exact (heq_of_eq sequence.symm).trans
    (compared.trans (heq_of_eq identity))

theorem k1qTargetDerivationRoundTrip
    {theory : K1qTheory}
    {judgment : K1qConstitutedJudgment theory.objectSignature}
    (derivation : K1qConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    TheoryMorphism.transportDerivation
        (@constitute_projectK1qJudgment theory.objectSignature judgment)
        ((k1qEncodingMorphism theory).mapDerivation
          ((k1qReflectionMorphism theory).mapDerivation derivation)) =
      derivation := by
  exact k1qTransportedDerivation_eq_of_heq
    (@constitute_projectK1qJudgment theory.objectSignature judgment) _ _
    (k1qTargetDerivationRoundTripHEq derivation)

theorem constituteK1qRuleCode_injective
    {signature : K1qObjectSignature} :
    Function.Injective (@constituteK1qRuleCode signature) := by
  intro left right exact
  have projected := congrArg projectK1qRuleCode exact
  simpa only [project_constituteK1qRuleCode] using projected

theorem projectK1qRuleCode_injective
    {signature : K1qObjectSignature} :
    Function.Injective (@projectK1qRuleCode signature) := by
  intro left right exact
  have constituted := congrArg constituteK1qRuleCode exact
  simpa only [constitute_projectK1qRuleCode] using constituted

theorem constituteK1qDerivation_injective
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature} :
    Function.Injective
      (@constituteK1qDerivation theory judgment) := by
  intro left right exact
  have reflected := congrArg reflectK1qConstitutedDerivation exact
  simpa only [reflect_constituteK1qDerivation] using reflected

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTransportedDerivation_eq_of_heq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceDerivationRoundTripHEq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceDerivationRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.reflect_constituteK1qDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTargetDerivationRoundTripHEq
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTargetDerivationRoundTrip
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qRuleCode_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qRuleCode_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qDerivation_injective
/- AXIOM_AUDIT_END -/
