import ClassicalFirstOrderCompleteness.HeytingArithmeticContrast

/-!
# Regression checks for the external classical completeness boundary

These checks exercise the exact bidirectional theorem and both inputs of the
relational totalization.  They quantify over arbitrary Foundation languages,
theories and sentences; no example-specific completeness assumption is added.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression

open CompletenessTotalization

universe u

theorem exact_first_order_correspondence
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L} :
    FoundationProvable T sentence ↔
      FoundationTarskiConsequence T sentence :=
  firstOrderExact

theorem proposition_totalization_from_derivation
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (derivation : FoundationProvable T sentence) :
    FoundationProvable T sentence ∧
      FoundationTarskiConsequence T sentence := by
  let closure :=
    (firstOrderRelationalTotalization L T).totalizeAt
      (RelationalInputAt.fromDerivation derivation)
  exact ⟨closure.derivable, closure.semantic⟩

theorem proposition_totalization_from_semantics
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (semantic : FoundationTarskiConsequence T sentence) :
    FoundationProvable T sentence ∧
      FoundationTarskiConsequence T sentence := by
  let closure :=
    (firstOrderRelationalTotalization L T).totalizeAt
      (RelationalInputAt.fromSemantics semantic)
  exact ⟨closure.derivable, closure.semantic⟩

theorem positive_totalization_preserves_derivation
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (derivation : FoundationDerivation T sentence) :
    (externalFirstOrderRelationalTotalization
      (ExternalFoundationRelationalInput.fromDerivation derivation)).derivation =
        derivation :=
  rfl

theorem positive_totalization_preserves_semantics
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (semantic : FoundationTarskiConsequenceEvidence T sentence) :
    (externalFirstOrderRelationalTotalization
      (ExternalFoundationRelationalInput.fromSemantics semantic)).semantic =
        semantic :=
  rfl

/-- Replacing the positive derivation by `Nonempty` would make this equality
    ill-typed: the selected output is the Foundation proof object itself. -/
theorem positive_totalization_from_semantics_produces_derivation
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (semantic : FoundationTarskiConsequenceEvidence T sentence) :
    (externalFirstOrderRelationalTotalization
      (ExternalFoundationRelationalInput.fromSemantics semantic)).derivation =
        externalFirstOrderCompletenessWitness semantic :=
  rfl

/-- The terminal obstruction is the concrete HA instance, not merely the
    generic Gödel interface. -/
theorem concrete_heyting_arithmetic_totalization_rejected
    (totalization :
      CompleteRelationalTotalization
        ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence
        HeytingArithmeticDerivable
        heytingArithmeticObstructedRegime) : False :=
  rejectHeytingArithmeticRelationalTotalization.rejects totalization

/-- The terminal adapter exposes the exact produced HA sentence together with
    the pre-existing truth and non-provability witnesses. -/
def concrete_heyting_arithmetic_witness_is_exposed :
    (ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth
      heytingArithmeticProducedSentence) ×
    (ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        heytingArithmeticProducedSentence → Empty) :=
  ⟨rejectHeytingArithmeticRelationalTotalization.trueWitness,
    rejectHeytingArithmeticRelationalTotalization.unprovable⟩

/-- The exposed terminal boundary is definitionally tied to the historical HA
    system, checker, truth family and produced sentence. -/
theorem concrete_heyting_arithmetic_boundary_is_exact :
    rejectHeytingArithmeticRelationalTotalization.system =
        ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEffectiveGodelSystem ∧
      rejectHeytingArithmeticRelationalTotalization.proofCheck =
        ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofCheck ∧
      rejectHeytingArithmeticRelationalTotalization.truth =
        ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth ∧
      rejectHeytingArithmeticRelationalTotalization.sentence =
        heytingArithmeticProducedSentence :=
  ⟨rejectHeytingArithmeticRelationalTotalization.system_exact,
    rejectHeytingArithmeticRelationalTotalization.proofCheck_exact,
    rejectHeytingArithmeticRelationalTotalization.truth_exact,
    rejectHeytingArithmeticRelationalTotalization.sentence_exact⟩

/-- The complete case of the terminal HA contrast still stores the exact
    Foundation correspondence as its constitutive source. -/
theorem terminal_complete_case_retains_foundation_correspondence
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :
    (heytingArithmeticConstitutedCompletenessContrast L T).completeCase.correspondence =
      foundationFirstOrderExactCorrespondence L T :=
  rfl

end FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.exact_first_order_correspondence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.proposition_totalization_from_derivation
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.proposition_totalization_from_semantics
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.positive_totalization_preserves_derivation
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.positive_totalization_preserves_semantics
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.positive_totalization_from_semantics_produces_derivation
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_totalization_rejected
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_witness_is_exposed
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_boundary_is_exact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.terminal_complete_case_retains_foundation_correspondence
/- AXIOM_AUDIT_END -/
