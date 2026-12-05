import CompletenessTotalization.FoundationalPriority

open ConstitutiveSearch.ConstitutiveReconstruction
open CompletenessTotalization

set_option autoImplicit false
set_option linter.defProp false

namespace CompletenessTotalizationTests.FoundationalPriorityRegression

inductive Judgment where
  | accepted

def Derivable (_ : Judgment) : Prop := True

def regime : SemanticRegime Judgment where
  Holds := fun _ => True

def correspondence :
    ExactLogicalCorrespondence Judgment Derivable regime where
  sound := fun _ => True.intro
  complete := fun _ => True.intro

def source : ExactCorrespondenceData Judgment Derivable regime :=
  ⟨correspondence⟩

def constituted :
    ConstitutedRelationalTotalization Judgment Derivable regime :=
  ⟨correspondence⟩

open RelationalFoundationalPriority

theorem formation_source_is_received :
    formationSource (totalizationFormation source) = source :=
  rfl

theorem totalization_projection_consumes_received_source :
    ((totalizationFormation source).project
      (algebra (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime))).totalization = constituted.asTotalization :=
  rfl

theorem constituted_uses_the_same_formation :
    formationOfConstituted constituted = totalizationFormation source :=
  rfl

theorem retained_source_history_is_exact :
    (correspondencePriorityReceipt source).sourceHistory =
      (totalizationFormation source).history.premiseHistory
        (correspondencePosition (Judgment := Judgment)
          (Derivable := Derivable) (regime := regime)) :=
  (correspondencePriorityReceipt source).sourceHistoryExact

theorem retained_source_precedes_fresh_totalization :
    (totalizationFormation source).history.premiseReference
        (correspondencePosition (Judgment := Judgment)
          (Derivable := Derivable) (regime := regime)) ≠
      (totalizationFormation source).history.fresh :=
  correspondenceReference_ne_totalizationFresh source

theorem generated_interpretation_factors_through_source :
    ((totalizationFormation source).project
      (algebra (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime))).totalization =
      CompleteRelationalTotalization.ofCorrespondence correspondence :=
  project_factors_through_source (totalizationFormation source)

/-- A deliberately different carrier, retaining an extra unit component,
    witnesses that the factorization theorem is not tied to the canonical
    carrier representation. -/
def AlternateCarrier : RelationalConstructionSort → Type
  | .correspondence =>
      ExactCorrespondenceData Judgment Derivable regime × Unit
  | .totalization =>
      RelationalTotalizationData Judgment Derivable regime × Unit

def alternateAlgebra : PositiveAlgebra
    (relationalConstructionGrammar Judgment Derivable regime)
    AlternateCarrier where
  form
    | .constitute received, .nil => (received, ())
    | .totalize, .cons received .nil =>
        (⟨CompleteRelationalTotalization.ofCorrespondence
          received.1.correspondence⟩, ())

def alternateInterpret :
    (sort : RelationalConstructionSort) → AlternateCarrier sort →
      RelationalFoundationalPriority.Carrier
        (Judgment := Judgment) (Derivable := Derivable) (regime := regime) sort
  | .correspondence, received => received.1
  | .totalization, received => received.1

def alternateRepresentation : ExactFormationRepresentation
    (Judgment := Judgment) (Derivable := Derivable) (regime := regime) where
  Representation := AlternateCarrier
  representationAlgebra := alternateAlgebra
  interpret := alternateInterpret
  formExact
    | .constitute _, .nil => rfl
    | .totalize, .cons _ .nil => rfl

def globalBeforeTotalizationCertificate :
    GlobalExactnessBeforeTotalizationCertificate source :=
  globalExactnessBeforeTotalization source

theorem certificate_retains_prior_premise :
    globalBeforeTotalizationCertificate.priorPremise.sourceHistory =
      (totalizationFormation source).history.premiseHistory
        (correspondencePosition (Judgment := Judgment)
          (Derivable := Derivable) (regime := regime)) :=
  globalBeforeTotalizationCertificate.priorPremise.sourceHistoryExact

theorem certificate_distinguishes_prior_occurrence :
    (totalizationFormation source).history.premiseReference
        (correspondencePosition (Judgment := Judgment)
          (Derivable := Derivable) (regime := regime)) ≠
      (totalizationFormation source).history.fresh :=
  globalBeforeTotalizationCertificate.priorOccurrenceDistinct

def certificate_excludes_reverse_formation :
    PositiveArity.Position
      (((relationalConstructionGrammar Judgment Derivable regime).arity
        (RelationalConstructionFormer.constitute source)).inputs)
      .totalization →
      Empty :=
  globalBeforeTotalizationCertificate.noReverseFormation

theorem certificate_computes_canonical_totalization :
    ((totalizationFormation source).project
      (algebra (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime))).totalization =
      CompleteRelationalTotalization.ofCorrespondence correspondence :=
  globalBeforeTotalizationCertificate.canonicalTotalization

theorem certificate_factors_alternate_representation :
    (alternateRepresentation.interpret .totalization
      ((totalizationFormation source).project
        alternateRepresentation.representationAlgebra)).totalization =
      CompleteRelationalTotalization.ofCorrespondence correspondence :=
  globalBeforeTotalizationCertificate.representationFactorization
    alternateRepresentation

theorem alternate_carrier_still_factors_through_source :
    (alternateRepresentation.interpret .totalization
      ((totalizationFormation source).project
        alternateRepresentation.representationAlgebra)).totalization =
      CompleteRelationalTotalization.ofCorrespondence correspondence :=
  every_exact_representation_factors_through_correspondence
    alternateRepresentation (totalizationFormation source)

def reverseFormationPremiseIsEmpty :
    PositiveArity.Position
      (((relationalConstructionGrammar Judgment Derivable regime).arity
        (RelationalConstructionFormer.constitute source)).inputs)
      .totalization → Empty :=
  noTotalizationPremiseOfCorrespondence source

theorem readback_consumes_totalization
    (derivation : Derivable .accepted) :
    (readback
      (⟨constituted.asTotalization⟩ :
        RelationalTotalizationData Judgment Derivable regime)).correspondence.sound
        derivation =
      (constituted.asTotalization.totalizeAt
        (RelationalInputAt.fromDerivation derivation)).semantic :=
  rfl

end CompletenessTotalizationTests.FoundationalPriorityRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.Judgment
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.Derivable
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.regime
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.correspondence
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.source
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.constituted
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.formation_source_is_received
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.totalization_projection_consumes_received_source
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.constituted_uses_the_same_formation
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.retained_source_history_is_exact
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.retained_source_precedes_fresh_totalization
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.generated_interpretation_factors_through_source
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.AlternateCarrier
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.alternateAlgebra
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.alternateInterpret
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.alternateRepresentation
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.globalBeforeTotalizationCertificate
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.certificate_retains_prior_premise
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.certificate_distinguishes_prior_occurrence
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.certificate_excludes_reverse_formation
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.certificate_computes_canonical_totalization
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.certificate_factors_alternate_representation
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.alternate_carrier_still_factors_through_source
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.reverseFormationPremiseIsEmpty
#print axioms CompletenessTotalizationTests.FoundationalPriorityRegression.readback_consumes_totalization
/- AXIOM_AUDIT_END -/
