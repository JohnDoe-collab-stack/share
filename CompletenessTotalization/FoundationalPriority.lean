import ConstitutiveCircularity.Foundation.ExactFormationProjection
import CompletenessTotalization.ConstitutedRelationalTotalization

/-!
# Formation-theoretic priority of exact correspondence

The raw contracts for exact correspondence and relational totalization are
interconvertible.  Interconvertibility of their values does not reverse their
formation order.  This module states that order independently of a chosen
carrier representation: a strictly positive grammar forms correspondence
first and admits totalization only from the retained correspondence premise.
Every interpretation satisfying these former equations is then forced by the
generic uniqueness theorem to factor the totalization through correspondence.
-/

set_option autoImplicit false

namespace CompletenessTotalization

open ConstitutiveSearch.ConstitutiveReconstruction

universe uJudgment

/-- The two formation levels relevant to relational totalization. -/
inductive RelationalConstructionSort where
  | correspondence
  | totalization

/-- A proof-relevant carrier for an exact logical correspondence.  The
    correspondence remains proposition-valued, but the received certificate
    is now a positively supplied datum of the formation theory. -/
structure ExactCorrespondenceData
    (Judgment : Type uJudgment)
    (Derivable : Judgment → Prop)
    (regime : SemanticRegime Judgment) : Type uJudgment where
  correspondence :
    ExactLogicalCorrespondence Judgment Derivable regime

/-- A proof-relevant carrier for a complete relational totalization. -/
structure RelationalTotalizationData
    (Judgment : Type uJudgment)
    (Derivable : Judgment → Prop)
    (regime : SemanticRegime Judgment) : Type uJudgment where
  totalization :
    CompleteRelationalTotalization Judgment Derivable regime

/-- Formation codes retain the exact correspondence as positive data.  The
    totalization former itself carries no replacement correspondence. -/
inductive RelationalConstructionFormer
    (Judgment : Type uJudgment)
    (Derivable : Judgment → Prop)
    (regime : SemanticRegime Judgment) where
  | constitute
      (source : ExactCorrespondenceData Judgment Derivable regime)
  | totalize

/-- The formation grammar: a correspondence is primitive at this layer,
    whereas a totalization has exactly one correspondence premise. -/
def relationalConstructionGrammar
    (Judgment : Type uJudgment)
    (Derivable : Judgment → Prop)
    (regime : SemanticRegime Judgment) : PositiveGrammar where
  SortCode := RelationalConstructionSort
  FormerCode := RelationalConstructionFormer Judgment Derivable regime
  arity
    | .constitute _ => ⟨[]⟩
    | .totalize => ⟨[.correspondence]⟩
  output
    | .constitute _ => .correspondence
    | .totalize => .totalization

namespace RelationalFoundationalPriority

variable
  {Judgment : Type uJudgment}
  {Derivable : Judgment → Prop}
  {regime : SemanticRegime Judgment}

abbrev Grammar :=
  relationalConstructionGrammar Judgment Derivable regime

abbrev ExactData :=
  ExactCorrespondenceData Judgment Derivable regime

abbrev TotalizationData :=
  RelationalTotalizationData Judgment Derivable regime

/-- The exact correspondence as a positively formed source node. -/
def correspondenceFormation
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    FormationTree
      (relationalConstructionGrammar Judgment Derivable regime)
      .correspondence :=
  FormationTree.form
    (grammar := relationalConstructionGrammar Judgment Derivable regime)
    (RelationalConstructionFormer.constitute source)
    FormationArguments.nil

/-- Totalization formed only after retaining the exact correspondence tree. -/
def totalizationFormation
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    FormationTree
      (relationalConstructionGrammar Judgment Derivable regime)
      .totalization :=
  FormationTree.form
    (grammar := relationalConstructionGrammar Judgment Derivable regime)
    (RelationalConstructionFormer.totalize
      (Judgment := Judgment) (Derivable := Derivable) (regime := regime))
    (FormationArguments.cons
      (correspondenceFormation source) FormationArguments.nil)

/-- The proof-relevant position of correspondence in totalization formation. -/
def correspondencePosition :
    PositiveArity.Position
      (((relationalConstructionGrammar Judgment Derivable regime).arity
        (RelationalConstructionFormer.totalize
          (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime))).inputs)
      .correspondence :=
  PositiveArity.Position.head

/-- The canonical totalization history retains the exact history and fresh
    occurrence of its correspondence premise before its own fresh occurrence. -/
def correspondencePriorityReceipt
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    FormationHistory.PremiseReferenceReceipt
      (totalizationFormation source).history
      (correspondencePosition (Judgment := Judgment)
        (Derivable := Derivable) (regime := regime)) :=
  (totalizationFormation source).history.premisePostfixPrefixReceipt
    (correspondencePosition (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime))

/-- The retained correspondence occurrence is not the fresh totalization
    occurrence.  This distinguishes prior formation from its downstream use. -/
theorem correspondenceReference_ne_totalizationFresh
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    (totalizationFormation source).history.premiseReference
        (correspondencePosition (Judgment := Judgment)
          (Derivable := Derivable) (regime := regime)) ≠
      (totalizationFormation source).history.fresh :=
  FormationHistory.premiseReference_ne_fresh
    (totalizationFormation source).history
    (correspondencePosition (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime))

/-- A primitive correspondence formation has no totalization premise.  Thus
    `toCorrespondence` is an eliminative readback from an already received
    totalization, not a reverse formation edge in this grammar. -/
def noTotalizationPremiseOfCorrespondence
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    PositiveArity.Position
      (((relationalConstructionGrammar Judgment Derivable regime).arity
        (RelationalConstructionFormer.constitute source)).inputs)
      .totalization →
      Empty :=
  fun position => nomatch position

/-- Read the correspondence embodied by a received totalization.  This
    consumes the totalization; it is not a formation of correspondence from
    an empty premise list. -/
def readback
    (target : TotalizationData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime) :=
  ⟨target.totalization.toCorrespondence⟩

theorem readback_sound_is_totalization_output
    (target : TotalizationData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime))
    {judgment : Judgment}
    (derivation : Derivable judgment) :
    (readback target).correspondence.sound derivation =
      (target.totalization.totalizeAt
        (RelationalInputAt.fromDerivation derivation)).semantic :=
  rfl

theorem readback_complete_is_totalization_output
    (target : TotalizationData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime))
    {judgment : Judgment}
    (semantic : regime.Holds judgment) :
    (readback target).correspondence.complete semantic =
      (target.totalization.totalizeAt
        (RelationalInputAt.fromSemantics semantic)).derivable :=
  rfl

/-- Carrier families may represent the two formation levels differently. -/
def Carrier : RelationalConstructionSort → Type uJudgment
  | .correspondence => ExactCorrespondenceData Judgment Derivable regime
  | .totalization => RelationalTotalizationData Judgment Derivable regime

/-- The canonical interpretation consumes the received correspondence premise
    when it computes totalization. -/
def algebra : PositiveAlgebra
    (relationalConstructionGrammar Judgment Derivable regime)
    (Carrier (Judgment := Judgment) (Derivable := Derivable)
      (regime := regime)) where
  form
    | .constitute source, .nil => source
    | .totalize, .cons source .nil =>
        ⟨CompleteRelationalTotalization.ofCorrespondence
          source.correspondence⟩

/-- Every formation level exposes the exact correspondence that justifies its
    interpretation.  At the totalization level this value is projected from
    the received correspondence premise. -/
def SourceCarrier (_ : RelationalConstructionSort) : Type uJudgment :=
  ExactCorrespondenceData Judgment Derivable regime

/-- The source algebra follows the same grammar but retains only the
    correspondence that each formation consumes. -/
def sourceAlgebra : PositiveAlgebra
    (relationalConstructionGrammar Judgment Derivable regime)
    (SourceCarrier (Judgment := Judgment) (Derivable := Derivable)
      (regime := regime)) where
  form
    | .constitute source, .nil => source
    | .totalize, .cons source .nil => source

/-- The representation-independent source calculated from any admissible
    formation tree. -/
def formationSource
    {sort : RelationalConstructionSort}
    (tree : FormationTree
      (relationalConstructionGrammar Judgment Derivable regime) sort) :
    ExactData (Judgment := Judgment) (Derivable := Derivable)
      (regime := regime) :=
  tree.project
    (sourceAlgebra (Judgment := Judgment) (Derivable := Derivable)
      (regime := regime))

/-- The canonical semantic projection factors through the source extracted
    from the positive formation, at both formation levels. -/
def ProjectFactorsThroughSource
    (sort : RelationalConstructionSort)
    (tree : FormationTree
      (relationalConstructionGrammar Judgment Derivable regime) sort) : Prop :=
  match sort with
  | .correspondence =>
      (tree.project
        (algebra (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime))).correspondence =
        (formationSource tree).correspondence
  | .totalization =>
      (tree.project
        (algebra (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime))).totalization =
        CompleteRelationalTotalization.ofCorrespondence
          (formationSource tree).correspondence

theorem projectFactorsThroughSource_form :
    (former :
      (relationalConstructionGrammar Judgment Derivable regime).FormerCode) →
    (arguments : FormationArguments
      (relationalConstructionGrammar Judgment Derivable regime)
      ((relationalConstructionGrammar Judgment Derivable regime).arity
        former).inputs) →
    FormationArguments.All
      (ProjectFactorsThroughSource (Judgment := Judgment)
        (Derivable := Derivable) (regime := regime)) arguments →
    ProjectFactorsThroughSource
      ((relationalConstructionGrammar Judgment Derivable regime).output
        former)
      (.form former arguments)
  | .constitute _, .nil, .nil => rfl
  | .totalize, .cons _ .nil, .cons sourceExact .nil =>
      congrArg CompleteRelationalTotalization.ofCorrespondence sourceExact

/-- Every admissible formation satisfies the source factorization law. -/
theorem project_factors_through_source
    {sort : RelationalConstructionSort}
    (tree : FormationTree
      (relationalConstructionGrammar Judgment Derivable regime) sort) :
    ProjectFactorsThroughSource sort tree :=
  tree.inductionGenerated
    (projectFactorsThroughSource_form (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime))

/-- An exact representation may choose arbitrary carrier types.  Its only
    obligation is to expose a map into the canonical contract carriers that
    commutes with every former. -/
structure ExactFormationRepresentation : Type (uJudgment + 1) where
  Representation : RelationalConstructionSort → Type uJudgment
  representationAlgebra : PositiveAlgebra
    (relationalConstructionGrammar Judgment Derivable regime) Representation
  interpret : (sort : RelationalConstructionSort) →
    Representation sort →
      Carrier (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime) sort
  formExact :
    (former :
      (relationalConstructionGrammar Judgment Derivable regime).FormerCode) →
    (values : PositiveArity.Values Representation
      ((relationalConstructionGrammar Judgment Derivable regime).arity
        former).inputs) →
      interpret _ (representationAlgebra.form former values) =
        (algebra (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime)).form former (values.map interpret)

/-- Pointwise commutation of an exact representation with canonical
    projection. -/
def RepresentationExactAt
    (representation : ExactFormationRepresentation
      (Judgment := Judgment) (Derivable := Derivable) (regime := regime))
    (sort : RelationalConstructionSort)
    (tree : FormationTree
      (relationalConstructionGrammar Judgment Derivable regime) sort) : Prop :=
  representation.interpret sort
      (tree.project representation.representationAlgebra) =
    tree.project
      (algebra (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime))

/-- Exactness on premise trees yields exactness of their ordered projected
    value family. -/
theorem argumentProjects_exact
    (representation : ExactFormationRepresentation
      (Judgment := Judgment) (Derivable := Derivable) (regime := regime)) :
    {inputs : List RelationalConstructionSort} →
    (arguments : FormationArguments
      (relationalConstructionGrammar Judgment Derivable regime) inputs) →
    FormationArguments.All
      (RepresentationExactAt representation) arguments →
      (arguments.project representation.representationAlgebra).map
          representation.interpret =
        arguments.project
          (algebra (Judgment := Judgment) (Derivable := Derivable)
            (regime := regime))
  | _, .nil, .nil => rfl
  | _, .cons _ tail, .cons headExact tailExact => by
      change PositiveArity.Values.cons _ _ = PositiveArity.Values.cons _ _
      rw [headExact, argumentProjects_exact representation tail tailExact]

theorem representationExact_form
    (representation : ExactFormationRepresentation
      (Judgment := Judgment) (Derivable := Derivable) (regime := regime))
    (former :
      (relationalConstructionGrammar Judgment Derivable regime).FormerCode)
    (arguments : FormationArguments
      (relationalConstructionGrammar Judgment Derivable regime)
      ((relationalConstructionGrammar Judgment Derivable regime).arity
        former).inputs)
    (argumentsExact : FormationArguments.All
      (RepresentationExactAt representation) arguments) :
    RepresentationExactAt representation _ (.form former arguments) := by
  change representation.interpret _
      (representation.representationAlgebra.form former
        (arguments.project representation.representationAlgebra)) =
    (algebra (Judgment := Judgment) (Derivable := Derivable)
      (regime := regime)).form former
        (arguments.project
          (algebra (Judgment := Judgment) (Derivable := Derivable)
            (regime := regime)))
  exact
    (representation.formExact former
      (arguments.project representation.representationAlgebra)).trans
      (congrArg
        ((algebra (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime)).form former)
        (argumentProjects_exact representation arguments argumentsExact))

/-- Exactness is forced on every generated formation, independently of the
    representation carrier chosen upstream. -/
theorem representation_project_exact
    (representation : ExactFormationRepresentation
      (Judgment := Judgment) (Derivable := Derivable) (regime := regime))
    {sort : RelationalConstructionSort}
    (tree : FormationTree
      (relationalConstructionGrammar Judgment Derivable regime) sort) :
    RepresentationExactAt representation sort tree :=
  tree.inductionGenerated
    (representationExact_form representation)

theorem correspondence_project
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    (correspondenceFormation source).project
        (algebra (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime)) = source :=
  rfl

theorem totalization_project
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    (totalizationFormation source).project
        (algebra (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime)) =
      ⟨CompleteRelationalTotalization.ofCorrespondence
        source.correspondence⟩ :=
  rfl

/-- Representation-independent factorization: every candidate interpretation
    of the same formation grammar that respects its former equations computes
    the totalization by the canonical correspondence-first projection. -/
theorem any_exact_interpretation_factors_through_correspondence
    (candidate : (sort : RelationalConstructionSort) →
      FormationTree
        (relationalConstructionGrammar Judgment Derivable regime) sort →
      Carrier (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime) sort)
    (atForm : (former :
        (relationalConstructionGrammar Judgment Derivable regime).FormerCode) →
      (arguments : FormationArguments
        (relationalConstructionGrammar Judgment Derivable regime)
        ((relationalConstructionGrammar Judgment Derivable regime).arity
          former).inputs) →
      candidate _ (.form former arguments) =
        (algebra (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime)).form former
            (arguments.evaluate candidate))
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    (candidate .totalization
      (totalizationFormation source)).totalization =
      CompleteRelationalTotalization.ofCorrespondence
        source.correspondence := by
  have candidateExact :=
    FormationTree.project_unique
      (algebra (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime)) candidate atForm
      (totalizationFormation source)
  exact congrArg RelationalTotalizationData.totalization candidateExact

/-- The factorization theorem applies to every admissible totalization tree,
    not only to a caller-selected canonical constructor. -/
theorem every_exact_interpretation_factors_through_correspondence
    (candidate : (sort : RelationalConstructionSort) →
      FormationTree
        (relationalConstructionGrammar Judgment Derivable regime) sort →
      Carrier (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime) sort)
    (atForm : (former :
        (relationalConstructionGrammar Judgment Derivable regime).FormerCode) →
      (arguments : FormationArguments
        (relationalConstructionGrammar Judgment Derivable regime)
        ((relationalConstructionGrammar Judgment Derivable regime).arity
          former).inputs) →
      candidate _ (.form former arguments) =
        (algebra (Judgment := Judgment) (Derivable := Derivable)
          (regime := regime)).form former
            (arguments.evaluate candidate))
    (tree : FormationTree
      (relationalConstructionGrammar Judgment Derivable regime)
      .totalization) :
    (candidate .totalization tree).totalization =
      CompleteRelationalTotalization.ofCorrespondence
        (formationSource tree).correspondence := by
  have candidateExact :=
    FormationTree.project_unique
      (algebra (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime)) candidate atForm tree
  exact
    (congrArg RelationalTotalizationData.totalization candidateExact).trans
      (project_factors_through_source tree)

/-- Carrier-independent factorization: every exact representation of the
    formation grammar interprets totalization through the correspondence
    positively extracted from that formation. -/
theorem every_exact_representation_factors_through_correspondence
    (representation : ExactFormationRepresentation
      (Judgment := Judgment) (Derivable := Derivable) (regime := regime))
    (tree : FormationTree
      (relationalConstructionGrammar Judgment Derivable regime)
      .totalization) :
    (representation.interpret .totalization
      (tree.project representation.representationAlgebra)).totalization =
        CompleteRelationalTotalization.ofCorrespondence
          (formationSource tree).correspondence :=
  (congrArg RelationalTotalizationData.totalization
      (representation_project_exact representation tree)).trans
    (project_factors_through_source tree)

/-- Positive terminal certificate that global exactness is not itself the
    downstream totalization operation.  The source correspondence is global
    because both of its directed fields range over every judgment.  Its
    `complete` field is the productive completeness resource consumed by
    totalization.  The certificate retains the prior source occurrence,
    excludes a reverse totalization premise, and forces the same
    correspondence-first computation in every exact carrier representation. -/
structure GlobalExactnessBeforeTotalizationCertificate
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) : Type (uJudgment + 1) where
  priorPremise :
    FormationHistory.PremiseReferenceReceipt
      (totalizationFormation source).history
      (correspondencePosition (Judgment := Judgment)
        (Derivable := Derivable) (regime := regime))
  priorOccurrenceDistinct :
    (totalizationFormation source).history.premiseReference
        (correspondencePosition (Judgment := Judgment)
          (Derivable := Derivable) (regime := regime)) ≠
      (totalizationFormation source).history.fresh
  noReverseFormation :
    PositiveArity.Position
      (((relationalConstructionGrammar Judgment Derivable regime).arity
        (RelationalConstructionFormer.constitute source)).inputs)
      .totalization →
      Empty
  canonicalTotalization :
    ((totalizationFormation source).project
      (algebra (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime))).totalization =
      CompleteRelationalTotalization.ofCorrespondence source.correspondence
  representationFactorization :
    (representation : ExactFormationRepresentation
      (Judgment := Judgment) (Derivable := Derivable) (regime := regime)) →
      (representation.interpret .totalization
        ((totalizationFormation source).project
          representation.representationAlgebra)).totalization =
        CompleteRelationalTotalization.ofCorrespondence source.correspondence

/-- Assemble the complete global-before-total certificate exclusively from
    the positive formation, its retained premise, and the generic exact
    representation theorem. -/
def globalExactnessBeforeTotalization
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime)) :
    GlobalExactnessBeforeTotalizationCertificate source where
  priorPremise := correspondencePriorityReceipt source
  priorOccurrenceDistinct :=
    correspondenceReference_ne_totalizationFresh source
  noReverseFormation := noTotalizationPremiseOfCorrespondence source
  canonicalTotalization :=
    congrArg RelationalTotalizationData.totalization
      (totalization_project source)
  representationFactorization := fun representation =>
    every_exact_representation_factors_through_correspondence representation
      (totalizationFormation source)

/-- The correspondence retained by the existing constituted totalization is
    the positive source datum of its formation. -/
def sourceOfConstituted
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime) :
    ExactData (Judgment := Judgment) (Derivable := Derivable)
      (regime := regime) :=
  ⟨constituted.correspondence⟩

/-- The existing provenance-preserving constructor is represented by the same
    correspondence-first formation, rather than by a second construction. -/
def formationOfConstituted
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime) :
    FormationTree
      (relationalConstructionGrammar Judgment Derivable regime)
      .totalization :=
  totalizationFormation (sourceOfConstituted constituted)

theorem formationOfConstituted_project
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime) :
    ((formationOfConstituted constituted).project
      (algebra (Judgment := Judgment) (Derivable := Derivable)
        (regime := regime))).totalization = constituted.asTotalization :=
  rfl

/-- Any received history of the fixed totalization tree is the canonical one;
    the retained prior occurrence cannot be exchanged for another history. -/
theorem totalizationHistory_unique
    (source : ExactData (Judgment := Judgment)
      (Derivable := Derivable) (regime := regime))
    (history : FormationHistory
      (relationalConstructionGrammar Judgment Derivable regime)
      (totalizationFormation source)) :
    history = (totalizationFormation source).history :=
  history.canonical_unique

end RelationalFoundationalPriority
end CompletenessTotalization

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalization.RelationalConstructionSort
#print axioms CompletenessTotalization.ExactCorrespondenceData
#print axioms CompletenessTotalization.RelationalTotalizationData
#print axioms CompletenessTotalization.RelationalConstructionFormer
#print axioms CompletenessTotalization.relationalConstructionGrammar
#print axioms CompletenessTotalization.RelationalFoundationalPriority.correspondenceFormation
#print axioms CompletenessTotalization.RelationalFoundationalPriority.totalizationFormation
#print axioms CompletenessTotalization.RelationalFoundationalPriority.correspondencePosition
#print axioms CompletenessTotalization.RelationalFoundationalPriority.correspondencePriorityReceipt
#print axioms CompletenessTotalization.RelationalFoundationalPriority.correspondenceReference_ne_totalizationFresh
#print axioms CompletenessTotalization.RelationalFoundationalPriority.noTotalizationPremiseOfCorrespondence
#print axioms CompletenessTotalization.RelationalFoundationalPriority.readback
#print axioms CompletenessTotalization.RelationalFoundationalPriority.readback_sound_is_totalization_output
#print axioms CompletenessTotalization.RelationalFoundationalPriority.readback_complete_is_totalization_output
#print axioms CompletenessTotalization.RelationalFoundationalPriority.Carrier
#print axioms CompletenessTotalization.RelationalFoundationalPriority.algebra
#print axioms CompletenessTotalization.RelationalFoundationalPriority.SourceCarrier
#print axioms CompletenessTotalization.RelationalFoundationalPriority.sourceAlgebra
#print axioms CompletenessTotalization.RelationalFoundationalPriority.formationSource
#print axioms CompletenessTotalization.RelationalFoundationalPriority.ProjectFactorsThroughSource
#print axioms CompletenessTotalization.RelationalFoundationalPriority.projectFactorsThroughSource_form
#print axioms CompletenessTotalization.RelationalFoundationalPriority.project_factors_through_source
#print axioms CompletenessTotalization.RelationalFoundationalPriority.ExactFormationRepresentation
#print axioms CompletenessTotalization.RelationalFoundationalPriority.RepresentationExactAt
#print axioms CompletenessTotalization.RelationalFoundationalPriority.argumentProjects_exact
#print axioms CompletenessTotalization.RelationalFoundationalPriority.representationExact_form
#print axioms CompletenessTotalization.RelationalFoundationalPriority.representation_project_exact
#print axioms CompletenessTotalization.RelationalFoundationalPriority.correspondence_project
#print axioms CompletenessTotalization.RelationalFoundationalPriority.totalization_project
#print axioms CompletenessTotalization.RelationalFoundationalPriority.any_exact_interpretation_factors_through_correspondence
#print axioms CompletenessTotalization.RelationalFoundationalPriority.every_exact_interpretation_factors_through_correspondence
#print axioms CompletenessTotalization.RelationalFoundationalPriority.every_exact_representation_factors_through_correspondence
#print axioms CompletenessTotalization.RelationalFoundationalPriority.GlobalExactnessBeforeTotalizationCertificate
#print axioms CompletenessTotalization.RelationalFoundationalPriority.globalExactnessBeforeTotalization
#print axioms CompletenessTotalization.RelationalFoundationalPriority.sourceOfConstituted
#print axioms CompletenessTotalization.RelationalFoundationalPriority.formationOfConstituted
#print axioms CompletenessTotalization.RelationalFoundationalPriority.formationOfConstituted_project
#print axioms CompletenessTotalization.RelationalFoundationalPriority.totalizationHistory_unique
/- AXIOM_AUDIT_END -/
