import ConstitutiveCircularity.Foundation.EffectiveQuotientPresentation
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.EnvironmentAlgebra

/-!
# Semantic decoding of the retained internal quotient presentation

This module never receives an `EffectiveQuotientPresentation`.  It receives
decoded values indexed by the exact `K1qClosedPresentation` stored in the
signature, and constructs the effective presentation from those values.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

universe v

/-- The decoded source carrier of the exact stored internal presentation. -/
def k1qDecodedSource
    {theory : K1qTheory}
    (algebra : K1qEnvironmentAlgebra.{v} theory)
    (presentation : K1qClosedPresentation theory.base) : Type v :=
  algebra.decodeType presentation.source algebra.emptyEnvironment

/-- The decoded normal carrier of the exact stored internal presentation. -/
def k1qDecodedNormal
    {theory : K1qTheory}
    (algebra : K1qEnvironmentAlgebra.{v} theory)
    (presentation : K1qClosedPresentation theory.base) : Type v :=
  algebra.decodeType presentation.normal algebra.emptyEnvironment

/-- The exact retained two-variable environment used to decode the internal
relation.  The endpoint values index the resulting proof-relevant family;
the environment itself follows the two context extensions stored in the
presentation. -/
def k1qDecodedRelated
    {theory : K1qTheory}
    (algebra : K1qEnvironmentAlgebra.{v} theory)
    (presentation : K1qClosedPresentation theory.base)
    (left right : k1qDecodedSource algebra presentation) : Type v :=
  algebra.decodeType presentation.related
    (algebra.extendEnvironment
      (algebra.extendEnvironment algebra.emptyEnvironment
        (k1qDecodedSource algebra presentation) left)
      (k1qDecodedSource algebra presentation) right)

/-- Decode the value of an exact stored typing derivation by consuming both
the derivation and the satisfaction witness produced from that same
derivation. -/
def k1qDecodedTypedTerm
    {theory : K1qTheory}
    (algebra : K1qEnvironmentAlgebra.{v} theory)
    {term : K1pRawTerm theory.base.signature 0}
    {type : K1pRawType theory.base.signature 0}
    (derivation : K1pChecking.Derivation theory.base.signature
      (.hasType .empty term type)) :
    algebra.decodeTerm term algebra.emptyEnvironment :=
  algebra.decodeTypedTerm derivation algebra.emptyEnvironment
    (checkedDerivationSatisfaction algebra.baseModel.toCheckedRuleModel
      derivation)

/-- Exact semantic decoding of the retained internal quotient presentation.
No carrier, operation, or law is received independently: source, normal and
relation are the direct decodings of the stored types, while every operation
and law is obtained by transporting the value decoded from its stored term
and exact typing derivation. -/
structure K1qSemanticPresentation
    {theory : K1qTheory}
    (algebra : K1qEnvironmentAlgebra.{v} theory)
    (presentation : K1qClosedPresentation theory.base) where
  normalizeExact : ExactTypeTransport
    (algebra.decodeTerm presentation.normalize algebra.emptyEnvironment)
    (k1qDecodedSource algebra presentation →
      k1qDecodedNormal algebra presentation)
  representativeExact : ExactTypeTransport
    (algebra.decodeTerm presentation.representative algebra.emptyEnvironment)
    (k1qDecodedNormal algebra presentation →
      k1qDecodedSource algebra presentation)
  representativeNormalizesExact : ExactSortTransport
    (algebra.decodeTerm presentation.representativeNormalizes
      algebra.emptyEnvironment)
    ((normal : k1qDecodedNormal algebra presentation) →
      normalizeExact.forward
          (k1qDecodedTypedTerm algebra presentation.normalizeTyping)
          (representativeExact.forward
            (k1qDecodedTypedTerm algebra presentation.representativeTyping)
            normal) =
        normal)
  relatedNormalizesExact : ExactSortTransport
    (algebra.decodeTerm presentation.relatedNormalizes
      algebra.emptyEnvironment)
    ({left right : k1qDecodedSource algebra presentation} →
      k1qDecodedRelated algebra presentation left right →
        normalizeExact.forward
            (k1qDecodedTypedTerm algebra presentation.normalizeTyping) left =
          normalizeExact.forward
            (k1qDecodedTypedTerm algebra presentation.normalizeTyping) right)
  sameNormalRelatesExact : ExactSortTransport
    (algebra.decodeTerm presentation.sameNormalRelates
      algebra.emptyEnvironment)
    ({left right : k1qDecodedSource algebra presentation} →
      normalizeExact.forward
          (k1qDecodedTypedTerm algebra presentation.normalizeTyping) left =
        normalizeExact.forward
          (k1qDecodedTypedTerm algebra presentation.normalizeTyping) right →
      k1qDecodedRelated algebra presentation left right)

namespace K1qSemanticPresentation

abbrev Source
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (_semantic : K1qSemanticPresentation algebra presentation) : Type v :=
  k1qDecodedSource algebra presentation

abbrev Normal
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (_semantic : K1qSemanticPresentation algebra presentation) : Type v :=
  k1qDecodedNormal algebra presentation

def Related
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (_semantic : K1qSemanticPresentation algebra presentation) :
    k1qDecodedSource algebra presentation →
      k1qDecodedSource algebra presentation → Type v :=
  k1qDecodedRelated algebra presentation

def normalize
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (semantic : K1qSemanticPresentation algebra presentation) :
    semantic.Source → semantic.Normal :=
  semantic.normalizeExact.forward
    (k1qDecodedTypedTerm algebra presentation.normalizeTyping)

def representative
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (semantic : K1qSemanticPresentation algebra presentation) :
    semantic.Normal → semantic.Source :=
  semantic.representativeExact.forward
    (k1qDecodedTypedTerm algebra presentation.representativeTyping)

theorem representativeNormalizes
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (semantic : K1qSemanticPresentation algebra presentation) :
    (normal : semantic.Normal) →
      semantic.normalize (semantic.representative normal) = normal :=
  semantic.representativeNormalizesExact.forward
    (k1qDecodedTypedTerm algebra
      presentation.representativeNormalizesTyping)

theorem relatedNormalizes
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (semantic : K1qSemanticPresentation algebra presentation) :
    {left right : semantic.Source} → semantic.Related left right →
      semantic.normalize left = semantic.normalize right :=
  semantic.relatedNormalizesExact.forward
    (k1qDecodedTypedTerm algebra presentation.relatedNormalizesTyping)

def relatedOfSameNormal
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (semantic : K1qSemanticPresentation algebra presentation) :
    {left right : semantic.Source} →
      semantic.normalize left = semantic.normalize right →
        semantic.Related left right :=
  semantic.sameNormalRelatesExact.forward
    (k1qDecodedTypedTerm algebra presentation.sameNormalRelatesTyping)

/-- The source-formation witness is calculated from the exact derivation
stored by the internal presentation. -/
def sourceFormationWitness
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (semantic : K1qSemanticPresentation algebra presentation) :
    SourceJudgmentSatisfaction algebra.baseModel.interpretation
        (.wellFormedType .empty presentation.source) ×
      ExactTypeTransport semantic.Source
        (algebra.decodeType presentation.source algebra.emptyEnvironment) :=
  (checkedDerivationSatisfaction algebra.baseModel.toCheckedRuleModel
      presentation.sourceFormation,
    ExactTypeTransport.reflexive semantic.Source)

/-- The normal-formation witness is calculated from the second exact stored
derivation. -/
def normalFormationWitness
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (semantic : K1qSemanticPresentation algebra presentation) :
    SourceJudgmentSatisfaction algebra.baseModel.interpretation
        (.wellFormedType .empty presentation.normal) ×
      ExactTypeTransport semantic.Normal
        (algebra.decodeType presentation.normal algebra.emptyEnvironment) :=
  (checkedDerivationSatisfaction algebra.baseModel.toCheckedRuleModel
      presentation.normalFormation,
    ExactTypeTransport.reflexive semantic.Normal)

/-- All three laws and both maps are assembled into the canonical effective
presentation; no independent effective quotient is an input. -/
def toEffective
    {theory : K1qTheory}
    {algebra : K1qEnvironmentAlgebra.{v} theory}
    {presentation : K1qClosedPresentation theory.base}
    (semantic : K1qSemanticPresentation algebra presentation) :
    EffectiveQuotientPresentation semantic.Source semantic.Related
      semantic.Normal where
  normalize := semantic.normalize
  representative := semantic.representative
  representativeNormalizes := semantic.representativeNormalizes
  relatedNormalizes := semantic.relatedNormalizes
  relatedOfSameNormal := semantic.relatedOfSameNormal

end K1qSemanticPresentation
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qDecodedSource
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qDecodedNormal
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qDecodedRelated
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qDecodedTypedTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.Source
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.Normal
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.Related
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.normalize
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.representative
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.representativeNormalizes
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.relatedNormalizes
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.relatedOfSameNormal
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.sourceFormationWitness
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.normalFormationWitness
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSemanticPresentation.toEffective
/- AXIOM_AUDIT_END -/
