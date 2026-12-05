import ConstitutiveCircularity.Foundation.ExactTypeTransport

/-!
# Constructive effective quotient presentations

A quotient is presented by executable normalization and representatives.
Correction and completeness characterize when the proof-relevant relation is
inhabited by equality of normal forms; they do not identify all relation
witnesses with equality proofs.  No ambient quotient or representative choice
is used.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uSource uRelation uNormal uTarget

/-- Proof-relevant equivalence laws retained in `Type`. -/
structure ProofRelevantEquivalence
    (Source : Type uSource)
    (Related : Source → Source → Type uRelation) where
  reflexive : (source : Source) → Related source source
  symmetric : {left right : Source} → Related left right → Related right left
  transitive : {left middle right : Source} →
    Related left middle → Related middle right → Related left right

/-- Positive effective presentation of a quotient by canonical normal forms. -/
structure EffectiveQuotientPresentation
    (Source : Type uSource)
    (Related : Source → Source → Type uRelation)
    (Normal : Type uNormal) where
  normalize : Source → Normal
  representative : Normal → Source
  representativeNormalizes :
    (normal : Normal) → normalize (representative normal) = normal
  relatedNormalizes :
    {left right : Source} → Related left right → normalize left = normalize right
  relatedOfSameNormal :
    {left right : Source} → normalize left = normalize right → Related left right

namespace EffectiveQuotientPresentation

variable
  {Source : Type uSource}
  {Related : Source → Source → Type uRelation}
  {Normal : Type uNormal}

/-- The equivalence laws are consequences of exact normalization. -/
def equivalence
    (presentation : EffectiveQuotientPresentation Source Related Normal) :
    ProofRelevantEquivalence Source Related where
  reflexive _source := presentation.relatedOfSameNormal rfl
  symmetric related :=
    presentation.relatedOfSameNormal
      (presentation.relatedNormalizes related).symm
  transitive first second :=
    presentation.relatedOfSameNormal
      ((presentation.relatedNormalizes first).trans
        (presentation.relatedNormalizes second))

/-- The canonical representative selected before any factorization. -/
def canonicalize
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (source : Source) : Source :=
  presentation.representative (presentation.normalize source)

theorem normalize_canonicalize
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (source : Source) :
    presentation.normalize (presentation.canonicalize source) =
      presentation.normalize source :=
  presentation.representativeNormalizes (presentation.normalize source)

def canonicalizeRelated
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (source : Source) :
    Related (presentation.canonicalize source) source :=
  presentation.relatedOfSameNormal (presentation.normalize_canonicalize source)

theorem canonicalize_idempotent
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (source : Source) :
    presentation.canonicalize (presentation.canonicalize source) =
      presentation.canonicalize source :=
  congrArg presentation.representative
    (presentation.normalize_canonicalize source)

theorem normalize_eq_of_related
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    {left right : Source} (related : Related left right) :
    presentation.normalize left = presentation.normalize right :=
  presentation.relatedNormalizes related

def related_of_normalize_eq
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    {left right : Source}
    (same : presentation.normalize left = presentation.normalize right) :
    Related left right :=
  presentation.relatedOfSameNormal same

end EffectiveQuotientPresentation

/-- A function supplied together with its exact constancy on related inputs. -/
structure ClassInvariantMap
    {Source : Type uSource}
    (Related : Source → Source → Type uRelation)
    (Target : Type uTarget) where
  map : Source → Target
  respects : {left right : Source} → Related left right → map left = map right

namespace ClassInvariantMap

variable
  {Source : Type uSource}
  {Related : Source → Source → Type uRelation}
  {Normal : Type uNormal}
  {Target : Type uTarget}

/-- The descended map consumes the representative stored by the presentation. -/
def descend
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (invariant : ClassInvariantMap Related Target) : Normal → Target :=
  fun normal => invariant.map (presentation.representative normal)

theorem descend_normalize
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (invariant : ClassInvariantMap Related Target)
    (source : Source) :
    invariant.descend presentation (presentation.normalize source) =
      invariant.map source :=
  invariant.respects (presentation.canonicalizeRelated source)

end ClassInvariantMap

/-- A pointwise factorization through the received normal forms. -/
structure PointwiseQuotientFactorization
    {Source : Type uSource}
    {Related : Source → Source → Type uRelation}
    {Normal : Type uNormal}
    {Target : Type uTarget}
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (invariant : ClassInvariantMap Related Target) where
  factor : Normal → Target
  commutes : (source : Source) →
    factor (presentation.normalize source) = invariant.map source

namespace PointwiseQuotientFactorization

variable
  {Source : Type uSource}
  {Related : Source → Source → Type uRelation}
  {Normal : Type uNormal}
  {Target : Type uTarget}

/-- Canonical factorization calculated from the positive representatives. -/
def canonical
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (invariant : ClassInvariantMap Related Target) :
    PointwiseQuotientFactorization presentation invariant where
  factor := invariant.descend presentation
  commutes := invariant.descend_normalize presentation

/-- Any factorization agreeing on source classes agrees pointwise everywhere. -/
theorem uniqueAt
    (presentation : EffectiveQuotientPresentation Source Related Normal)
    (invariant : ClassInvariantMap Related Target)
    (candidate : PointwiseQuotientFactorization presentation invariant)
    (normal : Normal) :
    candidate.factor normal = (canonical presentation invariant).factor normal := by
  calc
    candidate.factor normal =
        candidate.factor
          (presentation.normalize (presentation.representative normal)) :=
      congrArg candidate.factor
        (presentation.representativeNormalizes normal).symm
    _ = invariant.map (presentation.representative normal) :=
      candidate.commutes (presentation.representative normal)
    _ = (canonical presentation invariant).factor normal := rfl

end PointwiseQuotientFactorization
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantEquivalence
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.EffectiveQuotientPresentation
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.EffectiveQuotientPresentation.equivalence
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.EffectiveQuotientPresentation.canonicalize
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.EffectiveQuotientPresentation.normalize_canonicalize
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.EffectiveQuotientPresentation.canonicalizeRelated
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.EffectiveQuotientPresentation.canonicalize_idempotent
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.EffectiveQuotientPresentation.normalize_eq_of_related
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.EffectiveQuotientPresentation.related_of_normalize_eq
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ClassInvariantMap
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ClassInvariantMap.descend
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ClassInvariantMap.descend_normalize
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PointwiseQuotientFactorization
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PointwiseQuotientFactorization.canonical
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PointwiseQuotientFactorization.uniqueAt
/- AXIOM_AUDIT_END -/
