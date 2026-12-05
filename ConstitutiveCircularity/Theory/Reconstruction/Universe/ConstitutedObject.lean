import ConstitutiveCircularity.Foundation.FormationHistory
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ObjectGrammar

/-! # Canonically received constituted canonical-universe objects -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

structure K1uConstitutedObject
    (signature : K1uObjectSignature) (sort : K1uObjectSort) : Type where
  private mk ::
  formation : K1uObjectTree signature sort
  receipt : FormationHistory (k1uObjectGrammar signature) formation

namespace K1uConstitutedObject

def produce
    {signature : K1uObjectSignature} {sort : K1uObjectSort}
    (formation : K1uObjectTree signature sort) :
    K1uConstitutedObject signature sort :=
  .mk formation formation.history

private theorem formationHistory_unique
    {signature : K1uObjectSignature} {sort : K1uObjectSort}
    {formation : K1uObjectTree signature sort}
    (left right : FormationHistory (k1uObjectGrammar signature) formation) :
    left = right :=
  left.canonical_unique.trans right.canonical_unique.symm

theorem ext
    {signature : K1uObjectSignature} {sort : K1uObjectSort}
    (left right : K1uConstitutedObject signature sort)
    (sameFormation : left.formation = right.formation) : left = right := by
  cases left
  cases right
  simp only at sameFormation
  cases sameFormation
  congr
  exact formationHistory_unique _ _

@[simp] theorem formation_produce
    {signature : K1uObjectSignature} {sort : K1uObjectSort}
    (formation : K1uObjectTree signature sort) :
    (produce formation).formation = formation := rfl

end K1uConstitutedObject
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedObject
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedObject.produce
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedObject.ext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedObject.formation_produce
/- AXIOM_AUDIT_END -/
