import ConstitutiveCircularity.Foundation.FormationHistory
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ObjectGrammar

/-!
# Canonically received constituted objects

A constituted object contains an exact formation tree and the history generated
from that tree.  The constructor is private: clients introduce objects only by
executing `produce`, which calculates the history rather than accepting one.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- An exact target formation together with the history generated from it. -/
structure K1InfinityConstitutedObject
    (signature : K1InfinityObjectSignature) (sort : K1InfinityObjectSort) : Type where
  private mk ::
  formation : K1InfinityObjectTree signature sort
  receipt : FormationHistory (k1InfinityObjectGrammar signature) formation

namespace K1InfinityConstitutedObject

/-- Execute the sole primitive target producer and calculate its receipt. -/
def produce
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    (formation : K1InfinityObjectTree signature sort) :
    K1InfinityConstitutedObject signature sort :=
  .mk formation formation.history

/-- Any two received histories of one exact tree coincide with its canonical
generated history.  This is the proof-relevant replacement for proof
irrelevance in target extensionality. -/
private theorem formationHistory_unique
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    {formation : K1InfinityObjectTree signature sort}
    (left right : FormationHistory (k1InfinityObjectGrammar signature) formation) :
    left = right :=
  left.canonical_unique.trans right.canonical_unique.symm

/-- Constituted objects are equal when their exact formation trees are equal;
the retained receipts are identified only through generated-history
canonicity. -/
theorem ext
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    (left right : K1InfinityConstitutedObject signature sort)
    (sameFormation : left.formation = right.formation) :
    left = right := by
  cases left
  cases right
  simp only at sameFormation
  cases sameFormation
  congr
  exact formationHistory_unique _ _

@[simp] theorem formation_produce
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    (formation : K1InfinityObjectTree signature sort) :
    (produce formation).formation = formation :=
  rfl

end K1InfinityConstitutedObject
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedObject
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedObject.formation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedObject.receipt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedObject.produce
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedObject.ext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedObject.formation_produce
/- AXIOM_AUDIT_END -/
