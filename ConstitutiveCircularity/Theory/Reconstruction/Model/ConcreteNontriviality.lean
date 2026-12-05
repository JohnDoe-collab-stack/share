import ConstitutiveCircularity.Theory.Reconstruction.Model.BooleanValidity
import ConstitutiveCircularity.Theory.Reconstruction.Model.RelativeNontriviality

/-!
# Concrete relative non-triviality of `K1p`

The empty context has Boolean meaning `true`, while the empty type has meaning
`false`.  The concrete Boolean source model therefore rejects a unit term at
the empty type.  The published result consumes the generic relative
non-triviality theorem; it does not rebuild soundness or reflection locally.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The exact closed judgment separated by the Boolean validity model. -/
def booleanImpossibleJudgment
    (theory : ReconstructibleTheory) : K1pJudgment theory.signature :=
  .hasType .empty .unitIntro .empty

/-- Positive obstruction supplied by the concrete model. -/
@[noinline] def booleanImpossibleObstruction
    (theory : ReconstructibleTheory) :
    K1pSemanticObstruction (booleanValiditySourceModel theory)
      (booleanImpossibleJudgment theory) := by
  intro satisfaction
  have impossible : BooleanTyping true false :=
    readBooleanSourceTyping theory satisfaction
  cases impossible

/-- Source underivability obtained by consuming the concrete obstruction in
the generic semantic-obstruction theorem. -/
def booleanImpossibleSourceUnderivable
    (theory : ReconstructibleTheory) :
    (derivation : K1pChecking.Derivation theory.signature
      (booleanImpossibleJudgment theory)) → Empty :=
  k1pSourceUnderivableOfSemanticObstruction
    (booleanValiditySourceModel theory)
    (booleanImpossibleObstruction theory)

/-- Constituted-target underivability obtained from the same obstruction by
the already established generic reconstruction chain. -/
def booleanImpossibleConstitutedUnderivable
    (theory : ReconstructibleTheory) :
    (derivation : K1pConstitutedChecking.Derivation theory.signature
      (constituteJudgment (booleanImpossibleJudgment theory))) → Empty :=
  k1pConstitutedUnderivableOfSourceObstruction
    (booleanValiditySourceModel theory)
    (booleanImpossibleObstruction theory)

/-- The received judgment has neither a source derivation nor a derivation in
the constituted target.  Both functions are obtained by applying the generic
relative non-triviality theorem to the concrete obstruction. -/
@[noinline] def booleanConcreteRelativeNontriviality
    (theory : ReconstructibleTheory) :
    ((derivation : K1pChecking.Derivation theory.signature
      (booleanImpossibleJudgment theory)) → Empty) ×
    ((derivation : K1pConstitutedChecking.Derivation theory.signature
      (constituteJudgment (booleanImpossibleJudgment theory))) → Empty) :=
  k1pRelativeNontriviality theory (booleanValiditySourceModel theory)
    (booleanImpossibleObstruction theory)

theorem booleanConcreteRelativeNontriviality_exact
    (theory : ReconstructibleTheory) :
    booleanConcreteRelativeNontriviality theory =
      (booleanImpossibleSourceUnderivable theory,
        booleanImpossibleConstitutedUnderivable theory) :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanImpossibleJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanImpossibleObstruction
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanImpossibleSourceUnderivable
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanImpossibleConstitutedUnderivable
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanConcreteRelativeNontriviality
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanConcreteRelativeNontriviality_exact
/- AXIOM_AUDIT_END -/
