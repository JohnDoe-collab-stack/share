import ConstitutiveCircularity.Theory.Reconstruction.Model.Satisfaction

/-!
# The one-point `K1p` model

This model exercises every semantic former, judgment form, and rule with one
positive witness.  It proves habitability of the interfaces, not relative
non-triviality.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- One proof-relevant semantic point and one agreement between any points. -/
def onePointSemanticObject : SemanticObject where
  Carrier := ULift Unit
  Agreement := fun _ _ => ULift Unit
  reflexive := fun _ => ⟨()⟩
  symmetric := fun _ => ⟨()⟩
  transitive := fun _ _ => ⟨()⟩

/-- Every value of any received semantic domain has the retained positive
unit witness. -/
def unitPredicateFamily
    (domain : SemanticObject) : ExactPredicateFamily domain where
  Witness := fun _ => ULift Unit
  transport := fun _ => ExactTypeTransport.reflexive _
  transportRefl := fun _ _ => rfl
  transportTrans := fun _ _ _ => rfl
  transportParallel := fun _ _ _ => rfl
  transportSymmetric := fun _ _ => rfl

def onePointPredicateFamily : ExactPredicateFamily onePointSemanticObject :=
  unitPredicateFamily onePointSemanticObject

/-- Every former of the received positive grammar produces the one point. -/
def onePointSemanticAlgebra
    (theory : ReconstructibleTheory) : K1pSemanticAlgebra theory where
  Carrier := fun _ => onePointSemanticObject
  algebra :=
    { form := fun _ _ => ⟨()⟩ }
  formRespects := fun _ _ _ _ => ⟨()⟩

/-- The six judgment families are all the explicit one-point predicate. -/
def onePointInterpretation
    (theory : ReconstructibleTheory) : K1pInterpretation theory where
  semanticAlgebra := onePointSemanticAlgebra theory
  contextFormation := fun scope => unitPredicateFamily
    ((onePointSemanticAlgebra theory).Carrier (.context scope))
  typeFormation := fun scope => unitPredicateFamily
    (k1pContextTypeDomain (onePointSemanticAlgebra theory) scope)
  polynomialFormation := fun scope => unitPredicateFamily
    (k1pContextPolynomialDomain (onePointSemanticAlgebra theory) scope)
  termTyping := fun scope => unitPredicateFamily
    (k1pContextTermTypeDomain (onePointSemanticAlgebra theory) scope)
  typeEquality := fun scope => unitPredicateFamily
    (k1pContextTypeEqualityDomain (onePointSemanticAlgebra theory) scope)
  termEquality := fun scope => unitPredicateFamily
    (k1pContextTermEqualityDomain (onePointSemanticAlgebra theory) scope)

def onePointSourceSatisfaction
    (theory : ReconstructibleTheory)
    (judgment : K1pJudgment theory.signature) :
    SourceJudgmentSatisfaction (onePointInterpretation theory) judgment := by
  cases judgment <;> exact ⟨()⟩

def onePointTargetSatisfaction
    (theory : ReconstructibleTheory)
    (judgment : K1pConstitutedJudgment theory.signature) :
    TargetJudgmentSatisfaction (onePointInterpretation theory) judgment := by
  cases judgment <;> exact ⟨()⟩

/-- Every one of the 60 closed source rule codes consumes its received
premises and produces the unique conclusion witness. -/
def onePointSourceModel
    (theory : ReconstructibleTheory) : K1pSourceModel theory where
  interpretation := onePointInterpretation theory
  ruleSound := fun rule _ => onePointSourceSatisfaction theory
    (theory.ruleSystem.conclusion rule)

/-- Every constituted target rule likewise produces its unique conclusion
witness. -/
def onePointTargetModel
    (theory : ReconstructibleTheory) : K1pTargetModel theory where
  interpretation := onePointInterpretation theory
  ruleSound := fun rule _ => onePointTargetSatisfaction theory
    ((k1pConstitutedRuleSystem theory.signature).conclusion rule)

/-- Any alleged obstruction of the one-point source satisfaction is consumed
by its canonical positive witness. -/
def onePointSourceObstructionImpossible
    (theory : ReconstructibleTheory)
    (judgment : K1pJudgment theory.signature)
    (obstruction :
      SourceJudgmentSatisfaction (onePointInterpretation theory) judgment →
        Empty) : Empty :=
  obstruction (onePointSourceSatisfaction theory judgment)

/-- The corresponding target obstruction is equally impossible. -/
def onePointTargetObstructionImpossible
    (theory : ReconstructibleTheory)
    (judgment : K1pConstitutedJudgment theory.signature)
    (obstruction :
      TargetJudgmentSatisfaction (onePointInterpretation theory) judgment →
        Empty) : Empty :=
  obstruction (onePointTargetSatisfaction theory judgment)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointSemanticObject
#print axioms ConstitutiveSearch.TheoryReconstruction.unitPredicateFamily
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointPredicateFamily
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointSemanticAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointInterpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointSourceSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointTargetSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointSourceModel
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointTargetModel
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointSourceObstructionImpossible
#print axioms ConstitutiveSearch.TheoryReconstruction.onePointTargetObstructionImpossible
/- AXIOM_AUDIT_END -/
