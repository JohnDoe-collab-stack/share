import ConstitutiveCircularity.Theory.Reconstruction.ObjectRoundTrip
import ConstitutiveCircularity.Theory.Model.PositiveAlgebra

/-!
# Semantic evaluation of constituted `K1p` formations

Source objects are evaluated through their canonical formation trees.  Target
objects are evaluated directly through the exact formation retained by the
received constituted object.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

universe v

/-- Exact semantic algebra of the scoped constituted grammar of one theory. -/
abbrev K1pSemanticAlgebra
    (theory : ReconstructibleTheory) :=
  ExactPositiveAlgebra.{0, 0, v} (k1pObjectGrammar theory.signature)

/-- Evaluate one exact source formation tree. -/
def sourceObjectTreeMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {sort : K1pObjectSort}
    (formation : K1pObjectTree theory.signature sort) :
    (semantics.Carrier sort).Carrier :=
  formation.project semantics.algebra

/-- Evaluate the exact formation retained by a constituted target object. -/
@[noinline] def targetObjectMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {sort : K1pObjectSort}
    (object : ConstitutedObject theory.signature sort) :
    (semantics.Carrier sort).Carrier :=
  object.formation.project semantics.algebra

def sourceContextMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (context : K1pContext theory.signature scope) :
    (semantics.Carrier (.context scope)).Carrier :=
  sourceObjectTreeMeaning semantics (formContext context)

def sourceTypeMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (type : K1pRawType theory.signature scope) :
    (semantics.Carrier (.type scope)).Carrier :=
  sourceObjectTreeMeaning semantics (formType type)

def sourceTermMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (term : K1pRawTerm theory.signature scope) :
    (semantics.Carrier (.term scope)).Carrier :=
  sourceObjectTreeMeaning semantics (formTerm term)

def sourcePolynomialMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (code : K1pPolynomialCode theory.signature scope) :
    (semantics.Carrier (.polynomial scope)).Carrier :=
  sourceObjectTreeMeaning semantics (formPolynomial code)

def targetContextMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (context : ConstitutedContext theory.signature scope) :
    (semantics.Carrier (.context scope)).Carrier :=
  targetObjectMeaning semantics context

def targetTypeMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (type : ConstitutedType theory.signature scope) :
    (semantics.Carrier (.type scope)).Carrier :=
  targetObjectMeaning semantics type

def targetTermMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (term : ConstitutedTerm theory.signature scope) :
    (semantics.Carrier (.term scope)).Carrier :=
  targetObjectMeaning semantics term

def targetPolynomialMeaning
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (code : ConstitutedPolynomial theory.signature scope) :
    (semantics.Carrier (.polynomial scope)).Carrier :=
  targetObjectMeaning semantics code

@[simp] theorem targetContextMeaning_constitute
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (context : K1pContext theory.signature scope) :
    targetContextMeaning semantics (constituteContext context) =
      sourceContextMeaning semantics context :=
  rfl

@[simp] theorem targetTypeMeaning_constitute
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (type : K1pRawType theory.signature scope) :
    targetTypeMeaning semantics (constituteType type) =
      sourceTypeMeaning semantics type :=
  rfl

@[simp] theorem targetTermMeaning_constitute
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (term : K1pRawTerm theory.signature scope) :
    targetTermMeaning semantics (constituteTerm term) =
      sourceTermMeaning semantics term :=
  rfl

@[simp] theorem targetPolynomialMeaning_constitute
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (code : K1pPolynomialCode theory.signature scope) :
    targetPolynomialMeaning semantics (constitutePolynomial code) =
      sourcePolynomialMeaning semantics code :=
  rfl

def sourceContextMeaning_project_agrees
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (context : ConstitutedContext theory.signature scope) :
    (semantics.Carrier (.context scope)).Agreement
      (sourceContextMeaning semantics (projectContext context))
      (targetContextMeaning semantics context) := by
  have exact :
      sourceContextMeaning semantics (projectContext context) =
        targetContextMeaning semantics context :=
    (targetContextMeaning_constitute semantics
      (projectContext context)).symm.trans
      (congrArg (targetContextMeaning semantics)
        (constitute_projectContext context))
  exact Eq.mp
    (congrArg
      (fun right =>
        (semantics.Carrier (.context scope)).Agreement
          (sourceContextMeaning semantics (projectContext context)) right)
      exact)
    ((semantics.Carrier (.context scope)).reflexive _)

def sourceTypeMeaning_project_agrees
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (type : ConstitutedType theory.signature scope) :
    (semantics.Carrier (.type scope)).Agreement
      (sourceTypeMeaning semantics (projectType type))
      (targetTypeMeaning semantics type) := by
  have exact :
      sourceTypeMeaning semantics (projectType type) =
        targetTypeMeaning semantics type :=
    (targetTypeMeaning_constitute semantics
      (projectType type)).symm.trans
      (congrArg (targetTypeMeaning semantics)
        (constitute_projectType type))
  exact Eq.mp
    (congrArg
      (fun right =>
        (semantics.Carrier (.type scope)).Agreement
          (sourceTypeMeaning semantics (projectType type)) right)
      exact)
    ((semantics.Carrier (.type scope)).reflexive _)

def sourceTermMeaning_project_agrees
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (term : ConstitutedTerm theory.signature scope) :
    (semantics.Carrier (.term scope)).Agreement
      (sourceTermMeaning semantics (projectTerm term))
      (targetTermMeaning semantics term) := by
  have exact :
      sourceTermMeaning semantics (projectTerm term) =
        targetTermMeaning semantics term :=
    (targetTermMeaning_constitute semantics
      (projectTerm term)).symm.trans
      (congrArg (targetTermMeaning semantics)
        (constitute_projectTerm term))
  exact Eq.mp
    (congrArg
      (fun right =>
        (semantics.Carrier (.term scope)).Agreement
          (sourceTermMeaning semantics (projectTerm term)) right)
      exact)
    ((semantics.Carrier (.term scope)).reflexive _)

def sourcePolynomialMeaning_project_agrees
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    {scope : Nat}
    (code : ConstitutedPolynomial theory.signature scope) :
    (semantics.Carrier (.polynomial scope)).Agreement
      (sourcePolynomialMeaning semantics (projectPolynomial code))
      (targetPolynomialMeaning semantics code) := by
  have exact :
      sourcePolynomialMeaning semantics (projectPolynomial code) =
        targetPolynomialMeaning semantics code :=
    (targetPolynomialMeaning_constitute semantics
      (projectPolynomial code)).symm.trans
      (congrArg (targetPolynomialMeaning semantics)
        (constitute_projectPolynomial code))
  exact Eq.mp
    (congrArg
      (fun right =>
        (semantics.Carrier (.polynomial scope)).Agreement
          (sourcePolynomialMeaning semantics (projectPolynomial code)) right)
      exact)
    ((semantics.Carrier (.polynomial scope)).reflexive _)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSemanticAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceObjectTreeMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.targetObjectMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceContextMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceTypeMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceTermMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.sourcePolynomialMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.targetContextMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.targetTypeMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.targetTermMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.targetPolynomialMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.targetContextMeaning_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.targetTypeMeaning_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.targetTermMeaning_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.targetPolynomialMeaning_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceContextMeaning_project_agrees
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceTypeMeaning_project_agrees
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceTermMeaning_project_agrees
#print axioms ConstitutiveSearch.TheoryReconstruction.sourcePolynomialMeaning_project_agrees
/- AXIOM_AUDIT_END -/
