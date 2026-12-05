import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Coverage
import ConstitutiveCircularity.Theory.Model.PositiveAlgebra
import ConstitutiveCircularity.Theory.Reconstruction.Model.Satisfaction

/-!
# Relative semantic environment for constituted `K1Infinity` formations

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
abbrev K1InfinitySemanticAlgebra
    (theory : K1InfinityTheory) :=
  ExactPositiveAlgebra.{0, 0, v} (k1InfinityObjectGrammar theory.objectSignature)

/-- Positive environment received for the extended syntax.  The source model
is retained independently from the semantic algebra re-instantiated on all
`K1Infinity` formers; compatibility is supplied later as its own authority. -/
structure K1InfinityEnvironmentAlgebra (theory : K1InfinityTheory) where
  baseModel : K1pSourceModel.{v} theory.base
  semanticAlgebra : K1InfinitySemanticAlgebra.{v} theory

/-- Evaluate one exact source formation tree. -/
def k1InfinitySourceObjectTreeMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {sort : K1InfinityObjectSort}
    (formation : K1InfinityObjectTree theory.objectSignature sort) :
    (semantics.Carrier sort).Carrier :=
  formation.project semantics.algebra

/-- Evaluate the exact formation retained by a constituted target object. -/
@[noinline] def k1InfinityTargetObjectMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {sort : K1InfinityObjectSort}
    (object : K1InfinityConstitutedObject theory.objectSignature sort) :
    (semantics.Carrier sort).Carrier :=
  object.formation.project semantics.algebra

def k1InfinitySourceContextMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (context : K1InfinityContext theory.signature scope) :
    (semantics.Carrier (.context scope)).Carrier :=
  k1InfinitySourceObjectTreeMeaning semantics (formK1InfinityContext context)

def k1InfinitySourceTypeMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (type : K1InfinityRawType theory.signature scope) :
    (semantics.Carrier (.type scope)).Carrier :=
  k1InfinitySourceObjectTreeMeaning semantics (formK1InfinityType type)

def k1InfinitySourceTermMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (term : K1InfinityRawTerm theory.signature scope) :
    (semantics.Carrier (.term scope)).Carrier :=
  k1InfinitySourceObjectTreeMeaning semantics (formK1InfinityTerm term)

def k1InfinitySourcePolynomialMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (code : K1InfinityPolynomialCode theory.signature scope) :
    (semantics.Carrier (.polynomial scope)).Carrier :=
  k1InfinitySourceObjectTreeMeaning semantics (formK1InfinityPolynomial code)

def k1InfinityTargetContextMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (context : K1InfinityConstitutedContext theory.objectSignature scope) :
    (semantics.Carrier (.context scope)).Carrier :=
  k1InfinityTargetObjectMeaning semantics context

def k1InfinityTargetTypeMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (type : K1InfinityConstitutedType theory.objectSignature scope) :
    (semantics.Carrier (.type scope)).Carrier :=
  k1InfinityTargetObjectMeaning semantics type

def k1InfinityTargetTermMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (term : K1InfinityConstitutedTerm theory.objectSignature scope) :
    (semantics.Carrier (.term scope)).Carrier :=
  k1InfinityTargetObjectMeaning semantics term

def k1InfinityTargetPolynomialMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (code : K1InfinityConstitutedPolynomial theory.objectSignature scope) :
    (semantics.Carrier (.polynomial scope)).Carrier :=
  k1InfinityTargetObjectMeaning semantics code

@[simp] theorem k1InfinityTargetContextMeaning_constitute
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (context : K1InfinityContext theory.signature scope) :
    k1InfinityTargetContextMeaning semantics (constituteK1InfinityContext context) =
      k1InfinitySourceContextMeaning semantics context :=
  rfl

@[simp] theorem k1InfinityTargetTypeMeaning_constitute
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (type : K1InfinityRawType theory.signature scope) :
    k1InfinityTargetTypeMeaning semantics (constituteK1InfinityType type) =
      k1InfinitySourceTypeMeaning semantics type :=
  rfl

@[simp] theorem k1InfinityTargetTermMeaning_constitute
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (term : K1InfinityRawTerm theory.signature scope) :
    k1InfinityTargetTermMeaning semantics (constituteK1InfinityTerm term) =
      k1InfinitySourceTermMeaning semantics term :=
  rfl

@[simp] theorem k1InfinityTargetPolynomialMeaning_constitute
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (code : K1InfinityPolynomialCode theory.signature scope) :
    k1InfinityTargetPolynomialMeaning semantics (constituteK1InfinityPolynomial code) =
      k1InfinitySourcePolynomialMeaning semantics code :=
  rfl

def k1InfinitySourceContextMeaning_project_agrees
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (context : K1InfinityConstitutedContext theory.objectSignature scope) :
    (semantics.Carrier (.context scope)).Agreement
      (k1InfinitySourceContextMeaning semantics (projectK1InfinityContext context))
      (k1InfinityTargetContextMeaning semantics context) := by
  have exact :
      k1InfinitySourceContextMeaning semantics (projectK1InfinityContext context) =
        k1InfinityTargetContextMeaning semantics context :=
    (k1InfinityTargetContextMeaning_constitute semantics
      (projectK1InfinityContext context)).symm.trans
      (congrArg (k1InfinityTargetContextMeaning semantics)
        (constitute_projectK1InfinityContext context))
  exact Eq.mp
    (congrArg
      (fun right =>
        (semantics.Carrier (.context scope)).Agreement
          (k1InfinitySourceContextMeaning semantics (projectK1InfinityContext context)) right)
      exact)
    ((semantics.Carrier (.context scope)).reflexive _)

def k1InfinitySourceTypeMeaning_project_agrees
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (type : K1InfinityConstitutedType theory.objectSignature scope) :
    (semantics.Carrier (.type scope)).Agreement
      (k1InfinitySourceTypeMeaning semantics (projectK1InfinityType type))
      (k1InfinityTargetTypeMeaning semantics type) := by
  have exact :
      k1InfinitySourceTypeMeaning semantics (projectK1InfinityType type) =
        k1InfinityTargetTypeMeaning semantics type :=
    (k1InfinityTargetTypeMeaning_constitute semantics
      (projectK1InfinityType type)).symm.trans
      (congrArg (k1InfinityTargetTypeMeaning semantics)
        (constitute_projectK1InfinityType type))
  exact Eq.mp
    (congrArg
      (fun right =>
        (semantics.Carrier (.type scope)).Agreement
          (k1InfinitySourceTypeMeaning semantics (projectK1InfinityType type)) right)
      exact)
    ((semantics.Carrier (.type scope)).reflexive _)

def k1InfinitySourceTermMeaning_project_agrees
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (term : K1InfinityConstitutedTerm theory.objectSignature scope) :
    (semantics.Carrier (.term scope)).Agreement
      (k1InfinitySourceTermMeaning semantics (projectK1InfinityTerm term))
      (k1InfinityTargetTermMeaning semantics term) := by
  have exact :
      k1InfinitySourceTermMeaning semantics (projectK1InfinityTerm term) =
        k1InfinityTargetTermMeaning semantics term :=
    (k1InfinityTargetTermMeaning_constitute semantics
      (projectK1InfinityTerm term)).symm.trans
      (congrArg (k1InfinityTargetTermMeaning semantics)
        (constitute_projectK1InfinityTerm term))
  exact Eq.mp
    (congrArg
      (fun right =>
        (semantics.Carrier (.term scope)).Agreement
          (k1InfinitySourceTermMeaning semantics (projectK1InfinityTerm term)) right)
      exact)
    ((semantics.Carrier (.term scope)).reflexive _)

def k1InfinitySourcePolynomialMeaning_project_agrees
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (code : K1InfinityConstitutedPolynomial theory.objectSignature scope) :
    (semantics.Carrier (.polynomial scope)).Agreement
      (k1InfinitySourcePolynomialMeaning semantics (projectK1InfinityPolynomial code))
      (k1InfinityTargetPolynomialMeaning semantics code) := by
  have exact :
      k1InfinitySourcePolynomialMeaning semantics (projectK1InfinityPolynomial code) =
        k1InfinityTargetPolynomialMeaning semantics code :=
    (k1InfinityTargetPolynomialMeaning_constitute semantics
      (projectK1InfinityPolynomial code)).symm.trans
      (congrArg (k1InfinityTargetPolynomialMeaning semantics)
        (constitute_projectK1InfinityPolynomial code))
  exact Eq.mp
    (congrArg
      (fun right =>
        (semantics.Carrier (.polynomial scope)).Agreement
          (k1InfinitySourcePolynomialMeaning semantics (projectK1InfinityPolynomial code)) right)
      exact)
    ((semantics.Carrier (.polynomial scope)).reflexive _)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySemanticAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityEnvironmentAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceObjectTreeMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetObjectMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceContextMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceTypeMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceTermMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourcePolynomialMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetContextMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetTypeMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetTermMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetPolynomialMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetContextMeaning_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetTypeMeaning_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetTermMeaning_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityTargetPolynomialMeaning_constitute
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceContextMeaning_project_agrees
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceTypeMeaning_project_agrees
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceTermMeaning_project_agrees
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourcePolynomialMeaning_project_agrees
/- AXIOM_AUDIT_END -/
