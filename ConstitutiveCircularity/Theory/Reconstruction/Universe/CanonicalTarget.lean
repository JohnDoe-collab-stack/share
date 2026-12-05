import ConstitutiveCircularity.Theory.Reconstruction.Universe.ObjectFormation
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ObjectProjection
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ConstitutedObject

/-! # Canonical non-identity target for canonical-universe objects -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

abbrev K1uConstitutedContext (signature : K1uObjectSignature) (scope : Nat) :=
  K1uConstitutedObject signature (.context scope)

abbrev K1uConstitutedType (signature : K1uObjectSignature) (scope : Nat) :=
  K1uConstitutedObject signature (.type scope)

abbrev K1uConstitutedTerm (signature : K1uObjectSignature) (scope : Nat) :=
  K1uConstitutedObject signature (.term scope)

abbrev K1uConstitutedPolynomial (signature : K1uObjectSignature) (scope : Nat) :=
  K1uConstitutedObject signature (.polynomial scope)

abbrev K1uConstitutedCanonicalCode
    (signature : K1uObjectSignature) (scope : Nat) (level : TowerLevel) :=
  K1uConstitutedObject signature (.code scope level)

namespace K1uConstitutedObject

@[noinline] def project
    {signature : K1uObjectSignature} {sort : K1uObjectSort}
    (object : K1uConstitutedObject signature sort) :
    K1uSourceCarrier signature sort :=
  projectK1uTree object.formation

@[simp] theorem project_eq_projectK1uTree
    {signature : K1uObjectSignature} {sort : K1uObjectSort}
    (object : K1uConstitutedObject signature sort) :
    object.project = projectK1uTree object.formation := rfl

end K1uConstitutedObject

@[noinline] def constituteK1uContext
    {signature : K1uObjectSignature} {scope : Nat}
    (context : K1uContext signature.extension scope) :
    K1uConstitutedContext signature scope :=
  K1uConstitutedObject.produce (formK1uContext context)

@[noinline] def constituteK1uType
    {signature : K1uObjectSignature} {scope : Nat}
    (type : K1uRawType signature.extension scope) :
    K1uConstitutedType signature scope :=
  K1uConstitutedObject.produce (formK1uType type)

@[noinline] def constituteK1uTerm
    {signature : K1uObjectSignature} {scope : Nat}
    (term : K1uRawTerm signature.extension scope) :
    K1uConstitutedTerm signature scope :=
  K1uConstitutedObject.produce (formK1uTerm term)

@[noinline] def constituteK1uPolynomial
    {signature : K1uObjectSignature} {scope : Nat}
    (code : K1uPolynomialCode signature.extension scope) :
    K1uConstitutedPolynomial signature scope :=
  K1uConstitutedObject.produce (formK1uPolynomial code)

@[noinline] def constituteK1uCanonicalCode
    {signature : K1uObjectSignature} {scope : Nat} {level : TowerLevel}
    (code : K1uCanonicalCode signature.extension scope level) :
    K1uConstitutedCanonicalCode signature scope level :=
  K1uConstitutedObject.produce (formK1uCanonicalCode code)

@[noinline] def projectK1uContext
    {signature : K1uObjectSignature} {scope : Nat}
    (context : K1uConstitutedContext signature scope) :
    K1uContext signature.extension scope := context.project

@[noinline] def projectK1uType
    {signature : K1uObjectSignature} {scope : Nat}
    (type : K1uConstitutedType signature scope) :
    K1uRawType signature.extension scope := type.project

@[noinline] def projectK1uTerm
    {signature : K1uObjectSignature} {scope : Nat}
    (term : K1uConstitutedTerm signature scope) :
    K1uRawTerm signature.extension scope := term.project

@[noinline] def projectK1uPolynomial
    {signature : K1uObjectSignature} {scope : Nat}
    (code : K1uConstitutedPolynomial signature scope) :
    K1uPolynomialCode signature.extension scope := code.project

@[noinline] def projectK1uCanonicalCode
    {signature : K1uObjectSignature} {scope : Nat} {level : TowerLevel}
    (code : K1uConstitutedCanonicalCode signature scope level) :
    K1uCanonicalCode signature.extension scope level := code.project

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedObject.project
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uCanonicalCode
/- AXIOM_AUDIT_END -/
