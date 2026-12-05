import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ObjectFormation
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ObjectProjection
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ConstitutedObject

/-!
# Canonical non-identity target for `K1Infinity` objects

The four public target families are constituted formation trees carrying their
generated histories.  Their constructors first execute the exact source
formation and then the unique primitive target producer.  Projection reads
only the retained tree and calculates its structural fold.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Constituted contexts at their exact scope. -/
abbrev K1InfinityConstitutedContext
    (signature : K1InfinityObjectSignature) (scope : Nat) : Type :=
  K1InfinityConstitutedObject signature (.context scope)

/-- Constituted type formations at their exact scope. -/
abbrev K1InfinityConstitutedType
    (signature : K1InfinityObjectSignature) (scope : Nat) : Type :=
  K1InfinityConstitutedObject signature (.type scope)

/-- Constituted term formations at their exact scope. -/
abbrev K1InfinityConstitutedTerm
    (signature : K1InfinityObjectSignature) (scope : Nat) : Type :=
  K1InfinityConstitutedObject signature (.term scope)

/-- Constituted strictly-positive polynomial codes at their exact scope. -/
abbrev K1InfinityConstitutedPolynomial
    (signature : K1InfinityObjectSignature) (scope : Nat) : Type :=
  K1InfinityConstitutedObject signature (.polynomial scope)

namespace K1InfinityConstitutedObject

/-- Calculated downstream reading of a constituted object.  The receipt is
not an argument of the calculation: projection factorizes through the exact
formation tree. -/
@[noinline] def project
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    (object : K1InfinityConstitutedObject signature sort) :
    K1InfinitySourceCarrier signature sort :=
  projectK1InfinityTree object.formation

@[simp] theorem project_eq_projectTree
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    (object : K1InfinityConstitutedObject signature sort) :
    object.project = projectK1InfinityTree object.formation :=
  rfl

end K1InfinityConstitutedObject

/-- Execute exact context formation, then calculate the canonical receipt. -/
@[noinline] def constituteK1InfinityContext
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (context : K1InfinityContext signature.extension scope) :
    K1InfinityConstitutedContext signature scope :=
  K1InfinityConstitutedObject.produce (formK1InfinityContext context)

/-- Execute exact type formation, then calculate the canonical receipt. -/
@[noinline] def constituteK1InfinityType
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (type : K1InfinityRawType signature.extension scope) :
    K1InfinityConstitutedType signature scope :=
  K1InfinityConstitutedObject.produce (formK1InfinityType type)

/-- Execute exact term formation, then calculate the canonical receipt. -/
@[noinline] def constituteK1InfinityTerm
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (term : K1InfinityRawTerm signature.extension scope) :
    K1InfinityConstitutedTerm signature scope :=
  K1InfinityConstitutedObject.produce (formK1InfinityTerm term)

/-- Execute exact polynomial formation, then calculate the canonical receipt. -/
@[noinline] def constituteK1InfinityPolynomial
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (code : K1InfinityPolynomialCode signature.extension scope) :
    K1InfinityConstitutedPolynomial signature scope :=
  K1InfinityConstitutedObject.produce (formK1InfinityPolynomial code)

/-- Calculated context projection. -/
@[noinline] def projectK1InfinityContext
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (context : K1InfinityConstitutedContext signature scope) :
    K1InfinityContext signature.extension scope :=
  context.project

/-- Calculated type projection. -/
@[noinline] def projectK1InfinityType
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (type : K1InfinityConstitutedType signature scope) :
    K1InfinityRawType signature.extension scope :=
  type.project

/-- Calculated term projection. -/
@[noinline] def projectK1InfinityTerm
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (term : K1InfinityConstitutedTerm signature scope) :
    K1InfinityRawTerm signature.extension scope :=
  term.project

/-- Calculated polynomial-code projection. -/
@[noinline] def projectK1InfinityPolynomial
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (code : K1InfinityConstitutedPolynomial signature scope) :
    K1InfinityPolynomialCode signature.extension scope :=
  code.project

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedObject.project
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedObject.project_eq_projectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityPolynomial
/- AXIOM_AUDIT_END -/
