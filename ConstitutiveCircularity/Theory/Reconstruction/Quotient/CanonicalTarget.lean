import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ObjectFormation
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ObjectProjection
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ConstitutedObject

/-!
# Canonical non-identity target for `K1q` objects

The four public target families are constituted formation trees carrying their
generated histories.  Their constructors first execute the exact source
formation and then the unique primitive target producer.  Projection reads
only the retained tree and calculates its structural fold.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Constituted contexts at their exact scope. -/
abbrev K1qConstitutedContext
    (signature : K1qObjectSignature) (scope : Nat) : Type :=
  K1qConstitutedObject signature (.context scope)

/-- Constituted type formations at their exact scope. -/
abbrev K1qConstitutedType
    (signature : K1qObjectSignature) (scope : Nat) : Type :=
  K1qConstitutedObject signature (.type scope)

/-- Constituted term formations at their exact scope. -/
abbrev K1qConstitutedTerm
    (signature : K1qObjectSignature) (scope : Nat) : Type :=
  K1qConstitutedObject signature (.term scope)

/-- Constituted strictly-positive polynomial codes at their exact scope. -/
abbrev K1qConstitutedPolynomial
    (signature : K1qObjectSignature) (scope : Nat) : Type :=
  K1qConstitutedObject signature (.polynomial scope)

namespace K1qConstitutedObject

/-- Calculated downstream reading of a constituted object.  The receipt is
not an argument of the calculation: projection factorizes through the exact
formation tree. -/
@[noinline] def project
    {signature : K1qObjectSignature} {sort : K1qObjectSort}
    (object : K1qConstitutedObject signature sort) :
    K1qSourceCarrier signature sort :=
  projectK1qTree object.formation

@[simp] theorem project_eq_projectK1qTree
    {signature : K1qObjectSignature} {sort : K1qObjectSort}
    (object : K1qConstitutedObject signature sort) :
    object.project = projectK1qTree object.formation :=
  rfl

end K1qConstitutedObject

/-- Execute exact context formation, then calculate the canonical receipt. -/
@[noinline] def constituteK1qContext
    {signature : K1qObjectSignature} {scope : Nat}
    (context : K1qContext signature.extension scope) :
    K1qConstitutedContext signature scope :=
  K1qConstitutedObject.produce (formK1qContext context)

/-- Execute exact type formation, then calculate the canonical receipt. -/
@[noinline] def constituteK1qType
    {signature : K1qObjectSignature} {scope : Nat}
    (type : K1qRawType signature.extension scope) :
    K1qConstitutedType signature scope :=
  K1qConstitutedObject.produce (formK1qType type)

/-- Execute exact term formation, then calculate the canonical receipt. -/
@[noinline] def constituteK1qTerm
    {signature : K1qObjectSignature} {scope : Nat}
    (term : K1qRawTerm signature.extension scope) :
    K1qConstitutedTerm signature scope :=
  K1qConstitutedObject.produce (formK1qTerm term)

/-- Execute exact polynomial formation, then calculate the canonical receipt. -/
@[noinline] def constituteK1qPolynomial
    {signature : K1qObjectSignature} {scope : Nat}
    (code : K1qPolynomialCode signature.extension scope) :
    K1qConstitutedPolynomial signature scope :=
  K1qConstitutedObject.produce (formK1qPolynomial code)

/-- Calculated context projection. -/
@[noinline] def projectK1qContext
    {signature : K1qObjectSignature} {scope : Nat}
    (context : K1qConstitutedContext signature scope) :
    K1qContext signature.extension scope :=
  context.project

/-- Calculated type projection. -/
@[noinline] def projectK1qType
    {signature : K1qObjectSignature} {scope : Nat}
    (type : K1qConstitutedType signature scope) :
    K1qRawType signature.extension scope :=
  type.project

/-- Calculated term projection. -/
@[noinline] def projectK1qTerm
    {signature : K1qObjectSignature} {scope : Nat}
    (term : K1qConstitutedTerm signature scope) :
    K1qRawTerm signature.extension scope :=
  term.project

/-- Calculated polynomial-code projection. -/
@[noinline] def projectK1qPolynomial
    {signature : K1qObjectSignature} {scope : Nat}
    (code : K1qConstitutedPolynomial signature scope) :
    K1qPolynomialCode signature.extension scope :=
  code.project

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedObject.project
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedObject.project_eq_projectK1qTree
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qPolynomial
/- AXIOM_AUDIT_END -/
