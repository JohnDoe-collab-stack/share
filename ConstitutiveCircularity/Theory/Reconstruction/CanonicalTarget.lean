import ConstitutiveCircularity.Theory.Reconstruction.ObjectFormation
import ConstitutiveCircularity.Theory.Reconstruction.ObjectProjection
import ConstitutiveCircularity.Theory.Reconstruction.ConstitutedObject

/-!
# Canonical non-identity target for `K1p` objects

The four public target families are constituted formation trees carrying their
generated histories.  Their constructors first execute the exact source
formation and then the unique primitive target producer.  Projection reads
only the retained tree and calculates its structural fold.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Constituted contexts at their exact scope. -/
abbrev ConstitutedContext
    (signature : K1pBindingSignature) (scope : Nat) : Type :=
  ConstitutedObject signature (.context scope)

/-- Constituted type formations at their exact scope. -/
abbrev ConstitutedType
    (signature : K1pBindingSignature) (scope : Nat) : Type :=
  ConstitutedObject signature (.type scope)

/-- Constituted term formations at their exact scope. -/
abbrev ConstitutedTerm
    (signature : K1pBindingSignature) (scope : Nat) : Type :=
  ConstitutedObject signature (.term scope)

/-- Constituted strictly-positive polynomial codes at their exact scope. -/
abbrev ConstitutedPolynomial
    (signature : K1pBindingSignature) (scope : Nat) : Type :=
  ConstitutedObject signature (.polynomial scope)

namespace ConstitutedObject

/-- Calculated downstream reading of a constituted object.  The receipt is
not an argument of the calculation: projection factorizes through the exact
formation tree. -/
@[noinline] def project
    {signature : K1pBindingSignature} {sort : K1pObjectSort}
    (object : ConstitutedObject signature sort) :
    K1pSourceCarrier signature sort :=
  projectTree object.formation

@[simp] theorem project_eq_projectTree
    {signature : K1pBindingSignature} {sort : K1pObjectSort}
    (object : ConstitutedObject signature sort) :
    object.project = projectTree object.formation :=
  rfl

end ConstitutedObject

/-- Execute exact context formation, then calculate the canonical receipt. -/
@[noinline] def constituteContext
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope) :
    ConstitutedContext signature scope :=
  ConstitutedObject.produce (formContext context)

/-- Execute exact type formation, then calculate the canonical receipt. -/
@[noinline] def constituteType
    {signature : K1pBindingSignature} {scope : Nat}
    (type : K1pRawType signature scope) :
    ConstitutedType signature scope :=
  ConstitutedObject.produce (formType type)

/-- Execute exact term formation, then calculate the canonical receipt. -/
@[noinline] def constituteTerm
    {signature : K1pBindingSignature} {scope : Nat}
    (term : K1pRawTerm signature scope) :
    ConstitutedTerm signature scope :=
  ConstitutedObject.produce (formTerm term)

/-- Execute exact polynomial formation, then calculate the canonical receipt. -/
@[noinline] def constitutePolynomial
    {signature : K1pBindingSignature} {scope : Nat}
    (code : K1pPolynomialCode signature scope) :
    ConstitutedPolynomial signature scope :=
  ConstitutedObject.produce (formPolynomial code)

/-- Calculated context projection. -/
@[noinline] def projectContext
    {signature : K1pBindingSignature} {scope : Nat}
    (context : ConstitutedContext signature scope) :
    K1pContext signature scope :=
  context.project

/-- Calculated type projection. -/
@[noinline] def projectType
    {signature : K1pBindingSignature} {scope : Nat}
    (type : ConstitutedType signature scope) :
    K1pRawType signature scope :=
  type.project

/-- Calculated term projection. -/
@[noinline] def projectTerm
    {signature : K1pBindingSignature} {scope : Nat}
    (term : ConstitutedTerm signature scope) :
    K1pRawTerm signature scope :=
  term.project

/-- Calculated polynomial-code projection. -/
@[noinline] def projectPolynomial
    {signature : K1pBindingSignature} {scope : Nat}
    (code : ConstitutedPolynomial signature scope) :
    K1pPolynomialCode signature scope :=
  code.project

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.ConstitutedContext
#print axioms ConstitutiveSearch.TheoryReconstruction.ConstitutedType
#print axioms ConstitutiveSearch.TheoryReconstruction.ConstitutedTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.ConstitutedPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.ConstitutedObject.project
#print axioms ConstitutiveSearch.TheoryReconstruction.ConstitutedObject.project_eq_projectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteContext
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteType
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutePolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.projectContext
#print axioms ConstitutiveSearch.TheoryReconstruction.projectType
#print axioms ConstitutiveSearch.TheoryReconstruction.projectTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.projectPolynomial
/- AXIOM_AUDIT_END -/
