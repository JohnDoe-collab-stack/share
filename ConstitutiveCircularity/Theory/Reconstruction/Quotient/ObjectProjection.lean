import ConstitutiveCircularity.Foundation.ExactFormationProjection
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Context
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ObjectGrammar

/-!
# Calculated source projection of exact `K1q` object formations

The target former and the already projected premises determine the source
object.  The global projection is the generic structural fold from P7; no
source object or projection function is stored in a target object.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- Source object family read downstream from an exact target sort. -/
def K1qSourceCarrier
    (signature : K1qObjectSignature) : K1qObjectSort → Type
  | .context scope => K1qContext signature.extension scope
  | .type scope => K1qRawType signature.extension scope
  | .term scope => K1qRawTerm signature.extension scope
  | .polynomial scope => K1qPolynomialCode signature.extension scope

/-- Reassemble a relation-argument spine from its exact alternating projected
type and term values. -/
def projectK1qRelationArguments
    {signature : K1qObjectSignature} (scope : Nat) :
    (arity : Nat) →
      PositiveArity.Values (K1qSourceCarrier signature)
        ((K1pFormerCode.relationInputs arity).map
          (K1qObjectFormer.boundSort scope)) →
      K1qRelationArguments signature.extension scope arity
  | 0, .nil => .nil
  | arity + 1, .cons domain (.cons term tail) =>
      .cons domain term (projectK1qRelationArguments scope arity tail)

/-- Local source action of every exact target former. -/
def k1qSourceForm
    {signature : K1qObjectSignature} :
    (former : K1qObjectFormer signature) →
      PositiveArity.Values (K1qSourceCarrier signature) former.inputs →
        K1qSourceCarrier signature former.output
  | .contextEmpty, .nil => .empty
  | .contextExtend _, .cons context (.cons type .nil) =>
      .extend context type
  | .syntax _ .typeEmpty (), .nil => .empty
  | .syntax _ .typeUnit (), .nil => .unit
  | .syntax _ .typePi (), .cons domain (.cons codomain .nil) =>
      .pi domain codomain
  | .syntax _ .typeSigma (), .cons domain (.cons codomain .nil) =>
      .sigma domain codomain
  | .syntax _ .typeSum (), .cons left (.cons right .nil) =>
      .sum left right
  | .syntax _ .typeIdentity (),
      .cons type (.cons left (.cons right .nil)) =>
      .identity type left right
  | .syntax scope (.typeRelation symbol) (), values =>
      .relation symbol (projectK1qRelationArguments scope _ values)
  | .syntax _ .typeW (), .cons code .nil => .w code
  | .syntax _ (.typeQuotient symbol) (), .nil => .quotient symbol
  | .syntax _ .termVariable index, .nil => .variable index
  | .syntax _ .termEmptyElim (), .cons result (.cons absurd .nil) =>
      .emptyElim result absurd
  | .syntax _ .termUnit (), .nil => .unitIntro
  | .syntax _ .termUnitElim (),
      .cons result (.cons case (.cons scrutinee .nil)) =>
      .unitElim result case scrutinee
  | .syntax _ .termAbstraction (), .cons domain (.cons body .nil) =>
      .abstraction domain body
  | .syntax _ .termApplication (),
      .cons function (.cons argument .nil) =>
      .application function argument
  | .syntax _ .termPair (), .cons first (.cons second .nil) =>
      .pair first second
  | .syntax _ .termFirst (), .cons pair .nil => .first pair
  | .syntax _ .termSecond (), .cons pair .nil => .second pair
  | .syntax _ .termLeft (), .cons right (.cons value .nil) =>
      .left right value
  | .syntax _ .termRight (), .cons left (.cons value .nil) =>
      .right left value
  | .syntax _ .termSumElim (),
      .cons result
        (.cons scrutinee (.cons leftCase (.cons rightCase .nil))) =>
      .sumElim result scrutinee leftCase rightCase
  | .syntax _ .termRefl (), .cons value .nil => .refl value
  | .syntax _ .termIdentityElim (),
      .cons motive
        (.cons reflexiveCase
          (.cons left (.cons right (.cons proof .nil)))) =>
      .identityElim motive reflexiveCase left right proof
  | .syntax _ .termWSup (), .cons code (.cons layer .nil) =>
      .wSup code layer
  | .syntax _ .termPolynomialMap (),
      .cons code
        (.cons source
          (.cons target (.cons function (.cons layer .nil)))) =>
      .polynomialMap code source target function layer
  | .syntax _ .termWRec (),
      .cons code (.cons result (.cons step (.cons tree .nil))) =>
      .wRec code result step tree
  | .syntax _ (.termQuotientClass symbol) (), .cons source .nil =>
      .quotientClass symbol source
  | .syntax _ (.termQuotientLift symbol) (), .cons normal .nil =>
      .quotientLift symbol normal
  | .syntax _ (.termQuotientRead symbol) (), .cons quotient .nil =>
      .quotientRead symbol quotient
  | .syntax _ (.termQuotientElim symbol) (),
      .cons result (.cons map (.cons respects (.cons quotient .nil))) =>
      .quotientElim symbol result map respects quotient
  | .syntax _ (.termQuotientRelated symbol) (),
      .cons left (.cons right (.cons witness .nil)) =>
      .quotientRelated symbol left right witness
  | .syntax _ .polynomialConstant (), .cons type .nil => .constant type
  | .syntax _ .polynomialRecursive (), .nil => .recursive
  | .syntax _ .polynomialSum (), .cons left (.cons right .nil) =>
      .sum left right
  | .syntax _ .polynomialProduct (), .cons domain (.cons body .nil) =>
      .product domain body

/-- Exact local algebra used by every source projection. -/
def k1qSourceAlgebra (signature : K1qObjectSignature) :
    PositiveAlgebra (k1qObjectGrammar signature)
      (K1qSourceCarrier signature) where
  form former values := k1qSourceForm former values

/-- The only source projection of an exact object tree. -/
@[noinline] def projectK1qTree
    {signature : K1qObjectSignature} {sort : K1qObjectSort}
    (tree : K1qObjectTree signature sort) :
    K1qSourceCarrier signature sort :=
  tree.project (k1qSourceAlgebra signature)

@[simp] theorem projectK1qTree_form
    {signature : K1qObjectSignature}
    (former : K1qObjectFormer signature)
    (arguments : K1qObjectArguments signature former.inputs) :
    projectK1qTree (FormationTree.form
      (grammar := k1qObjectGrammar signature) former arguments) =
      k1qSourceForm former
        (arguments.project (k1qSourceAlgebra signature)) :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSourceCarrier
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceForm
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qTree
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qTree_form
/- AXIOM_AUDIT_END -/
