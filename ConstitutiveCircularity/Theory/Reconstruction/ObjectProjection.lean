import ConstitutiveCircularity.Foundation.ExactFormationProjection
import ConstitutiveCircularity.Theory.Reconstruction.Context
import ConstitutiveCircularity.Theory.Reconstruction.ObjectGrammar

/-!
# Calculated source projection of exact `K1p` object formations

The target former and the already projected premises determine the source
object.  The global projection is the generic structural fold from P7; no
source object or projection function is stored in a target object.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- Source object family read downstream from an exact target sort. -/
def K1pSourceCarrier
    (signature : K1pBindingSignature) : K1pObjectSort → Type
  | .context scope => K1pContext signature scope
  | .type scope => K1pRawType signature scope
  | .term scope => K1pRawTerm signature scope
  | .polynomial scope => K1pPolynomialCode signature scope

/-- Reassemble a relation-argument spine from its exact alternating projected
type and term values. -/
def projectRelationArguments
    {signature : K1pBindingSignature} (scope : Nat) :
    (arity : Nat) →
      PositiveArity.Values (K1pSourceCarrier signature)
        ((K1pFormerCode.relationInputs arity).map
          (K1pObjectFormer.boundSort scope)) →
      K1pRelationArguments signature scope arity
  | 0, .nil => .nil
  | arity + 1, .cons domain (.cons term tail) =>
      .cons domain term (projectRelationArguments scope arity tail)

/-- Local source action of every exact target former. -/
def k1pSourceForm
    {signature : K1pBindingSignature} :
    (former : K1pObjectFormer signature) →
      PositiveArity.Values (K1pSourceCarrier signature) former.inputs →
        K1pSourceCarrier signature former.output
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
      .relation symbol (projectRelationArguments scope _ values)
  | .syntax _ .typeW (), .cons code .nil => .w code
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
  | .syntax _ .polynomialConstant (), .cons type .nil => .constant type
  | .syntax _ .polynomialRecursive (), .nil => .recursive
  | .syntax _ .polynomialSum (), .cons left (.cons right .nil) =>
      .sum left right
  | .syntax _ .polynomialProduct (), .cons domain (.cons body .nil) =>
      .product domain body

/-- Exact local algebra used by every source projection. -/
def k1pSourceAlgebra (signature : K1pBindingSignature) :
    PositiveAlgebra (k1pObjectGrammar signature)
      (K1pSourceCarrier signature) where
  form former values := k1pSourceForm former values

/-- The only source projection of an exact object tree. -/
@[noinline] def projectTree
    {signature : K1pBindingSignature} {sort : K1pObjectSort}
    (tree : K1pObjectTree signature sort) :
    K1pSourceCarrier signature sort :=
  tree.project (k1pSourceAlgebra signature)

@[simp] theorem projectTree_form
    {signature : K1pBindingSignature}
    (former : K1pObjectFormer signature)
    (arguments : K1pObjectArguments signature former.inputs) :
    projectTree (FormationTree.form
      (grammar := k1pObjectGrammar signature) former arguments) =
      k1pSourceForm former
        (arguments.project (k1pSourceAlgebra signature)) :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSourceCarrier
#print axioms ConstitutiveSearch.TheoryReconstruction.projectRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pSourceForm
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pSourceAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.projectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.projectTree_form
/- AXIOM_AUDIT_END -/
