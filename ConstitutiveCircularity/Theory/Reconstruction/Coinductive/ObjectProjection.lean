import ConstitutiveCircularity.Foundation.ExactFormationProjection
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Context
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ObjectGrammar

/-!
# Calculated source projection of exact `K1Infinity` object formations

The target former and the already projected premises determine the source
object.  The global projection is the generic structural fold from P7; no
source object or projection function is stored in a target object.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- Source object family read downstream from an exact target sort. -/
def K1InfinitySourceCarrier
    (signature : K1InfinityObjectSignature) : K1InfinityObjectSort → Type
  | .context scope => K1InfinityContext signature.extension scope
  | .type scope => K1InfinityRawType signature.extension scope
  | .term scope => K1InfinityRawTerm signature.extension scope
  | .polynomial scope => K1InfinityPolynomialCode signature.extension scope

/-- Reassemble a relation-argument spine from its exact alternating projected
type and term values. -/
def projectK1InfinityRelationArguments
    {signature : K1InfinityObjectSignature} (scope : Nat) :
    (arity : Nat) →
      PositiveArity.Values (K1InfinitySourceCarrier signature)
        ((K1pFormerCode.relationInputs arity).map
          (K1InfinityObjectFormer.boundSort scope)) →
      K1InfinityRelationArguments signature.extension scope arity
  | 0, .nil => .nil
  | arity + 1, .cons domain (.cons term tail) =>
      .cons domain term (projectK1InfinityRelationArguments scope arity tail)

/-- Local source action of every exact target former. -/
def k1InfinitySourceForm
    {signature : K1InfinityObjectSignature} :
    (former : K1InfinityObjectFormer signature) →
      PositiveArity.Values (K1InfinitySourceCarrier signature) former.inputs →
        K1InfinitySourceCarrier signature former.output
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
      .relation symbol (projectK1InfinityRelationArguments scope _ values)
  | .syntax _ .typeW (), .cons code .nil => .w code
  | .syntax _ (.typeNu symbol) (), .nil => .nu symbol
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
  | .syntax _ (.termOut symbol) (), .cons value .nil =>
      .out symbol value
  | .syntax _ (.termCoiter symbol) (),
      .cons carrier (.cons step (.cons seed .nil)) =>
      .coiter symbol carrier step seed
  | .syntax _ .polynomialConstant (), .cons type .nil => .constant type
  | .syntax _ .polynomialRecursive (), .nil => .recursive
  | .syntax _ .polynomialSum (), .cons left (.cons right .nil) =>
      .sum left right
  | .syntax _ .polynomialProduct (), .cons domain (.cons body .nil) =>
      .product domain body

/-- Exact local algebra used by every source projection. -/
def k1InfinitySourceAlgebra (signature : K1InfinityObjectSignature) :
    PositiveAlgebra (k1InfinityObjectGrammar signature)
      (K1InfinitySourceCarrier signature) where
  form former values := k1InfinitySourceForm former values

/-- The only source projection of an exact object tree. -/
@[noinline] def projectK1InfinityTree
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    (tree : K1InfinityObjectTree signature sort) :
    K1InfinitySourceCarrier signature sort :=
  tree.project (k1InfinitySourceAlgebra signature)

@[simp] theorem k1InfinityProjectTree_form
    {signature : K1InfinityObjectSignature}
    (former : K1InfinityObjectFormer signature)
    (arguments : K1InfinityObjectArguments signature former.inputs) :
    projectK1InfinityTree (FormationTree.form
      (grammar := k1InfinityObjectGrammar signature) former arguments) =
      k1InfinitySourceForm former
        (arguments.project (k1InfinitySourceAlgebra signature)) :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceCarrier
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceForm
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityTree
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityProjectTree_form
/- AXIOM_AUDIT_END -/
