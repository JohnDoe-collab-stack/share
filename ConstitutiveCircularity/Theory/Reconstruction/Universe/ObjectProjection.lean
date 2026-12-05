import ConstitutiveCircularity.Foundation.ExactFormationProjection
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Context
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ObjectGrammar

/-! # Calculated source projection of exact canonical-universe formations -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

def K1uSourceCarrier
    (signature : K1uObjectSignature) : K1uObjectSort → Type
  | .context scope => K1uContext signature.extension scope
  | .type scope => K1uRawType signature.extension scope
  | .term scope => K1uRawTerm signature.extension scope
  | .polynomial scope => K1uPolynomialCode signature.extension scope
  | .code scope level => K1uCanonicalCode signature.extension scope level

def projectK1uRelationArguments
    {signature : K1uObjectSignature} (scope : Nat) :
    (arity : Nat) →
      PositiveArity.Values (K1uSourceCarrier signature)
        ((K1uFormerCode.relationInputs arity).map
          (K1uObjectFormer.boundSort scope)) →
      K1uRelationArguments signature.extension scope arity
  | 0, .nil => .nil
  | arity + 1, .cons domain (.cons term tail) =>
      .cons domain term (projectK1uRelationArguments scope arity tail)

def k1uSourceForm
    {signature : K1uObjectSignature} :
    (former : K1uObjectFormer signature) →
      PositiveArity.Values (K1uSourceCarrier signature) former.inputs →
        K1uSourceCarrier signature former.output
  | .contextEmpty, .nil => .empty
  | .contextExtend _, .cons context (.cons type .nil) => .extend context type
  | .syntax _ .typeEmpty (), .nil => .empty
  | .syntax _ .typeUnit (), .nil => .unit
  | .syntax _ .typePi (), .cons domain (.cons codomain .nil) =>
      .pi domain codomain
  | .syntax _ .typeSigma (), .cons domain (.cons codomain .nil) =>
      .sigma domain codomain
  | .syntax _ .typeSum (), .cons left (.cons right .nil) => .sum left right
  | .syntax _ .typeIdentity (), .cons type (.cons left (.cons right .nil)) =>
      .identity type left right
  | .syntax scope (.typeRelation symbol) (), values =>
      .relation symbol (projectK1uRelationArguments scope _ values)
  | .syntax _ .typeW (), .cons code .nil => .w code
  | .syntax _ (.typeUniverse level) (), .nil => .universe level
  | .syntax _ (.typeEl _level) (), .cons code .nil => .el code
  | .syntax _ .termVariable index, .nil => .variable index
  | .syntax _ .termEmptyElim (), .cons result (.cons absurd .nil) =>
      .emptyElim result absurd
  | .syntax _ .termUnit (), .nil => .unitIntro
  | .syntax _ .termUnitElim (),
      .cons result (.cons case (.cons scrutinee .nil)) =>
      .unitElim result case scrutinee
  | .syntax _ .termAbstraction (), .cons domain (.cons body .nil) =>
      .abstraction domain body
  | .syntax _ .termApplication (), .cons function (.cons argument .nil) =>
      .application function argument
  | .syntax _ .termPair (), .cons first (.cons second .nil) => .pair first second
  | .syntax _ .termFirst (), .cons pair .nil => .first pair
  | .syntax _ .termSecond (), .cons pair .nil => .second pair
  | .syntax _ .termLeft (), .cons right (.cons value .nil) => .left right value
  | .syntax _ .termRight (), .cons left (.cons value .nil) => .right left value
  | .syntax _ .termSumElim (),
      .cons result (.cons scrutinee (.cons leftCase (.cons rightCase .nil))) =>
      .sumElim result scrutinee leftCase rightCase
  | .syntax _ .termRefl (), .cons value .nil => .refl value
  | .syntax _ .termIdentityElim (),
      .cons motive
        (.cons reflexiveCase (.cons left (.cons right (.cons proof .nil)))) =>
      .identityElim motive reflexiveCase left right proof
  | .syntax _ .termWSup (), .cons code (.cons layer .nil) => .wSup code layer
  | .syntax _ .termPolynomialMap (),
      .cons code (.cons source (.cons target (.cons function (.cons layer .nil)))) =>
      .polynomialMap code source target function layer
  | .syntax _ .termWRec (),
      .cons code (.cons result (.cons step (.cons tree .nil))) =>
      .wRec code result step tree
  | .syntax _ (.termQuote _level) (), .cons code .nil => .quote code
  | .syntax _ .polynomialConstant (), .cons type .nil => .constant type
  | .syntax _ .polynomialRecursive (), .nil => .recursive
  | .syntax _ .polynomialSum (), .cons left (.cons right .nil) => .sum left right
  | .syntax _ .polynomialProduct (), .cons domain (.cons body .nil) =>
      .product domain body
  | .syntax _ (.codeEmpty _level) (), .nil => .empty
  | .syntax _ (.codeUnit _level) (), .nil => .unit
  | .syntax _ (.codeSum _level) (), .cons left (.cons right .nil) =>
      .sum left right
  | .syntax _ (.codePi _level) (), .cons domain (.cons codomain .nil) =>
      .pi domain codomain
  | .syntax _ (.codeSigma _level) (), .cons domain (.cons codomain .nil) =>
      .sigma domain codomain
  | .syntax _ (.codeIdentity _level) (),
      .cons domain (.cons left (.cons right .nil)) => .identity domain left right
  | .syntax _ (.codeLift lower) (), .cons code .nil => .lift lower code
  | .syntax _ (.codeLowerUniverse lower) (), .nil => .lowerUniverse lower

def k1uSourceAlgebra (signature : K1uObjectSignature) :
    PositiveAlgebra (k1uObjectGrammar signature) (K1uSourceCarrier signature) where
  form former values := k1uSourceForm former values

@[noinline] def projectK1uTree
    {signature : K1uObjectSignature} {sort : K1uObjectSort}
    (tree : K1uObjectTree signature sort) : K1uSourceCarrier signature sort :=
  tree.project (k1uSourceAlgebra signature)

@[simp] theorem projectK1uTree_form
    {signature : K1uObjectSignature}
    (former : K1uObjectFormer signature)
    (arguments : K1uObjectArguments signature former.inputs) :
    projectK1uTree (FormationTree.form
      (grammar := k1uObjectGrammar signature) former arguments) =
      k1uSourceForm former (arguments.project (k1uSourceAlgebra signature)) :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSourceCarrier
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceForm
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uTree
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uTree_form
/- AXIOM_AUDIT_END -/
