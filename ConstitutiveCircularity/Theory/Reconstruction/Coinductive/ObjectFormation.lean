import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Context
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ObjectGrammar

/-!
# Canonical exact formations of `K1Infinity` source objects

The four mutually related source categories are translated to the exact
scoped positive grammar by structural recursion.  Relation arguments retain
their declared type/term order.  No source object is stored at a target node:
only its former atom and recursively produced premises remain.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- Apply one exact former to its already produced premise trees. -/
private def objectForm
    {signature : K1InfinityObjectSignature}
    (former : K1InfinityObjectFormer signature)
    (arguments : K1InfinityObjectArguments signature former.inputs) :
    K1InfinityObjectTree signature former.output :=
  FormationTree.form (grammar := k1InfinityObjectGrammar signature) former arguments

/-- Proof-relevant recursively produced trees of one relation-argument spine.
This intermediate family prevents a dependent list cast from entering the
mutual producer. -/
inductive K1InfinityRelationArgumentFormation
    (signature : K1InfinityObjectSignature) (scope : Nat) :
    {arity : Nat} → K1InfinityRelationArguments signature.extension scope arity → Type
  | nil : K1InfinityRelationArgumentFormation signature scope .nil
  | cons {arity : Nat}
      {domain : K1InfinityRawType signature.extension scope}
      {term : K1InfinityRawTerm signature.extension scope}
      {tail : K1InfinityRelationArguments signature.extension scope arity} :
      K1InfinityObjectTree signature (.type scope) →
      K1InfinityObjectTree signature (.term scope) →
      K1InfinityRelationArgumentFormation signature scope tail →
      K1InfinityRelationArgumentFormation signature scope
        (.cons domain term tail)

namespace K1InfinityRelationArgumentFormation

/-- Flatten the retained relation spine into the exact ordered premise family
expected by the relation former. -/
def toArguments
    {signature : K1InfinityObjectSignature} {scope arity : Nat}
    {arguments : K1InfinityRelationArguments signature.extension scope arity} :
    K1InfinityRelationArgumentFormation signature scope arguments →
      K1InfinityObjectArguments signature
        ((K1pFormerCode.relationInputs arity).map
          (K1InfinityObjectFormer.boundSort scope))
  | .nil => .nil
  | .cons domain term tail =>
      .cons domain (.cons term tail.toArguments)

end K1InfinityRelationArgumentFormation

mutual
  /-- Canonical formation tree of an intrinsically scoped type. -/
  def formK1InfinityType {signature : K1InfinityObjectSignature} :
      {scope : Nat} → K1InfinityRawType signature.extension scope →
        K1InfinityObjectTree signature (.type scope)
    | scope, .empty =>
        objectForm (.syntax scope .typeEmpty ()) .nil
    | scope, .unit =>
        objectForm (.syntax scope .typeUnit ()) .nil
    | scope, .pi domain codomain =>
        objectForm (.syntax scope .typePi ())
          (.cons (formK1InfinityType domain) (.cons (formK1InfinityType codomain) .nil))
    | scope, .sigma domain codomain =>
        objectForm (.syntax scope .typeSigma ())
          (.cons (formK1InfinityType domain) (.cons (formK1InfinityType codomain) .nil))
    | scope, .sum left right =>
        objectForm (.syntax scope .typeSum ())
          (.cons (formK1InfinityType left) (.cons (formK1InfinityType right) .nil))
    | scope, .identity type left right =>
        objectForm (.syntax scope .typeIdentity ())
          (.cons (formK1InfinityType type)
            (.cons (formK1InfinityTerm left) (.cons (formK1InfinityTerm right) .nil)))
    | scope, .relation symbol arguments =>
        objectForm (.syntax scope (.typeRelation symbol) ())
          ((formK1InfinityRelationArguments arguments).toArguments)
    | scope, .w code =>
        objectForm (.syntax scope .typeW ())
          (.cons (formK1InfinityPolynomial code) .nil)
    | scope, .nu symbol =>
        objectForm (.syntax scope (.typeNu symbol) ()) .nil

  /-- Canonical formation tree of an intrinsically scoped term. -/
  def formK1InfinityTerm {signature : K1InfinityObjectSignature} :
      {scope : Nat} → K1InfinityRawTerm signature.extension scope →
        K1InfinityObjectTree signature (.term scope)
    | scope, .variable index =>
        objectForm (.syntax scope .termVariable index) .nil
    | scope, .emptyElim result absurd =>
        objectForm (.syntax scope .termEmptyElim ())
          (.cons (formK1InfinityType result) (.cons (formK1InfinityTerm absurd) .nil))
    | scope, .unitIntro =>
        objectForm (.syntax scope .termUnit ()) .nil
    | scope, .unitElim result case scrutinee =>
        objectForm (.syntax scope .termUnitElim ())
          (.cons (formK1InfinityType result)
            (.cons (formK1InfinityTerm case)
              (.cons (formK1InfinityTerm scrutinee) .nil)))
    | scope, .abstraction domain body =>
        objectForm (.syntax scope .termAbstraction ())
          (.cons (formK1InfinityType domain) (.cons (formK1InfinityTerm body) .nil))
    | scope, .application function argument =>
        objectForm (.syntax scope .termApplication ())
          (.cons (formK1InfinityTerm function) (.cons (formK1InfinityTerm argument) .nil))
    | scope, .pair first second =>
        objectForm (.syntax scope .termPair ())
          (.cons (formK1InfinityTerm first) (.cons (formK1InfinityTerm second) .nil))
    | scope, .first pair =>
        objectForm (.syntax scope .termFirst ())
          (.cons (formK1InfinityTerm pair) .nil)
    | scope, .second pair =>
        objectForm (.syntax scope .termSecond ())
          (.cons (formK1InfinityTerm pair) .nil)
    | scope, .left right value =>
        objectForm (.syntax scope .termLeft ())
          (.cons (formK1InfinityType right) (.cons (formK1InfinityTerm value) .nil))
    | scope, .right left value =>
        objectForm (.syntax scope .termRight ())
          (.cons (formK1InfinityType left) (.cons (formK1InfinityTerm value) .nil))
    | scope, .sumElim result scrutinee leftCase rightCase =>
        objectForm (.syntax scope .termSumElim ())
          (.cons (formK1InfinityType result)
            (.cons (formK1InfinityTerm scrutinee)
              (.cons (formK1InfinityTerm leftCase)
                (.cons (formK1InfinityTerm rightCase) .nil))))
    | scope, .refl value =>
        objectForm (.syntax scope .termRefl ())
          (.cons (formK1InfinityTerm value) .nil)
    | scope, .identityElim motive reflexiveCase left right proof =>
        objectForm (.syntax scope .termIdentityElim ())
          (.cons (formK1InfinityType motive)
            (.cons (formK1InfinityTerm reflexiveCase)
              (.cons (formK1InfinityTerm left)
                (.cons (formK1InfinityTerm right)
                  (.cons (formK1InfinityTerm proof) .nil)))))
    | scope, .wSup code layer =>
        objectForm (.syntax scope .termWSup ())
          (.cons (formK1InfinityPolynomial code) (.cons (formK1InfinityTerm layer) .nil))
    | scope, .polynomialMap code source target function layer =>
        objectForm (.syntax scope .termPolynomialMap ())
          (.cons (formK1InfinityPolynomial code)
            (.cons (formK1InfinityType source)
              (.cons (formK1InfinityType target)
                (.cons (formK1InfinityTerm function)
                  (.cons (formK1InfinityTerm layer) .nil)))))
    | scope, .wRec code result step tree =>
        objectForm (.syntax scope .termWRec ())
          (.cons (formK1InfinityPolynomial code)
            (.cons (formK1InfinityType result)
              (.cons (formK1InfinityTerm step) (.cons (formK1InfinityTerm tree) .nil))))
    | scope, .out symbol value =>
        objectForm (.syntax scope (.termOut symbol) ())
          (.cons (formK1InfinityTerm value) .nil)
    | scope, .coiter symbol carrier step seed =>
        objectForm (.syntax scope (.termCoiter symbol) ())
          (.cons (formK1InfinityType carrier)
            (.cons (formK1InfinityTerm step)
              (.cons (formK1InfinityTerm seed) .nil)))

  /-- Exact ordered premise trees of a proof-relevant relation application. -/
  def formK1InfinityRelationArguments
      {signature : K1InfinityObjectSignature} {scope : Nat} :
      {arity : Nat} → (arguments : K1InfinityRelationArguments signature.extension scope arity) →
        K1InfinityRelationArgumentFormation signature scope arguments
    | _, .nil => .nil
    | _, .cons domain term tail =>
        .cons (formK1InfinityType domain) (formK1InfinityTerm term)
          (formK1InfinityRelationArguments tail)

  /-- Canonical formation tree of an intrinsically scoped polynomial. -/
  def formK1InfinityPolynomial {signature : K1InfinityObjectSignature} :
      {scope : Nat} → K1InfinityPolynomialCode signature.extension scope →
        K1InfinityObjectTree signature (.polynomial scope)
    | scope, .constant type =>
        objectForm (.syntax scope .polynomialConstant ())
          (.cons (formK1InfinityType type) .nil)
    | scope, .recursive =>
        objectForm (.syntax scope .polynomialRecursive ()) .nil
    | scope, .sum left right =>
        objectForm (.syntax scope .polynomialSum ())
          (.cons (formK1InfinityPolynomial left) (.cons (formK1InfinityPolynomial right) .nil))
    | scope, .product domain body =>
        objectForm (.syntax scope .polynomialProduct ())
          (.cons (formK1InfinityType domain) (.cons (formK1InfinityPolynomial body) .nil))
end

/-- Proof-relevant recursively produced constituents of one context. -/
inductive K1InfinityContextFormation (signature : K1InfinityObjectSignature) :
    {scope : Nat} → K1InfinityContext signature.extension scope → Type
  | empty : K1InfinityContextFormation signature .empty
  | extend {scope : Nat} {initial : K1InfinityContext signature.extension scope}
      {type : K1InfinityRawType signature.extension scope} :
      K1InfinityContextFormation signature initial →
      K1InfinityObjectTree signature (.type scope) →
      K1InfinityContextFormation signature (.extend initial type)

namespace K1InfinityContextFormation

/-- Assemble the exact context tree from the retained constituent trees. -/
def toTree
    {signature : K1InfinityObjectSignature} {scope : Nat}
    {context : K1InfinityContext signature.extension scope} :
    K1InfinityContextFormation signature context →
      K1InfinityObjectTree signature (.context scope)
  | .empty => objectForm .contextEmpty .nil
  | .extend initial type =>
      objectForm (.contextExtend _)
        (.cons initial.toTree (.cons type .nil))

end K1InfinityContextFormation

/-- Canonical recursively produced constituents of an intrinsically scoped
context. -/
def formK1InfinityContextReceipt
    {signature : K1InfinityObjectSignature} {scope : Nat} :
    (context : K1InfinityContext signature.extension scope) →
      K1InfinityContextFormation signature context
  | .empty => .empty
  | .extend initial type =>
      .extend (formK1InfinityContextReceipt initial) (formK1InfinityType type)

/-- Canonical formation tree of an intrinsically scoped context. -/
def formK1InfinityContext
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (context : K1InfinityContext signature.extension scope) :
    K1InfinityObjectTree signature (.context scope) :=
  (formK1InfinityContextReceipt context).toTree

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRelationArgumentFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRelationArgumentFormation.toArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinityPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextFormation.toTree
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinityContextReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinityContext
/- AXIOM_AUDIT_END -/
