import ConstitutiveCircularity.Theory.Reconstruction.Context
import ConstitutiveCircularity.Theory.Reconstruction.ObjectGrammar

/-!
# Canonical exact formations of `K1p` source objects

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
    {signature : K1pBindingSignature}
    (former : K1pObjectFormer signature)
    (arguments : K1pObjectArguments signature former.inputs) :
    K1pObjectTree signature former.output :=
  FormationTree.form (grammar := k1pObjectGrammar signature) former arguments

/-- Proof-relevant recursively produced trees of one relation-argument spine.
This intermediate family prevents a dependent list cast from entering the
mutual producer. -/
inductive K1pRelationArgumentFormation
    (signature : K1pBindingSignature) (scope : Nat) :
    {arity : Nat} → K1pRelationArguments signature scope arity → Type
  | nil : K1pRelationArgumentFormation signature scope .nil
  | cons {arity : Nat}
      {domain : K1pRawType signature scope}
      {term : K1pRawTerm signature scope}
      {tail : K1pRelationArguments signature scope arity} :
      K1pObjectTree signature (.type scope) →
      K1pObjectTree signature (.term scope) →
      K1pRelationArgumentFormation signature scope tail →
      K1pRelationArgumentFormation signature scope
        (.cons domain term tail)

namespace K1pRelationArgumentFormation

/-- Flatten the retained relation spine into the exact ordered premise family
expected by the relation former. -/
def toArguments
    {signature : K1pBindingSignature} {scope arity : Nat}
    {arguments : K1pRelationArguments signature scope arity} :
    K1pRelationArgumentFormation signature scope arguments →
      K1pObjectArguments signature
        ((K1pFormerCode.relationInputs arity).map
          (K1pObjectFormer.boundSort scope))
  | .nil => .nil
  | .cons domain term tail =>
      .cons domain (.cons term tail.toArguments)

end K1pRelationArgumentFormation

mutual
  /-- Canonical formation tree of an intrinsically scoped type. -/
  def formType {signature : K1pBindingSignature} :
      {scope : Nat} → K1pRawType signature scope →
        K1pObjectTree signature (.type scope)
    | scope, .empty =>
        objectForm (.syntax scope .typeEmpty ()) .nil
    | scope, .unit =>
        objectForm (.syntax scope .typeUnit ()) .nil
    | scope, .pi domain codomain =>
        objectForm (.syntax scope .typePi ())
          (.cons (formType domain) (.cons (formType codomain) .nil))
    | scope, .sigma domain codomain =>
        objectForm (.syntax scope .typeSigma ())
          (.cons (formType domain) (.cons (formType codomain) .nil))
    | scope, .sum left right =>
        objectForm (.syntax scope .typeSum ())
          (.cons (formType left) (.cons (formType right) .nil))
    | scope, .identity type left right =>
        objectForm (.syntax scope .typeIdentity ())
          (.cons (formType type)
            (.cons (formTerm left) (.cons (formTerm right) .nil)))
    | scope, .relation symbol arguments =>
        objectForm (.syntax scope (.typeRelation symbol) ())
          ((formRelationArguments arguments).toArguments)
    | scope, .w code =>
        objectForm (.syntax scope .typeW ())
          (.cons (formPolynomial code) .nil)

  /-- Canonical formation tree of an intrinsically scoped term. -/
  def formTerm {signature : K1pBindingSignature} :
      {scope : Nat} → K1pRawTerm signature scope →
        K1pObjectTree signature (.term scope)
    | scope, .variable index =>
        objectForm (.syntax scope .termVariable index) .nil
    | scope, .emptyElim result absurd =>
        objectForm (.syntax scope .termEmptyElim ())
          (.cons (formType result) (.cons (formTerm absurd) .nil))
    | scope, .unitIntro =>
        objectForm (.syntax scope .termUnit ()) .nil
    | scope, .unitElim result case scrutinee =>
        objectForm (.syntax scope .termUnitElim ())
          (.cons (formType result)
            (.cons (formTerm case) (.cons (formTerm scrutinee) .nil)))
    | scope, .abstraction domain body =>
        objectForm (.syntax scope .termAbstraction ())
          (.cons (formType domain) (.cons (formTerm body) .nil))
    | scope, .application function argument =>
        objectForm (.syntax scope .termApplication ())
          (.cons (formTerm function) (.cons (formTerm argument) .nil))
    | scope, .pair first second =>
        objectForm (.syntax scope .termPair ())
          (.cons (formTerm first) (.cons (formTerm second) .nil))
    | scope, .first pair =>
        objectForm (.syntax scope .termFirst ())
          (.cons (formTerm pair) .nil)
    | scope, .second pair =>
        objectForm (.syntax scope .termSecond ())
          (.cons (formTerm pair) .nil)
    | scope, .left right value =>
        objectForm (.syntax scope .termLeft ())
          (.cons (formType right) (.cons (formTerm value) .nil))
    | scope, .right left value =>
        objectForm (.syntax scope .termRight ())
          (.cons (formType left) (.cons (formTerm value) .nil))
    | scope, .sumElim result scrutinee leftCase rightCase =>
        objectForm (.syntax scope .termSumElim ())
          (.cons (formType result)
            (.cons (formTerm scrutinee)
              (.cons (formTerm leftCase)
                (.cons (formTerm rightCase) .nil))))
    | scope, .refl value =>
        objectForm (.syntax scope .termRefl ())
          (.cons (formTerm value) .nil)
    | scope, .identityElim motive reflexiveCase left right proof =>
        objectForm (.syntax scope .termIdentityElim ())
          (.cons (formType motive)
            (.cons (formTerm reflexiveCase)
              (.cons (formTerm left)
                (.cons (formTerm right)
                  (.cons (formTerm proof) .nil)))))
    | scope, .wSup code layer =>
        objectForm (.syntax scope .termWSup ())
          (.cons (formPolynomial code) (.cons (formTerm layer) .nil))
    | scope, .polynomialMap code source target function layer =>
        objectForm (.syntax scope .termPolynomialMap ())
          (.cons (formPolynomial code)
            (.cons (formType source)
              (.cons (formType target)
                (.cons (formTerm function)
                  (.cons (formTerm layer) .nil)))))
    | scope, .wRec code result step tree =>
        objectForm (.syntax scope .termWRec ())
          (.cons (formPolynomial code)
            (.cons (formType result)
              (.cons (formTerm step) (.cons (formTerm tree) .nil))))

  /-- Exact ordered premise trees of a proof-relevant relation application. -/
  def formRelationArguments
      {signature : K1pBindingSignature} {scope : Nat} :
      {arity : Nat} → (arguments : K1pRelationArguments signature scope arity) →
        K1pRelationArgumentFormation signature scope arguments
    | _, .nil => .nil
    | _, .cons domain term tail =>
        .cons (formType domain) (formTerm term)
          (formRelationArguments tail)

  /-- Canonical formation tree of an intrinsically scoped polynomial. -/
  def formPolynomial {signature : K1pBindingSignature} :
      {scope : Nat} → K1pPolynomialCode signature scope →
        K1pObjectTree signature (.polynomial scope)
    | scope, .constant type =>
        objectForm (.syntax scope .polynomialConstant ())
          (.cons (formType type) .nil)
    | scope, .recursive =>
        objectForm (.syntax scope .polynomialRecursive ()) .nil
    | scope, .sum left right =>
        objectForm (.syntax scope .polynomialSum ())
          (.cons (formPolynomial left) (.cons (formPolynomial right) .nil))
    | scope, .product domain body =>
        objectForm (.syntax scope .polynomialProduct ())
          (.cons (formType domain) (.cons (formPolynomial body) .nil))
end

/-- Proof-relevant recursively produced constituents of one context. -/
inductive K1pContextFormation (signature : K1pBindingSignature) :
    {scope : Nat} → K1pContext signature scope → Type
  | empty : K1pContextFormation signature .empty
  | extend {scope : Nat} {initial : K1pContext signature scope}
      {type : K1pRawType signature scope} :
      K1pContextFormation signature initial →
      K1pObjectTree signature (.type scope) →
      K1pContextFormation signature (.extend initial type)

namespace K1pContextFormation

/-- Assemble the exact context tree from the retained constituent trees. -/
def toTree
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope} :
    K1pContextFormation signature context →
      K1pObjectTree signature (.context scope)
  | .empty => objectForm .contextEmpty .nil
  | .extend initial type =>
      objectForm (.contextExtend _)
        (.cons initial.toTree (.cons type .nil))

end K1pContextFormation

/-- Canonical recursively produced constituents of an intrinsically scoped
context. -/
def formContextReceipt
    {signature : K1pBindingSignature} {scope : Nat} :
    (context : K1pContext signature scope) →
      K1pContextFormation signature context
  | .empty => .empty
  | .extend initial type =>
      .extend (formContextReceipt initial) (formType type)

/-- Canonical formation tree of an intrinsically scoped context. -/
def formContext
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope) :
    K1pObjectTree signature (.context scope) :=
  (formContextReceipt context).toTree

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.formType
#print axioms ConstitutiveSearch.TheoryReconstruction.formTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArgumentFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArgumentFormation.toArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextFormation.toTree
#print axioms ConstitutiveSearch.TheoryReconstruction.formContextReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.formContext
/- AXIOM_AUDIT_END -/
