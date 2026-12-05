import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Context
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ObjectGrammar

/-!
# Canonical exact formations of `K1q` source objects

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
    {signature : K1qObjectSignature}
    (former : K1qObjectFormer signature)
    (arguments : K1qObjectArguments signature former.inputs) :
    K1qObjectTree signature former.output :=
  FormationTree.form (grammar := k1qObjectGrammar signature) former arguments

/-- Proof-relevant recursively produced trees of one relation-argument spine.
This intermediate family prevents a dependent list cast from entering the
mutual producer. -/
inductive K1qRelationArgumentFormation
    (signature : K1qObjectSignature) (scope : Nat) :
    {arity : Nat} → K1qRelationArguments signature.extension scope arity → Type
  | nil : K1qRelationArgumentFormation signature scope .nil
  | cons {arity : Nat}
      {domain : K1qRawType signature.extension scope}
      {term : K1qRawTerm signature.extension scope}
      {tail : K1qRelationArguments signature.extension scope arity} :
      K1qObjectTree signature (.type scope) →
      K1qObjectTree signature (.term scope) →
      K1qRelationArgumentFormation signature scope tail →
      K1qRelationArgumentFormation signature scope
        (.cons domain term tail)

namespace K1qRelationArgumentFormation

/-- Flatten the retained relation spine into the exact ordered premise family
expected by the relation former. -/
def toArguments
    {signature : K1qObjectSignature} {scope arity : Nat}
    {arguments : K1qRelationArguments signature.extension scope arity} :
    K1qRelationArgumentFormation signature scope arguments →
      K1qObjectArguments signature
        ((K1pFormerCode.relationInputs arity).map
          (K1qObjectFormer.boundSort scope))
  | .nil => .nil
  | .cons domain term tail =>
      .cons domain (.cons term tail.toArguments)

end K1qRelationArgumentFormation

mutual
  /-- Canonical formation tree of an intrinsically scoped type. -/
  def formK1qType {signature : K1qObjectSignature} :
      {scope : Nat} → K1qRawType signature.extension scope →
        K1qObjectTree signature (.type scope)
    | scope, .empty =>
        objectForm (.syntax scope .typeEmpty ()) .nil
    | scope, .unit =>
        objectForm (.syntax scope .typeUnit ()) .nil
    | scope, .pi domain codomain =>
        objectForm (.syntax scope .typePi ())
          (.cons (formK1qType domain) (.cons (formK1qType codomain) .nil))
    | scope, .sigma domain codomain =>
        objectForm (.syntax scope .typeSigma ())
          (.cons (formK1qType domain) (.cons (formK1qType codomain) .nil))
    | scope, .sum left right =>
        objectForm (.syntax scope .typeSum ())
          (.cons (formK1qType left) (.cons (formK1qType right) .nil))
    | scope, .identity type left right =>
        objectForm (.syntax scope .typeIdentity ())
          (.cons (formK1qType type)
            (.cons (formK1qTerm left) (.cons (formK1qTerm right) .nil)))
    | scope, .relation symbol arguments =>
        objectForm (.syntax scope (.typeRelation symbol) ())
          ((formK1qRelationArguments arguments).toArguments)
    | scope, .w code =>
        objectForm (.syntax scope .typeW ())
          (.cons (formK1qPolynomial code) .nil)
    | scope, .quotient symbol =>
        objectForm (.syntax scope (.typeQuotient symbol) ()) .nil

  /-- Canonical formation tree of an intrinsically scoped term. -/
  def formK1qTerm {signature : K1qObjectSignature} :
      {scope : Nat} → K1qRawTerm signature.extension scope →
        K1qObjectTree signature (.term scope)
    | scope, .variable index =>
        objectForm (.syntax scope .termVariable index) .nil
    | scope, .emptyElim result absurd =>
        objectForm (.syntax scope .termEmptyElim ())
          (.cons (formK1qType result) (.cons (formK1qTerm absurd) .nil))
    | scope, .unitIntro =>
        objectForm (.syntax scope .termUnit ()) .nil
    | scope, .unitElim result case scrutinee =>
        objectForm (.syntax scope .termUnitElim ())
          (.cons (formK1qType result)
            (.cons (formK1qTerm case) (.cons (formK1qTerm scrutinee) .nil)))
    | scope, .abstraction domain body =>
        objectForm (.syntax scope .termAbstraction ())
          (.cons (formK1qType domain) (.cons (formK1qTerm body) .nil))
    | scope, .application function argument =>
        objectForm (.syntax scope .termApplication ())
          (.cons (formK1qTerm function) (.cons (formK1qTerm argument) .nil))
    | scope, .pair first second =>
        objectForm (.syntax scope .termPair ())
          (.cons (formK1qTerm first) (.cons (formK1qTerm second) .nil))
    | scope, .first pair =>
        objectForm (.syntax scope .termFirst ())
          (.cons (formK1qTerm pair) .nil)
    | scope, .second pair =>
        objectForm (.syntax scope .termSecond ())
          (.cons (formK1qTerm pair) .nil)
    | scope, .left right value =>
        objectForm (.syntax scope .termLeft ())
          (.cons (formK1qType right) (.cons (formK1qTerm value) .nil))
    | scope, .right left value =>
        objectForm (.syntax scope .termRight ())
          (.cons (formK1qType left) (.cons (formK1qTerm value) .nil))
    | scope, .sumElim result scrutinee leftCase rightCase =>
        objectForm (.syntax scope .termSumElim ())
          (.cons (formK1qType result)
            (.cons (formK1qTerm scrutinee)
              (.cons (formK1qTerm leftCase)
                (.cons (formK1qTerm rightCase) .nil))))
    | scope, .refl value =>
        objectForm (.syntax scope .termRefl ())
          (.cons (formK1qTerm value) .nil)
    | scope, .identityElim motive reflexiveCase left right proof =>
        objectForm (.syntax scope .termIdentityElim ())
          (.cons (formK1qType motive)
            (.cons (formK1qTerm reflexiveCase)
              (.cons (formK1qTerm left)
                (.cons (formK1qTerm right)
                  (.cons (formK1qTerm proof) .nil)))))
    | scope, .wSup code layer =>
        objectForm (.syntax scope .termWSup ())
          (.cons (formK1qPolynomial code) (.cons (formK1qTerm layer) .nil))
    | scope, .polynomialMap code source target function layer =>
        objectForm (.syntax scope .termPolynomialMap ())
          (.cons (formK1qPolynomial code)
            (.cons (formK1qType source)
              (.cons (formK1qType target)
                (.cons (formK1qTerm function)
                  (.cons (formK1qTerm layer) .nil)))))
    | scope, .wRec code result step tree =>
        objectForm (.syntax scope .termWRec ())
          (.cons (formK1qPolynomial code)
            (.cons (formK1qType result)
              (.cons (formK1qTerm step) (.cons (formK1qTerm tree) .nil))))
    | scope, .quotientClass symbol source =>
        objectForm (.syntax scope (.termQuotientClass symbol) ())
          (.cons (formK1qTerm source) .nil)
    | scope, .quotientLift symbol normal =>
        objectForm (.syntax scope (.termQuotientLift symbol) ())
          (.cons (formK1qTerm normal) .nil)
    | scope, .quotientRead symbol quotient =>
        objectForm (.syntax scope (.termQuotientRead symbol) ())
          (.cons (formK1qTerm quotient) .nil)
    | scope, .quotientElim symbol result map respects quotient =>
        objectForm (.syntax scope (.termQuotientElim symbol) ())
          (.cons (formK1qType result)
            (.cons (formK1qTerm map)
              (.cons (formK1qTerm respects)
                (.cons (formK1qTerm quotient) .nil))))
    | scope, .quotientRelated symbol left right witness =>
        objectForm (.syntax scope (.termQuotientRelated symbol) ())
          (.cons (formK1qTerm left)
            (.cons (formK1qTerm right)
              (.cons (formK1qTerm witness) .nil)))

  /-- Exact ordered premise trees of a proof-relevant relation application. -/
  def formK1qRelationArguments
      {signature : K1qObjectSignature} {scope : Nat} :
      {arity : Nat} →
        (arguments : K1qRelationArguments signature.extension scope arity) →
        K1qRelationArgumentFormation signature scope arguments
    | _, .nil => .nil
    | _, .cons domain term tail =>
        .cons (formK1qType domain) (formK1qTerm term)
          (formK1qRelationArguments tail)

  /-- Canonical formation tree of an intrinsically scoped polynomial. -/
  def formK1qPolynomial {signature : K1qObjectSignature} :
      {scope : Nat} → K1qPolynomialCode signature.extension scope →
        K1qObjectTree signature (.polynomial scope)
    | scope, .constant type =>
        objectForm (.syntax scope .polynomialConstant ())
          (.cons (formK1qType type) .nil)
    | scope, .recursive =>
        objectForm (.syntax scope .polynomialRecursive ()) .nil
    | scope, .sum left right =>
        objectForm (.syntax scope .polynomialSum ())
          (.cons (formK1qPolynomial left) (.cons (formK1qPolynomial right) .nil))
    | scope, .product domain body =>
        objectForm (.syntax scope .polynomialProduct ())
          (.cons (formK1qType domain) (.cons (formK1qPolynomial body) .nil))
end

/-- Proof-relevant recursively produced constituents of one context. -/
inductive K1qContextFormation (signature : K1qObjectSignature) :
    {scope : Nat} → K1qContext signature.extension scope → Type
  | empty : K1qContextFormation signature .empty
  | extend {scope : Nat} {initial : K1qContext signature.extension scope}
      {type : K1qRawType signature.extension scope} :
      K1qContextFormation signature initial →
      K1qObjectTree signature (.type scope) →
      K1qContextFormation signature (.extend initial type)

namespace K1qContextFormation

/-- Assemble the exact context tree from the retained constituent trees. -/
def toTree
    {signature : K1qObjectSignature} {scope : Nat}
    {context : K1qContext signature.extension scope} :
    K1qContextFormation signature context →
      K1qObjectTree signature (.context scope)
  | .empty => objectForm .contextEmpty .nil
  | .extend initial type =>
      objectForm (.contextExtend _)
        (.cons initial.toTree (.cons type .nil))

end K1qContextFormation

/-- Canonical recursively produced constituents of an intrinsically scoped
context. -/
def formK1qContextReceipt
    {signature : K1qObjectSignature} {scope : Nat} :
    (context : K1qContext signature.extension scope) →
      K1qContextFormation signature context
  | .empty => .empty
  | .extend initial type =>
      .extend (formK1qContextReceipt initial) (formK1qType type)

/-- Canonical formation tree of an intrinsically scoped context. -/
def formK1qContext
    {signature : K1qObjectSignature} {scope : Nat}
    (context : K1qContext signature.extension scope) :
    K1qObjectTree signature (.context scope) :=
  (formK1qContextReceipt context).toTree

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArgumentFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArgumentFormation.toArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1qPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qContextFormation.toTree
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1qContextReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1qContext
/- AXIOM_AUDIT_END -/
