import ConstitutiveCircularity.Theory.Reconstruction.Universe.Context
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ObjectGrammar

/-! # Canonical exact formations of canonical-universe source objects -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

private def objectForm
    {signature : K1uObjectSignature}
    (former : K1uObjectFormer signature)
    (arguments : K1uObjectArguments signature former.inputs) :
    K1uObjectTree signature former.output :=
  FormationTree.form (grammar := k1uObjectGrammar signature) former arguments

inductive K1uRelationArgumentFormation
    (signature : K1uObjectSignature) (scope : Nat) :
    {arity : Nat} → K1uRelationArguments signature.extension scope arity → Type
  | nil : K1uRelationArgumentFormation signature scope .nil
  | cons {arity : Nat}
      {domain : K1uRawType signature.extension scope}
      {term : K1uRawTerm signature.extension scope}
      {tail : K1uRelationArguments signature.extension scope arity} :
      K1uObjectTree signature (.type scope) →
      K1uObjectTree signature (.term scope) →
      K1uRelationArgumentFormation signature scope tail →
      K1uRelationArgumentFormation signature scope (.cons domain term tail)

namespace K1uRelationArgumentFormation

def toArguments
    {signature : K1uObjectSignature} {scope arity : Nat}
    {arguments : K1uRelationArguments signature.extension scope arity} :
    K1uRelationArgumentFormation signature scope arguments →
      K1uObjectArguments signature
        ((K1uFormerCode.relationInputs arity).map
          (K1uObjectFormer.boundSort scope))
  | .nil => .nil
  | .cons domain term tail => .cons domain (.cons term tail.toArguments)

end K1uRelationArgumentFormation

mutual
  def formK1uType {signature : K1uObjectSignature} :
      {scope : Nat} → K1uRawType signature.extension scope →
        K1uObjectTree signature (.type scope)
    | scope, .empty => objectForm (.syntax scope .typeEmpty ()) .nil
    | scope, .unit => objectForm (.syntax scope .typeUnit ()) .nil
    | scope, .pi domain codomain =>
        objectForm (.syntax scope .typePi ())
          (.cons (formK1uType domain) (.cons (formK1uType codomain) .nil))
    | scope, .sigma domain codomain =>
        objectForm (.syntax scope .typeSigma ())
          (.cons (formK1uType domain) (.cons (formK1uType codomain) .nil))
    | scope, .sum left right =>
        objectForm (.syntax scope .typeSum ())
          (.cons (formK1uType left) (.cons (formK1uType right) .nil))
    | scope, .identity type left right =>
        objectForm (.syntax scope .typeIdentity ())
          (.cons (formK1uType type)
            (.cons (formK1uTerm left) (.cons (formK1uTerm right) .nil)))
    | scope, .relation symbol arguments =>
        objectForm (.syntax scope (.typeRelation symbol) ())
          ((formK1uRelationArguments arguments).toArguments)
    | scope, .w code =>
        objectForm (.syntax scope .typeW ())
          (.cons (formK1uPolynomial code) .nil)
    | scope, .universe level =>
        objectForm (.syntax scope (.typeUniverse level) ()) .nil
    | scope, .el code =>
        objectForm (.syntax scope (.typeEl _) ())
          (.cons (formK1uCanonicalCode code) .nil)

  def formK1uTerm {signature : K1uObjectSignature} :
      {scope : Nat} → K1uRawTerm signature.extension scope →
        K1uObjectTree signature (.term scope)
    | scope, .variable index =>
        objectForm (.syntax scope .termVariable index) .nil
    | scope, .emptyElim result absurd =>
        objectForm (.syntax scope .termEmptyElim ())
          (.cons (formK1uType result) (.cons (formK1uTerm absurd) .nil))
    | scope, .unitIntro => objectForm (.syntax scope .termUnit ()) .nil
    | scope, .unitElim result case scrutinee =>
        objectForm (.syntax scope .termUnitElim ())
          (.cons (formK1uType result)
            (.cons (formK1uTerm case) (.cons (formK1uTerm scrutinee) .nil)))
    | scope, .abstraction domain body =>
        objectForm (.syntax scope .termAbstraction ())
          (.cons (formK1uType domain) (.cons (formK1uTerm body) .nil))
    | scope, .application function argument =>
        objectForm (.syntax scope .termApplication ())
          (.cons (formK1uTerm function) (.cons (formK1uTerm argument) .nil))
    | scope, .pair first second =>
        objectForm (.syntax scope .termPair ())
          (.cons (formK1uTerm first) (.cons (formK1uTerm second) .nil))
    | scope, .first pair =>
        objectForm (.syntax scope .termFirst ()) (.cons (formK1uTerm pair) .nil)
    | scope, .second pair =>
        objectForm (.syntax scope .termSecond ()) (.cons (formK1uTerm pair) .nil)
    | scope, .left right value =>
        objectForm (.syntax scope .termLeft ())
          (.cons (formK1uType right) (.cons (formK1uTerm value) .nil))
    | scope, .right left value =>
        objectForm (.syntax scope .termRight ())
          (.cons (formK1uType left) (.cons (formK1uTerm value) .nil))
    | scope, .sumElim result scrutinee leftCase rightCase =>
        objectForm (.syntax scope .termSumElim ())
          (.cons (formK1uType result)
            (.cons (formK1uTerm scrutinee)
              (.cons (formK1uTerm leftCase)
                (.cons (formK1uTerm rightCase) .nil))))
    | scope, .refl value =>
        objectForm (.syntax scope .termRefl ()) (.cons (formK1uTerm value) .nil)
    | scope, .identityElim motive reflexiveCase left right proof =>
        objectForm (.syntax scope .termIdentityElim ())
          (.cons (formK1uType motive)
            (.cons (formK1uTerm reflexiveCase)
              (.cons (formK1uTerm left)
                (.cons (formK1uTerm right)
                  (.cons (formK1uTerm proof) .nil)))))
    | scope, .wSup code layer =>
        objectForm (.syntax scope .termWSup ())
          (.cons (formK1uPolynomial code) (.cons (formK1uTerm layer) .nil))
    | scope, .polynomialMap code source target function layer =>
        objectForm (.syntax scope .termPolynomialMap ())
          (.cons (formK1uPolynomial code)
            (.cons (formK1uType source)
              (.cons (formK1uType target)
                (.cons (formK1uTerm function)
                  (.cons (formK1uTerm layer) .nil)))))
    | scope, .wRec code result step tree =>
        objectForm (.syntax scope .termWRec ())
          (.cons (formK1uPolynomial code)
            (.cons (formK1uType result)
              (.cons (formK1uTerm step) (.cons (formK1uTerm tree) .nil))))
    | scope, .quote code =>
        objectForm (.syntax scope (.termQuote _) ())
          (.cons (formK1uCanonicalCode code) .nil)

  def formK1uRelationArguments
      {signature : K1uObjectSignature} {scope : Nat} :
      {arity : Nat} →
        (arguments : K1uRelationArguments signature.extension scope arity) →
        K1uRelationArgumentFormation signature scope arguments
    | _, .nil => .nil
    | _, .cons domain term tail =>
        .cons (formK1uType domain) (formK1uTerm term)
          (formK1uRelationArguments tail)

  def formK1uPolynomial {signature : K1uObjectSignature} :
      {scope : Nat} → K1uPolynomialCode signature.extension scope →
        K1uObjectTree signature (.polynomial scope)
    | scope, .constant type =>
        objectForm (.syntax scope .polynomialConstant ())
          (.cons (formK1uType type) .nil)
    | scope, .recursive =>
        objectForm (.syntax scope .polynomialRecursive ()) .nil
    | scope, .sum left right =>
        objectForm (.syntax scope .polynomialSum ())
          (.cons (formK1uPolynomial left) (.cons (formK1uPolynomial right) .nil))
    | scope, .product domain body =>
        objectForm (.syntax scope .polynomialProduct ())
          (.cons (formK1uType domain) (.cons (formK1uPolynomial body) .nil))

  def formK1uCanonicalCode {signature : K1uObjectSignature} :
      {scope : Nat} → {level : TowerLevel} →
        K1uCanonicalCode signature.extension scope level →
          K1uObjectTree signature (.code scope level)
    | scope, level, .empty =>
        objectForm (.syntax scope (.codeEmpty level) ()) .nil
    | scope, level, .unit =>
        objectForm (.syntax scope (.codeUnit level) ()) .nil
    | scope, level, .sum left right =>
        objectForm (.syntax scope (.codeSum level) ())
          (.cons (formK1uCanonicalCode left)
            (.cons (formK1uCanonicalCode right) .nil))
    | scope, level, .pi domain codomain =>
        objectForm (.syntax scope (.codePi level) ())
          (.cons (formK1uCanonicalCode domain)
            (.cons (formK1uCanonicalCode codomain) .nil))
    | scope, level, .sigma domain codomain =>
        objectForm (.syntax scope (.codeSigma level) ())
          (.cons (formK1uCanonicalCode domain)
            (.cons (formK1uCanonicalCode codomain) .nil))
    | scope, level, .identity domain left right =>
        objectForm (.syntax scope (.codeIdentity level) ())
          (.cons (formK1uCanonicalCode domain)
            (.cons (formK1uTerm left) (.cons (formK1uTerm right) .nil)))
    | scope, _, .lift lower code =>
        objectForm (.syntax scope (.codeLift lower) ())
          (.cons (formK1uCanonicalCode code) .nil)
    | scope, _, .lowerUniverse lower =>
        objectForm (.syntax scope (.codeLowerUniverse lower) ()) .nil
end

inductive K1uContextFormation (signature : K1uObjectSignature) :
    {scope : Nat} → K1uContext signature.extension scope → Type
  | empty : K1uContextFormation signature .empty
  | extend {scope : Nat} {initial : K1uContext signature.extension scope}
      {type : K1uRawType signature.extension scope} :
      K1uContextFormation signature initial →
      K1uObjectTree signature (.type scope) →
      K1uContextFormation signature (.extend initial type)

namespace K1uContextFormation

def toTree
    {signature : K1uObjectSignature} {scope : Nat}
    {context : K1uContext signature.extension scope} :
    K1uContextFormation signature context →
      K1uObjectTree signature (.context scope)
  | .empty => objectForm .contextEmpty .nil
  | .extend initial type =>
      objectForm (.contextExtend _) (.cons initial.toTree (.cons type .nil))

end K1uContextFormation

def formK1uContextReceipt
    {signature : K1uObjectSignature} {scope : Nat} :
    (context : K1uContext signature.extension scope) →
      K1uContextFormation signature context
  | .empty => .empty
  | .extend initial type =>
      .extend (formK1uContextReceipt initial) (formK1uType type)

def formK1uContext
    {signature : K1uObjectSignature} {scope : Nat}
    (context : K1uContext signature.extension scope) :
    K1uObjectTree signature (.context scope) :=
  (formK1uContextReceipt context).toTree

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRelationArgumentFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1uContext
/- AXIOM_AUDIT_END -/
