import ConstitutiveCircularity.Theory.Reconstruction.FormerRegime

/-!
# Intrinsically scoped raw formations of `K1p`

Types, terms, relation arguments and polynomial codes are generated mutually.
The scope is an index of every object.  Relation arguments are indexed by the
declared arity of their relation symbol and retain both the authorizing type
and the argument term.  The syntax therefore has no malformed binding depth
or relation arity for a later predicate to repair.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

mutual
  /-- Intrinsically scoped type formations. -/
  inductive K1pRawType
      (signature : K1pBindingSignature) : Nat → Type
    | empty {scope} : K1pRawType signature scope
    | unit {scope} : K1pRawType signature scope
    | pi {scope} :
        K1pRawType signature scope →
        K1pRawType signature (scope + 1) →
        K1pRawType signature scope
    | sigma {scope} :
        K1pRawType signature scope →
        K1pRawType signature (scope + 1) →
        K1pRawType signature scope
    | sum {scope} :
        K1pRawType signature scope →
        K1pRawType signature scope →
        K1pRawType signature scope
    | identity {scope} :
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawType signature scope
    | relation {scope}
        (symbol : Fin signature.relationCount) :
        K1pRelationArguments signature scope
          (signature.relationArity symbol) →
        K1pRawType signature scope
    | w {scope} :
        K1pPolynomialCode signature scope →
        K1pRawType signature scope

  /-- Intrinsically scoped term formations.  Typing is supplied later by
  reified rules; scope correctness is already enforced here. -/
  inductive K1pRawTerm
      (signature : K1pBindingSignature) : Nat → Type
    | variable {scope} : Fin scope → K1pRawTerm signature scope
    | emptyElim {scope} :
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | unitIntro {scope} : K1pRawTerm signature scope
    | unitElim {scope} :
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | abstraction {scope} :
        K1pRawType signature scope →
        K1pRawTerm signature (scope + 1) →
        K1pRawTerm signature scope
    | application {scope} :
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | pair {scope} :
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | first {scope} :
        K1pRawTerm signature scope → K1pRawTerm signature scope
    | second {scope} :
        K1pRawTerm signature scope → K1pRawTerm signature scope
    | left {scope} :
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | right {scope} :
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | sumElim {scope} :
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature (scope + 1) →
        K1pRawTerm signature (scope + 1) →
        K1pRawTerm signature scope
    | refl {scope} :
        K1pRawTerm signature scope → K1pRawTerm signature scope
    | identityElim {scope} :
        K1pRawType signature (scope + 2) →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | wSup {scope} :
        K1pPolynomialCode signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | polynomialMap {scope} :
        K1pPolynomialCode signature scope →
        K1pRawType signature scope →
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope
    | wRec {scope} :
        K1pPolynomialCode signature scope →
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope →
        K1pRawTerm signature scope

  /-- A relation receives exactly its declared number of arguments.  Every
  argument retains its authorizing type next to its term. -/
  inductive K1pRelationArguments
      (signature : K1pBindingSignature) : Nat → Nat → Type
    | nil {scope} : K1pRelationArguments signature scope 0
    | cons {scope arity} :
        K1pRawType signature scope →
        K1pRawTerm signature scope →
        K1pRelationArguments signature scope arity →
        K1pRelationArguments signature scope (arity + 1)

  /-- Finitary strictly-positive polynomial codes.  Recursive positions occur
  only through `recursive`; the dependent product body is formed under one
  explicitly bound variable. -/
  inductive K1pPolynomialCode
      (signature : K1pBindingSignature) : Nat → Type
    | constant {scope} :
        K1pRawType signature scope → K1pPolynomialCode signature scope
    | recursive {scope} : K1pPolynomialCode signature scope
    | sum {scope} :
        K1pPolynomialCode signature scope →
        K1pPolynomialCode signature scope →
        K1pPolynomialCode signature scope
    | product {scope} :
        K1pRawType signature scope →
        K1pPolynomialCode signature (scope + 1) →
        K1pPolynomialCode signature scope
end

namespace K1pRawType

/-- The former code read from a type formation. -/
def former {signature : K1pBindingSignature} {scope : Nat} :
    K1pRawType signature scope → K1pFormerCode signature
  | .empty => .typeEmpty
  | .unit => .typeUnit
  | .pi _ _ => .typePi
  | .sigma _ _ => .typeSigma
  | .sum _ _ => .typeSum
  | .identity _ _ _ => .typeIdentity
  | .relation symbol _ => .typeRelation symbol
  | .w _ => .typeW

end K1pRawType

namespace K1pRawTerm

/-- The former code read from a term formation. -/
def former {signature : K1pBindingSignature} {scope : Nat} :
    K1pRawTerm signature scope → K1pFormerCode signature
  | .variable _ => .termVariable
  | .emptyElim _ _ => .termEmptyElim
  | .unitIntro => .termUnit
  | .unitElim _ _ _ => .termUnitElim
  | .abstraction _ _ => .termAbstraction
  | .application _ _ => .termApplication
  | .pair _ _ => .termPair
  | .first _ => .termFirst
  | .second _ => .termSecond
  | .left _ _ => .termLeft
  | .right _ _ => .termRight
  | .sumElim _ _ _ _ => .termSumElim
  | .refl _ => .termRefl
  | .identityElim _ _ _ _ _ => .termIdentityElim
  | .wSup _ _ => .termWSup
  | .polynomialMap _ _ _ _ _ => .termPolynomialMap
  | .wRec _ _ _ _ => .termWRec

end K1pRawTerm

namespace K1pPolynomialCode

/-- The former code read from a polynomial formation. -/
def former {signature : K1pBindingSignature} {scope : Nat} :
    K1pPolynomialCode signature scope → K1pFormerCode signature
  | .constant _ => .polynomialConstant
  | .recursive => .polynomialRecursive
  | .sum _ _ => .polynomialSum
  | .product _ _ => .polynomialProduct

end K1pPolynomialCode

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pPolynomialCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawType.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawTerm.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pPolynomialCode.former
/- AXIOM_AUDIT_END -/
