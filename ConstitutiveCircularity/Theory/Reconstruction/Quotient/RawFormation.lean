import ConstitutiveCircularity.Theory.Reconstruction.Quotient.FormerRegime

/-!
# Intrinsically scoped raw formations of `K1q`

The four mutually generated families structurally reproduce `K1p` and add
only finite quotient symbols.  No constructor stores a `K1p` syntax object or
a host-level quotient operation.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

mutual
  /-- Intrinsically scoped quotient types. -/
  inductive K1qRawType
      {base : ReconstructibleTheory}
      (signature : K1qSignature base) : Nat → Type
    | empty {scope} : K1qRawType signature scope
    | unit {scope} : K1qRawType signature scope
    | pi {scope} :
        K1qRawType signature scope →
        K1qRawType signature (scope + 1) →
        K1qRawType signature scope
    | sigma {scope} :
        K1qRawType signature scope →
        K1qRawType signature (scope + 1) →
        K1qRawType signature scope
    | sum {scope} :
        K1qRawType signature scope →
        K1qRawType signature scope →
        K1qRawType signature scope
    | identity {scope} :
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawType signature scope
    | relation {scope}
        (symbol : Fin base.signature.relationCount) :
        K1qRelationArguments signature scope
          (base.signature.relationArity symbol) →
        K1qRawType signature scope
    | w {scope} :
        K1qPolynomialCode signature scope →
        K1qRawType signature scope
    | quotient {scope}
        (symbol : Fin signature.presentationCount) :
        K1qRawType signature scope

  /-- Intrinsically scoped quotient terms. -/
  inductive K1qRawTerm
      {base : ReconstructibleTheory}
      (signature : K1qSignature base) : Nat → Type
    | variable {scope} : Fin scope → K1qRawTerm signature scope
    | emptyElim {scope} :
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | unitIntro {scope} : K1qRawTerm signature scope
    | unitElim {scope} :
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | abstraction {scope} :
        K1qRawType signature scope →
        K1qRawTerm signature (scope + 1) →
        K1qRawTerm signature scope
    | application {scope} :
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | pair {scope} :
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | first {scope} : K1qRawTerm signature scope → K1qRawTerm signature scope
    | second {scope} : K1qRawTerm signature scope → K1qRawTerm signature scope
    | left {scope} :
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | right {scope} :
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | sumElim {scope} :
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature (scope + 1) →
        K1qRawTerm signature (scope + 1) →
        K1qRawTerm signature scope
    | refl {scope} : K1qRawTerm signature scope → K1qRawTerm signature scope
    | identityElim {scope} :
        K1qRawType signature (scope + 2) →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | wSup {scope} :
        K1qPolynomialCode signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | polynomialMap {scope} :
        K1qPolynomialCode signature scope →
        K1qRawType signature scope →
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | wRec {scope} :
        K1qPolynomialCode signature scope →
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | quotientClass {scope}
        (symbol : Fin signature.presentationCount) :
        K1qRawTerm signature scope → K1qRawTerm signature scope
    | quotientLift {scope}
        (symbol : Fin signature.presentationCount) :
        K1qRawTerm signature scope → K1qRawTerm signature scope
    | quotientRead {scope}
        (symbol : Fin signature.presentationCount) :
        K1qRawTerm signature scope → K1qRawTerm signature scope
    | quotientElim {scope}
        (symbol : Fin signature.presentationCount) :
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope
    | quotientRelated {scope}
        (symbol : Fin signature.presentationCount) :
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope →
        K1qRawTerm signature scope

  /-- Relation arguments retain exact arity and type/term order. -/
  inductive K1qRelationArguments
      {base : ReconstructibleTheory}
      (signature : K1qSignature base) : Nat → Nat → Type
    | nil {scope} : K1qRelationArguments signature scope 0
    | cons {scope arity} :
        K1qRawType signature scope →
        K1qRawTerm signature scope →
        K1qRelationArguments signature scope arity →
        K1qRelationArguments signature scope (arity + 1)

  /-- Strictly positive polynomial codes over the extended type syntax. -/
  inductive K1qPolynomialCode
      {base : ReconstructibleTheory}
      (signature : K1qSignature base) : Nat → Type
    | constant {scope} :
        K1qRawType signature scope → K1qPolynomialCode signature scope
    | recursive {scope} : K1qPolynomialCode signature scope
    | sum {scope} :
        K1qPolynomialCode signature scope →
        K1qPolynomialCode signature scope →
        K1qPolynomialCode signature scope
    | product {scope} :
        K1qRawType signature scope →
        K1qPolynomialCode signature (scope + 1) →
        K1qPolynomialCode signature scope
end

namespace K1qRawType

/-- Former read from a quotient type. -/
def former
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat} :
    K1qRawType signature scope → K1qFormerCode signature
  | .empty => .typeEmpty
  | .unit => .typeUnit
  | .pi _ _ => .typePi
  | .sigma _ _ => .typeSigma
  | .sum _ _ => .typeSum
  | .identity _ _ _ => .typeIdentity
  | .relation symbol _ => .typeRelation symbol
  | .w _ => .typeW
  | .quotient symbol => .typeQuotient symbol

end K1qRawType

namespace K1qRawTerm

/-- Former read from a quotient term. -/
def former
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat} :
    K1qRawTerm signature scope → K1qFormerCode signature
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
  | .quotientClass symbol _ => .termQuotientClass symbol
  | .quotientLift symbol _ => .termQuotientLift symbol
  | .quotientRead symbol _ => .termQuotientRead symbol
  | .quotientElim symbol _ _ _ _ => .termQuotientElim symbol
  | .quotientRelated symbol _ _ _ => .termQuotientRelated symbol

end K1qRawTerm

namespace K1qPolynomialCode

/-- Former read from a quotient polynomial code. -/
def former
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat} :
    K1qPolynomialCode signature scope → K1qFormerCode signature
  | .constant _ => .polynomialConstant
  | .recursive => .polynomialRecursive
  | .sum _ _ => .polynomialSum
  | .product _ _ => .polynomialProduct

end K1qPolynomialCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.former
/- AXIOM_AUDIT_END -/
