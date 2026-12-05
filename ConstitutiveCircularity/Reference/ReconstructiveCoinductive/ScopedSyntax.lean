import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.FormerRegime

/-!
# Independent intrinsically scoped formations of `K₁∞`

The four mutually generated `K₁ᵖ` families are reproduced structurally so
that inherited constructors may contain the new coinductive type.  Exactly
three constructors are added: `ν`, its destructor, and canonical coiteration.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

mutual
  inductive ReferenceCoinductiveType
            (signature : ReferenceCoinductiveSignature) : Nat → Type
    | empty {scope} : ReferenceCoinductiveType signature scope
    | unit {scope} : ReferenceCoinductiveType signature scope
    | pi {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveType signature (scope + 1) →
        ReferenceCoinductiveType signature scope
    | sigma {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveType signature (scope + 1) →
        ReferenceCoinductiveType signature scope
    | sum {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveType signature scope
    | identity {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveType signature scope
    | relation {scope}
        (symbol : Fin signature.base.relationCount) :
        ReferenceCoinductiveRelationArguments signature scope
          (signature.base.relationArity symbol) →
        ReferenceCoinductiveType signature scope
    | w {scope} :
        ReferenceCoinductivePolynomial signature scope →
        ReferenceCoinductiveType signature scope
    | nu {scope} :
        Fin signature.coalgebraCount →
        ReferenceCoinductiveType signature scope

  inductive ReferenceCoinductiveTerm
            (signature : ReferenceCoinductiveSignature) : Nat → Type
    | variable {scope} : Fin scope → ReferenceCoinductiveTerm signature scope
    | emptyElim {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | unitIntro {scope} : ReferenceCoinductiveTerm signature scope
    | unitElim {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | abstraction {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature (scope + 1) →
        ReferenceCoinductiveTerm signature scope
    | application {scope} :
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | pair {scope} :
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | first {scope} :
        ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope
    | second {scope} :
        ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope
    | left {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | right {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | sumElim {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature (scope + 1) →
        ReferenceCoinductiveTerm signature (scope + 1) →
        ReferenceCoinductiveTerm signature scope
    | refl {scope} :
        ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope
    | identityElim {scope} :
        ReferenceCoinductiveType signature (scope + 2) →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | wSup {scope} :
        ReferenceCoinductivePolynomial signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | polynomialMap {scope} :
        ReferenceCoinductivePolynomial signature scope →
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | wRec {scope} :
        ReferenceCoinductivePolynomial signature scope →
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | out {scope} :
        Fin signature.coalgebraCount →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope
    | coiter {scope} :
        Fin signature.coalgebraCount →
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveTerm signature scope

  inductive ReferenceCoinductiveRelationArguments
            (signature : ReferenceCoinductiveSignature) : Nat → Nat → Type
    | nil {scope} : ReferenceCoinductiveRelationArguments signature scope 0
    | cons {scope arity} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductiveTerm signature scope →
        ReferenceCoinductiveRelationArguments signature scope arity →
        ReferenceCoinductiveRelationArguments signature scope (arity + 1)

  inductive ReferenceCoinductivePolynomial
            (signature : ReferenceCoinductiveSignature) : Nat → Type
    | constant {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductivePolynomial signature scope
    | recursive {scope} : ReferenceCoinductivePolynomial signature scope
    | sum {scope} :
        ReferenceCoinductivePolynomial signature scope →
        ReferenceCoinductivePolynomial signature scope →
        ReferenceCoinductivePolynomial signature scope
    | product {scope} :
        ReferenceCoinductiveType signature scope →
        ReferenceCoinductivePolynomial signature (scope + 1) →
        ReferenceCoinductivePolynomial signature scope
end

namespace ReferenceCoinductiveType

def former
        {signature : ReferenceCoinductiveSignature} {scope : Nat} :
    ReferenceCoinductiveType signature scope → ReferenceCoinductiveFormerCode signature
  | .empty => .typeEmpty
  | .unit => .typeUnit
  | .pi _ _ => .typePi
  | .sigma _ _ => .typeSigma
  | .sum _ _ => .typeSum
  | .identity _ _ _ => .typeIdentity
  | .relation symbol _ => .typeRelation symbol
  | .w _ => .typeW
  | .nu symbol => .typeNu symbol

end ReferenceCoinductiveType

namespace ReferenceCoinductiveTerm

def former
        {signature : ReferenceCoinductiveSignature} {scope : Nat} :
    ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveFormerCode signature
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
  | .out symbol _ => .termOut symbol
  | .coiter symbol _ _ _ => .termCoiter symbol

end ReferenceCoinductiveTerm

namespace ReferenceCoinductivePolynomial

def former
        {signature : ReferenceCoinductiveSignature} {scope : Nat} :
    ReferenceCoinductivePolynomial signature scope → ReferenceCoinductiveFormerCode signature
  | .constant _ => .polynomialConstant
  | .recursive => .polynomialRecursive
  | .sum _ _ => .polynomialSum
  | .product _ _ => .polynomialProduct

end ReferenceCoinductivePolynomial

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductivePolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveType.former
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveTerm.former
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductivePolynomial.former
/- AXIOM_AUDIT_END -/
