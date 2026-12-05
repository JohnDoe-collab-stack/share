import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.FormerRegime

/-!
# Intrinsically scoped raw formations of `K₁∞`

The four mutually generated `K₁ᵖ` families are reproduced structurally so
that inherited constructors may contain the new coinductive type.  Exactly
three constructors are added: `ν`, its destructor, and canonical coiteration.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

mutual
  inductive K1InfinityRawType
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) : Nat → Type
    | empty {scope} : K1InfinityRawType signature scope
    | unit {scope} : K1InfinityRawType signature scope
    | pi {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawType signature (scope + 1) →
        K1InfinityRawType signature scope
    | sigma {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawType signature (scope + 1) →
        K1InfinityRawType signature scope
    | sum {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawType signature scope →
        K1InfinityRawType signature scope
    | identity {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawType signature scope
    | relation {scope}
        (symbol : Fin base.signature.relationCount) :
        K1InfinityRelationArguments signature scope
          (base.signature.relationArity symbol) →
        K1InfinityRawType signature scope
    | w {scope} :
        K1InfinityPolynomialCode signature scope →
        K1InfinityRawType signature scope
    | nu {scope} :
        Fin signature.coalgebraCount →
        K1InfinityRawType signature scope

  inductive K1InfinityRawTerm
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) : Nat → Type
    | variable {scope} : Fin scope → K1InfinityRawTerm signature scope
    | emptyElim {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | unitIntro {scope} : K1InfinityRawTerm signature scope
    | unitElim {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | abstraction {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature (scope + 1) →
        K1InfinityRawTerm signature scope
    | application {scope} :
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | pair {scope} :
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | first {scope} :
        K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope
    | second {scope} :
        K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope
    | left {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | right {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | sumElim {scope} :
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature (scope + 1) →
        K1InfinityRawTerm signature (scope + 1) →
        K1InfinityRawTerm signature scope
    | refl {scope} :
        K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope
    | identityElim {scope} :
        K1InfinityRawType signature (scope + 2) →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | wSup {scope} :
        K1InfinityPolynomialCode signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | polynomialMap {scope} :
        K1InfinityPolynomialCode signature scope →
        K1InfinityRawType signature scope →
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | wRec {scope} :
        K1InfinityPolynomialCode signature scope →
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | out {scope} :
        Fin signature.coalgebraCount →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope
    | coiter {scope} :
        Fin signature.coalgebraCount →
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRawTerm signature scope

  inductive K1InfinityRelationArguments
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) : Nat → Nat → Type
    | nil {scope} : K1InfinityRelationArguments signature scope 0
    | cons {scope arity} :
        K1InfinityRawType signature scope →
        K1InfinityRawTerm signature scope →
        K1InfinityRelationArguments signature scope arity →
        K1InfinityRelationArguments signature scope (arity + 1)

  inductive K1InfinityPolynomialCode
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) : Nat → Type
    | constant {scope} :
        K1InfinityRawType signature scope →
        K1InfinityPolynomialCode signature scope
    | recursive {scope} : K1InfinityPolynomialCode signature scope
    | sum {scope} :
        K1InfinityPolynomialCode signature scope →
        K1InfinityPolynomialCode signature scope →
        K1InfinityPolynomialCode signature scope
    | product {scope} :
        K1InfinityRawType signature scope →
        K1InfinityPolynomialCode signature (scope + 1) →
        K1InfinityPolynomialCode signature scope
end

namespace K1InfinityRawType

def former
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat} :
    K1InfinityRawType signature scope → K1InfinityFormerCode signature
  | .empty => .typeEmpty
  | .unit => .typeUnit
  | .pi _ _ => .typePi
  | .sigma _ _ => .typeSigma
  | .sum _ _ => .typeSum
  | .identity _ _ _ => .typeIdentity
  | .relation symbol _ => .typeRelation symbol
  | .w _ => .typeW
  | .nu symbol => .typeNu symbol

end K1InfinityRawType

namespace K1InfinityRawTerm

def former
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat} :
    K1InfinityRawTerm signature scope → K1InfinityFormerCode signature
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

end K1InfinityRawTerm

namespace K1InfinityPolynomialCode

def former
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat} :
    K1InfinityPolynomialCode signature scope → K1InfinityFormerCode signature
  | .constant _ => .polynomialConstant
  | .recursive => .polynomialRecursive
  | .sum _ _ => .polynomialSum
  | .product _ _ => .polynomialProduct

end K1InfinityPolynomialCode

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.former
/- AXIOM_AUDIT_END -/
