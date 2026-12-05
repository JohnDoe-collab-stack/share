import ConstitutiveCircularity.Theory.Reconstruction.Universe.FormerRegime

/-! # Intrinsically scoped raw formations of the canonical Tarski fragment -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

mutual
  inductive K1uRawType
      {base : ReconstructibleTheory} (signature : K1uSignature base) : Nat → Type
    | empty {scope} : K1uRawType signature scope
    | unit {scope} : K1uRawType signature scope
    | pi {scope} : K1uRawType signature scope →
        K1uRawType signature (scope + 1) → K1uRawType signature scope
    | sigma {scope} : K1uRawType signature scope →
        K1uRawType signature (scope + 1) → K1uRawType signature scope
    | sum {scope} : K1uRawType signature scope → K1uRawType signature scope →
        K1uRawType signature scope
    | identity {scope} : K1uRawType signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature scope →
        K1uRawType signature scope
    | relation {scope} (symbol : Fin base.signature.relationCount) :
        K1uRelationArguments signature scope
          (base.signature.relationArity symbol) → K1uRawType signature scope
    | w {scope} : K1uPolynomialCode signature scope → K1uRawType signature scope
    | universe {scope} (level : TowerLevel) : K1uRawType signature scope
    | el {scope} {level : TowerLevel} :
        K1uCanonicalCode signature scope level → K1uRawType signature scope

  inductive K1uRawTerm
      {base : ReconstructibleTheory} (signature : K1uSignature base) : Nat → Type
    | variable {scope} : Fin scope → K1uRawTerm signature scope
    | emptyElim {scope} : K1uRawType signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature scope
    | unitIntro {scope} : K1uRawTerm signature scope
    | unitElim {scope} : K1uRawType signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature scope →
        K1uRawTerm signature scope
    | abstraction {scope} : K1uRawType signature scope →
        K1uRawTerm signature (scope + 1) → K1uRawTerm signature scope
    | application {scope} : K1uRawTerm signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature scope
    | pair {scope} : K1uRawTerm signature scope → K1uRawTerm signature scope →
        K1uRawTerm signature scope
    | first {scope} : K1uRawTerm signature scope → K1uRawTerm signature scope
    | second {scope} : K1uRawTerm signature scope → K1uRawTerm signature scope
    | left {scope} : K1uRawType signature scope → K1uRawTerm signature scope →
        K1uRawTerm signature scope
    | right {scope} : K1uRawType signature scope → K1uRawTerm signature scope →
        K1uRawTerm signature scope
    | sumElim {scope} : K1uRawType signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature (scope + 1) →
        K1uRawTerm signature (scope + 1) → K1uRawTerm signature scope
    | refl {scope} : K1uRawTerm signature scope → K1uRawTerm signature scope
    | identityElim {scope} : K1uRawType signature (scope + 2) →
        K1uRawTerm signature scope → K1uRawTerm signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature scope →
        K1uRawTerm signature scope
    | wSup {scope} : K1uPolynomialCode signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature scope
    | polynomialMap {scope} : K1uPolynomialCode signature scope →
        K1uRawType signature scope → K1uRawType signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature scope →
        K1uRawTerm signature scope
    | wRec {scope} : K1uPolynomialCode signature scope →
        K1uRawType signature scope → K1uRawTerm signature scope →
        K1uRawTerm signature scope → K1uRawTerm signature scope
    | quote {scope} {level : TowerLevel} :
        K1uCanonicalCode signature scope level → K1uRawTerm signature scope

  inductive K1uRelationArguments
      {base : ReconstructibleTheory} (signature : K1uSignature base) :
      Nat → Nat → Type
    | nil {scope} : K1uRelationArguments signature scope 0
    | cons {scope arity} : K1uRawType signature scope →
        K1uRawTerm signature scope →
        K1uRelationArguments signature scope arity →
        K1uRelationArguments signature scope (arity + 1)

  inductive K1uPolynomialCode
      {base : ReconstructibleTheory} (signature : K1uSignature base) : Nat → Type
    | constant {scope} : K1uRawType signature scope →
        K1uPolynomialCode signature scope
    | recursive {scope} : K1uPolynomialCode signature scope
    | sum {scope} : K1uPolynomialCode signature scope →
        K1uPolynomialCode signature scope → K1uPolynomialCode signature scope
    | product {scope} : K1uRawType signature scope →
        K1uPolynomialCode signature (scope + 1) →
        K1uPolynomialCode signature scope

  /-- Canonical codes are a separate intrinsically scoped family; no raw term
  of universe type can be eliminated as a code. -/
  inductive K1uCanonicalCode
      {base : ReconstructibleTheory} (signature : K1uSignature base) :
      Nat → TowerLevel → Type
    | empty {scope level} : K1uCanonicalCode signature scope level
    | unit {scope level} : K1uCanonicalCode signature scope level
    | sum {scope level} : K1uCanonicalCode signature scope level →
        K1uCanonicalCode signature scope level →
        K1uCanonicalCode signature scope level
    | pi {scope level} : K1uCanonicalCode signature scope level →
        K1uCanonicalCode signature (scope + 1) level →
        K1uCanonicalCode signature scope level
    | sigma {scope level} : K1uCanonicalCode signature scope level →
        K1uCanonicalCode signature (scope + 1) level →
        K1uCanonicalCode signature scope level
    | identity {scope level} : K1uCanonicalCode signature scope level →
        K1uRawTerm signature scope → K1uRawTerm signature scope →
        K1uCanonicalCode signature scope level
    | lift {scope} (lower : TowerLevel) :
        K1uCanonicalCode signature scope lower →
        K1uCanonicalCode signature scope (.next lower)
    | lowerUniverse {scope} (lower : TowerLevel) :
        K1uCanonicalCode signature scope (.next lower)
end

namespace K1uRawType

def former
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat} :
    K1uRawType signature scope → K1uFormerCode signature
  | .empty => .typeEmpty | .unit => .typeUnit | .pi _ _ => .typePi
  | .sigma _ _ => .typeSigma | .sum _ _ => .typeSum
  | .identity _ _ _ => .typeIdentity | .relation symbol _ => .typeRelation symbol
  | .w _ => .typeW | .universe level => .typeUniverse level
  | .el (level := level) _ => .typeEl level

end K1uRawType

namespace K1uRawTerm

def former
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat} :
    K1uRawTerm signature scope → K1uFormerCode signature
  | .variable _ => .termVariable | .emptyElim _ _ => .termEmptyElim
  | .unitIntro => .termUnit | .unitElim _ _ _ => .termUnitElim
  | .abstraction _ _ => .termAbstraction
  | .application _ _ => .termApplication | .pair _ _ => .termPair
  | .first _ => .termFirst | .second _ => .termSecond | .left _ _ => .termLeft
  | .right _ _ => .termRight | .sumElim _ _ _ _ => .termSumElim
  | .refl _ => .termRefl | .identityElim _ _ _ _ _ => .termIdentityElim
  | .wSup _ _ => .termWSup | .polynomialMap _ _ _ _ _ => .termPolynomialMap
  | .wRec _ _ _ _ => .termWRec
  | .quote (level := level) _ => .termQuote level

end K1uRawTerm

namespace K1uPolynomialCode

def former
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat} :
    K1uPolynomialCode signature scope → K1uFormerCode signature
  | .constant _ => .polynomialConstant | .recursive => .polynomialRecursive
  | .sum _ _ => .polynomialSum | .product _ _ => .polynomialProduct

end K1uPolynomialCode

namespace K1uCanonicalCode

def former
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {scope : Nat} {level : TowerLevel} :
    K1uCanonicalCode signature scope level → K1uFormerCode signature
  | .empty => .codeEmpty level | .unit => .codeUnit level
  | .sum _ _ => .codeSum level | .pi _ _ => .codePi level
  | .sigma _ _ => .codeSigma level | .identity _ _ _ => .codeIdentity level
  | .lift lower _ => .codeLift lower | .lowerUniverse lower => .codeLowerUniverse lower

end K1uCanonicalCode

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uPolynomialCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawType.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawTerm.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uPolynomialCode.former
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uCanonicalCode.former
/- AXIOM_AUDIT_END -/
