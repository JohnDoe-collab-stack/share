import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.Adapter

/-! # Total rule-code adapter and readback -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

def adaptRuleCode {signature : ReferenceCoinductiveSignature} :
    ReferenceCoinductiveRuleCode signature → K1InfinityRuleCode (adaptSignature signature)
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (adaptContext c) (adaptType a)
  | .typeEmpty c => .typeEmpty (adaptContext c)
  | .typeUnit c => .typeUnit (adaptContext c)
  | .typePi c a b => .typePi (adaptContext c) (adaptType a) (adaptType b)
  | .typeSigma c a b => .typeSigma (adaptContext c) (adaptType a) (adaptType b)
  | .typeSum c a b => .typeSum (adaptContext c) (adaptType a) (adaptType b)
  | .typeIdentity c a x y => .typeIdentity (adaptContext c) (adaptType a) (adaptTerm x) (adaptTerm y)
  | .typeRelation c symbol arguments => .typeRelation (adaptContext c) symbol (adaptRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (adaptContext c) (adaptType a)
  | .polynomialRecursive c => .polynomialRecursive (adaptContext c)
  | .polynomialSum c p q => .polynomialSum (adaptContext c) (adaptPolynomial p) (adaptPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (adaptContext c) (adaptType a) (adaptPolynomial p)
  | .typeW c p => .typeW (adaptContext c) (adaptPolynomial p)
  | .variable c index => .variable (adaptContext c) index
  | .emptyElim c a x => .emptyElim (adaptContext c) (adaptType a) (adaptTerm x)
  | .unitIntro c => .unitIntro (adaptContext c)
  | .unitElim c a x y =>
      .unitElim (adaptContext c) (adaptType a) (adaptTerm x) (adaptTerm y)
  | .abstraction c a b x => .abstraction (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x)
  | .application c a b f x => .application (adaptContext c) (adaptType a) (adaptType b) (adaptTerm f) (adaptTerm x)
  | .sigmaPair c a b x y => .sigmaPair (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x) (adaptTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x)
  | .sumLeft c a b x => .sumLeft (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x)
  | .sumRight c a b x => .sumRight (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x)
  | .sumElim c a b r x l h => .sumElim (adaptContext c) (adaptType a) (adaptType b) (adaptType r) (adaptTerm x) (adaptTerm l) (adaptTerm h)
  | .refl c a x => .refl (adaptContext c) (adaptType a) (adaptTerm x)
  | .identityElim c a x y p m r => .identityElim (adaptContext c) (adaptType a) (adaptTerm x) (adaptTerm y) (adaptTerm p) (adaptType m) (adaptTerm r)
  | .wSup c p x => .wSup (adaptContext c) (adaptPolynomial p) (adaptTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (adaptContext c) (adaptPolynomial p) (adaptType a) (adaptType b) (adaptTerm f) (adaptTerm x)
  | .wRec c p a f x => .wRec (adaptContext c) (adaptPolynomial p) (adaptType a) (adaptTerm f) (adaptTerm x)
  | .typeReflexivity c a => .typeReflexivity (adaptContext c) (adaptType a)
  | .typeSymmetry c a b => .typeSymmetry (adaptContext c) (adaptType a) (adaptType b)
  | .typeTransitivity c a b d => .typeTransitivity (adaptContext c) (adaptType a) (adaptType b) (adaptType d)
  | .termReflexivity c x a => .termReflexivity (adaptContext c) (adaptTerm x) (adaptType a)
  | .termSymmetry c x y a => .termSymmetry (adaptContext c) (adaptTerm x) (adaptTerm y) (adaptType a)
  | .termTransitivity c x y z a => .termTransitivity (adaptContext c) (adaptTerm x) (adaptTerm y) (adaptTerm z) (adaptType a)
  | .conversion c x a b => .conversion (adaptContext c) (adaptTerm x) (adaptType a) (adaptType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (adaptContext c) (adaptType a) (adaptType b) (adaptType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x) (adaptTerm y) (adaptTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (adaptContext c) (adaptType a) (adaptType b) (adaptType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (adaptContext c) (adaptType a) (adaptTerm x) (adaptTerm y) (adaptType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (adaptContext c) (adaptTerm f) (adaptTerm g) (adaptTerm x) (adaptType a) (adaptType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x) (adaptTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x) (adaptTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (adaptContext c) (adaptType a) (adaptType b) (adaptTerm f) (adaptTerm x) (adaptTerm y)
  | .betaUnit c a x => .betaUnit (adaptContext c) (adaptType a) (adaptTerm x)
  | .betaPi c a b x y => .betaPi (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x) (adaptTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x) (adaptTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x) (adaptTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (adaptContext c) (adaptType a) (adaptType b) (adaptTerm x) (adaptTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (adaptContext c) (adaptType a) (adaptType b) (adaptType r) (adaptTerm l) (adaptTerm h) (adaptTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (adaptContext c) (adaptType a) (adaptType b) (adaptType r) (adaptTerm l) (adaptTerm h) (adaptTerm x)
  | .betaIdentity c a x m r => .betaIdentity (adaptContext c) (adaptType a) (adaptTerm x) (adaptType m) (adaptTerm r)
  | .betaW c p a f x => .betaW (adaptContext c) (adaptPolynomial p) (adaptType a) (adaptTerm f) (adaptTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (adaptContext c) (adaptType a) (adaptType s) (adaptType t) (adaptTerm f) (adaptTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (adaptContext c) (adaptType s) (adaptType t) (adaptTerm f) (adaptTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (adaptContext c) (adaptPolynomial p) (adaptPolynomial q) (adaptType s) (adaptType t) (adaptTerm f) (adaptTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (adaptContext c) (adaptPolynomial p) (adaptPolynomial q) (adaptType s) (adaptType t) (adaptTerm f) (adaptTerm x)
  | .betaPolynomialMapProduct c a p s t f x => .betaPolynomialMapProduct (adaptContext c) (adaptType a) (adaptPolynomial p) (adaptType s) (adaptType t) (adaptTerm f) (adaptTerm x)
  | .typeNu c symbol => .typeNu (adaptContext c) symbol
  | .out c symbol value => .out (adaptContext c) symbol (adaptTerm value)
  | .coiter c symbol carrier step seed =>
      .coiter (adaptContext c) symbol (adaptType carrier)
        (adaptTerm step) (adaptTerm seed)
  | .betaOutCoiter c symbol carrier step seed =>
      .betaOutCoiter (adaptContext c) symbol (adaptType carrier)
        (adaptTerm step) (adaptTerm seed)
  | .outCongruence c symbol left right =>
      .outCongruence (adaptContext c) symbol (adaptTerm left) (adaptTerm right)
  | .coiterStepCongruence c symbol carrier left right seed =>
      .coiterStepCongruence (adaptContext c) symbol (adaptType carrier)
        (adaptTerm left) (adaptTerm right) (adaptTerm seed)
  | .coiterSeedCongruence c symbol carrier step left right =>
      .coiterSeedCongruence (adaptContext c) symbol (adaptType carrier)
        (adaptTerm step) (adaptTerm left) (adaptTerm right)


def readbackRuleCode {signature : ReferenceCoinductiveSignature} :
    K1InfinityRuleCode (adaptSignature signature) → ReferenceCoinductiveRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (readbackContext c) (readbackType a)
  | .typeEmpty c => .typeEmpty (readbackContext c)
  | .typeUnit c => .typeUnit (readbackContext c)
  | .typePi c a b => .typePi (readbackContext c) (readbackType a) (readbackType b)
  | .typeSigma c a b => .typeSigma (readbackContext c) (readbackType a) (readbackType b)
  | .typeSum c a b => .typeSum (readbackContext c) (readbackType a) (readbackType b)
  | .typeIdentity c a x y => .typeIdentity (readbackContext c) (readbackType a) (readbackTerm x) (readbackTerm y)
  | .typeRelation c symbol arguments => .typeRelation (readbackContext c) symbol (readbackRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (readbackContext c) (readbackType a)
  | .polynomialRecursive c => .polynomialRecursive (readbackContext c)
  | .polynomialSum c p q => .polynomialSum (readbackContext c) (readbackPolynomial p) (readbackPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (readbackContext c) (readbackType a) (readbackPolynomial p)
  | .typeW c p => .typeW (readbackContext c) (readbackPolynomial p)
  | .variable c index => .variable (readbackContext c) index
  | .emptyElim c a x => .emptyElim (readbackContext c) (readbackType a) (readbackTerm x)
  | .unitIntro c => .unitIntro (readbackContext c)
  | .unitElim c a x y =>
      .unitElim (readbackContext c) (readbackType a) (readbackTerm x) (readbackTerm y)
  | .abstraction c a b x => .abstraction (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x)
  | .application c a b f x => .application (readbackContext c) (readbackType a) (readbackType b) (readbackTerm f) (readbackTerm x)
  | .sigmaPair c a b x y => .sigmaPair (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x) (readbackTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x)
  | .sumLeft c a b x => .sumLeft (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x)
  | .sumRight c a b x => .sumRight (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x)
  | .sumElim c a b r x l h => .sumElim (readbackContext c) (readbackType a) (readbackType b) (readbackType r) (readbackTerm x) (readbackTerm l) (readbackTerm h)
  | .refl c a x => .refl (readbackContext c) (readbackType a) (readbackTerm x)
  | .identityElim c a x y p m r => .identityElim (readbackContext c) (readbackType a) (readbackTerm x) (readbackTerm y) (readbackTerm p) (readbackType m) (readbackTerm r)
  | .wSup c p x => .wSup (readbackContext c) (readbackPolynomial p) (readbackTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (readbackContext c) (readbackPolynomial p) (readbackType a) (readbackType b) (readbackTerm f) (readbackTerm x)
  | .wRec c p a f x => .wRec (readbackContext c) (readbackPolynomial p) (readbackType a) (readbackTerm f) (readbackTerm x)
  | .typeReflexivity c a => .typeReflexivity (readbackContext c) (readbackType a)
  | .typeSymmetry c a b => .typeSymmetry (readbackContext c) (readbackType a) (readbackType b)
  | .typeTransitivity c a b d => .typeTransitivity (readbackContext c) (readbackType a) (readbackType b) (readbackType d)
  | .termReflexivity c x a => .termReflexivity (readbackContext c) (readbackTerm x) (readbackType a)
  | .termSymmetry c x y a => .termSymmetry (readbackContext c) (readbackTerm x) (readbackTerm y) (readbackType a)
  | .termTransitivity c x y z a => .termTransitivity (readbackContext c) (readbackTerm x) (readbackTerm y) (readbackTerm z) (readbackType a)
  | .conversion c x a b => .conversion (readbackContext c) (readbackTerm x) (readbackType a) (readbackType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (readbackContext c) (readbackType a) (readbackType b) (readbackType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x) (readbackTerm y) (readbackTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (readbackContext c) (readbackType a) (readbackType b) (readbackType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (readbackContext c) (readbackType a) (readbackTerm x) (readbackTerm y) (readbackType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (readbackContext c) (readbackTerm f) (readbackTerm g) (readbackTerm x) (readbackType a) (readbackType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x) (readbackTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x) (readbackTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (readbackContext c) (readbackType a) (readbackType b) (readbackTerm f) (readbackTerm x) (readbackTerm y)
  | .betaUnit c a x => .betaUnit (readbackContext c) (readbackType a) (readbackTerm x)
  | .betaPi c a b x y => .betaPi (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x) (readbackTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x) (readbackTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x) (readbackTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (readbackContext c) (readbackType a) (readbackType b) (readbackTerm x) (readbackTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (readbackContext c) (readbackType a) (readbackType b) (readbackType r) (readbackTerm l) (readbackTerm h) (readbackTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (readbackContext c) (readbackType a) (readbackType b) (readbackType r) (readbackTerm l) (readbackTerm h) (readbackTerm x)
  | .betaIdentity c a x m r => .betaIdentity (readbackContext c) (readbackType a) (readbackTerm x) (readbackType m) (readbackTerm r)
  | .betaW c p a f x => .betaW (readbackContext c) (readbackPolynomial p) (readbackType a) (readbackTerm f) (readbackTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (readbackContext c) (readbackType a) (readbackType s) (readbackType t) (readbackTerm f) (readbackTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (readbackContext c) (readbackType s) (readbackType t) (readbackTerm f) (readbackTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (readbackContext c) (readbackPolynomial p) (readbackPolynomial q) (readbackType s) (readbackType t) (readbackTerm f) (readbackTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (readbackContext c) (readbackPolynomial p) (readbackPolynomial q) (readbackType s) (readbackType t) (readbackTerm f) (readbackTerm x)
  | .betaPolynomialMapProduct c a p s t f x => .betaPolynomialMapProduct (readbackContext c) (readbackType a) (readbackPolynomial p) (readbackType s) (readbackType t) (readbackTerm f) (readbackTerm x)
  | .typeNu c symbol => .typeNu (readbackContext c) symbol
  | .out c symbol value => .out (readbackContext c) symbol (readbackTerm value)
  | .coiter c symbol carrier step seed =>
      .coiter (readbackContext c) symbol (readbackType carrier)
        (readbackTerm step) (readbackTerm seed)
  | .betaOutCoiter c symbol carrier step seed =>
      .betaOutCoiter (readbackContext c) symbol (readbackType carrier)
        (readbackTerm step) (readbackTerm seed)
  | .outCongruence c symbol left right =>
      .outCongruence (readbackContext c) symbol (readbackTerm left)
        (readbackTerm right)
  | .coiterStepCongruence c symbol carrier left right seed =>
      .coiterStepCongruence (readbackContext c) symbol (readbackType carrier)
        (readbackTerm left) (readbackTerm right) (readbackTerm seed)
  | .coiterSeedCongruence c symbol carrier step left right =>
      .coiterSeedCongruence (readbackContext c) symbol (readbackType carrier)
        (readbackTerm step) (readbackTerm left) (readbackTerm right)


end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptRuleCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackRuleCode
/- AXIOM_AUDIT_END -/
