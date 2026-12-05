import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.BaseRuleEmbedding

/-!
# Total classification of the P12 rule image

Every base-shaped `K₁∞` rule is traversed structurally.  Projection succeeds
exactly when all of its context, type, term, relation-argument and polynomial
arguments belong to the recursive P12 syntax image.  The seven coinductive
rule families return `none` directly.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Project a `K₁∞` judgment when all of its syntax is inherited. -/
def projectK1InfinityJudgmentToK1p
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    K1InfinityJudgment signature → Option (K1pJudgment base.signature)
  | .wellFormedContext context => do
      let context' ← projectK1InfinityContextToK1p signature context
      pure (.wellFormedContext context')
  | .wellFormedType context type => do
      let context' ← projectK1InfinityContextToK1p signature context
      let type' ← projectK1InfinityTypeToK1p signature type
      pure (.wellFormedType context' type')
  | .wellFormedPolynomial context code => do
      let context' ← projectK1InfinityContextToK1p signature context
      let code' ← projectK1InfinityPolynomialToK1p signature code
      pure (.wellFormedPolynomial context' code')
  | .hasType context term type => do
      let context' ← projectK1InfinityContextToK1p signature context
      let term' ← projectK1InfinityTermToK1p signature term
      let type' ← projectK1InfinityTypeToK1p signature type
      pure (.hasType context' term' type')
  | .equalType context left right => do
      let context' ← projectK1InfinityContextToK1p signature context
      let left' ← projectK1InfinityTypeToK1p signature left
      let right' ← projectK1InfinityTypeToK1p signature right
      pure (.equalType context' left' right')
  | .equalTerm context left right type => do
      let context' ← projectK1InfinityContextToK1p signature context
      let left' ← projectK1InfinityTermToK1p signature left
      let right' ← projectK1InfinityTermToK1p signature right
      let type' ← projectK1InfinityTypeToK1p signature type
      pure (.equalTerm context' left' right' type')

/-- Project every judgment of a calculated premise list, in order. -/
def projectK1InfinityJudgmentListToK1p
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    List (K1InfinityJudgment signature) →
      Option (List (K1pJudgment base.signature))
  | [] => some []
  | head :: tail => do
      let head' ← projectK1InfinityJudgmentToK1p signature head
      let tail' ← projectK1InfinityJudgmentListToK1p signature tail
      pure (head' :: tail')

/-- Total classifier for the exact image of the 60 P12 rule families. -/
def projectK1InfinityRuleCodeToK1p
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    K1InfinityRuleCode signature → Option (K1pRuleCode base.signature)
  | .contextEmpty => some .contextEmpty
  | .contextExtend c a => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      pure (.contextExtend c' a')
  | .typeEmpty c => do
      let c' ← projectK1InfinityContextToK1p signature c
      pure (.typeEmpty c')
  | .typeUnit c => do
      let c' ← projectK1InfinityContextToK1p signature c
      pure (.typeUnit c')
  | .typePi c a b => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      pure (.typePi c' a' b')
  | .typeSigma c a b => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      pure (.typeSigma c' a' b')
  | .typeSum c a b => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      pure (.typeSum c' a' b')
  | .typeIdentity c a x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.typeIdentity c' a' x' y')
  | .typeRelation c symbol arguments => do
      let c' ← projectK1InfinityContextToK1p signature c
      let arguments' ←
        projectK1InfinityRelationArgumentsToK1p signature arguments
      pure (.typeRelation c' symbol arguments')
  | .polynomialConstant c a => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      pure (.polynomialConstant c' a')
  | .polynomialRecursive c => do
      let c' ← projectK1InfinityContextToK1p signature c
      pure (.polynomialRecursive c')
  | .polynomialSum c p q => do
      let c' ← projectK1InfinityContextToK1p signature c
      let p' ← projectK1InfinityPolynomialToK1p signature p
      let q' ← projectK1InfinityPolynomialToK1p signature q
      pure (.polynomialSum c' p' q')
  | .polynomialProduct c a p => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let p' ← projectK1InfinityPolynomialToK1p signature p
      pure (.polynomialProduct c' a' p')
  | .typeW c p => do
      let c' ← projectK1InfinityContextToK1p signature c
      let p' ← projectK1InfinityPolynomialToK1p signature p
      pure (.typeW c' p')
  | .variable c index => do
      let c' ← projectK1InfinityContextToK1p signature c
      pure (.variable c' index)
  | .emptyElim c a x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.emptyElim c' a' x')
  | .unitIntro c => do
      let c' ← projectK1InfinityContextToK1p signature c
      pure (.unitIntro c')
  | .unitElim c r u x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let r' ← projectK1InfinityTypeToK1p signature r
      let u' ← projectK1InfinityTermToK1p signature u
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.unitElim c' r' u' x')
  | .abstraction c a b x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.abstraction c' a' b' x')
  | .application c a b f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.application c' a' b' f' x')
  | .sigmaPair c a b x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.sigmaPair c' a' b' x' y')
  | .sigmaFirst c a b x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.sigmaFirst c' a' b' x')
  | .sigmaSecond c a b x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.sigmaSecond c' a' b' x')
  | .sumLeft c a b x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.sumLeft c' a' b' x')
  | .sumRight c a b x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.sumRight c' a' b' x')
  | .sumElim c a b r x l h => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let r' ← projectK1InfinityTypeToK1p signature r
      let x' ← projectK1InfinityTermToK1p signature x
      let l' ← projectK1InfinityTermToK1p signature l
      let h' ← projectK1InfinityTermToK1p signature h
      pure (.sumElim c' a' b' r' x' l' h')
  | .refl c a x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.refl c' a' x')
  | .identityElim c a x y p m r => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      let p' ← projectK1InfinityTermToK1p signature p
      let m' ← projectK1InfinityTypeToK1p signature m
      let r' ← projectK1InfinityTermToK1p signature r
      pure (.identityElim c' a' x' y' p' m' r')
  | .wSup c p x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let p' ← projectK1InfinityPolynomialToK1p signature p
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.wSup c' p' x')
  | .polynomialMap c p a b f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let p' ← projectK1InfinityPolynomialToK1p signature p
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.polynomialMap c' p' a' b' f' x')
  | .wRec c p a f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let p' ← projectK1InfinityPolynomialToK1p signature p
      let a' ← projectK1InfinityTypeToK1p signature a
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.wRec c' p' a' f' x')
  | .typeReflexivity c a => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      pure (.typeReflexivity c' a')
  | .typeSymmetry c a b => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      pure (.typeSymmetry c' a' b')
  | .typeTransitivity c a b d => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let d' ← projectK1InfinityTypeToK1p signature d
      pure (.typeTransitivity c' a' b' d')
  | .termReflexivity c x a => do
      let c' ← projectK1InfinityContextToK1p signature c
      let x' ← projectK1InfinityTermToK1p signature x
      let a' ← projectK1InfinityTypeToK1p signature a
      pure (.termReflexivity c' x' a')
  | .termSymmetry c x y a => do
      let c' ← projectK1InfinityContextToK1p signature c
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      let a' ← projectK1InfinityTypeToK1p signature a
      pure (.termSymmetry c' x' y' a')
  | .termTransitivity c x y z a => do
      let c' ← projectK1InfinityContextToK1p signature c
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      let z' ← projectK1InfinityTermToK1p signature z
      let a' ← projectK1InfinityTypeToK1p signature a
      pure (.termTransitivity c' x' y' z' a')
  | .conversion c x a b => do
      let c' ← projectK1InfinityContextToK1p signature c
      let x' ← projectK1InfinityTermToK1p signature x
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      pure (.conversion c' x' a' b')
  | .typeSigmaCongruence c a b d => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let d' ← projectK1InfinityTypeToK1p signature d
      pure (.typeSigmaCongruence c' a' b' d')
  | .sigmaPairCongruence c a b x y z => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      let z' ← projectK1InfinityTermToK1p signature z
      pure (.sigmaPairCongruence c' a' b' x' y' z')
  | .typePiCongruence c a b d => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let d' ← projectK1InfinityTypeToK1p signature d
      pure (.typePiCongruence c' a' b' d')
  | .piAbstractionCongruence c a x y b => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      let b' ← projectK1InfinityTypeToK1p signature b
      pure (.piAbstractionCongruence c' a' x' y' b')
  | .piApplicationCongruence c f g x a b => do
      let c' ← projectK1InfinityContextToK1p signature c
      let f' ← projectK1InfinityTermToK1p signature f
      let g' ← projectK1InfinityTermToK1p signature g
      let x' ← projectK1InfinityTermToK1p signature x
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      pure (.piApplicationCongruence c' f' g' x' a' b')
  | .sumLeftCongruence c a b x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.sumLeftCongruence c' a' b' x' y')
  | .sumRightCongruence c a b x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.sumRightCongruence c' a' b' x' y')
  | .nondependentApplicationArgumentCongruence c a b f x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.nondependentApplicationArgumentCongruence c' a' b' f' x' y')
  | .betaUnit c r u => do
      let c' ← projectK1InfinityContextToK1p signature c
      let r' ← projectK1InfinityTypeToK1p signature r
      let u' ← projectK1InfinityTermToK1p signature u
      pure (.betaUnit c' r' u')
  | .betaPi c a b x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.betaPi c' a' b' x' y')
  | .betaPiTypedEndpoints c a b x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.betaPiTypedEndpoints c' a' b' x' y')
  | .betaSigmaFirst c a b x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.betaSigmaFirst c' a' b' x' y')
  | .betaSigmaSecond c a b x y => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let x' ← projectK1InfinityTermToK1p signature x
      let y' ← projectK1InfinityTermToK1p signature y
      pure (.betaSigmaSecond c' a' b' x' y')
  | .betaSumLeft c a b r l h x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let r' ← projectK1InfinityTypeToK1p signature r
      let l' ← projectK1InfinityTermToK1p signature l
      let h' ← projectK1InfinityTermToK1p signature h
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.betaSumLeft c' a' b' r' l' h' x')
  | .betaSumRight c a b r l h x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let b' ← projectK1InfinityTypeToK1p signature b
      let r' ← projectK1InfinityTypeToK1p signature r
      let l' ← projectK1InfinityTermToK1p signature l
      let h' ← projectK1InfinityTermToK1p signature h
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.betaSumRight c' a' b' r' l' h' x')
  | .betaIdentity c a x m r => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let x' ← projectK1InfinityTermToK1p signature x
      let m' ← projectK1InfinityTypeToK1p signature m
      let r' ← projectK1InfinityTermToK1p signature r
      pure (.betaIdentity c' a' x' m' r')
  | .betaW c p a f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let p' ← projectK1InfinityPolynomialToK1p signature p
      let a' ← projectK1InfinityTypeToK1p signature a
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.betaW c' p' a' f' x')
  | .betaPolynomialMapConstant c a s t f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let s' ← projectK1InfinityTypeToK1p signature s
      let t' ← projectK1InfinityTypeToK1p signature t
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.betaPolynomialMapConstant c' a' s' t' f' x')
  | .betaPolynomialMapRecursive c s t f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let s' ← projectK1InfinityTypeToK1p signature s
      let t' ← projectK1InfinityTypeToK1p signature t
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.betaPolynomialMapRecursive c' s' t' f' x')
  | .betaPolynomialMapSumLeft c p q s t f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let p' ← projectK1InfinityPolynomialToK1p signature p
      let q' ← projectK1InfinityPolynomialToK1p signature q
      let s' ← projectK1InfinityTypeToK1p signature s
      let t' ← projectK1InfinityTypeToK1p signature t
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.betaPolynomialMapSumLeft c' p' q' s' t' f' x')
  | .betaPolynomialMapSumRight c p q s t f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let p' ← projectK1InfinityPolynomialToK1p signature p
      let q' ← projectK1InfinityPolynomialToK1p signature q
      let s' ← projectK1InfinityTypeToK1p signature s
      let t' ← projectK1InfinityTypeToK1p signature t
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.betaPolynomialMapSumRight c' p' q' s' t' f' x')
  | .betaPolynomialMapProduct c a p s t f x => do
      let c' ← projectK1InfinityContextToK1p signature c
      let a' ← projectK1InfinityTypeToK1p signature a
      let p' ← projectK1InfinityPolynomialToK1p signature p
      let s' ← projectK1InfinityTypeToK1p signature s
      let t' ← projectK1InfinityTypeToK1p signature t
      let f' ← projectK1InfinityTermToK1p signature f
      let x' ← projectK1InfinityTermToK1p signature x
      pure (.betaPolynomialMapProduct c' a' p' s' t' f' x')
  | .typeNu _ _ | .out _ _ _ | .coiter _ _ _ _ _
  | .betaOutCoiter _ _ _ _ _ | .outCongruence _ _ _ _
  | .coiterStepCongruence _ _ _ _ _ _
  | .coiterSeedCongruence _ _ _ _ _ _ => none

/-- Projection of the calculated premise list of a rule. -/
def projectK1InfinityRulePremisesToK1p
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    (code : K1InfinityRuleCode signature) :
    Option (List (K1pJudgment base.signature)) :=
  projectK1InfinityJudgmentListToK1p signature code.premises

/-- Projection of the calculated conclusion of a rule. -/
def projectK1InfinityRuleConclusionToK1p
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    (code : K1InfinityRuleCode signature) :
    Option (K1pJudgment base.signature) :=
  projectK1InfinityJudgmentToK1p signature code.conclusion

theorem project_embed_k1p_judgment
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    (judgment : K1pJudgment base.signature) :
    projectK1InfinityJudgmentToK1p signature
        (embedK1pInK1InfinityJudgment signature judgment) = some judgment := by
  cases judgment <;>
    dsimp only [embedK1pInK1InfinityJudgment,
      projectK1InfinityJudgmentToK1p, Option.bind_eq_bind]
  all_goals
    repeat
      first
      | rw [project_embed_k1p_context]
      | rw [project_embed_k1p_type]
      | rw [project_embed_k1p_term]
      | rw [project_embed_k1p_polynomial]
      | rfl

theorem project_map_embed_k1p_judgments
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    (judgments : List (K1pJudgment base.signature)) :
    projectK1InfinityJudgmentListToK1p signature
        (List.map (embedK1pInK1InfinityJudgment signature) judgments) =
      some judgments := by
  induction judgments with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      dsimp only [List.map, projectK1InfinityJudgmentListToK1p,
        Option.bind_eq_bind]
      rw [project_embed_k1p_judgment, inductionHypothesis]
      rfl

theorem project_embed_k1p_ruleCode
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    (code : K1pRuleCode base.signature) :
    projectK1InfinityRuleCodeToK1p signature
        (embedK1pInK1InfinityRuleCode signature code) = some code := by
  cases code <;>
    dsimp only [embedK1pInK1InfinityRuleCode,
      projectK1InfinityRuleCodeToK1p, Option.bind_eq_bind]
  all_goals
    repeat
      first
      | rw [project_embed_k1p_context]
      | rw [project_embed_k1p_type]
      | rw [project_embed_k1p_term]
      | rw [project_embed_k1p_relation_arguments]
      | rw [project_embed_k1p_polynomial]
      | rfl

theorem project_embed_k1p_rulePremises
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    (code : K1pRuleCode base.signature) :
    projectK1InfinityRulePremisesToK1p signature
        (embedK1pInK1InfinityRuleCode signature code) = some code.premises := by
  unfold projectK1InfinityRulePremisesToK1p
  rw [← embedK1pInK1InfinityRuleCode_premises
    (signature := signature) code]
  exact project_map_embed_k1p_judgments signature code.premises

theorem project_embed_k1p_ruleConclusion
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    (code : K1pRuleCode base.signature) :
    projectK1InfinityRuleConclusionToK1p signature
        (embedK1pInK1InfinityRuleCode signature code) = some code.conclusion := by
  unfold projectK1InfinityRuleConclusionToK1p
  rw [← embedK1pInK1InfinityRuleCode_conclusion
    (signature := signature) code]
  exact project_embed_k1p_judgment signature code.conclusion

theorem project_typeNu_is_none
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount) :
    projectK1InfinityRuleCodeToK1p signature (.typeNu context symbol) = none :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityJudgmentToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityJudgmentListToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityRuleCodeToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityRulePremisesToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityRuleConclusionToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.project_map_embed_k1p_judgments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_ruleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_rulePremises
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_ruleConclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.project_typeNu_is_none
/- AXIOM_AUDIT_END -/
