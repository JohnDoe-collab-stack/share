import ConstitutiveCircularity.Foundation.PositiveGrammar
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Sort

/-! # Positively enumerated formers of the canonical Tarski fragment -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- All inherited formers plus the canonical Tarski formers. -/
inductive K1uFormerCode
    {base : ReconstructibleTheory}
    (signature : K1uSignature base) : Type
  | typeEmpty | typeUnit | typePi | typeSigma | typeSum | typeIdentity
  | typeRelation (symbol : Fin base.signature.relationCount)
  | typeW
  | typeUniverse (level : TowerLevel)
  | typeEl (level : TowerLevel)
  | termVariable | termEmptyElim | termUnit | termUnitElim | termAbstraction
  | termApplication | termPair | termFirst | termSecond | termLeft | termRight
  | termSumElim | termRefl | termIdentityElim | termWSup | termPolynomialMap
  | termWRec
  | termQuote (level : TowerLevel)
  | polynomialConstant | polynomialRecursive | polynomialSum | polynomialProduct
  | codeEmpty (level : TowerLevel)
  | codeUnit (level : TowerLevel)
  | codeSum (level : TowerLevel)
  | codePi (level : TowerLevel)
  | codeSigma (level : TowerLevel)
  | codeIdentity (level : TowerLevel)
  | codeLift (lower : TowerLevel)
  | codeLowerUniverse (lower : TowerLevel)
  deriving DecidableEq

namespace K1uFormerCode

private def plain (sort : K1uSort) : K1uBoundInput := ⟨sort, 0⟩
private def under (binders : Nat) (sort : K1uSort) : K1uBoundInput :=
  ⟨sort, binders⟩

def relationInputs : Nat → List K1uBoundInput
  | 0 => []
  | arity + 1 => plain .type :: plain .term :: relationInputs arity

/-- Exact ordered binding profile of every inherited and canonical former. -/
def profile
    {base : ReconstructibleTheory} {signature : K1uSignature base} :
    K1uFormerCode signature → K1uBindingProfile
  | .typeEmpty | .typeUnit => ⟨[], .type⟩
  | .typePi | .typeSigma => ⟨[plain .type, under 1 .type], .type⟩
  | .typeSum => ⟨[plain .type, plain .type], .type⟩
  | .typeIdentity => ⟨[plain .type, plain .term, plain .term], .type⟩
  | .typeRelation symbol =>
      ⟨relationInputs (base.signature.relationArity symbol), .type⟩
  | .typeW => ⟨[plain .polynomial], .type⟩
  | .typeUniverse _ => ⟨[], .type⟩
  | .typeEl level => ⟨[plain (.code level)], .type⟩
  | .termVariable | .termUnit => ⟨[], .term⟩
  | .termEmptyElim => ⟨[plain .type, plain .term], .term⟩
  | .termUnitElim =>
      ⟨[plain .type, plain .term, plain .term], .term⟩
  | .termAbstraction => ⟨[plain .type, under 1 .term], .term⟩
  | .termApplication | .termPair => ⟨[plain .term, plain .term], .term⟩
  | .termFirst | .termSecond => ⟨[plain .term], .term⟩
  | .termLeft | .termRight => ⟨[plain .type, plain .term], .term⟩
  | .termSumElim =>
      ⟨[plain .type, plain .term, under 1 .term, under 1 .term], .term⟩
  | .termRefl => ⟨[plain .term], .term⟩
  | .termIdentityElim =>
      ⟨[under 2 .type, plain .term, plain .term, plain .term, plain .term],
        .term⟩
  | .termWSup => ⟨[plain .polynomial, plain .term], .term⟩
  | .termPolynomialMap =>
      ⟨[plain .polynomial, plain .type, plain .type, plain .term, plain .term],
        .term⟩
  | .termWRec =>
      ⟨[plain .polynomial, plain .type, plain .term, plain .term], .term⟩
  | .termQuote level => ⟨[plain (.code level)], .term⟩
  | .polynomialConstant => ⟨[plain .type], .polynomial⟩
  | .polynomialRecursive => ⟨[], .polynomial⟩
  | .polynomialSum =>
      ⟨[plain .polynomial, plain .polynomial], .polynomial⟩
  | .polynomialProduct =>
      ⟨[plain .type, under 1 .polynomial], .polynomial⟩
  | .codeEmpty level | .codeUnit level => ⟨[], .code level⟩
  | .codeSum level =>
      ⟨[plain (.code level), plain (.code level)], .code level⟩
  | .codePi level | .codeSigma level =>
      ⟨[plain (.code level), under 1 (.code level)], .code level⟩
  | .codeIdentity level =>
      ⟨[plain (.code level), plain .term, plain .term], .code level⟩
  | .codeLift lower =>
      ⟨[plain (.code lower)], .code (.next lower)⟩
  | .codeLowerUniverse lower => ⟨[], .code (.next lower)⟩

def positiveGrammar
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    PositiveGrammar where
  SortCode := K1uSort
  FormerCode := K1uFormerCode signature
  arity former := ⟨former.profile.inputs.map K1uBoundInput.sort⟩
  output former := former.profile.output

end K1uFormerCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uFormerCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uFormerCode.relationInputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uFormerCode.profile
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uFormerCode.positiveGrammar
/- AXIOM_AUDIT_END -/
