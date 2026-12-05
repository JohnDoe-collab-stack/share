import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.Readback

/-!
# Compatibility of the two structural base embeddings

The independent coinductive syntax embeds its independent P15 base, while the
common syntax embeds the adapted `K1p` base.  These mutually recursive laws
show that adaptation commutes with those two embeddings constructor by
constructor.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

mutual
  theorem adapt_embedBaseType (signature : ReferenceCoinductiveSignature) :
      {scope : Nat} → (value : ReconstructiveDependent.ReferenceType
        signature.base scope) →
      adaptType (embedBaseType signature value) =
        embedK1pInK1InfinityType (adaptSignature signature)
          (ReconstructiveDependent.adaptType value)
    | _, .empty => rfl
    | _, .unit => rfl
    | _, .pi domain codomain => by
        simp only [embedBaseType, adaptType,
          ReconstructiveDependent.adaptType, embedK1pInK1InfinityType]
        rw [adapt_embedBaseType signature domain,
          adapt_embedBaseType signature codomain]
    | _, .sigma domain codomain => by
        simp only [embedBaseType, adaptType,
          ReconstructiveDependent.adaptType, embedK1pInK1InfinityType]
        rw [adapt_embedBaseType signature domain,
          adapt_embedBaseType signature codomain]
    | _, .sum left right => by
        simp only [embedBaseType, adaptType,
          ReconstructiveDependent.adaptType, embedK1pInK1InfinityType]
        rw [adapt_embedBaseType signature left,
          adapt_embedBaseType signature right]
    | _, .identity type left right => by
        simp only [embedBaseType, adaptType,
          ReconstructiveDependent.adaptType, embedK1pInK1InfinityType]
        rw [adapt_embedBaseType signature type,
          adapt_embedBaseTerm signature left,
          adapt_embedBaseTerm signature right]
    | _, .relation symbol arguments => by
        simp only [embedBaseType, adaptType,
          ReconstructiveDependent.adaptType, embedK1pInK1InfinityType]
        exact congrArg
          (fun mapped => K1InfinityRawType.relation
            (signature := adaptSignature signature) symbol mapped)
          (adapt_embedBaseRelationArguments signature arguments)
    | _, .w code => by
        simp only [embedBaseType, adaptType,
          ReconstructiveDependent.adaptType, embedK1pInK1InfinityType]
        rw [adapt_embedBasePolynomial signature code]

  theorem adapt_embedBaseTerm (signature : ReferenceCoinductiveSignature) :
      {scope : Nat} → (value : ReconstructiveDependent.ReferenceTerm
        signature.base scope) →
      adaptTerm (embedBaseTerm signature value) =
        embedK1pInK1InfinityTerm (adaptSignature signature)
          (ReconstructiveDependent.adaptTerm value)
    | _, .variable _ => rfl
    | _, .emptyElim motive absurd => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseType signature motive,
          adapt_embedBaseTerm signature absurd]
    | _, .unitIntro => rfl
    | _, .unitElim result case scrutinee => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseType signature result,
          adapt_embedBaseTerm signature case,
          adapt_embedBaseTerm signature scrutinee]
    | _, .abstraction domain body => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseType signature domain,
          adapt_embedBaseTerm signature body]
    | _, .application function argument => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseTerm signature function,
          adapt_embedBaseTerm signature argument]
    | _, .pair first second => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseTerm signature first,
          adapt_embedBaseTerm signature second]
    | _, .first pair => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseTerm signature pair]
    | _, .second pair => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseTerm signature pair]
    | _, .left rightType value => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseType signature rightType,
          adapt_embedBaseTerm signature value]
    | _, .right leftType value => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseType signature leftType,
          adapt_embedBaseTerm signature value]
    | _, .sumElim result scrutinee leftCase rightCase => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseType signature result,
          adapt_embedBaseTerm signature scrutinee,
          adapt_embedBaseTerm signature leftCase,
          adapt_embedBaseTerm signature rightCase]
    | _, .refl value => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseTerm signature value]
    | _, .identityElim motive reflexiveCase left right proof => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBaseType signature motive,
          adapt_embedBaseTerm signature reflexiveCase,
          adapt_embedBaseTerm signature left,
          adapt_embedBaseTerm signature right,
          adapt_embedBaseTerm signature proof]
    | _, .wSup code layer => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBasePolynomial signature code,
          adapt_embedBaseTerm signature layer]
    | _, .polynomialMap code source target function layer => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBasePolynomial signature code,
          adapt_embedBaseType signature source,
          adapt_embedBaseType signature target,
          adapt_embedBaseTerm signature function,
          adapt_embedBaseTerm signature layer]
    | _, .wRec code result step tree => by
        simp only [embedBaseTerm, adaptTerm,
          ReconstructiveDependent.adaptTerm, embedK1pInK1InfinityTerm]
        rw [adapt_embedBasePolynomial signature code,
          adapt_embedBaseType signature result,
          adapt_embedBaseTerm signature step,
          adapt_embedBaseTerm signature tree]

  theorem adapt_embedBaseRelationArguments
      (signature : ReferenceCoinductiveSignature) {scope arity : Nat} :
      (value : ReconstructiveDependent.ReferenceRelationArguments
        signature.base scope arity) →
      adaptRelationArguments (embedBaseRelationArguments signature value) =
        embedK1pInK1InfinityRelationArguments (adaptSignature signature)
          (ReconstructiveDependent.adaptRelationArguments value)
    | .nil => rfl
    | .cons type term tail => by
        simp only [embedBaseRelationArguments, adaptRelationArguments,
          ReconstructiveDependent.adaptRelationArguments,
          embedK1pInK1InfinityRelationArguments]
        rw [adapt_embedBaseType signature type,
          adapt_embedBaseTerm signature term,
          adapt_embedBaseRelationArguments signature tail]

  theorem adapt_embedBasePolynomial
      (signature : ReferenceCoinductiveSignature) {scope : Nat} :
      (value : ReconstructiveDependent.ReferencePolynomial
        signature.base scope) →
      adaptPolynomial (embedBasePolynomial signature value) =
        embedK1pInK1InfinityPolynomial (adaptSignature signature)
          (ReconstructiveDependent.adaptPolynomial value)
    | .constant type => by
        simp only [embedBasePolynomial, adaptPolynomial,
          ReconstructiveDependent.adaptPolynomial,
          embedK1pInK1InfinityPolynomial]
        rw [adapt_embedBaseType signature type]
    | .recursive => rfl
    | .sum left right => by
        simp only [embedBasePolynomial, adaptPolynomial,
          ReconstructiveDependent.adaptPolynomial,
          embedK1pInK1InfinityPolynomial]
        rw [adapt_embedBasePolynomial signature left,
          adapt_embedBasePolynomial signature right]
    | .product domain body => by
        simp only [embedBasePolynomial, adaptPolynomial,
          ReconstructiveDependent.adaptPolynomial,
          embedK1pInK1InfinityPolynomial]
        rw [adapt_embedBaseType signature domain,
          adapt_embedBasePolynomial signature body]
end

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_embedBaseType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_embedBaseTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_embedBaseRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_embedBasePolynomial
/- AXIOM_AUDIT_END -/
