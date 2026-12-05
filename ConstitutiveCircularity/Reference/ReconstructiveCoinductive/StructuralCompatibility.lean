import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.BaseEmbeddingCompatibility

/-!
# Compatibility with calculated rule boundaries

The rule codes calculate dependent substitutions, weakenings, context lookup,
polynomial actions and support contexts.  The comparison proves commutation
with those operations before transporting a derivation.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

theorem map_append_exact {alpha beta : Type}
    (function : alpha → beta) :
    (left right : List alpha) →
      (left ++ right).map function = left.map function ++ right.map function
  | [], _ => rfl
  | head :: tail, right =>
      congrArg (List.cons (function head))
        (map_append_exact function tail right)

theorem renamingLift_agrees {source target : Nat}
    (reference : ReferenceCoinductiveRenaming source target)
    (canonical : K1InfinityRenaming source target)
    (agreement : (index : Fin source) → reference index = canonical index) :
    (index : Fin (source + 1)) →
      ReferenceCoinductiveRenaming.lift reference index = K1InfinityRenaming.lift canonical index
  | ⟨0, _⟩ => rfl
  | ⟨position + 1, bound⟩ =>
      congrArg Fin.succ
        (agreement ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

mutual
  theorem adapt_rename_type_with {signature : ReferenceCoinductiveSignature} :
      {source target : Nat} → (value : ReferenceCoinductiveType signature source) →
      (reference : ReferenceCoinductiveRenaming source target) →
      (canonical : K1InfinityRenaming source target) →
      ((index : Fin source) → reference index = canonical index) →
      adaptType (value.rename reference) = (adaptType value).rename canonical
    | _, _, .empty, _, _, _ => rfl
    | _, _, .unit, _, _, _ => rfl
    | _, _, .pi domain codomain, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_type_with codomain reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
    | _, _, .sigma domain codomain, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_type_with codomain reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
    | _, _, .sum left right, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with left reference canonical agreement,
          adapt_rename_type_with right reference canonical agreement]
    | _, _, .identity type left right, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with type reference canonical agreement,
          adapt_rename_term_with left reference canonical agreement,
          adapt_rename_term_with right reference canonical agreement]
    | _, _, .relation symbol arguments, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        apply congrArg
        exact adapt_rename_relationArguments_with arguments reference canonical
          agreement
    | _, _, .w code, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with code reference canonical agreement]
    | _, _, .nu symbol, _, _, _ => rfl

  theorem adapt_rename_term_with {signature : ReferenceCoinductiveSignature} :
      {source target : Nat} → (value : ReferenceCoinductiveTerm signature source) →
      (reference : ReferenceCoinductiveRenaming source target) →
      (canonical : K1InfinityRenaming source target) →
      ((index : Fin source) → reference index = canonical index) →
      adaptTerm (value.rename reference) = (adaptTerm value).rename canonical
    | _, _, .variable index, reference, canonical, agreement =>
        congrArg (fun mapped =>
          K1InfinityRawTerm.variable (signature := adaptSignature signature) mapped)
          (agreement index)
    | _, _, .emptyElim result absurd, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with result reference canonical agreement,
          adapt_rename_term_with absurd reference canonical agreement]
    | _, _, .unitIntro, _, _, _ => rfl
    | _, _, .unitElim result case scrutinee,
        reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename,
          ReferenceCoinductiveTerm.rename, K1InfinityRawType.rename,
          K1InfinityRawTerm.rename, adaptType, adaptTerm]
        rw [adapt_rename_type_with result reference canonical agreement,
          adapt_rename_term_with case reference canonical agreement,
          adapt_rename_term_with scrutinee reference canonical agreement]
    | _, _, .abstraction domain body, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_term_with body reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
    | _, _, .application function argument, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with function reference canonical agreement,
          adapt_rename_term_with argument reference canonical agreement]
    | _, _, .pair first second, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with first reference canonical agreement,
          adapt_rename_term_with second reference canonical agreement]
    | _, _, .first pair, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with pair reference canonical agreement]
    | _, _, .second pair, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with pair reference canonical agreement]
    | _, _, .left right value, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with right reference canonical agreement,
          adapt_rename_term_with value reference canonical agreement]
    | _, _, .right left value, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with left reference canonical agreement,
          adapt_rename_term_with value reference canonical agreement]
    | _, _, .sumElim result scrutinee leftCase rightCase,
        reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with result reference canonical agreement,
          adapt_rename_term_with scrutinee reference canonical agreement,
          adapt_rename_term_with leftCase reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement),
          adapt_rename_term_with rightCase reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
    | _, _, .refl value, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with value reference canonical agreement]
    | _, _, .identityElim motive reflexiveCase left right proof,
        reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with motive reference.lift.lift
          canonical.lift.lift
          (renamingLift_agrees reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)),
          adapt_rename_term_with reflexiveCase reference canonical agreement,
          adapt_rename_term_with left reference canonical agreement,
          adapt_rename_term_with right reference canonical agreement,
          adapt_rename_term_with proof reference canonical agreement]
    | _, _, .wSup code layer, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with code reference canonical agreement,
          adapt_rename_term_with layer reference canonical agreement]
    | _, _, .polynomialMap code source target function layer,
        reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with code reference canonical agreement,
          adapt_rename_type_with source reference canonical agreement,
          adapt_rename_type_with target reference canonical agreement,
          adapt_rename_term_with function reference canonical agreement,
          adapt_rename_term_with layer reference canonical agreement]
    | _, _, .wRec code result step tree, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with code reference canonical agreement,
          adapt_rename_type_with result reference canonical agreement,
          adapt_rename_term_with step reference canonical agreement,
          adapt_rename_term_with tree reference canonical agreement]
    | _, _, .out symbol value, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveTerm.rename, K1InfinityRawTerm.rename,
          adaptTerm]
        rw [adapt_rename_term_with value reference canonical agreement]
    | _, _, .coiter symbol carrier step seed, reference, canonical,
        agreement => by
        dsimp only [ReferenceCoinductiveTerm.rename, K1InfinityRawTerm.rename,
          adaptTerm]
        rw [adapt_rename_type_with carrier reference canonical agreement,
          adapt_rename_term_with step reference canonical agreement,
          adapt_rename_term_with seed reference canonical agreement]

  theorem adapt_rename_relationArguments_with
      {signature : ReferenceCoinductiveSignature} {arity : Nat} :
      {source target : Nat} →
      (value : ReferenceCoinductiveRelationArguments signature source arity) →
      (reference : ReferenceCoinductiveRenaming source target) →
      (canonical : K1InfinityRenaming source target) →
      ((index : Fin source) → reference index = canonical index) →
      adaptRelationArguments (value.rename reference) =
        (adaptRelationArguments value).rename canonical
    | _, _, .nil, _, _, _ => rfl
    | _, _, .cons domain term tail, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_term_with term reference canonical agreement,
          adapt_rename_relationArguments_with tail reference canonical agreement]

  theorem adapt_rename_polynomial_with {signature : ReferenceCoinductiveSignature} :
      {source target : Nat} →
      (value : ReferenceCoinductivePolynomial signature source) →
      (reference : ReferenceCoinductiveRenaming source target) →
      (canonical : K1InfinityRenaming source target) →
      ((index : Fin source) → reference index = canonical index) →
      adaptPolynomial (value.rename reference) =
        (adaptPolynomial value).rename canonical
    | _, _, .constant type, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with type reference canonical agreement]
    | _, _, .recursive, _, _, _ => rfl
    | _, _, .sum left right, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with left reference canonical agreement,
          adapt_rename_polynomial_with right reference canonical agreement]
    | _, _, .product domain body, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.rename, ReferenceCoinductiveTerm.rename, ReferenceCoinductiveRelationArguments.rename, ReferenceCoinductivePolynomial.rename, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_polynomial_with body reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
end

theorem adapt_rename_type {signature : ReferenceCoinductiveSignature} {source target : Nat}
    (value : ReferenceCoinductiveType signature source)
    (rho : ReferenceCoinductiveRenaming source target) :
    adaptType (value.rename rho) = (adaptType value).rename rho :=
  adapt_rename_type_with value rho rho (fun _ => rfl)

theorem adapt_rename_term {signature : ReferenceCoinductiveSignature} {source target : Nat}
    (value : ReferenceCoinductiveTerm signature source)
    (rho : ReferenceCoinductiveRenaming source target) :
    adaptTerm (value.rename rho) = (adaptTerm value).rename rho :=
  adapt_rename_term_with value rho rho (fun _ => rfl)

theorem adapt_rename_relationArguments
    {signature : ReferenceCoinductiveSignature} {source target arity : Nat}
    (value : ReferenceCoinductiveRelationArguments signature source arity)
    (rho : ReferenceCoinductiveRenaming source target) :
    adaptRelationArguments (value.rename rho) =
      (adaptRelationArguments value).rename rho :=
  adapt_rename_relationArguments_with value rho rho (fun _ => rfl)

theorem adapt_rename_polynomial
    {signature : ReferenceCoinductiveSignature} {source target : Nat}
    (value : ReferenceCoinductivePolynomial signature source)
    (rho : ReferenceCoinductiveRenaming source target) :
    adaptPolynomial (value.rename rho) =
      (adaptPolynomial value).rename rho :=
  adapt_rename_polynomial_with value rho rho (fun _ => rfl)

theorem adapt_weaken_type
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (value : ReferenceCoinductiveType signature scope) :
    adaptType (value.rename (ReferenceCoinductiveRenaming.weaken scope)) =
      (adaptType value).rename (K1InfinityRenaming.weaken scope) :=
  adapt_rename_type_with value (ReferenceCoinductiveRenaming.weaken scope)
    (K1InfinityRenaming.weaken scope) (fun _ => rfl)

theorem adapt_weaken_term
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (value : ReferenceCoinductiveTerm signature scope) :
    adaptTerm (value.rename (ReferenceCoinductiveRenaming.weaken scope)) =
      (adaptTerm value).rename (K1InfinityRenaming.weaken scope) :=
  adapt_rename_term_with value (ReferenceCoinductiveRenaming.weaken scope)
    (K1InfinityRenaming.weaken scope) (fun _ => rfl)

theorem adapt_weaken_polynomial
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (value : ReferenceCoinductivePolynomial signature scope) :
    adaptPolynomial (value.rename (ReferenceCoinductiveRenaming.weaken scope)) =
      (adaptPolynomial value).rename (K1InfinityRenaming.weaken scope) :=
  adapt_rename_polynomial_with value (ReferenceCoinductiveRenaming.weaken scope)
    (K1InfinityRenaming.weaken scope) (fun _ => rfl)

theorem adaptedType_k1InfinityReferenceWeaken_eq_k1InfinityWeaken
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (value : ReferenceCoinductiveType signature scope) :
    (adaptType value).rename (ReferenceCoinductiveRenaming.weaken scope) =
      (adaptType value).rename (K1InfinityRenaming.weaken scope) :=
  (adapt_rename_type value (ReferenceCoinductiveRenaming.weaken scope)).symm.trans
    (adapt_weaken_type value)

theorem adaptedTerm_k1InfinityReferenceWeaken_eq_k1InfinityWeaken
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (value : ReferenceCoinductiveTerm signature scope) :
    (adaptTerm value).rename (ReferenceCoinductiveRenaming.weaken scope) =
      (adaptTerm value).rename (K1InfinityRenaming.weaken scope) :=
  (adapt_rename_term value (ReferenceCoinductiveRenaming.weaken scope)).symm.trans
    (adapt_weaken_term value)

theorem adaptedPolynomial_k1InfinityReferenceWeaken_eq_k1InfinityWeaken
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (value : ReferenceCoinductivePolynomial signature scope) :
    (adaptPolynomial value).rename (ReferenceCoinductiveRenaming.weaken scope) =
      (adaptPolynomial value).rename (K1InfinityRenaming.weaken scope) :=
  (adapt_rename_polynomial value (ReferenceCoinductiveRenaming.weaken scope)).symm.trans
    (adapt_weaken_polynomial value)

def adaptSubstitution {signature : ReferenceCoinductiveSignature} {source target : Nat}
    (substitution : ReferenceCoinductiveSubstitution signature source target) :
    K1InfinitySubstitution (adaptSignature signature) source target :=
  fun index => adaptTerm (substitution index)

theorem substitutionLift_agrees
    {signature : ReferenceCoinductiveSignature} {source target : Nat}
    (reference : ReferenceCoinductiveSubstitution signature source target)
    (canonical : K1InfinitySubstitution (adaptSignature signature) source target)
    (agreement : (index : Fin source) →
      adaptTerm (reference index) = canonical index) :
    (index : Fin (source + 1)) →
      adaptTerm (ReferenceCoinductiveSubstitution.lift reference index) =
        K1InfinitySubstitution.lift canonical index
  | ⟨0, _⟩ => rfl
  | ⟨position + 1, bound⟩ => by
      change adaptTerm
          ((reference ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
            (ReferenceCoinductiveRenaming.weaken target)) =
        (canonical ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
          (K1InfinityRenaming.weaken target)
      rw [adapt_rename_term]
      exact congrArg
        (fun term => term.rename (K1InfinityRenaming.weaken target))
        (agreement ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

mutual
  theorem adapt_substitute_type_with {signature : ReferenceCoinductiveSignature} :
      {source target : Nat} → (value : ReferenceCoinductiveType signature source) →
      (reference : ReferenceCoinductiveSubstitution signature source target) →
      (canonical : K1InfinitySubstitution (adaptSignature signature) source target) →
      ((index : Fin source) → adaptTerm (reference index) = canonical index) →
      adaptType (value.substitute reference) =
        (adaptType value).substitute canonical
    | _, _, .empty, _, _, _ => rfl
    | _, _, .unit, _, _, _ => rfl
    | _, _, .pi domain codomain, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_type_with codomain reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
    | _, _, .sigma domain codomain, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_type_with codomain reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
    | _, _, .sum left right, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with left reference canonical agreement,
          adapt_substitute_type_with right reference canonical agreement]
    | _, _, .identity type left right, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with type reference canonical agreement,
          adapt_substitute_term_with left reference canonical agreement,
          adapt_substitute_term_with right reference canonical agreement]
    | _, _, .relation symbol arguments, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        apply congrArg
        exact adapt_substitute_relationArguments_with arguments reference canonical
          agreement
    | _, _, .w code, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with code reference canonical agreement]
    | _, _, .nu symbol, _, _, _ => rfl

  theorem adapt_substitute_term_with {signature : ReferenceCoinductiveSignature} :
      {source target : Nat} → (value : ReferenceCoinductiveTerm signature source) →
      (reference : ReferenceCoinductiveSubstitution signature source target) →
      (canonical : K1InfinitySubstitution (adaptSignature signature) source target) →
      ((index : Fin source) → adaptTerm (reference index) = canonical index) →
      adaptTerm (value.substitute reference) =
        (adaptTerm value).substitute canonical
    | _, _, .variable index, reference, canonical, agreement => agreement index
    | _, _, .emptyElim result absurd, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with result reference canonical agreement,
          adapt_substitute_term_with absurd reference canonical agreement]
    | _, _, .unitIntro, _, _, _ => rfl
    | _, _, .unitElim result case scrutinee,
        reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute,
          ReferenceCoinductiveTerm.substitute, K1InfinityRawType.substitute,
          K1InfinityRawTerm.substitute, adaptType, adaptTerm]
        rw [adapt_substitute_type_with result reference canonical agreement,
          adapt_substitute_term_with case reference canonical agreement,
          adapt_substitute_term_with scrutinee reference canonical agreement]
    | _, _, .abstraction domain body, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_term_with body reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
    | _, _, .application function argument, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with function reference canonical agreement,
          adapt_substitute_term_with argument reference canonical agreement]
    | _, _, .pair first second, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with first reference canonical agreement,
          adapt_substitute_term_with second reference canonical agreement]
    | _, _, .first pair, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with pair reference canonical agreement]
    | _, _, .second pair, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with pair reference canonical agreement]
    | _, _, .left right value, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with right reference canonical agreement,
          adapt_substitute_term_with value reference canonical agreement]
    | _, _, .right left value, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with left reference canonical agreement,
          adapt_substitute_term_with value reference canonical agreement]
    | _, _, .sumElim result scrutinee leftCase rightCase,
        reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with result reference canonical agreement,
          adapt_substitute_term_with scrutinee reference canonical agreement,
          adapt_substitute_term_with leftCase reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement),
          adapt_substitute_term_with rightCase reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
    | _, _, .refl value, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with value reference canonical agreement]
    | _, _, .identityElim motive reflexiveCase left right proof,
        reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with motive reference.lift.lift
          canonical.lift.lift
          (substitutionLift_agrees reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)),
          adapt_substitute_term_with reflexiveCase reference canonical agreement,
          adapt_substitute_term_with left reference canonical agreement,
          adapt_substitute_term_with right reference canonical agreement,
          adapt_substitute_term_with proof reference canonical agreement]
    | _, _, .wSup code layer, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with code reference canonical agreement,
          adapt_substitute_term_with layer reference canonical agreement]
    | _, _, .polynomialMap code source target function layer,
        reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with code reference canonical agreement,
          adapt_substitute_type_with source reference canonical agreement,
          adapt_substitute_type_with target reference canonical agreement,
          adapt_substitute_term_with function reference canonical agreement,
          adapt_substitute_term_with layer reference canonical agreement]
    | _, _, .wRec code result step tree, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with code reference canonical agreement,
          adapt_substitute_type_with result reference canonical agreement,
          adapt_substitute_term_with step reference canonical agreement,
          adapt_substitute_term_with tree reference canonical agreement]
    | _, _, .out symbol value, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveTerm.substitute,
          K1InfinityRawTerm.substitute, adaptTerm]
        rw [adapt_substitute_term_with value reference canonical agreement]
    | _, _, .coiter symbol carrier step seed, reference, canonical,
        agreement => by
        dsimp only [ReferenceCoinductiveTerm.substitute,
          K1InfinityRawTerm.substitute, adaptTerm]
        rw [adapt_substitute_type_with carrier reference canonical agreement,
          adapt_substitute_term_with step reference canonical agreement,
          adapt_substitute_term_with seed reference canonical agreement]

  theorem adapt_substitute_relationArguments_with
      {signature : ReferenceCoinductiveSignature} {arity : Nat} :
      {source target : Nat} →
      (value : ReferenceCoinductiveRelationArguments signature source arity) →
      (reference : ReferenceCoinductiveSubstitution signature source target) →
      (canonical : K1InfinitySubstitution (adaptSignature signature) source target) →
      ((index : Fin source) → adaptTerm (reference index) = canonical index) →
      adaptRelationArguments (value.substitute reference) =
        (adaptRelationArguments value).substitute canonical
    | _, _, .nil, _, _, _ => rfl
    | _, _, .cons domain term tail, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_term_with term reference canonical agreement,
          adapt_substitute_relationArguments_with tail reference canonical
            agreement]

  theorem adapt_substitute_polynomial_with {signature : ReferenceCoinductiveSignature} :
      {source target : Nat} →
      (value : ReferenceCoinductivePolynomial signature source) →
      (reference : ReferenceCoinductiveSubstitution signature source target) →
      (canonical : K1InfinitySubstitution (adaptSignature signature) source target) →
      ((index : Fin source) → adaptTerm (reference index) = canonical index) →
      adaptPolynomial (value.substitute reference) =
        (adaptPolynomial value).substitute canonical
    | _, _, .constant type, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with type reference canonical agreement]
    | _, _, .recursive, _, _, _ => rfl
    | _, _, .sum left right, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with left reference canonical agreement,
          adapt_substitute_polynomial_with right reference canonical agreement]
    | _, _, .product domain body, reference, canonical, agreement => by
        dsimp only [ReferenceCoinductiveType.substitute, ReferenceCoinductiveTerm.substitute, ReferenceCoinductiveRelationArguments.substitute, ReferenceCoinductivePolynomial.substitute, K1InfinityRawType.substitute, K1InfinityRawTerm.substitute, K1InfinityRelationArguments.substitute, K1InfinityPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_polynomial_with body reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
end

theorem adapt_substitute_type
    {signature : ReferenceCoinductiveSignature} {source target : Nat}
    (value : ReferenceCoinductiveType signature source)
    (substitution : ReferenceCoinductiveSubstitution signature source target) :
    adaptType (value.substitute substitution) =
      (adaptType value).substitute (adaptSubstitution substitution) :=
  adapt_substitute_type_with value substitution (adaptSubstitution substitution)
    (fun _ => rfl)

theorem adapt_substitute_term
    {signature : ReferenceCoinductiveSignature} {source target : Nat}
    (value : ReferenceCoinductiveTerm signature source)
    (substitution : ReferenceCoinductiveSubstitution signature source target) :
    adaptTerm (value.substitute substitution) =
      (adaptTerm value).substitute (adaptSubstitution substitution) :=
  adapt_substitute_term_with value substitution (adaptSubstitution substitution)
    (fun _ => rfl)

theorem adapt_substitute_relationArguments
    {signature : ReferenceCoinductiveSignature} {source target arity : Nat}
    (value : ReferenceCoinductiveRelationArguments signature source arity)
    (substitution : ReferenceCoinductiveSubstitution signature source target) :
    adaptRelationArguments (value.substitute substitution) =
      (adaptRelationArguments value).substitute
        (adaptSubstitution substitution) :=
  adapt_substitute_relationArguments_with value substitution
    (adaptSubstitution substitution) (fun _ => rfl)

theorem adapt_substitute_polynomial
    {signature : ReferenceCoinductiveSignature} {source target : Nat}
    (value : ReferenceCoinductivePolynomial signature source)
    (substitution : ReferenceCoinductiveSubstitution signature source target) :
    adaptPolynomial (value.substitute substitution) =
      (adaptPolynomial value).substitute (adaptSubstitution substitution) :=
  adapt_substitute_polynomial_with value substitution
    (adaptSubstitution substitution) (fun _ => rfl)

theorem instantiateSubstitution_agrees
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (value : ReferenceCoinductiveTerm signature scope) :
    (index : Fin (scope + 1)) →
      adaptTerm (ReferenceCoinductiveSubstitution.instantiate value index) =
        K1InfinitySubstitution.instantiate (adaptTerm value) index
  | ⟨0, _⟩ => rfl
  | ⟨_position + 1, _⟩ => rfl

theorem instantiateTwoSubstitution_agrees
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (previous newest : ReferenceCoinductiveTerm signature scope) :
    (index : Fin (scope + 2)) →
      adaptTerm
          (ReferenceCoinductiveSubstitution.instantiateTwo previous newest index) =
        K1InfinitySubstitution.instantiateTwo (adaptTerm previous)
          (adaptTerm newest) index
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨_position + 2, _⟩ => rfl

@[simp] theorem adapt_instantiate_type
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (body : ReferenceCoinductiveType signature (scope + 1))
    (value : ReferenceCoinductiveTerm signature scope) :
    adaptType (body.instantiate value) =
      (adaptType body).instantiate (adaptTerm value) := by
  unfold ReferenceCoinductiveType.instantiate K1InfinityRawType.instantiate
  exact adapt_substitute_type_with body
    (ReferenceCoinductiveSubstitution.instantiate value)
    (K1InfinitySubstitution.instantiate (adaptTerm value))
    (instantiateSubstitution_agrees value)

@[simp] theorem adapt_instantiate_term
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (body : ReferenceCoinductiveTerm signature (scope + 1))
    (value : ReferenceCoinductiveTerm signature scope) :
    adaptTerm (body.instantiate value) =
      (adaptTerm body).instantiate (adaptTerm value) := by
  unfold ReferenceCoinductiveTerm.instantiate K1InfinityRawTerm.instantiate
  exact adapt_substitute_term_with body
    (ReferenceCoinductiveSubstitution.instantiate value)
    (K1InfinitySubstitution.instantiate (adaptTerm value))
    (instantiateSubstitution_agrees value)

@[simp] theorem adapt_instantiateTwo_type
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (body : ReferenceCoinductiveType signature (scope + 2))
    (previous newest : ReferenceCoinductiveTerm signature scope) :
    adaptType (body.instantiateTwo previous newest) =
      (adaptType body).instantiateTwo (adaptTerm previous) (adaptTerm newest) := by
  unfold ReferenceCoinductiveType.instantiateTwo K1InfinityRawType.instantiateTwo
  exact adapt_substitute_type_with body
    (ReferenceCoinductiveSubstitution.instantiateTwo previous newest)
    (K1InfinitySubstitution.instantiateTwo (adaptTerm previous) (adaptTerm newest))
    (instantiateTwoSubstitution_agrees previous newest)

theorem adapt_polynomial_action
    {signature : ReferenceCoinductiveSignature} {scope : Nat} :
    (code : ReferenceCoinductivePolynomial signature scope) →
    (carrier : ReferenceCoinductiveType signature scope) →
    adaptType (code.action carrier) =
      (adaptPolynomial code).action (adaptType carrier)
  | .constant _, _ => rfl
  | .recursive, _ => rfl
  | .sum left right, carrier => by
      dsimp only [ReferenceCoinductivePolynomial.action, K1InfinityPolynomialCode.action,
        adaptType, adaptPolynomial]
      rw [adapt_polynomial_action left carrier,
        adapt_polynomial_action right carrier]
  | .product domain body, carrier => by
      dsimp only [ReferenceCoinductivePolynomial.action, K1InfinityPolynomialCode.action,
        adaptType, adaptPolynomial]
      rw [adapt_polynomial_action body
        (carrier.rename (ReferenceCoinductiveRenaming.weaken scope)),
        adapt_rename_type_with carrier (ReferenceCoinductiveRenaming.weaken scope)
          (K1InfinityRenaming.weaken scope) (fun _ => rfl)]

@[simp] theorem adapt_context_append
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (type : ReferenceCoinductiveType signature scope) :
    adaptContext (context.append type) =
      (adaptContext context).append (adaptType type) := rfl

theorem adapt_context_lookup
    {signature : ReferenceCoinductiveSignature} :
    {scope : Nat} → (context : ReferenceCoinductiveContext signature scope) →
    (index : Fin scope) →
    adaptType (context.lookup index) =
      (adaptContext context).lookup index
  | _, .empty, index => Fin.elim0 index
  | scope + 1, .extend prior latest, ⟨0, _⟩ => adapt_weaken_type latest
  | scope + 1, .extend prior _, ⟨position + 1, bound⟩ => by
      let previous : Fin scope :=
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩
      calc
        adaptType
            ((ReferenceCoinductiveContext.lookup prior previous).rename
              (ReferenceCoinductiveRenaming.weaken scope)) =
            (adaptType (ReferenceCoinductiveContext.lookup prior previous)).rename
              (K1InfinityRenaming.weaken scope) :=
          adapt_weaken_type (ReferenceCoinductiveContext.lookup prior previous)
        _ =
            (K1InfinityContext.lookup (adaptContext prior) previous).rename
              (K1InfinityRenaming.weaken scope) :=
          congrArg (fun value => value.rename (K1InfinityRenaming.weaken scope))
            (adapt_context_lookup prior previous)

theorem adapt_identityMotiveContext
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (domain : ReferenceCoinductiveType signature scope)
    (left : ReferenceCoinductiveTerm signature scope) :
    adaptContext
        (ReferenceCoinductiveRuleSupport.identityMotiveContext context domain left) =
      K1InfinityRuleSupport.identityMotiveContext (adaptContext context)
        (adaptType domain) (adaptTerm left) := by
  unfold ReferenceCoinductiveRuleSupport.identityMotiveContext
    K1InfinityRuleSupport.identityMotiveContext
  rw [adapt_context_append, adapt_context_append]
  dsimp only [adaptType, adaptTerm]
  rw [adapt_weaken_type domain, adapt_weaken_term left]

theorem adapt_polynomialProductMapResult
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (domain : ReferenceCoinductiveType signature scope)
    (body : ReferenceCoinductivePolynomial signature (scope + 1))
    (source target : ReferenceCoinductiveType signature scope)
    (function layer : ReferenceCoinductiveTerm signature scope) :
    adaptTerm
        (ReferenceCoinductiveRuleSupport.polynomialProductMapResult
          domain body source target function layer) =
      K1InfinityRuleSupport.polynomialProductMapResult
        (adaptType domain) (adaptPolynomial body)
        (adaptType source) (adaptType target)
        (adaptTerm function) (adaptTerm layer) := by
  unfold ReferenceCoinductiveRuleSupport.polynomialProductMapResult
    K1InfinityRuleSupport.polynomialProductMapResult
  dsimp only [adaptTerm, adaptType, adaptPolynomial]
  rw [adapt_weaken_type source, adapt_weaken_type target,
    adapt_weaken_term function, adapt_weaken_term layer]

theorem adapt_coinductivePolynomialAt
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (symbol : Fin signature.coalgebraCount) :
    adaptPolynomial
        (ReferenceCoinductiveRuleSupport.coinductivePolynomialAt context symbol) =
      K1InfinityRuleSupport.coinductivePolynomialAt
        (adaptContext context) symbol := by
  unfold ReferenceCoinductiveRuleSupport.coinductivePolynomialAt
    K1InfinityRuleSupport.coinductivePolynomialAt
    ReferenceCoinductiveRuleSupport.basePolynomialAt
    K1InfinityRuleSupport.basePolynomialAt
  rw [adapt_embedBasePolynomial]
  apply congrArg (embedK1pInK1InfinityPolynomial (adaptSignature signature))
  exact ReconstructiveDependent.adapt_rename_polynomial
    (signature.polynomial symbol) (fun index => Fin.elim0 index)

theorem adapt_stepType
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : ReferenceCoinductiveType signature scope) :
    adaptType (ReferenceCoinductiveRuleSupport.stepType context symbol carrier) =
      K1InfinityRuleSupport.stepType (adaptContext context) symbol
        (adaptType carrier) := by
  unfold ReferenceCoinductiveRuleSupport.stepType
    K1InfinityRuleSupport.stepType
  dsimp only [adaptType]
  rw [adapt_polynomial_action, adapt_coinductivePolynomialAt,
    adapt_context_append, adapt_weaken_type]

theorem adapt_coiterFunction
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (symbol : Fin signature.coalgebraCount)
    (carrier : ReferenceCoinductiveType signature scope)
    (step : ReferenceCoinductiveTerm signature scope) :
    adaptTerm
        (ReferenceCoinductiveRuleSupport.coiterFunction symbol carrier step) =
      K1InfinityRuleSupport.coiterFunction symbol (adaptType carrier)
        (adaptTerm step) := by
  unfold ReferenceCoinductiveRuleSupport.coiterFunction
    K1InfinityRuleSupport.coiterFunction
  dsimp only [adaptTerm]
  rw [adapt_weaken_type, adapt_weaken_term]

theorem adapt_betaRight
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : ReferenceCoinductiveType signature scope)
    (step seed : ReferenceCoinductiveTerm signature scope) :
    adaptTerm
        (ReferenceCoinductiveRuleSupport.betaRight context symbol carrier
          step seed) =
      K1InfinityRuleSupport.betaRight (adaptContext context) symbol
        (adaptType carrier) (adaptTerm step) (adaptTerm seed) := by
  unfold ReferenceCoinductiveRuleSupport.betaRight
    K1InfinityRuleSupport.betaRight
  dsimp only [adaptTerm, adaptType, adaptPolynomial]
  rw [adapt_coinductivePolynomialAt, adapt_coiterFunction]

theorem adapt_formationPremises
    {signature : ReferenceCoinductiveSignature} {scope : Nat} :
    {arity : Nat} →
    (arguments : ReferenceCoinductiveRelationArguments signature scope arity) →
    (context : ReferenceCoinductiveContext signature scope) →
    (arguments.formationPremises context).map adaptJudgment =
      (adaptRelationArguments arguments).formationPremises
        (adaptContext context)
  | _, .nil, _ => rfl
  | _, .cons domain term tail, context => by
      dsimp only [ReferenceCoinductiveRelationArguments.formationPremises,
        K1InfinityRelationArguments.formationPremises, List.map, adaptJudgment,
        adaptRelationArguments]
      rw [adapt_formationPremises tail context]

theorem adaptRuleCode_premises {signature : ReferenceCoinductiveSignature}
    (code : ReferenceCoinductiveRuleCode signature) :
    code.premises.map adaptJudgment = (adaptRuleCode code).premises := by
  cases code <;>
    dsimp only [ReferenceCoinductiveRuleCode.premises, K1InfinityRuleCode.premises,
      ReferenceCoinductiveRuleCode.formationPrefix, K1InfinityRuleCode.formationPrefix,
      ReferenceCoinductiveRuleCode.specificPremises, K1InfinityRuleCode.specificPremises,
      adaptRuleCode, adaptJudgment, adaptType, adaptTerm,
      adaptRelationArguments, adaptPolynomial, adaptContext,
      List.map, List.append,
      ReferenceCoinductiveRuleSupport.identityReflexiveType,
      K1InfinityRuleSupport.identityReflexiveType,
      ReferenceCoinductiveRuleSupport.identityResultType,
      K1InfinityRuleSupport.identityResultType,
      ReferenceCoinductiveRuleSupport.wRecursiveFunction,
      K1InfinityRuleSupport.wRecursiveFunction]
  all_goals
    repeat
      first
      | rw [map_append_exact]
      | rw [List.map_cons]
      | rw [List.map_nil]
  all_goals dsimp only [adaptJudgment, adaptType, adaptTerm,
    adaptPolynomial, adaptRelationArguments]
  all_goals
    repeat
      first
      | rw [adapt_identityMotiveContext]
      | rw [adapt_context_append]
      | rw [adapt_context_lookup]
      | rw [adapt_formationPremises]
      | rw [adapt_rename_type]
      | rw [adapt_rename_term]
      | rw [adapt_rename_polynomial]
      | rw [adapt_weaken_type]
      | rw [adapt_weaken_term]
      | rw [adapt_weaken_polynomial]
      | rw [adaptedType_k1InfinityReferenceWeaken_eq_k1InfinityWeaken]
      | rw [adaptedTerm_k1InfinityReferenceWeaken_eq_k1InfinityWeaken]
      | rw [adaptedPolynomial_k1InfinityReferenceWeaken_eq_k1InfinityWeaken]
      | rw [adapt_substitute_type]
      | rw [adapt_substitute_term]
      | rw [adapt_instantiate_type]
      | rw [adapt_instantiate_term]
      | rw [adapt_instantiateTwo_type]
      | rw [adapt_polynomial_action]
      | rw [adapt_polynomialProductMapResult]
      | rw [adapt_coinductivePolynomialAt]
      | rw [adapt_stepType]
      | rw [adapt_coiterFunction]
      | rw [adapt_betaRight]
    all_goals rfl

theorem adaptRuleCode_conclusion {signature : ReferenceCoinductiveSignature}
    (code : ReferenceCoinductiveRuleCode signature) :
    adaptJudgment code.conclusion = (adaptRuleCode code).conclusion := by
  cases code <;>
    dsimp only [ReferenceCoinductiveRuleCode.conclusion, K1InfinityRuleCode.conclusion,
      adaptRuleCode, adaptJudgment, adaptType, adaptTerm,
      adaptRelationArguments, adaptPolynomial, adaptContext,
      ReferenceCoinductiveRuleSupport.identityReflexiveType,
      K1InfinityRuleSupport.identityReflexiveType,
      ReferenceCoinductiveRuleSupport.identityResultType,
      K1InfinityRuleSupport.identityResultType,
      ReferenceCoinductiveRuleSupport.wRecursiveFunction,
      K1InfinityRuleSupport.wRecursiveFunction]
  all_goals
    repeat
      first
      | rw [adapt_identityMotiveContext]
      | rw [adapt_context_lookup]
      | rw [adapt_formationPremises]
      | rw [adapt_rename_type]
      | rw [adapt_rename_term]
      | rw [adapt_rename_polynomial]
      | rw [adapt_weaken_type]
      | rw [adapt_weaken_term]
      | rw [adapt_weaken_polynomial]
      | rw [adaptedType_k1InfinityReferenceWeaken_eq_k1InfinityWeaken]
      | rw [adaptedTerm_k1InfinityReferenceWeaken_eq_k1InfinityWeaken]
      | rw [adaptedPolynomial_k1InfinityReferenceWeaken_eq_k1InfinityWeaken]
      | rw [adapt_substitute_type]
      | rw [adapt_substitute_term]
      | rw [adapt_instantiate_type]
      | rw [adapt_instantiate_term]
      | rw [adapt_instantiateTwo_type]
      | rw [adapt_polynomial_action]
      | rw [adapt_polynomialProductMapResult]
      | rw [adapt_coinductivePolynomialAt]
      | rw [adapt_stepType]
      | rw [adapt_coiterFunction]
      | rw [adapt_betaRight]
    all_goals rfl

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_rename_type
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.map_append_exact
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_substitute_type
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_polynomial_action
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_polynomialProductMapResult
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptRuleCode_premises
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptRuleCode_conclusion
/- AXIOM_AUDIT_END -/
