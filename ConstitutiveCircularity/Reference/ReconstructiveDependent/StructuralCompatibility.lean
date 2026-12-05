import ConstitutiveCircularity.Reference.ReconstructiveDependent.Readback

/-!
# Compatibility with calculated rule boundaries

The rule codes calculate dependent substitutions, weakenings, context lookup,
polynomial actions and support contexts.  The comparison proves commutation
with those operations before transporting a derivation.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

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
    (reference : ReferenceRenaming source target)
    (canonical : K1pRenaming source target)
    (agreement : (index : Fin source) → reference index = canonical index) :
    (index : Fin (source + 1)) →
      ReferenceRenaming.lift reference index = K1pRenaming.lift canonical index
  | ⟨0, _⟩ => rfl
  | ⟨position + 1, bound⟩ =>
      congrArg Fin.succ
        (agreement ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

mutual
  theorem adapt_rename_type_with {signature : ReferenceSignature} :
      {source target : Nat} → (value : ReferenceType signature source) →
      (reference : ReferenceRenaming source target) →
      (canonical : K1pRenaming source target) →
      ((index : Fin source) → reference index = canonical index) →
      adaptType (value.rename reference) = (adaptType value).rename canonical
    | _, _, .empty, _, _, _ => rfl
    | _, _, .unit, _, _, _ => rfl
    | _, _, .pi domain codomain, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_type_with codomain reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
    | _, _, .sigma domain codomain, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_type_with codomain reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
    | _, _, .sum left right, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with left reference canonical agreement,
          adapt_rename_type_with right reference canonical agreement]
    | _, _, .identity type left right, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with type reference canonical agreement,
          adapt_rename_term_with left reference canonical agreement,
          adapt_rename_term_with right reference canonical agreement]
    | _, _, .relation symbol arguments, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        apply congrArg
        exact adapt_rename_relationArguments_with arguments reference canonical
          agreement
    | _, _, .w code, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with code reference canonical agreement]

  theorem adapt_rename_term_with {signature : ReferenceSignature} :
      {source target : Nat} → (value : ReferenceTerm signature source) →
      (reference : ReferenceRenaming source target) →
      (canonical : K1pRenaming source target) →
      ((index : Fin source) → reference index = canonical index) →
      adaptTerm (value.rename reference) = (adaptTerm value).rename canonical
    | _, _, .variable index, reference, canonical, agreement =>
        congrArg (fun mapped =>
          K1pRawTerm.variable (signature := adaptSignature signature) mapped)
          (agreement index)
    | _, _, .emptyElim result absurd, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with result reference canonical agreement,
          adapt_rename_term_with absurd reference canonical agreement]
    | _, _, .unitIntro, _, _, _ => rfl
    | _, _, .unitElim result case scrutinee,
        reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename,
          K1pRawType.rename, K1pRawTerm.rename, adaptType, adaptTerm]
        rw [adapt_rename_type_with result reference canonical agreement,
          adapt_rename_term_with case reference canonical agreement,
          adapt_rename_term_with scrutinee reference canonical agreement]
    | _, _, .abstraction domain body, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_term_with body reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
    | _, _, .application function argument, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with function reference canonical agreement,
          adapt_rename_term_with argument reference canonical agreement]
    | _, _, .pair first second, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with first reference canonical agreement,
          adapt_rename_term_with second reference canonical agreement]
    | _, _, .first pair, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with pair reference canonical agreement]
    | _, _, .second pair, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with pair reference canonical agreement]
    | _, _, .left right value, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with right reference canonical agreement,
          adapt_rename_term_with value reference canonical agreement]
    | _, _, .right left value, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with left reference canonical agreement,
          adapt_rename_term_with value reference canonical agreement]
    | _, _, .sumElim result scrutinee leftCase rightCase,
        reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with result reference canonical agreement,
          adapt_rename_term_with scrutinee reference canonical agreement,
          adapt_rename_term_with leftCase reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement),
          adapt_rename_term_with rightCase reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
    | _, _, .refl value, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_term_with value reference canonical agreement]
    | _, _, .identityElim motive reflexiveCase left right proof,
        reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with motive reference.lift.lift
          canonical.lift.lift
          (renamingLift_agrees reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)),
          adapt_rename_term_with reflexiveCase reference canonical agreement,
          adapt_rename_term_with left reference canonical agreement,
          adapt_rename_term_with right reference canonical agreement,
          adapt_rename_term_with proof reference canonical agreement]
    | _, _, .wSup code layer, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with code reference canonical agreement,
          adapt_rename_term_with layer reference canonical agreement]
    | _, _, .polynomialMap code source target function layer,
        reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with code reference canonical agreement,
          adapt_rename_type_with source reference canonical agreement,
          adapt_rename_type_with target reference canonical agreement,
          adapt_rename_term_with function reference canonical agreement,
          adapt_rename_term_with layer reference canonical agreement]
    | _, _, .wRec code result step tree, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with code reference canonical agreement,
          adapt_rename_type_with result reference canonical agreement,
          adapt_rename_term_with step reference canonical agreement,
          adapt_rename_term_with tree reference canonical agreement]

  theorem adapt_rename_relationArguments_with
      {signature : ReferenceSignature} {arity : Nat} :
      {source target : Nat} →
      (value : ReferenceRelationArguments signature source arity) →
      (reference : ReferenceRenaming source target) →
      (canonical : K1pRenaming source target) →
      ((index : Fin source) → reference index = canonical index) →
      adaptRelationArguments (value.rename reference) =
        (adaptRelationArguments value).rename canonical
    | _, _, .nil, _, _, _ => rfl
    | _, _, .cons domain term tail, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_term_with term reference canonical agreement,
          adapt_rename_relationArguments_with tail reference canonical agreement]

  theorem adapt_rename_polynomial_with {signature : ReferenceSignature} :
      {source target : Nat} →
      (value : ReferencePolynomial signature source) →
      (reference : ReferenceRenaming source target) →
      (canonical : K1pRenaming source target) →
      ((index : Fin source) → reference index = canonical index) →
      adaptPolynomial (value.rename reference) =
        (adaptPolynomial value).rename canonical
    | _, _, .constant type, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with type reference canonical agreement]
    | _, _, .recursive, _, _, _ => rfl
    | _, _, .sum left right, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_polynomial_with left reference canonical agreement,
          adapt_rename_polynomial_with right reference canonical agreement]
    | _, _, .product domain body, reference, canonical, agreement => by
        dsimp only [ReferenceType.rename, ReferenceTerm.rename, ReferenceRelationArguments.rename, ReferencePolynomial.rename, K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_rename_type_with domain reference canonical agreement,
          adapt_rename_polynomial_with body reference.lift canonical.lift
            (renamingLift_agrees reference canonical agreement)]
end

theorem adapt_rename_type {signature : ReferenceSignature} {source target : Nat}
    (value : ReferenceType signature source)
    (rho : ReferenceRenaming source target) :
    adaptType (value.rename rho) = (adaptType value).rename rho :=
  adapt_rename_type_with value rho rho (fun _ => rfl)

theorem adapt_rename_term {signature : ReferenceSignature} {source target : Nat}
    (value : ReferenceTerm signature source)
    (rho : ReferenceRenaming source target) :
    adaptTerm (value.rename rho) = (adaptTerm value).rename rho :=
  adapt_rename_term_with value rho rho (fun _ => rfl)

theorem adapt_rename_relationArguments
    {signature : ReferenceSignature} {source target arity : Nat}
    (value : ReferenceRelationArguments signature source arity)
    (rho : ReferenceRenaming source target) :
    adaptRelationArguments (value.rename rho) =
      (adaptRelationArguments value).rename rho :=
  adapt_rename_relationArguments_with value rho rho (fun _ => rfl)

theorem adapt_rename_polynomial
    {signature : ReferenceSignature} {source target : Nat}
    (value : ReferencePolynomial signature source)
    (rho : ReferenceRenaming source target) :
    adaptPolynomial (value.rename rho) =
      (adaptPolynomial value).rename rho :=
  adapt_rename_polynomial_with value rho rho (fun _ => rfl)

theorem adapt_weaken_type
    {signature : ReferenceSignature} {scope : Nat}
    (value : ReferenceType signature scope) :
    adaptType (value.rename (ReferenceRenaming.weaken scope)) =
      (adaptType value).rename (K1pRenaming.weaken scope) :=
  adapt_rename_type_with value (ReferenceRenaming.weaken scope)
    (K1pRenaming.weaken scope) (fun _ => rfl)

theorem adapt_weaken_term
    {signature : ReferenceSignature} {scope : Nat}
    (value : ReferenceTerm signature scope) :
    adaptTerm (value.rename (ReferenceRenaming.weaken scope)) =
      (adaptTerm value).rename (K1pRenaming.weaken scope) :=
  adapt_rename_term_with value (ReferenceRenaming.weaken scope)
    (K1pRenaming.weaken scope) (fun _ => rfl)

theorem adapt_weaken_polynomial
    {signature : ReferenceSignature} {scope : Nat}
    (value : ReferencePolynomial signature scope) :
    adaptPolynomial (value.rename (ReferenceRenaming.weaken scope)) =
      (adaptPolynomial value).rename (K1pRenaming.weaken scope) :=
  adapt_rename_polynomial_with value (ReferenceRenaming.weaken scope)
    (K1pRenaming.weaken scope) (fun _ => rfl)

theorem adaptedType_referenceWeaken_eq_k1pWeaken
    {signature : ReferenceSignature} {scope : Nat}
    (value : ReferenceType signature scope) :
    (adaptType value).rename (ReferenceRenaming.weaken scope) =
      (adaptType value).rename (K1pRenaming.weaken scope) :=
  (adapt_rename_type value (ReferenceRenaming.weaken scope)).symm.trans
    (adapt_weaken_type value)

theorem adaptedTerm_referenceWeaken_eq_k1pWeaken
    {signature : ReferenceSignature} {scope : Nat}
    (value : ReferenceTerm signature scope) :
    (adaptTerm value).rename (ReferenceRenaming.weaken scope) =
      (adaptTerm value).rename (K1pRenaming.weaken scope) :=
  (adapt_rename_term value (ReferenceRenaming.weaken scope)).symm.trans
    (adapt_weaken_term value)

theorem adaptedPolynomial_referenceWeaken_eq_k1pWeaken
    {signature : ReferenceSignature} {scope : Nat}
    (value : ReferencePolynomial signature scope) :
    (adaptPolynomial value).rename (ReferenceRenaming.weaken scope) =
      (adaptPolynomial value).rename (K1pRenaming.weaken scope) :=
  (adapt_rename_polynomial value (ReferenceRenaming.weaken scope)).symm.trans
    (adapt_weaken_polynomial value)

def adaptSubstitution {signature : ReferenceSignature} {source target : Nat}
    (substitution : ReferenceSubstitution signature source target) :
    K1pSubstitution (adaptSignature signature) source target :=
  fun index => adaptTerm (substitution index)

theorem substitutionLift_agrees
    {signature : ReferenceSignature} {source target : Nat}
    (reference : ReferenceSubstitution signature source target)
    (canonical : K1pSubstitution (adaptSignature signature) source target)
    (agreement : (index : Fin source) →
      adaptTerm (reference index) = canonical index) :
    (index : Fin (source + 1)) →
      adaptTerm (ReferenceSubstitution.lift reference index) =
        K1pSubstitution.lift canonical index
  | ⟨0, _⟩ => rfl
  | ⟨position + 1, bound⟩ => by
      change adaptTerm
          ((reference ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
            (ReferenceRenaming.weaken target)) =
        (canonical ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
          (K1pRenaming.weaken target)
      rw [adapt_rename_term]
      exact congrArg
        (fun term => term.rename (K1pRenaming.weaken target))
        (agreement ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

mutual
  theorem adapt_substitute_type_with {signature : ReferenceSignature} :
      {source target : Nat} → (value : ReferenceType signature source) →
      (reference : ReferenceSubstitution signature source target) →
      (canonical : K1pSubstitution (adaptSignature signature) source target) →
      ((index : Fin source) → adaptTerm (reference index) = canonical index) →
      adaptType (value.substitute reference) =
        (adaptType value).substitute canonical
    | _, _, .empty, _, _, _ => rfl
    | _, _, .unit, _, _, _ => rfl
    | _, _, .pi domain codomain, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_type_with codomain reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
    | _, _, .sigma domain codomain, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_type_with codomain reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
    | _, _, .sum left right, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with left reference canonical agreement,
          adapt_substitute_type_with right reference canonical agreement]
    | _, _, .identity type left right, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with type reference canonical agreement,
          adapt_substitute_term_with left reference canonical agreement,
          adapt_substitute_term_with right reference canonical agreement]
    | _, _, .relation symbol arguments, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        apply congrArg
        exact adapt_substitute_relationArguments_with arguments reference canonical
          agreement
    | _, _, .w code, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with code reference canonical agreement]

  theorem adapt_substitute_term_with {signature : ReferenceSignature} :
      {source target : Nat} → (value : ReferenceTerm signature source) →
      (reference : ReferenceSubstitution signature source target) →
      (canonical : K1pSubstitution (adaptSignature signature) source target) →
      ((index : Fin source) → adaptTerm (reference index) = canonical index) →
      adaptTerm (value.substitute reference) =
        (adaptTerm value).substitute canonical
    | _, _, .variable index, reference, canonical, agreement => agreement index
    | _, _, .emptyElim result absurd, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with result reference canonical agreement,
          adapt_substitute_term_with absurd reference canonical agreement]
    | _, _, .unitIntro, _, _, _ => rfl
    | _, _, .unitElim result case scrutinee,
        reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute,
          K1pRawType.substitute, K1pRawTerm.substitute, adaptType, adaptTerm]
        rw [adapt_substitute_type_with result reference canonical agreement,
          adapt_substitute_term_with case reference canonical agreement,
          adapt_substitute_term_with scrutinee reference canonical agreement]
    | _, _, .abstraction domain body, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_term_with body reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
    | _, _, .application function argument, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with function reference canonical agreement,
          adapt_substitute_term_with argument reference canonical agreement]
    | _, _, .pair first second, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with first reference canonical agreement,
          adapt_substitute_term_with second reference canonical agreement]
    | _, _, .first pair, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with pair reference canonical agreement]
    | _, _, .second pair, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with pair reference canonical agreement]
    | _, _, .left right value, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with right reference canonical agreement,
          adapt_substitute_term_with value reference canonical agreement]
    | _, _, .right left value, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with left reference canonical agreement,
          adapt_substitute_term_with value reference canonical agreement]
    | _, _, .sumElim result scrutinee leftCase rightCase,
        reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with result reference canonical agreement,
          adapt_substitute_term_with scrutinee reference canonical agreement,
          adapt_substitute_term_with leftCase reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement),
          adapt_substitute_term_with rightCase reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
    | _, _, .refl value, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_term_with value reference canonical agreement]
    | _, _, .identityElim motive reflexiveCase left right proof,
        reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with motive reference.lift.lift
          canonical.lift.lift
          (substitutionLift_agrees reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)),
          adapt_substitute_term_with reflexiveCase reference canonical agreement,
          adapt_substitute_term_with left reference canonical agreement,
          adapt_substitute_term_with right reference canonical agreement,
          adapt_substitute_term_with proof reference canonical agreement]
    | _, _, .wSup code layer, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with code reference canonical agreement,
          adapt_substitute_term_with layer reference canonical agreement]
    | _, _, .polynomialMap code source target function layer,
        reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with code reference canonical agreement,
          adapt_substitute_type_with source reference canonical agreement,
          adapt_substitute_type_with target reference canonical agreement,
          adapt_substitute_term_with function reference canonical agreement,
          adapt_substitute_term_with layer reference canonical agreement]
    | _, _, .wRec code result step tree, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with code reference canonical agreement,
          adapt_substitute_type_with result reference canonical agreement,
          adapt_substitute_term_with step reference canonical agreement,
          adapt_substitute_term_with tree reference canonical agreement]

  theorem adapt_substitute_relationArguments_with
      {signature : ReferenceSignature} {arity : Nat} :
      {source target : Nat} →
      (value : ReferenceRelationArguments signature source arity) →
      (reference : ReferenceSubstitution signature source target) →
      (canonical : K1pSubstitution (adaptSignature signature) source target) →
      ((index : Fin source) → adaptTerm (reference index) = canonical index) →
      adaptRelationArguments (value.substitute reference) =
        (adaptRelationArguments value).substitute canonical
    | _, _, .nil, _, _, _ => rfl
    | _, _, .cons domain term tail, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_term_with term reference canonical agreement,
          adapt_substitute_relationArguments_with tail reference canonical
            agreement]

  theorem adapt_substitute_polynomial_with {signature : ReferenceSignature} :
      {source target : Nat} →
      (value : ReferencePolynomial signature source) →
      (reference : ReferenceSubstitution signature source target) →
      (canonical : K1pSubstitution (adaptSignature signature) source target) →
      ((index : Fin source) → adaptTerm (reference index) = canonical index) →
      adaptPolynomial (value.substitute reference) =
        (adaptPolynomial value).substitute canonical
    | _, _, .constant type, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with type reference canonical agreement]
    | _, _, .recursive, _, _, _ => rfl
    | _, _, .sum left right, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_polynomial_with left reference canonical agreement,
          adapt_substitute_polynomial_with right reference canonical agreement]
    | _, _, .product domain body, reference, canonical, agreement => by
        dsimp only [ReferenceType.substitute, ReferenceTerm.substitute, ReferenceRelationArguments.substitute, ReferencePolynomial.substitute, K1pRawType.substitute, K1pRawTerm.substitute, K1pRelationArguments.substitute, K1pPolynomialCode.substitute, adaptType, adaptTerm, adaptRelationArguments, adaptPolynomial]
        rw [adapt_substitute_type_with domain reference canonical agreement,
          adapt_substitute_polynomial_with body reference.lift canonical.lift
            (substitutionLift_agrees reference canonical agreement)]
end

theorem adapt_substitute_type
    {signature : ReferenceSignature} {source target : Nat}
    (value : ReferenceType signature source)
    (substitution : ReferenceSubstitution signature source target) :
    adaptType (value.substitute substitution) =
      (adaptType value).substitute (adaptSubstitution substitution) :=
  adapt_substitute_type_with value substitution (adaptSubstitution substitution)
    (fun _ => rfl)

theorem adapt_substitute_term
    {signature : ReferenceSignature} {source target : Nat}
    (value : ReferenceTerm signature source)
    (substitution : ReferenceSubstitution signature source target) :
    adaptTerm (value.substitute substitution) =
      (adaptTerm value).substitute (adaptSubstitution substitution) :=
  adapt_substitute_term_with value substitution (adaptSubstitution substitution)
    (fun _ => rfl)

theorem adapt_substitute_relationArguments
    {signature : ReferenceSignature} {source target arity : Nat}
    (value : ReferenceRelationArguments signature source arity)
    (substitution : ReferenceSubstitution signature source target) :
    adaptRelationArguments (value.substitute substitution) =
      (adaptRelationArguments value).substitute
        (adaptSubstitution substitution) :=
  adapt_substitute_relationArguments_with value substitution
    (adaptSubstitution substitution) (fun _ => rfl)

theorem adapt_substitute_polynomial
    {signature : ReferenceSignature} {source target : Nat}
    (value : ReferencePolynomial signature source)
    (substitution : ReferenceSubstitution signature source target) :
    adaptPolynomial (value.substitute substitution) =
      (adaptPolynomial value).substitute (adaptSubstitution substitution) :=
  adapt_substitute_polynomial_with value substitution
    (adaptSubstitution substitution) (fun _ => rfl)

theorem instantiateSubstitution_agrees
    {signature : ReferenceSignature} {scope : Nat}
    (value : ReferenceTerm signature scope) :
    (index : Fin (scope + 1)) →
      adaptTerm (ReferenceSubstitution.instantiate value index) =
        K1pSubstitution.instantiate (adaptTerm value) index
  | ⟨0, _⟩ => rfl
  | ⟨_position + 1, _⟩ => rfl

theorem instantiateTwoSubstitution_agrees
    {signature : ReferenceSignature} {scope : Nat}
    (previous newest : ReferenceTerm signature scope) :
    (index : Fin (scope + 2)) →
      adaptTerm
          (ReferenceSubstitution.instantiateTwo previous newest index) =
        K1pSubstitution.instantiateTwo (adaptTerm previous)
          (adaptTerm newest) index
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨_position + 2, _⟩ => rfl

@[simp] theorem adapt_instantiate_type
    {signature : ReferenceSignature} {scope : Nat}
    (body : ReferenceType signature (scope + 1))
    (value : ReferenceTerm signature scope) :
    adaptType (body.instantiate value) =
      (adaptType body).instantiate (adaptTerm value) := by
  unfold ReferenceType.instantiate K1pRawType.instantiate
  exact adapt_substitute_type_with body
    (ReferenceSubstitution.instantiate value)
    (K1pSubstitution.instantiate (adaptTerm value))
    (instantiateSubstitution_agrees value)

@[simp] theorem adapt_instantiate_term
    {signature : ReferenceSignature} {scope : Nat}
    (body : ReferenceTerm signature (scope + 1))
    (value : ReferenceTerm signature scope) :
    adaptTerm (body.instantiate value) =
      (adaptTerm body).instantiate (adaptTerm value) := by
  unfold ReferenceTerm.instantiate K1pRawTerm.instantiate
  exact adapt_substitute_term_with body
    (ReferenceSubstitution.instantiate value)
    (K1pSubstitution.instantiate (adaptTerm value))
    (instantiateSubstitution_agrees value)

@[simp] theorem adapt_instantiateTwo_type
    {signature : ReferenceSignature} {scope : Nat}
    (body : ReferenceType signature (scope + 2))
    (previous newest : ReferenceTerm signature scope) :
    adaptType (body.instantiateTwo previous newest) =
      (adaptType body).instantiateTwo (adaptTerm previous) (adaptTerm newest) := by
  unfold ReferenceType.instantiateTwo K1pRawType.instantiateTwo
  exact adapt_substitute_type_with body
    (ReferenceSubstitution.instantiateTwo previous newest)
    (K1pSubstitution.instantiateTwo (adaptTerm previous) (adaptTerm newest))
    (instantiateTwoSubstitution_agrees previous newest)

theorem adapt_polynomial_action
    {signature : ReferenceSignature} {scope : Nat} :
    (code : ReferencePolynomial signature scope) →
    (carrier : ReferenceType signature scope) →
    adaptType (code.action carrier) =
      (adaptPolynomial code).action (adaptType carrier)
  | .constant _, _ => rfl
  | .recursive, _ => rfl
  | .sum left right, carrier => by
      dsimp only [ReferencePolynomial.action, K1pPolynomialCode.action,
        adaptType, adaptPolynomial]
      rw [adapt_polynomial_action left carrier,
        adapt_polynomial_action right carrier]
  | .product domain body, carrier => by
      dsimp only [ReferencePolynomial.action, K1pPolynomialCode.action,
        adaptType, adaptPolynomial]
      rw [adapt_polynomial_action body
        (carrier.rename (ReferenceRenaming.weaken scope)),
        adapt_rename_type_with carrier (ReferenceRenaming.weaken scope)
          (K1pRenaming.weaken scope) (fun _ => rfl)]

@[simp] theorem adapt_context_append
    {signature : ReferenceSignature} {scope : Nat}
    (context : ReferenceContext signature scope)
    (type : ReferenceType signature scope) :
    adaptContext (context.append type) =
      (adaptContext context).append (adaptType type) := rfl

theorem adapt_context_lookup
    {signature : ReferenceSignature} :
    {scope : Nat} → (context : ReferenceContext signature scope) →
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
            ((ReferenceContext.lookup prior previous).rename
              (ReferenceRenaming.weaken scope)) =
            (adaptType (ReferenceContext.lookup prior previous)).rename
              (K1pRenaming.weaken scope) :=
          adapt_weaken_type (ReferenceContext.lookup prior previous)
        _ =
            (K1pContext.lookup (adaptContext prior) previous).rename
              (K1pRenaming.weaken scope) :=
          congrArg (fun value => value.rename (K1pRenaming.weaken scope))
            (adapt_context_lookup prior previous)

theorem adapt_identityMotiveContext
    {signature : ReferenceSignature} {scope : Nat}
    (context : ReferenceContext signature scope)
    (domain : ReferenceType signature scope)
    (left : ReferenceTerm signature scope) :
    adaptContext
        (ReferenceRuleSupport.identityMotiveContext context domain left) =
      K1pRuleSupport.identityMotiveContext (adaptContext context)
        (adaptType domain) (adaptTerm left) := by
  unfold ReferenceRuleSupport.identityMotiveContext
    K1pRuleSupport.identityMotiveContext
  rw [adapt_context_append, adapt_context_append]
  dsimp only [adaptType, adaptTerm]
  rw [adapt_weaken_type domain, adapt_weaken_term left]

theorem adapt_polynomialProductMapResult
    {signature : ReferenceSignature} {scope : Nat}
    (domain : ReferenceType signature scope)
    (body : ReferencePolynomial signature (scope + 1))
    (source target : ReferenceType signature scope)
    (function layer : ReferenceTerm signature scope) :
    adaptTerm
        (ReferenceRuleSupport.polynomialProductMapResult
          domain body source target function layer) =
      K1pRuleSupport.polynomialProductMapResult
        (adaptType domain) (adaptPolynomial body)
        (adaptType source) (adaptType target)
        (adaptTerm function) (adaptTerm layer) := by
  unfold ReferenceRuleSupport.polynomialProductMapResult
    K1pRuleSupport.polynomialProductMapResult
  dsimp only [adaptTerm, adaptType, adaptPolynomial]
  rw [adapt_weaken_type source, adapt_weaken_type target,
    adapt_weaken_term function, adapt_weaken_term layer]

theorem adapt_formationPremises
    {signature : ReferenceSignature} {scope : Nat} :
    {arity : Nat} →
    (arguments : ReferenceRelationArguments signature scope arity) →
    (context : ReferenceContext signature scope) →
    (arguments.formationPremises context).map adaptJudgment =
      (adaptRelationArguments arguments).formationPremises
        (adaptContext context)
  | _, .nil, _ => rfl
  | _, .cons domain term tail, context => by
      dsimp only [ReferenceRelationArguments.formationPremises,
        K1pRelationArguments.formationPremises, List.map, adaptJudgment,
        adaptRelationArguments]
      rw [adapt_formationPremises tail context]

theorem adaptRuleCode_premises {signature : ReferenceSignature}
    (code : ReferenceRuleCode signature) :
    code.premises.map adaptJudgment = (adaptRuleCode code).premises := by
  cases code <;>
    dsimp only [ReferenceRuleCode.premises, K1pRuleCode.premises,
      ReferenceRuleCode.formationPrefix, K1pRuleCode.formationPrefix,
      ReferenceRuleCode.specificPremises, K1pRuleCode.specificPremises,
      adaptRuleCode, adaptJudgment, adaptType, adaptTerm,
      adaptRelationArguments, adaptPolynomial, adaptContext,
      List.map, List.append,
      ReferenceRuleSupport.identityReflexiveType,
      K1pRuleSupport.identityReflexiveType,
      ReferenceRuleSupport.identityResultType,
      K1pRuleSupport.identityResultType,
      ReferenceRuleSupport.wRecursiveFunction,
      K1pRuleSupport.wRecursiveFunction]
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
      | rw [adaptedType_referenceWeaken_eq_k1pWeaken]
      | rw [adaptedTerm_referenceWeaken_eq_k1pWeaken]
      | rw [adaptedPolynomial_referenceWeaken_eq_k1pWeaken]
      | rw [adapt_substitute_type]
      | rw [adapt_substitute_term]
      | rw [adapt_instantiate_type]
      | rw [adapt_instantiate_term]
      | rw [adapt_instantiateTwo_type]
      | rw [adapt_polynomial_action]
      | rw [adapt_polynomialProductMapResult]
    all_goals rfl

theorem adaptRuleCode_conclusion {signature : ReferenceSignature}
    (code : ReferenceRuleCode signature) :
    adaptJudgment code.conclusion = (adaptRuleCode code).conclusion := by
  cases code <;>
    dsimp only [ReferenceRuleCode.conclusion, K1pRuleCode.conclusion,
      adaptRuleCode, adaptJudgment, adaptType, adaptTerm,
      adaptRelationArguments, adaptPolynomial, adaptContext,
      ReferenceRuleSupport.identityReflexiveType,
      K1pRuleSupport.identityReflexiveType,
      ReferenceRuleSupport.identityResultType,
      K1pRuleSupport.identityResultType,
      ReferenceRuleSupport.wRecursiveFunction,
      K1pRuleSupport.wRecursiveFunction]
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
      | rw [adaptedType_referenceWeaken_eq_k1pWeaken]
      | rw [adaptedTerm_referenceWeaken_eq_k1pWeaken]
      | rw [adaptedPolynomial_referenceWeaken_eq_k1pWeaken]
      | rw [adapt_substitute_type]
      | rw [adapt_substitute_term]
      | rw [adapt_instantiate_type]
      | rw [adapt_instantiate_term]
      | rw [adapt_instantiateTwo_type]
      | rw [adapt_polynomial_action]
      | rw [adapt_polynomialProductMapResult]
    all_goals rfl

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adapt_rename_type
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.map_append_exact
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adapt_substitute_type
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adapt_polynomial_action
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adapt_polynomialProductMapResult
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptRuleCode_premises
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptRuleCode_conclusion
/- AXIOM_AUDIT_END -/
