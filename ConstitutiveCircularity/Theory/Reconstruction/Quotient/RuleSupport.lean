import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Judgment

/-!
# Calculated support types for quotient rules

The map, relation-respect, eliminator result and factorization-commutation
types are computed from the selected presentation.  Raw terms and rule codes
cannot receive competing annotations for these obligations.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Weaken a type by one freshly bound head variable. -/
def k1qLiftType
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (type : K1qRawType signature scope) :
    K1qRawType signature (scope + 1) :=
  type.rename (K1qRenaming.weaken scope)

/-- Weaken a term by one freshly bound head variable. -/
def k1qLiftTerm
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (term : K1qRawTerm signature scope) :
    K1qRawTerm signature (scope + 1) :=
  term.rename (K1qRenaming.weaken scope)

theorem k1qInstantiate_afterWeaken_pointwise
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (value : K1qRawTerm signature scope)
    (index : Fin scope) :
    K1qSubstitution.precomposeRenaming (K1qRenaming.weaken scope)
        (K1qSubstitution.instantiate value) index =
      K1qSubstitution.identity signature scope index := by
  rcases index with ⟨position, bound⟩
  rfl

/-- Instantiating a weakened non-dependent type returns the exact original
type. -/
theorem k1qLiftType_instantiate
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (type : K1qRawType signature scope)
    (value : K1qRawTerm signature scope) :
    (k1qLiftType type).instantiate value = type := by
  unfold k1qLiftType K1qRawType.instantiate
  rw [type.substitute_afterRenaming]
  rw [type.substitute_congr _ (K1qSubstitution.identity signature scope)
    (k1qInstantiate_afterWeaken_pointwise value)]
  exact type.substitute_identity

/-- Weaken a type through three new head variables. -/
def k1qLiftTypeThree
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (type : K1qRawType signature scope) :
    K1qRawType signature (scope + 3) :=
  k1qLiftType (k1qLiftType (k1qLiftType type))

/-- Weaken a term through three new head variables. -/
def k1qLiftTermThree
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (term : K1qRawTerm signature scope) :
    K1qRawTerm signature (scope + 3) :=
  k1qLiftTerm (k1qLiftTerm (k1qLiftTerm term))

/-- A fixed ternary-scope term can be widened by ambient variables at the
tail without changing its three head indices. -/
def k1qWidenTernaryTerm
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    (term : K1qRawTerm signature 3) :
    (scope : Nat) → K1qRawTerm signature (scope + 3)
  | 0 => term
  | scope + 1 =>
      (k1qWidenTernaryTerm term scope).rename Fin.castSucc

/-- Left source variable under left, right and relation-witness binders. -/
def k1qLeftUnderRelation
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (scope : Nat) : K1qRawTerm signature (scope + 3) :=
  k1qWidenTernaryTerm
    (.variable ⟨2, Nat.lt_succ_self 2⟩) scope

/-- Right source variable under left, right and relation-witness binders. -/
def k1qRightUnderRelation
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (scope : Nat) : K1qRawTerm signature (scope + 3) :=
  k1qWidenTernaryTerm
    (.variable ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) scope

/-- Non-dependent map type `source → result`. -/
def quotientMapType
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    {scope : Nat}
    (result : K1qRawType signature scope) : K1qRawType signature scope :=
  .pi (k1qPresentationSource signature symbol scope) (k1qLiftType result)

/-- Exact type saying that `map` transports every relation witness to an
internal identity between its two images. -/
def quotientRespectsType
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    {scope : Nat}
    (result : K1qRawType signature scope)
    (map : K1qRawTerm signature scope) : K1qRawType signature scope :=
  let source := k1qPresentationSource signature symbol scope
  let related := k1qPresentationRelated signature symbol scope
  let resultAtThree := k1qLiftTypeThree result
  let mapAtThree := k1qLiftTermThree map
  let leftImage :=
    K1qRawTerm.application mapAtThree
      (k1qLeftUnderRelation signature scope)
  let rightImage :=
    K1qRawTerm.application mapAtThree
      (k1qRightUnderRelation signature scope)
  .pi source (.pi (k1qLiftType source)
    (.pi related (.identity resultAtThree leftImage rightImage)))

/-- The eliminator is non-dependent, hence its calculated result type is the
received result type.  The additional arguments identify the exact term whose
typing rule uses this calculation. -/
def quotientEliminatorResultType
    {base : ReconstructibleTheory}
    (_signature : K1qSignature base)
    (_symbol : Fin _signature.presentationCount)
    {scope : Nat}
    (result : K1qRawType _signature scope)
    (_map _quotient : K1qRawTerm _signature scope) :
    K1qRawType _signature scope :=
  result

/-- Type asserting that a candidate on normal forms commutes pointwise with
the received source map. -/
def quotientFactorizationCommutesType
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    {scope : Nat}
    (result : K1qRawType signature scope)
    (map candidate : K1qRawTerm signature scope) :
    K1qRawType signature scope :=
  let source := k1qPresentationSource signature symbol scope
  let resultAtOne := k1qLiftType result
  let sourceValue : K1qRawTerm signature (scope + 1) :=
    .variable ⟨0, Nat.zero_lt_succ scope⟩
  let mapAtOne := k1qLiftTerm map
  let candidateAtOne := k1qLiftTerm candidate
  let normalizeAtOne :=
    k1qLiftTerm (k1qPresentationNormalize signature symbol scope)
  let normalized := K1qRawTerm.application normalizeAtOne sourceValue
  let candidateValue := K1qRawTerm.application candidateAtOne normalized
  let mapValue := K1qRawTerm.application mapAtOne sourceValue
  .pi source (.identity resultAtOne candidateValue mapValue)

/-- Non-dependent candidate type `normal → result`. -/
def quotientFactorizationCandidateType
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    {scope : Nat}
    (result : K1qRawType signature scope) : K1qRawType signature scope :=
  .pi (k1qPresentationNormal signature symbol scope) (k1qLiftType result)

/-- Canonical value of the factorization at one normal form. -/
def quotientCanonicalFactorizationValue
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    {scope : Nat}
    (map normal : K1qRawTerm signature scope) : K1qRawTerm signature scope :=
  .application map
    (.application (k1qPresentationRepresentative signature symbol scope) normal)

/-- Explicit internal witness used by beta on a quotient class.  Its relation
witness is produced by `representativeNormalizes` and
`sameNormalRelates`, then consumed by the received `respects` term. -/
def quotientClassBetaProof
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    {scope : Nat}
    (respects source : K1qRawTerm signature scope) :
    K1qRawTerm signature scope :=
  let normalized := .application
    (k1qPresentationNormalize signature symbol scope) source
  let representative := .application
    (k1qPresentationRepresentative signature symbol scope) normalized
  let representativeNormalizes := .application
    (k1qPresentationRepresentativeNormalizes signature symbol scope)
    normalized
  let related := .application
    (.application
      (.application
        (k1qPresentationSameNormalRelates signature symbol scope)
        representative)
      source)
    representativeNormalizes
  .application (.application (.application respects representative) source)
    related

/-- Motive transporting pointwise commutation from
`normalize (representative normal)` to `normal`. -/
def quotientFactorizationUniquenessMotive
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    {scope : Nat}
    (result : K1qRawType signature scope)
    (map candidate normal : K1qRawTerm signature scope) :
    K1qRawType signature (scope + 2) :=
  let resultAtTwo := k1qLiftType (k1qLiftType result)
  let candidateAtTwo := k1qLiftTerm (k1qLiftTerm candidate)
  let endpoint : K1qRawTerm signature (scope + 2) :=
    .variable ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩
  let canonicalAtTwo := k1qLiftTerm (k1qLiftTerm
    (quotientCanonicalFactorizationValue signature symbol map normal))
  .identity resultAtTwo (.application candidateAtTwo endpoint)
    canonicalAtTwo

/-- Explicit `J`-term proving pointwise uniqueness of a candidate
factorization.  The reflexive branch is the received commutation witness at
the canonical representative; the path is the retained right-inverse law. -/
def quotientFactorizationUniqueProof
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    {scope : Nat}
    (result : K1qRawType signature scope)
    (map candidate commutes normal : K1qRawTerm signature scope) :
    K1qRawTerm signature scope :=
  let representative := .application
    (k1qPresentationRepresentative signature symbol scope) normal
  let normalizedRepresentative := .application
    (k1qPresentationNormalize signature symbol scope) representative
  let representativeNormalizes := .application
    (k1qPresentationRepresentativeNormalizes signature symbol scope) normal
  let commutesAtRepresentative := .application commutes representative
  .identityElim
    (quotientFactorizationUniquenessMotive signature symbol result map
      candidate normal)
    commutesAtRepresentative
    normalizedRepresentative normal representativeNormalizes

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLiftType
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLiftTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qInstantiate_afterWeaken_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLiftType_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLiftTypeThree
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLiftTermThree
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWidenTernaryTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLeftUnderRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qRightUnderRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientMapType
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientRespectsType
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientEliminatorResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientFactorizationCommutesType
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientFactorizationCandidateType
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientCanonicalFactorizationValue
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientClassBetaProof
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientFactorizationUniquenessMotive
#print axioms ConstitutiveSearch.TheoryReconstruction.quotientFactorizationUniqueProof
/- AXIOM_AUDIT_END -/
