import ConstitutiveCircularity.Theory.Reconstruction.ReconstructibleTheory

/-!
# Closed internal presentations for effective quotients

Every operation and law is a closed `K1p` term accompanied by the derivation
of its exact calculated type.  The binary relation is formed in the canonical
two-variable context: de Bruijn index one is the left source and index zero is
the right source.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Transport a closed type into a received scope by repeated weakening. -/
def k1qWeakenClosedType
    {signature : K1pBindingSignature}
    (type : K1pRawType signature 0) :
    (scope : Nat) → K1pRawType signature scope
  | 0 => type
  | scope + 1 =>
      (k1qWeakenClosedType type scope).rename (K1pRenaming.weaken scope)

/-- Transport a closed term into a received scope by repeated weakening. -/
def k1qWeakenClosedTerm
    {signature : K1pBindingSignature}
    (term : K1pRawTerm signature 0) :
    (scope : Nat) → K1pRawTerm signature scope
  | 0 => term
  | scope + 1 =>
      (k1qWeakenClosedTerm term scope).rename (K1pRenaming.weaken scope)

/-- Non-dependent function type between two closed `K1p` types. -/
def k1qClosedFunctionType
    {signature : K1pBindingSignature}
    (source target : K1pRawType signature 0) :
    K1pRawType signature 0 :=
  .pi source (k1qWeakenClosedType target 1)

/-- Context in which the exact binary relation is declared. -/
def k1qRelatedContext
    {signature : K1pBindingSignature}
    (source : K1pRawType signature 0) : K1pContext signature 2 :=
  (K1pContext.empty.append source).append
    (source.rename (K1pRenaming.weaken 0))

/-- The left source at scope two, using de Bruijn index one. -/
def k1qLeftAtTwo
    (signature : K1pBindingSignature) : K1pRawTerm signature 2 :=
  .variable ⟨1, Nat.lt_succ_self 1⟩

/-- The right source at scope two, using de Bruijn index zero. -/
def k1qRightAtTwo
    (signature : K1pBindingSignature) : K1pRawTerm signature 2 :=
  .variable ⟨0, Nat.zero_lt_succ 1⟩

/-- The retained left source after binding one additional witness. -/
def k1qLeftAtThree
    (signature : K1pBindingSignature) : K1pRawTerm signature 3 :=
  .variable ⟨2, Nat.lt_succ_self 2⟩

/-- The retained right source after binding one additional witness. -/
def k1qRightAtThree
    (signature : K1pBindingSignature) : K1pRawTerm signature 3 :=
  .variable ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩

/-- Type of `normalize (representative normal) = normal`. -/
def k1qRepresentativeNormalizesType
    {signature : K1pBindingSignature}
    (_source normal : K1pRawType signature 0)
    (normalize representative : K1pRawTerm signature 0) :
    K1pRawType signature 0 :=
  let normalAtOne := k1qWeakenClosedType normal 1
  let normalValue : K1pRawTerm signature 1 :=
    .variable ⟨0, Nat.zero_lt_succ 0⟩
  let represented := .application
    (k1qWeakenClosedTerm representative 1) normalValue
  let normalized := .application
    (k1qWeakenClosedTerm normalize 1) represented
  .pi normal (.identity normalAtOne normalized normalValue)

/-- Type of relation correction into equality of normal forms. -/
def k1qRelatedNormalizesType
    {signature : K1pBindingSignature}
    (source normal : K1pRawType signature 0)
    (related : K1pRawType signature 2)
    (normalize : K1pRawTerm signature 0) :
    K1pRawType signature 0 :=
  let sourceAtOne := k1qWeakenClosedType source 1
  let normalAtThree := k1qWeakenClosedType normal 3
  let normalizeAtThree := k1qWeakenClosedTerm normalize 3
  let leftNormal := .application normalizeAtThree (k1qLeftAtThree signature)
  let rightNormal := .application normalizeAtThree (k1qRightAtThree signature)
  .pi source (.pi sourceAtOne
    (.pi related (.identity normalAtThree leftNormal rightNormal)))

/-- Type of completeness: equality of normal forms produces a relation
witness. -/
def k1qSameNormalRelatesType
    {signature : K1pBindingSignature}
    (source normal : K1pRawType signature 0)
    (related : K1pRawType signature 2)
    (normalize : K1pRawTerm signature 0) :
    K1pRawType signature 0 :=
  let sourceAtOne := k1qWeakenClosedType source 1
  let normalAtTwo := k1qWeakenClosedType normal 2
  let normalizeAtTwo := k1qWeakenClosedTerm normalize 2
  let leftNormal := .application normalizeAtTwo (k1qLeftAtTwo signature)
  let rightNormal := .application normalizeAtTwo (k1qRightAtTwo signature)
  let sameNormal := .identity normalAtTwo leftNormal rightNormal
  .pi source (.pi sourceAtOne
    (.pi sameNormal (related.rename (K1pRenaming.weaken 2))))

/-- A finite quotient symbol is backed by a fully typed closed presentation
in the already closed base theory. -/
structure K1qClosedPresentation (base : ReconstructibleTheory) : Type where
  source : K1pRawType base.signature 0
  normal : K1pRawType base.signature 0
  related : K1pRawType base.signature 2
  normalize : K1pRawTerm base.signature 0
  representative : K1pRawTerm base.signature 0
  representativeNormalizes : K1pRawTerm base.signature 0
  relatedNormalizes : K1pRawTerm base.signature 0
  sameNormalRelates : K1pRawTerm base.signature 0
  sourceFormation : K1pChecking.Derivation base.signature
    (.wellFormedType .empty source)
  normalFormation : K1pChecking.Derivation base.signature
    (.wellFormedType .empty normal)
  relatedFormation : K1pChecking.Derivation base.signature
    (.wellFormedType (k1qRelatedContext source) related)
  normalizeTyping : K1pChecking.Derivation base.signature
    (.hasType .empty normalize (k1qClosedFunctionType source normal))
  representativeTyping : K1pChecking.Derivation base.signature
    (.hasType .empty representative (k1qClosedFunctionType normal source))
  representativeNormalizesTyping : K1pChecking.Derivation base.signature
    (.hasType .empty representativeNormalizes
      (k1qRepresentativeNormalizesType source normal normalize representative))
  relatedNormalizesTyping : K1pChecking.Derivation base.signature
    (.hasType .empty relatedNormalizes
      (k1qRelatedNormalizesType source normal related normalize))
  sameNormalRelatesTyping : K1pChecking.Derivation base.signature
    (.hasType .empty sameNormalRelates
      (k1qSameNormalRelatesType source normal related normalize))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedType
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qClosedFunctionType
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qRelatedContext
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLeftAtTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qRightAtTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLeftAtThree
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qRightAtThree
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qRepresentativeNormalizesType
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qRelatedNormalizesType
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSameNormalRelatesType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qClosedPresentation
/- AXIOM_AUDIT_END -/
