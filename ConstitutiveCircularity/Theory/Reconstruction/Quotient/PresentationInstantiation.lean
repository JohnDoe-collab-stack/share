import ConstitutiveCircularity.Theory.Reconstruction.Quotient.BaseSyntaxEmbedding

/-!
# Canonical instantiation of closed quotient presentations

Every component stored in a closed `K1p` presentation is embedded once and
then weakened structurally to the requested `K1q` scope.  The binary relation
keeps its two head variables at de Bruijn indices one and zero while ambient
variables are added at the tail.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Weaken an embedded closed type into the received ambient scope. -/
def k1qWeakenEmbeddedClosedType
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    (type : K1qRawType signature 0) :
    (scope : Nat) → K1qRawType signature scope
  | 0 => type
  | scope + 1 =>
      (k1qWeakenEmbeddedClosedType type scope).rename (K1qRenaming.weaken scope)

/-- Weaken an embedded closed term into the received ambient scope. -/
def k1qWeakenEmbeddedClosedTerm
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    (term : K1qRawTerm signature 0) :
    (scope : Nat) → K1qRawTerm signature scope
  | 0 => term
  | scope + 1 =>
      (k1qWeakenEmbeddedClosedTerm term scope).rename (K1qRenaming.weaken scope)

/-- Add ambient variables after two retained head variables.  In particular,
indices one and zero remain the left and right source variables. -/
def k1qWidenBinaryType
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    (type : K1qRawType signature 2) :
    (scope : Nat) → K1qRawType signature (scope + 2)
  | 0 => type
  | scope + 1 =>
      (k1qWidenBinaryType type scope).rename Fin.castSucc

/-- Instantiated source type of a quotient symbol. -/
def k1qPresentationSource
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    (scope : Nat) : K1qRawType signature scope :=
  k1qWeakenEmbeddedClosedType
    (embedK1pType signature (signature.presentation symbol).source) scope

/-- Instantiated normal-form type of a quotient symbol. -/
def k1qPresentationNormal
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    (scope : Nat) : K1qRawType signature scope :=
  k1qWeakenEmbeddedClosedType
    (embedK1pType signature (signature.presentation symbol).normal) scope

/-- Instantiated exact relation, retaining left at index one and right at
index zero above the ambient scope. -/
def k1qPresentationRelated
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    (scope : Nat) : K1qRawType signature (scope + 2) :=
  k1qWidenBinaryType
    (embedK1pType signature (signature.presentation symbol).related) scope

/-- Instantiated normalizer term. -/
def k1qPresentationNormalize
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    (scope : Nat) : K1qRawTerm signature scope :=
  k1qWeakenEmbeddedClosedTerm
    (embedK1pTerm signature (signature.presentation symbol).normalize) scope

/-- Instantiated representative term. -/
def k1qPresentationRepresentative
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    (scope : Nat) : K1qRawTerm signature scope :=
  k1qWeakenEmbeddedClosedTerm
    (embedK1pTerm signature (signature.presentation symbol).representative)
    scope

/-- Instantiated right-inverse law term. -/
def k1qPresentationRepresentativeNormalizes
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    (scope : Nat) : K1qRawTerm signature scope :=
  k1qWeakenEmbeddedClosedTerm
    (embedK1pTerm signature
      (signature.presentation symbol).representativeNormalizes) scope

/-- Instantiated correction law term. -/
def k1qPresentationRelatedNormalizes
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    (scope : Nat) : K1qRawTerm signature scope :=
  k1qWeakenEmbeddedClosedTerm
    (embedK1pTerm signature
      (signature.presentation symbol).relatedNormalizes) scope

/-- Instantiated completeness law term. -/
def k1qPresentationSameNormalRelates
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount)
    (scope : Nat) : K1qRawTerm signature scope :=
  k1qWeakenEmbeddedClosedTerm
    (embedK1pTerm signature
      (signature.presentation symbol).sameNormalRelates) scope

@[simp] theorem k1qPresentationSource_zero
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) :
    k1qPresentationSource signature symbol 0 =
      embedK1pType signature (signature.presentation symbol).source :=
  rfl

@[simp] theorem k1qPresentationRelated_zero
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) :
    k1qPresentationRelated signature symbol 0 =
      embedK1pType signature (signature.presentation symbol).related :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenEmbeddedClosedType
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenEmbeddedClosedTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWidenBinaryType
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationSource
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationNormal
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationRelated
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationNormalize
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationRepresentative
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationRepresentativeNormalizes
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationRelatedNormalizes
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationSameNormalRelates
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationSource_zero
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationRelated_zero
/- AXIOM_AUDIT_END -/
