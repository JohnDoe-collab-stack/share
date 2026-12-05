import ConstitutiveCircularity.Theory.Reconstruction.Universe.Judgment

/-! # Calculated support objects for canonical-universe rules -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Weaken a type under one freshly produced head variable. -/
def k1uLiftType
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {scope : Nat} (type : K1uRawType signature scope) :
    K1uRawType signature (scope + 1) :=
  type.rename (K1uRenaming.weaken scope)

/-- The context in which a dependent canonical codomain is formed. -/
def k1uCodeBodyContext
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {scope : Nat} (context : K1uContext signature scope)
    {level : TowerLevel}
    (domain : K1uCanonicalCode signature scope level) :
    K1uContext signature (scope + 1) :=
  context.append (.el domain)

/-- The decoded internal type of a canonical sum. -/
def k1uElSum
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {scope : Nat} {level : TowerLevel}
    (left right : K1uCanonicalCode signature scope level) :
    K1uRawType signature scope :=
  .sum (.el left) (.el right)

/-- The decoded internal type of a canonical dependent product. -/
def k1uElPi
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {scope : Nat} {level : TowerLevel}
    (domain : K1uCanonicalCode signature scope level)
    (codomain : K1uCanonicalCode signature (scope + 1) level) :
    K1uRawType signature scope :=
  .pi (.el domain) (.el codomain)

/-- The decoded internal type of a canonical dependent sum. -/
def k1uElSigma
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {scope : Nat} {level : TowerLevel}
    (domain : K1uCanonicalCode signature scope level)
    (codomain : K1uCanonicalCode signature (scope + 1) level) :
    K1uRawType signature scope :=
  .sigma (.el domain) (.el codomain)

/-- The decoded internal identity type of a canonical identity code. -/
def k1uElIdentity
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {scope : Nat} {level : TowerLevel}
    (domain : K1uCanonicalCode signature scope level)
    (left right : K1uRawTerm signature scope) :
    K1uRawType signature scope :=
  .identity (.el domain) left right

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uLiftType
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uCodeBodyContext
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uElSum
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uElPi
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uElSigma
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uElIdentity
/- AXIOM_AUDIT_END -/
