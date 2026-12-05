import ConstitutiveCircularity.Theory.Reconstruction.Checking

/-!
# The internal natural object of `K1p`

The construction uses only the already constituted strictly-positive
polynomial formers.  No additional inductive carrier and no runtime natural
number enters this module: the internal carrier is `W (1 + X)`, and its two
constructors are the corresponding `wSup` layers.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The polynomial `1 + X` in any received scope. -/
def internalNaturalPolynomial
    (signature : K1pBindingSignature) (scope : Nat) :
    K1pPolynomialCode signature scope :=
  .sum (.constant .unit) .recursive

/-- The internal natural carrier `W (1 + X)`. -/
def internalNaturalType
    (signature : K1pBindingSignature) (scope : Nat) :
    K1pRawType signature scope :=
  .w (internalNaturalPolynomial signature scope)

/-- The left layer carrying the unique unit term. -/
def internalNaturalZeroLayer
    (signature : K1pBindingSignature) (scope : Nat) :
    K1pRawTerm signature scope :=
  .left (internalNaturalType signature scope) .unitIntro

/-- Zero is the supremum of the unit layer. -/
def internalNaturalZero
    (signature : K1pBindingSignature) (scope : Nat) :
    K1pRawTerm signature scope :=
  .wSup (internalNaturalPolynomial signature scope)
    (internalNaturalZeroLayer signature scope)

/-- The right layer retaining the exact predecessor term received. -/
def internalNaturalSuccessorLayer
    {signature : K1pBindingSignature} {scope : Nat}
    (predecessor : K1pRawTerm signature scope) :
    K1pRawTerm signature scope :=
  .right .unit predecessor

/-- Successor is the supremum of the retained recursive layer. -/
def internalNaturalSuccessor
    {signature : K1pBindingSignature} {scope : Nat}
    (predecessor : K1pRawTerm signature scope) :
    K1pRawTerm signature scope :=
  .wSup (internalNaturalPolynomial signature scope)
    (internalNaturalSuccessorLayer predecessor)

/-- Insert two later variables while retaining every variable of the original
scope. -/
def internalNaturalWeakenTwo (scope : Nat) :
    K1pRenaming scope (scope + 2) :=
  (K1pRenaming.weaken scope).compose
    (K1pRenaming.weaken (scope + 1))

/-- The left branch retained by the canonical recursor algebra. -/
def internalNaturalZeroBranch
    {signature : K1pBindingSignature} {scope : Nat}
    (zeroCase : K1pRawTerm signature scope) :
    K1pRawTerm signature (scope + 1) :=
  zeroCase.rename (K1pRenaming.weaken scope)

/-- The right branch applies the received successor case to the recursive
value bound at the head of the branch context. -/
def internalNaturalSuccessorBranch
    {signature : K1pBindingSignature} {scope : Nat}
    (successorCase : K1pRawTerm signature scope) :
    K1pRawTerm signature (scope + 1) :=
  .application
    (successorCase.rename (K1pRenaming.weaken scope))
    (.variable ⟨0, Nat.zero_lt_succ _⟩)

/-- Body of the canonical non-dependent algebra, before abstraction over the
`1 + R` layer. -/
def internalNaturalStepBody
    {signature : K1pBindingSignature} {scope : Nat}
    (result : K1pRawType signature scope)
    (zeroCase successorCase : K1pRawTerm signature scope) :
    K1pRawTerm signature (scope + 1) :=
  let layerVariable : K1pRawTerm signature (scope + 1) :=
    .variable ⟨0, Nat.zero_lt_succ _⟩
  .sumElim (result.rename (K1pRenaming.weaken scope)) layerVariable
    (zeroCase.rename (internalNaturalWeakenTwo scope))
    (.application
      (successorCase.rename (internalNaturalWeakenTwo scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩))

/-- The non-dependent algebra expected by `wRec`: a zero result and a
successor function are assembled into a function on the layer `1 + R`. -/
def internalNaturalStep
    {signature : K1pBindingSignature} {scope : Nat}
    (result : K1pRawType signature scope)
    (zeroCase successorCase : K1pRawTerm signature scope) :
    K1pRawTerm signature scope :=
  let layer := (internalNaturalPolynomial signature scope).action result
  .abstraction layer
    (internalNaturalStepBody result zeroCase successorCase)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalType
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalZeroLayer
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalZero
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalSuccessorLayer
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalSuccessor
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalWeakenTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalZeroBranch
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalSuccessorBranch
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalStepBody
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalStep
/- AXIOM_AUDIT_END -/
