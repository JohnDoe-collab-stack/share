import ConstitutiveCircularity.Reference.ReconstructiveDependent.RawDerivation
import ConstitutiveCircularity.Theory.Reconstruction.Checking

/-!
# Total adapter to the canonical `K1p` source

This is the first module of the reference branch allowed to import the common
theory.  Every function is a structural total map.  The independent checker
and its receipts are not replaced by a partial reparsing operation.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

open ConstitutiveSearch TheoryReconstruction

def adaptSignature (signature : ReferenceSignature) : K1pBindingSignature where
  relationCount := signature.relationCount
  relationArity := signature.relationArity

def referenceSignatureOfK1p
    (signature : K1pBindingSignature) : ReferenceSignature where
  relationCount := signature.relationCount
  relationArity := signature.relationArity

@[simp] theorem adapt_referenceSignatureOfK1p
    (signature : K1pBindingSignature) :
    adaptSignature (referenceSignatureOfK1p signature) = signature := by
  cases signature
  rfl

@[simp] theorem reference_adaptSignature
    (signature : ReferenceSignature) :
    referenceSignatureOfK1p (adaptSignature signature) = signature := by
  cases signature
  rfl

mutual
  def adaptType {signature : ReferenceSignature} :
      {scope : Nat} → ReferenceType signature scope →
        K1pRawType (adaptSignature signature) scope
    | _, .empty => .empty
    | _, .unit => .unit
    | _, .pi domain codomain => .pi (adaptType domain) (adaptType codomain)
    | _, .sigma domain codomain =>
        .sigma (adaptType domain) (adaptType codomain)
    | _, .sum left right => .sum (adaptType left) (adaptType right)
    | _, .identity type left right =>
        .identity (adaptType type) (adaptTerm left) (adaptTerm right)
    | _, .relation symbol arguments =>
        .relation symbol (adaptRelationArguments arguments)
    | _, .w code => .w (adaptPolynomial code)

  def adaptTerm {signature : ReferenceSignature} :
      {scope : Nat} → ReferenceTerm signature scope →
        K1pRawTerm (adaptSignature signature) scope
    | _, .variable index => .variable index
    | _, .emptyElim result absurd =>
        .emptyElim (adaptType result) (adaptTerm absurd)
    | _, .unitIntro => .unitIntro
    | _, .unitElim result case scrutinee =>
        .unitElim (adaptType result) (adaptTerm case) (adaptTerm scrutinee)
    | _, .abstraction domain body =>
        .abstraction (adaptType domain) (adaptTerm body)
    | _, .application function argument =>
        .application (adaptTerm function) (adaptTerm argument)
    | _, .pair first second => .pair (adaptTerm first) (adaptTerm second)
    | _, .first pair => .first (adaptTerm pair)
    | _, .second pair => .second (adaptTerm pair)
    | _, .left right value => .left (adaptType right) (adaptTerm value)
    | _, .right left value => .right (adaptType left) (adaptTerm value)
    | _, .sumElim result scrutinee leftCase rightCase =>
        .sumElim (adaptType result) (adaptTerm scrutinee)
          (adaptTerm leftCase) (adaptTerm rightCase)
    | _, .refl value => .refl (adaptTerm value)
    | _, .identityElim motive reflexiveCase left right proof =>
        .identityElim (adaptType motive) (adaptTerm reflexiveCase)
          (adaptTerm left) (adaptTerm right) (adaptTerm proof)
    | _, .wSup code layer => .wSup (adaptPolynomial code) (adaptTerm layer)
    | _, .polynomialMap code source target function layer =>
        .polynomialMap (adaptPolynomial code) (adaptType source)
          (adaptType target) (adaptTerm function) (adaptTerm layer)
    | _, .wRec code result step tree =>
        .wRec (adaptPolynomial code) (adaptType result)
          (adaptTerm step) (adaptTerm tree)

  def adaptRelationArguments {signature : ReferenceSignature} {scope : Nat} :
      {arity : Nat} → ReferenceRelationArguments signature scope arity →
        K1pRelationArguments (adaptSignature signature) scope arity
    | _, .nil => .nil
    | _, .cons domain term tail =>
        .cons (adaptType domain) (adaptTerm term)
          (adaptRelationArguments tail)

  def adaptPolynomial {signature : ReferenceSignature} :
      {scope : Nat} → ReferencePolynomial signature scope →
        K1pPolynomialCode (adaptSignature signature) scope
    | _, .constant type => .constant (adaptType type)
    | _, .recursive => .recursive
    | _, .sum left right =>
        .sum (adaptPolynomial left) (adaptPolynomial right)
    | _, .product domain body =>
        .product (adaptType domain) (adaptPolynomial body)
end

mutual
  def readbackType {signature : ReferenceSignature} :
      {scope : Nat} → K1pRawType (adaptSignature signature) scope →
        ReferenceType signature scope
    | _, .empty => .empty
    | _, .unit => .unit
    | _, .pi domain codomain =>
        .pi (readbackType domain) (readbackType codomain)
    | _, .sigma domain codomain =>
        .sigma (readbackType domain) (readbackType codomain)
    | _, .sum left right => .sum (readbackType left) (readbackType right)
    | _, .identity type left right =>
        .identity (readbackType type) (readbackTerm left) (readbackTerm right)
    | _, .relation symbol arguments =>
        .relation symbol (readbackRelationArguments arguments)
    | _, .w code => .w (readbackPolynomial code)

  def readbackTerm {signature : ReferenceSignature} :
      {scope : Nat} → K1pRawTerm (adaptSignature signature) scope →
        ReferenceTerm signature scope
    | _, .variable index => .variable index
    | _, .emptyElim result absurd =>
        .emptyElim (readbackType result) (readbackTerm absurd)
    | _, .unitIntro => .unitIntro
    | _, .unitElim result case scrutinee =>
        .unitElim (readbackType result) (readbackTerm case)
          (readbackTerm scrutinee)
    | _, .abstraction domain body =>
        .abstraction (readbackType domain) (readbackTerm body)
    | _, .application function argument =>
        .application (readbackTerm function) (readbackTerm argument)
    | _, .pair first second => .pair (readbackTerm first) (readbackTerm second)
    | _, .first pair => .first (readbackTerm pair)
    | _, .second pair => .second (readbackTerm pair)
    | _, .left right value => .left (readbackType right) (readbackTerm value)
    | _, .right left value => .right (readbackType left) (readbackTerm value)
    | _, .sumElim result scrutinee leftCase rightCase =>
        .sumElim (readbackType result) (readbackTerm scrutinee)
          (readbackTerm leftCase) (readbackTerm rightCase)
    | _, .refl value => .refl (readbackTerm value)
    | _, .identityElim motive reflexiveCase left right proof =>
        .identityElim (readbackType motive) (readbackTerm reflexiveCase)
          (readbackTerm left) (readbackTerm right) (readbackTerm proof)
    | _, .wSup code layer =>
        .wSup (readbackPolynomial code) (readbackTerm layer)
    | _, .polynomialMap code source target function layer =>
        .polynomialMap (readbackPolynomial code) (readbackType source)
          (readbackType target) (readbackTerm function) (readbackTerm layer)
    | _, .wRec code result step tree =>
        .wRec (readbackPolynomial code) (readbackType result)
          (readbackTerm step) (readbackTerm tree)

  def readbackRelationArguments
      {signature : ReferenceSignature} {scope : Nat} :
      {arity : Nat} →
      K1pRelationArguments (adaptSignature signature) scope arity →
        ReferenceRelationArguments signature scope arity
    | _, .nil => .nil
    | _, .cons domain term tail =>
        .cons (readbackType domain) (readbackTerm term)
          (readbackRelationArguments tail)

  def readbackPolynomial {signature : ReferenceSignature} :
      {scope : Nat} → K1pPolynomialCode (adaptSignature signature) scope →
        ReferencePolynomial signature scope
    | _, .constant type => .constant (readbackType type)
    | _, .recursive => .recursive
    | _, .sum left right =>
        .sum (readbackPolynomial left) (readbackPolynomial right)
    | _, .product domain body =>
        .product (readbackType domain) (readbackPolynomial body)
end

def adaptContext {signature : ReferenceSignature} :
    {scope : Nat} → ReferenceContext signature scope →
      K1pContext (adaptSignature signature) scope
  | _, .empty => .empty
  | _, .extend initial type => .extend (adaptContext initial) (adaptType type)

def readbackContext {signature : ReferenceSignature} :
    {scope : Nat} → K1pContext (adaptSignature signature) scope →
      ReferenceContext signature scope
  | _, .empty => .empty
  | _, .extend initial type =>
      .extend (readbackContext initial) (readbackType type)

def adaptJudgment {signature : ReferenceSignature} :
    ReferenceJudgment signature → K1pJudgment (adaptSignature signature)
  | .wellFormedContext context => .wellFormedContext (adaptContext context)
  | .wellFormedType context type =>
      .wellFormedType (adaptContext context) (adaptType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (adaptContext context) (adaptPolynomial code)
  | .hasType context term type =>
      .hasType (adaptContext context) (adaptTerm term) (adaptType type)
  | .equalType context left right =>
      .equalType (adaptContext context) (adaptType left) (adaptType right)
  | .equalTerm context left right type =>
      .equalTerm (adaptContext context) (adaptTerm left) (adaptTerm right)
        (adaptType type)

def readbackJudgment {signature : ReferenceSignature} :
    K1pJudgment (adaptSignature signature) → ReferenceJudgment signature
  | .wellFormedContext context => .wellFormedContext (readbackContext context)
  | .wellFormedType context type =>
      .wellFormedType (readbackContext context) (readbackType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (readbackContext context) (readbackPolynomial code)
  | .hasType context term type =>
      .hasType (readbackContext context) (readbackTerm term)
        (readbackType type)
  | .equalType context left right =>
      .equalType (readbackContext context) (readbackType left)
        (readbackType right)
  | .equalTerm context left right type =>
      .equalTerm (readbackContext context) (readbackTerm left)
        (readbackTerm right) (readbackType type)

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptSignature
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.referenceSignatureOfK1p
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptPolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readbackType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readbackTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readbackRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readbackPolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readbackContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.adaptJudgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.readbackJudgment
/- AXIOM_AUDIT_END -/
