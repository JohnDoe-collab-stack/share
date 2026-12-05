import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.RawDerivation
import ConstitutiveCircularity.Reference.ReconstructiveDependent.DerivationAdapter
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Checking

/-!
# Total adapter to the canonical `K1Infinity` source

This is the first module of the reference branch allowed to import the common
theory.  Every function is a structural total map.  The independent checker
and its receipts are not replaced by a partial reparsing operation.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

abbrev adaptedBaseTheory (signature : ReferenceCoinductiveSignature) :
    ReconstructibleTheory :=
  ReconstructibleTheory.ofSignature
    (ReconstructiveDependent.adaptSignature signature.base)

/-- The common signature is built only from the positively supplied base
signature, polynomial codes and their stored formation derivations. -/
def adaptSignature (signature : ReferenceCoinductiveSignature) :
    K1InfinitySignature (adaptedBaseTheory signature) where
  coalgebraCount := signature.coalgebraCount
  polynomial symbol :=
    ReconstructiveDependent.adaptPolynomial (signature.polynomial symbol)
  polynomialFormed symbol :=
    ReconstructiveDependent.adaptDerivation
      (signature.polynomialFormed symbol)

/-- Total readback of an arbitrary common coinductive signature over the
adapted independent base.  The stored formation receipt is transported by the
already closed P15 derivation readback; it is never reconstructed from the
polynomial code. -/
def readbackSignature (base : ReconstructiveDependent.ReferenceSignature)
    (signature : K1InfinitySignature
      (ReconstructibleTheory.ofSignature
        (ReconstructiveDependent.adaptSignature base))) :
    ReferenceCoinductiveSignature where
  base := base
  coalgebraCount := signature.coalgebraCount
  polynomial symbol :=
    ReconstructiveDependent.readbackPolynomial (signature.polynomial symbol)
  polynomialFormed symbol :=
    ReconstructiveDependent.readbackDerivation
      (signature.polynomialFormed symbol)

mutual
  def adaptType {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → ReferenceCoinductiveType signature scope →
        K1InfinityRawType (adaptSignature signature) scope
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
    | _, .nu symbol => .nu symbol

  def adaptTerm {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → ReferenceCoinductiveTerm signature scope →
        K1InfinityRawTerm (adaptSignature signature) scope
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
    | _, .out symbol value => .out symbol (adaptTerm value)
    | _, .coiter symbol carrier step seed =>
        .coiter symbol (adaptType carrier) (adaptTerm step) (adaptTerm seed)

  def adaptRelationArguments {signature : ReferenceCoinductiveSignature} {scope : Nat} :
      {arity : Nat} → ReferenceCoinductiveRelationArguments signature scope arity →
        K1InfinityRelationArguments (adaptSignature signature) scope arity
    | _, .nil => .nil
    | _, .cons domain term tail =>
        .cons (adaptType domain) (adaptTerm term)
          (adaptRelationArguments tail)

  def adaptPolynomial {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → ReferenceCoinductivePolynomial signature scope →
        K1InfinityPolynomialCode (adaptSignature signature) scope
    | _, .constant type => .constant (adaptType type)
    | _, .recursive => .recursive
    | _, .sum left right =>
        .sum (adaptPolynomial left) (adaptPolynomial right)
    | _, .product domain body =>
        .product (adaptType domain) (adaptPolynomial body)
end

mutual
  def readbackType {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → K1InfinityRawType (adaptSignature signature) scope →
        ReferenceCoinductiveType signature scope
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
    | _, .nu symbol => .nu symbol

  def readbackTerm {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → K1InfinityRawTerm (adaptSignature signature) scope →
        ReferenceCoinductiveTerm signature scope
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
    | _, .out symbol value => .out symbol (readbackTerm value)
    | _, .coiter symbol carrier step seed =>
        .coiter symbol (readbackType carrier) (readbackTerm step)
          (readbackTerm seed)

  def readbackRelationArguments
      {signature : ReferenceCoinductiveSignature} {scope : Nat} :
      {arity : Nat} →
      K1InfinityRelationArguments (adaptSignature signature) scope arity →
        ReferenceCoinductiveRelationArguments signature scope arity
    | _, .nil => .nil
    | _, .cons domain term tail =>
        .cons (readbackType domain) (readbackTerm term)
          (readbackRelationArguments tail)

  def readbackPolynomial {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → K1InfinityPolynomialCode (adaptSignature signature) scope →
        ReferenceCoinductivePolynomial signature scope
    | _, .constant type => .constant (readbackType type)
    | _, .recursive => .recursive
    | _, .sum left right =>
        .sum (readbackPolynomial left) (readbackPolynomial right)
    | _, .product domain body =>
        .product (readbackType domain) (readbackPolynomial body)
end

def adaptContext {signature : ReferenceCoinductiveSignature} :
    {scope : Nat} → ReferenceCoinductiveContext signature scope →
      K1InfinityContext (adaptSignature signature) scope
  | _, .empty => .empty
  | _, .extend initial type => .extend (adaptContext initial) (adaptType type)

def readbackContext {signature : ReferenceCoinductiveSignature} :
    {scope : Nat} → K1InfinityContext (adaptSignature signature) scope →
      ReferenceCoinductiveContext signature scope
  | _, .empty => .empty
  | _, .extend initial type =>
      .extend (readbackContext initial) (readbackType type)

def adaptJudgment {signature : ReferenceCoinductiveSignature} :
    ReferenceCoinductiveJudgment signature → K1InfinityJudgment (adaptSignature signature)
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

def readbackJudgment {signature : ReferenceCoinductiveSignature} :
    K1InfinityJudgment (adaptSignature signature) → ReferenceCoinductiveJudgment signature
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

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptSignature
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackSignature
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptedBaseTheory
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptPolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackPolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adaptJudgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readbackJudgment
/- AXIOM_AUDIT_END -/
