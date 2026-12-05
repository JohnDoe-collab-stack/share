import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Checking

/-!
# Constructive formation inversion for `K1q`

Every consequence is extracted from the exact premise derivations stored by
the received rule application.  No formation proof is reconstructed from the
shape of the conclusion.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1qChecking

/-- Formation retained by a derivation of a context. -/
def K1qContextFormationConsequence
    {base : ReconstructibleTheory} (signature : K1qSignature base) :
    {scope : Nat} → K1qContext signature scope → Type
  | _, .empty => Unit
  | _, .extend context type =>
      Derivation signature (.wellFormedType context type)

/-- Exact formation information required by each judgment form. -/
def K1qFormationConsequence
    {base : ReconstructibleTheory} (signature : K1qSignature base) :
    K1qJudgment signature → Type
  | .wellFormedContext context =>
      K1qContextFormationConsequence signature context
  | .wellFormedType context _ =>
      Derivation signature (.wellFormedContext context)
  | .wellFormedPolynomial context _ =>
      Derivation signature (.wellFormedContext context)
  | .hasType context _ type =>
      Derivation signature (.wellFormedContext context) ×
        Derivation signature (.wellFormedType context type)
  | .equalType context left right =>
      Derivation signature (.wellFormedType context left) ×
        Derivation signature (.wellFormedType context right)
  | .equalTerm context left right type =>
      Derivation signature (.hasType context left type) ×
        Derivation signature (.hasType context right type)

def firstK1qDerivation
    {base : ReconstructibleTheory} {signature : K1qSignature base}
    {head : K1qJudgment signature}
    {tail : List (K1qJudgment signature)} :
    DerivationList signature (head :: tail) → Derivation signature head
  | .cons head _ => head

def secondK1qDerivation
    {base : ReconstructibleTheory} {signature : K1qSignature base}
    {first second : K1qJudgment signature}
    {tail : List (K1qJudgment signature)} :
    DerivationList signature (first :: second :: tail) →
      Derivation signature second
  | .cons _ (.cons second _) => second

/-- Consume one checked rule application and return exactly the formation
authorities stored in its premises. -/
def k1qFormationConsequenceOfRule
    {base : ReconstructibleTheory} {signature : K1qSignature base}
    (rule : Rule signature)
    (premises : DerivationList signature
      ((k1qRuleSystem signature).premises rule)) :
    K1qFormationConsequence signature
      ((k1qRuleSystem signature).conclusion rule) :=
  match rule with
  | ⟨code, _accepted⟩ =>
      match code with
      | .contextEmpty => ()
      | .contextExtend _ _ => secondK1qDerivation premises
      | .typeEmpty _ | .typeUnit _
      | .typePi _ _ _ | .typeSigma _ _ _ | .typeSum _ _ _
      | .typeIdentity _ _ _ _ | .typeRelation _ _ _ | .typeW _ _
      | .typeQuotient _ _
      | .polynomialConstant _ _ | .polynomialRecursive _
      | .polynomialSum _ _ _ | .polynomialProduct _ _ _ =>
          firstK1qDerivation premises
      | .variable _ _ | .emptyElim _ _ _ | .unitIntro _
      | .unitElim _ _ _ _
      | .abstraction _ _ _ _ | .application _ _ _ _ _
      | .sigmaPair _ _ _ _ _ | .sigmaFirst _ _ _ _
      | .sigmaSecond _ _ _ _ | .sumLeft _ _ _ _ | .sumRight _ _ _ _
      | .sumElim _ _ _ _ _ _ _ | .refl _ _ _
      | .identityElim _ _ _ _ _ _ _ | .wSup _ _ _
      | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
      | .quotientClass _ _ _ | .quotientLift _ _ _
      | .quotientRead _ _ _ | .quotientElim _ _ _ _ _ _
      | .quotientRelated _ _ _ _ _
      | .quotientClassBetaIdentity _ _ _ _ _ _
      | .quotientFactorizationUnique _ _ _ _ _ _ _
      | .conversion _ _ _ _ =>
          ⟨firstK1qDerivation premises, secondK1qDerivation premises⟩
      | .typeReflexivity _ _ =>
          let formation := firstK1qDerivation premises
          ⟨formation, formation⟩
      | .typeSymmetry _ _ _ | .typeTransitivity _ _ _ _ =>
          ⟨firstK1qDerivation premises, secondK1qDerivation premises⟩
      | .termReflexivity _ _ _ =>
          let typing := firstK1qDerivation premises
          ⟨typing, typing⟩
      | .termSymmetry _ _ _ _ | .termTransitivity _ _ _ _ _
      | .typeSigmaCongruence _ _ _ _
      | .sigmaPairCongruence _ _ _ _ _ _
      | .typePiCongruence _ _ _ _
      | .piAbstractionCongruence _ _ _ _ _
      | .piApplicationCongruence _ _ _ _ _ _
      | .sumLeftCongruence _ _ _ _ _
      | .sumRightCongruence _ _ _ _ _
      | .nondependentApplicationArgumentCongruence _ _ _ _ _ _
      | .betaUnit _ _ _ | .betaPi _ _ _ _ _
      | .betaPiTypedEndpoints _ _ _ _ _
      | .betaSigmaFirst _ _ _ _ _
      | .betaSigmaSecond _ _ _ _ _ | .betaSumLeft _ _ _ _ _ _ _
      | .betaSumRight _ _ _ _ _ _ _ | .betaIdentity _ _ _ _ _
      | .betaW _ _ _ _ _
      | .betaPolynomialMapConstant _ _ _ _ _ _
      | .betaPolynomialMapRecursive _ _ _ _ _
      | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
      | .betaPolynomialMapSumRight _ _ _ _ _ _ _
      | .betaPolynomialMapProduct _ _ _ _ _ _ _
      | .quotientReadLift _ _ _ | .quotientLiftRead _ _ _
      | .quotientClassNormalize _ _ _
      | .quotientElimCompute _ _ _ _ _ _
      | .quotientClassCongruence _ _ _ _
      | .quotientLiftCongruence _ _ _ _
      | .quotientReadCongruence _ _ _ _
      | .quotientElimArgumentCongruence _ _ _ _ _ _ _ =>
          ⟨firstK1qDerivation premises, secondK1qDerivation premises⟩

/-- Formation inversion on the exact derivation received. -/
def k1qFormationConsequenceOfDerivation
    {base : ReconstructibleTheory} {signature : K1qSignature base}
    {judgment : K1qJudgment signature}
    (derivation : Derivation signature judgment) :
    K1qFormationConsequence signature judgment :=
  match derivation with
  | .apply rule premises => k1qFormationConsequenceOfRule rule premises

/-- Public inversion interface of the reconstructible fragment. -/
structure K1qFormationInversion {base : ReconstructibleTheory}
    (signature : K1qSignature base) where
  contextOfType :
    {scope : Nat} → {context : K1qContext signature scope} →
      {type : K1qRawType signature scope} →
      Derivation signature (.wellFormedType context type) →
        Derivation signature (.wellFormedContext context)
  contextOfPolynomial :
    {scope : Nat} → {context : K1qContext signature scope} →
      {code : K1qPolynomialCode signature scope} →
      Derivation signature (.wellFormedPolynomial context code) →
        Derivation signature (.wellFormedContext context)
  contextOfTyping :
    {scope : Nat} → {context : K1qContext signature scope} →
      {term : K1qRawTerm signature scope} →
      {type : K1qRawType signature scope} →
      Derivation signature (.hasType context term type) →
        Derivation signature (.wellFormedContext context)
  typeOfTyping :
    {scope : Nat} → {context : K1qContext signature scope} →
      {term : K1qRawTerm signature scope} →
      {type : K1qRawType signature scope} →
      Derivation signature (.hasType context term type) →
        Derivation signature (.wellFormedType context type)
  leftTypeOfEquality :
    {scope : Nat} → {context : K1qContext signature scope} →
      {left right : K1qRawType signature scope} →
      Derivation signature (.equalType context left right) →
        Derivation signature (.wellFormedType context left)
  rightTypeOfEquality :
    {scope : Nat} → {context : K1qContext signature scope} →
      {left right : K1qRawType signature scope} →
      Derivation signature (.equalType context left right) →
        Derivation signature (.wellFormedType context right)
  leftTypingOfEquality :
    {scope : Nat} → {context : K1qContext signature scope} →
      {left right : K1qRawTerm signature scope} →
      {type : K1qRawType signature scope} →
      Derivation signature (.equalTerm context left right type) →
        Derivation signature (.hasType context left type)
  rightTypingOfEquality :
    {scope : Nat} → {context : K1qContext signature scope} →
      {left right : K1qRawTerm signature scope} →
      {type : K1qRawType signature scope} →
      Derivation signature (.equalTerm context left right type) →
        Derivation signature (.hasType context right type)
  extensionType :
    {scope : Nat} → {context : K1qContext signature scope} →
      {type : K1qRawType signature scope} →
      Derivation signature (.wellFormedContext (context.append type)) →
        Derivation signature (.wellFormedType context type)

def k1qFormationInversion
    {base : ReconstructibleTheory} (signature : K1qSignature base) :
    K1qFormationInversion signature where
  contextOfType derivation :=
    k1qFormationConsequenceOfDerivation derivation
  contextOfPolynomial derivation :=
    k1qFormationConsequenceOfDerivation derivation
  contextOfTyping derivation :=
    (k1qFormationConsequenceOfDerivation derivation).1
  typeOfTyping derivation :=
    (k1qFormationConsequenceOfDerivation derivation).2
  leftTypeOfEquality derivation :=
    (k1qFormationConsequenceOfDerivation derivation).1
  rightTypeOfEquality derivation :=
    (k1qFormationConsequenceOfDerivation derivation).2
  leftTypingOfEquality derivation :=
    (k1qFormationConsequenceOfDerivation derivation).1
  rightTypingOfEquality derivation :=
    (k1qFormationConsequenceOfDerivation derivation).2
  extensionType derivation :=
    k1qFormationConsequenceOfDerivation derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qContextFormationConsequence
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qFormationConsequence
#print axioms ConstitutiveSearch.TheoryReconstruction.firstK1qDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.secondK1qDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qFormationConsequenceOfRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qFormationConsequenceOfDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qFormationInversion
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qFormationInversion
/- AXIOM_AUDIT_END -/
