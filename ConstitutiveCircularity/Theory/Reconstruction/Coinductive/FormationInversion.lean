import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Checking

/-!
# Constructive formation inversion for `K₁∞`

Every consequence is extracted from the exact premise derivations stored by
the received rule application.  No formation proof is reconstructed from the
shape of the conclusion.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1InfinityChecking

/-- Formation retained by a derivation of a context. -/
def K1InfinityContextFormationConsequence
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    {scope : Nat} → K1InfinityContext signature scope → Type
  | _, .empty => Unit
  | _, .extend context type =>
      Derivation signature (.wellFormedType context type)

/-- Exact formation information required by each judgment form. -/
def K1InfinityFormationConsequence
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    K1InfinityJudgment signature → Type
  | .wellFormedContext context =>
      K1InfinityContextFormationConsequence signature context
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

def firstK1InfinityDerivation
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {head : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    DerivationList signature (head :: tail) → Derivation signature head
  | .cons head _ => head

def secondK1InfinityDerivation
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {first second : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    DerivationList signature (first :: second :: tail) →
      Derivation signature second
  | .cons _ (.cons second _) => second

/-- Consume one checked rule application and return exactly the formation
authorities stored in its premises. -/
def k1InfinityFormationConsequenceOfRule
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    (rule : Rule signature)
    (premises : DerivationList signature
      ((k1InfinityRuleSystem signature).premises rule)) :
    K1InfinityFormationConsequence signature
      ((k1InfinityRuleSystem signature).conclusion rule) :=
  match rule with
  | ⟨code, _accepted⟩ =>
      match code with
      | .contextEmpty => ()
      | .contextExtend _ _ => secondK1InfinityDerivation premises
      | .typeEmpty _ | .typeUnit _
      | .typePi _ _ _ | .typeSigma _ _ _ | .typeSum _ _ _
      | .typeIdentity _ _ _ _ | .typeRelation _ _ _ | .typeW _ _
      | .polynomialConstant _ _ | .polynomialRecursive _
      | .polynomialSum _ _ _ | .polynomialProduct _ _ _ =>
          firstK1InfinityDerivation premises
      | .variable _ _ | .emptyElim _ _ _ | .unitIntro _
      | .unitElim _ _ _ _
      | .abstraction _ _ _ _ | .application _ _ _ _ _
      | .sigmaPair _ _ _ _ _ | .sigmaFirst _ _ _ _
      | .sigmaSecond _ _ _ _ | .sumLeft _ _ _ _ | .sumRight _ _ _ _
      | .sumElim _ _ _ _ _ _ _ | .refl _ _ _
      | .identityElim _ _ _ _ _ _ _ | .wSup _ _ _
      | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
      | .conversion _ _ _ _ =>
          ⟨firstK1InfinityDerivation premises,
            secondK1InfinityDerivation premises⟩
      | .typeReflexivity _ _ =>
          let formation := firstK1InfinityDerivation premises
          ⟨formation, formation⟩
      | .typeSymmetry _ _ _ | .typeTransitivity _ _ _ _ =>
          ⟨firstK1InfinityDerivation premises,
            secondK1InfinityDerivation premises⟩
      | .termReflexivity _ _ _ =>
          let typing := firstK1InfinityDerivation premises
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
      | .betaUnit _ _ _
      | .betaPi _ _ _ _ _ | .betaPiTypedEndpoints _ _ _ _ _
      | .betaSigmaFirst _ _ _ _ _
      | .betaSigmaSecond _ _ _ _ _ | .betaSumLeft _ _ _ _ _ _ _
      | .betaSumRight _ _ _ _ _ _ _ | .betaIdentity _ _ _ _ _
      | .betaW _ _ _ _ _
      | .betaPolynomialMapConstant _ _ _ _ _ _
      | .betaPolynomialMapRecursive _ _ _ _ _
      | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
      | .betaPolynomialMapSumRight _ _ _ _ _ _ _ =>
          ⟨firstK1InfinityDerivation premises,
            secondK1InfinityDerivation premises⟩
      | .betaPolynomialMapProduct _ _ _ _ _ _ _ =>
          ⟨firstK1InfinityDerivation premises,
            secondK1InfinityDerivation premises⟩
      | .typeNu _ _ => firstK1InfinityDerivation premises
      | .out _ _ _ | .coiter _ _ _ _ _ =>
          ⟨firstK1InfinityDerivation premises,
            secondK1InfinityDerivation premises⟩
      | .betaOutCoiter _ _ _ _ _ | .outCongruence _ _ _ _
      | .coiterStepCongruence _ _ _ _ _ _
      | .coiterSeedCongruence _ _ _ _ _ _ =>
          ⟨firstK1InfinityDerivation premises,
            secondK1InfinityDerivation premises⟩

/-- Formation inversion on the exact derivation received. -/
def k1InfinityFormationConsequenceOfDerivation
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {judgment : K1InfinityJudgment signature}
    (derivation : Derivation signature judgment) :
    K1InfinityFormationConsequence signature judgment :=
  match derivation with
  | .apply rule premises => k1InfinityFormationConsequenceOfRule rule premises

/-- One checked derivation exposed without losing the exact conclusion
equation that indexes its stored rule application.  Keeping this equation
explicit avoids dependent elimination through the proof field of `Rule`. -/
structure K1InfinityExposedDerivation {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base)
    (judgment : K1InfinityJudgment signature) where
  rule : Rule signature
  conclusionExact :
    (k1InfinityRuleSystem signature).conclusion rule = judgment
  premises : DerivationList signature
    ((k1InfinityRuleSystem signature).premises rule)

/-- Expose the received application and its ordered stored premises. -/
def exposeK1InfinityDerivation
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {judgment : K1InfinityJudgment signature}
    (derivation : Derivation signature judgment) :
    K1InfinityExposedDerivation signature judgment :=
  match derivation with
  | .apply rule premises => ⟨rule, rfl, premises⟩

/-- Public inversion interface of the reconstructible fragment. -/
structure K1InfinityFormationInversion {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) where
  contextOfType :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {type : K1InfinityRawType signature scope} →
      Derivation signature (.wellFormedType context type) →
        Derivation signature (.wellFormedContext context)
  contextOfPolynomial :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {code : K1InfinityPolynomialCode signature scope} →
      Derivation signature (.wellFormedPolynomial context code) →
        Derivation signature (.wellFormedContext context)
  contextOfTyping :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {term : K1InfinityRawTerm signature scope} →
      {type : K1InfinityRawType signature scope} →
      Derivation signature (.hasType context term type) →
        Derivation signature (.wellFormedContext context)
  typeOfTyping :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {term : K1InfinityRawTerm signature scope} →
      {type : K1InfinityRawType signature scope} →
      Derivation signature (.hasType context term type) →
        Derivation signature (.wellFormedType context type)
  leftTypeOfEquality :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {left right : K1InfinityRawType signature scope} →
      Derivation signature (.equalType context left right) →
        Derivation signature (.wellFormedType context left)
  rightTypeOfEquality :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {left right : K1InfinityRawType signature scope} →
      Derivation signature (.equalType context left right) →
        Derivation signature (.wellFormedType context right)
  leftTypingOfEquality :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {left right : K1InfinityRawTerm signature scope} →
      {type : K1InfinityRawType signature scope} →
      Derivation signature (.equalTerm context left right type) →
        Derivation signature (.hasType context left type)
  rightTypingOfEquality :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {left right : K1InfinityRawTerm signature scope} →
      {type : K1InfinityRawType signature scope} →
      Derivation signature (.equalTerm context left right type) →
        Derivation signature (.hasType context right type)
  extensionType :
    {scope : Nat} → {context : K1InfinityContext signature scope} →
      {type : K1InfinityRawType signature scope} →
      Derivation signature (.wellFormedContext (context.append type)) →
        Derivation signature (.wellFormedType context type)

def k1InfinityFormationInversion
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    K1InfinityFormationInversion signature where
  contextOfType derivation :=
    k1InfinityFormationConsequenceOfDerivation derivation
  contextOfPolynomial derivation :=
    k1InfinityFormationConsequenceOfDerivation derivation
  contextOfTyping derivation :=
    (k1InfinityFormationConsequenceOfDerivation derivation).1
  typeOfTyping derivation :=
    (k1InfinityFormationConsequenceOfDerivation derivation).2
  leftTypeOfEquality derivation :=
    (k1InfinityFormationConsequenceOfDerivation derivation).1
  rightTypeOfEquality derivation :=
    (k1InfinityFormationConsequenceOfDerivation derivation).2
  leftTypingOfEquality derivation :=
    (k1InfinityFormationConsequenceOfDerivation derivation).1
  rightTypingOfEquality derivation :=
    (k1InfinityFormationConsequenceOfDerivation derivation).2
  extensionType derivation :=
    k1InfinityFormationConsequenceOfDerivation derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextFormationConsequence
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormationConsequence
#print axioms ConstitutiveSearch.TheoryReconstruction.firstK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.secondK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityFormationConsequenceOfRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityFormationConsequenceOfDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityExposedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.exposeK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormationInversion
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityFormationInversion
/- AXIOM_AUDIT_END -/
