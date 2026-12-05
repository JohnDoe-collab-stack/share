import ConstitutiveCircularity.Theory.Reconstruction.Universe.Checking

/-!
# Constructive formation inversion for `K1u`

Every consequence is extracted from the exact premise derivations stored by
the received rule application.  No formation proof is reconstructed from the
shape of the conclusion.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1uChecking

/-- Formation retained by a derivation of a context. -/
def K1uContextFormationConsequence
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    {scope : Nat} → K1uContext signature scope → Type
  | _, .empty => Unit
  | _, .extend context type =>
      Derivation signature (.wellFormedType context type)

/-- Exact formation information required by each judgment form. -/
def K1uFormationConsequence
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    K1uJudgment signature → Type
  | .wellFormedContext context =>
      K1uContextFormationConsequence signature context
  | .wellFormedType context _ =>
      Derivation signature (.wellFormedContext context)
  | .wellFormedPolynomial context _ =>
      Derivation signature (.wellFormedContext context)
  | .wellFormedCode context _ =>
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

def firstK1uDerivation
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {head : K1uJudgment signature}
    {tail : List (K1uJudgment signature)} :
    DerivationList signature (head :: tail) → Derivation signature head
  | .cons head _ => head

def secondK1uDerivation
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {first second : K1uJudgment signature}
    {tail : List (K1uJudgment signature)} :
    DerivationList signature (first :: second :: tail) →
      Derivation signature second
  | .cons _ (.cons second _) => second

/-- Consume one checked rule application and return exactly the formation
authorities stored in its premises. -/
def k1uFormationConsequenceOfRule
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    (rule : Rule signature)
    (premises : DerivationList signature
      ((k1uRuleSystem signature).premises rule)) :
    K1uFormationConsequence signature
      ((k1uRuleSystem signature).conclusion rule) :=
  match rule with
  | ⟨code, _accepted⟩ =>
      match code with
      | .contextEmpty => ()
      | .contextExtend _ _ => secondK1uDerivation premises
      | .typeEmpty _ | .typeUnit _
      | .typePi _ _ _ | .typeSigma _ _ _ | .typeSum _ _ _
      | .typeIdentity _ _ _ _ | .typeRelation _ _ _ | .typeW _ _
      | .typeUniverse _ _ | .typeEl _ _ _
      | .codeEmpty _ _ | .codeUnit _ _ | .codeSum _ _ _ _
      | .codePi _ _ _ _ | .codeSigma _ _ _ _
      | .codeIdentity _ _ _ _ _ | .codeLift _ _ _
      | .codeLowerUniverse _ _
      | .polynomialConstant _ _ | .polynomialRecursive _
      | .polynomialSum _ _ _ | .polynomialProduct _ _ _ =>
          firstK1uDerivation premises
      | .variable _ _ | .emptyElim _ _ _ | .unitIntro _
      | .unitElim _ _ _ _
      | .abstraction _ _ _ _ | .application _ _ _ _ _
      | .sigmaPair _ _ _ _ _ | .sigmaFirst _ _ _ _
      | .sigmaSecond _ _ _ _ | .sumLeft _ _ _ _ | .sumRight _ _ _ _
      | .sumElim _ _ _ _ _ _ _ | .refl _ _ _
      | .identityElim _ _ _ _ _ _ _ | .wSup _ _ _
      | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
      | .quote _ _ _
      | .conversion _ _ _ _ =>
          ⟨firstK1uDerivation premises, secondK1uDerivation premises⟩
      | .typeReflexivity _ _ =>
          let formation := firstK1uDerivation premises
          ⟨formation, formation⟩
      | .typeSymmetry _ _ _ | .typeTransitivity _ _ _ _ =>
          ⟨firstK1uDerivation premises, secondK1uDerivation premises⟩
      | .termReflexivity _ _ _ =>
          let typing := firstK1uDerivation premises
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
      | .betaPolynomialMapSumRight _ _ _ _ _ _ _
      | .betaPolynomialMapProduct _ _ _ _ _ _ _
      | .elEmptyCompute _ _ | .elUnitCompute _ _
      | .elSumCompute _ _ _ _ | .elPiCompute _ _ _ _
      | .elSigmaCompute _ _ _ _ | .elIdentityCompute _ _ _ _ _
      | .elLiftCompute _ _ _ | .elLowerUniverseCompute _ _ =>
          ⟨firstK1uDerivation premises, secondK1uDerivation premises⟩

/-- Formation inversion on the exact derivation received. -/
def k1uFormationConsequenceOfDerivation
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {judgment : K1uJudgment signature}
    (derivation : Derivation signature judgment) :
    K1uFormationConsequence signature judgment :=
  match derivation with
  | .apply rule premises => k1uFormationConsequenceOfRule rule premises

/-- Public inversion interface of the reconstructible fragment. -/
structure K1uFormationInversion {base : ReconstructibleTheory}
    (signature : K1uSignature base) where
  contextOfType :
    {scope : Nat} → {context : K1uContext signature scope} →
      {type : K1uRawType signature scope} →
      Derivation signature (.wellFormedType context type) →
        Derivation signature (.wellFormedContext context)
  contextOfPolynomial :
    {scope : Nat} → {context : K1uContext signature scope} →
      {code : K1uPolynomialCode signature scope} →
      Derivation signature (.wellFormedPolynomial context code) →
        Derivation signature (.wellFormedContext context)
  contextOfCode :
    {scope : Nat} → {context : K1uContext signature scope} →
      {level : TowerLevel} →
      {code : K1uCanonicalCode signature scope level} →
      Derivation signature (.wellFormedCode context code) →
        Derivation signature (.wellFormedContext context)
  contextOfTyping :
    {scope : Nat} → {context : K1uContext signature scope} →
      {term : K1uRawTerm signature scope} →
      {type : K1uRawType signature scope} →
      Derivation signature (.hasType context term type) →
        Derivation signature (.wellFormedContext context)
  typeOfTyping :
    {scope : Nat} → {context : K1uContext signature scope} →
      {term : K1uRawTerm signature scope} →
      {type : K1uRawType signature scope} →
      Derivation signature (.hasType context term type) →
        Derivation signature (.wellFormedType context type)
  leftTypeOfEquality :
    {scope : Nat} → {context : K1uContext signature scope} →
      {left right : K1uRawType signature scope} →
      Derivation signature (.equalType context left right) →
        Derivation signature (.wellFormedType context left)
  rightTypeOfEquality :
    {scope : Nat} → {context : K1uContext signature scope} →
      {left right : K1uRawType signature scope} →
      Derivation signature (.equalType context left right) →
        Derivation signature (.wellFormedType context right)
  leftTypingOfEquality :
    {scope : Nat} → {context : K1uContext signature scope} →
      {left right : K1uRawTerm signature scope} →
      {type : K1uRawType signature scope} →
      Derivation signature (.equalTerm context left right type) →
        Derivation signature (.hasType context left type)
  rightTypingOfEquality :
    {scope : Nat} → {context : K1uContext signature scope} →
      {left right : K1uRawTerm signature scope} →
      {type : K1uRawType signature scope} →
      Derivation signature (.equalTerm context left right type) →
        Derivation signature (.hasType context right type)
  extensionType :
    {scope : Nat} → {context : K1uContext signature scope} →
      {type : K1uRawType signature scope} →
      Derivation signature (.wellFormedContext (context.append type)) →
        Derivation signature (.wellFormedType context type)
  checkedLevel :
    (rule : Rule signature) → {level : TowerLevel} →
      rule.1.checkedLevel = some level →
      TowerLevelWithin level signature.towerHeight

def k1uFormationInversion
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    K1uFormationInversion signature where
  contextOfType derivation :=
    k1uFormationConsequenceOfDerivation derivation
  contextOfPolynomial derivation :=
    k1uFormationConsequenceOfDerivation derivation
  contextOfCode derivation :=
    k1uFormationConsequenceOfDerivation derivation
  contextOfTyping derivation :=
    (k1uFormationConsequenceOfDerivation derivation).1
  typeOfTyping derivation :=
    (k1uFormationConsequenceOfDerivation derivation).2
  leftTypeOfEquality derivation :=
    (k1uFormationConsequenceOfDerivation derivation).1
  rightTypeOfEquality derivation :=
    (k1uFormationConsequenceOfDerivation derivation).2
  leftTypingOfEquality derivation :=
    (k1uFormationConsequenceOfDerivation derivation).1
  rightTypingOfEquality derivation :=
    (k1uFormationConsequenceOfDerivation derivation).2
  extensionType derivation :=
    k1uFormationConsequenceOfDerivation derivation
  checkedLevel rule _ exact := acceptedLevelWithin signature rule exact

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uContextFormationConsequence
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uFormationConsequence
#print axioms ConstitutiveSearch.TheoryReconstruction.firstK1uDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.secondK1uDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uFormationConsequenceOfRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uFormationConsequenceOfDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uFormationInversion
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uFormationInversion
/- AXIOM_AUDIT_END -/
