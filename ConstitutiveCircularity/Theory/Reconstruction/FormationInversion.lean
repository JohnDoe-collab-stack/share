import ConstitutiveCircularity.Theory.Reconstruction.Checking

/-!
# Constructive formation inversion for `K1p`

Every consequence is extracted from the exact premise derivations stored by
the received rule application.  No formation proof is reconstructed from the
shape of the conclusion.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1pChecking

/-- Formation retained by a derivation of a context. -/
def K1pContextFormationConsequence
    (signature : K1pBindingSignature) :
    {scope : Nat} → K1pContext signature scope → Type
  | _, .empty => Unit
  | _, .extend context type =>
      Derivation signature (.wellFormedType context type)

/-- Exact formation information required by each judgment form. -/
def K1pFormationConsequence
    (signature : K1pBindingSignature) : K1pJudgment signature → Type
  | .wellFormedContext context =>
      K1pContextFormationConsequence signature context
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

def firstK1pDerivation
    {signature : K1pBindingSignature}
    {head : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    DerivationList signature (head :: tail) → Derivation signature head
  | .cons head _ => head

def secondK1pDerivation
    {signature : K1pBindingSignature}
    {first second : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    DerivationList signature (first :: second :: tail) →
      Derivation signature second
  | .cons _ (.cons second _) => second

/-- Consume one checked rule application and return exactly the formation
authorities stored in its premises. -/
def k1pFormationConsequenceOfRule
    {signature : K1pBindingSignature}
    (rule : Rule signature)
    (premises : DerivationList signature
      ((k1pRuleSystem signature).premises rule)) :
    K1pFormationConsequence signature
      ((k1pRuleSystem signature).conclusion rule) :=
  match rule with
  | ⟨code, _accepted⟩ =>
      match code with
      | .contextEmpty => ()
      | .contextExtend _ _ => secondK1pDerivation premises
      | .typeEmpty _ | .typeUnit _
      | .typePi _ _ _ | .typeSigma _ _ _ | .typeSum _ _ _
      | .typeIdentity _ _ _ _ | .typeRelation _ _ _ | .typeW _ _
      | .polynomialConstant _ _ | .polynomialRecursive _
      | .polynomialSum _ _ _ | .polynomialProduct _ _ _ =>
          firstK1pDerivation premises
      | .variable _ _ | .emptyElim _ _ _ | .unitIntro _
      | .unitElim _ _ _ _
      | .abstraction _ _ _ _ | .application _ _ _ _ _
      | .sigmaPair _ _ _ _ _ | .sigmaFirst _ _ _ _
      | .sigmaSecond _ _ _ _ | .sumLeft _ _ _ _ | .sumRight _ _ _ _
      | .sumElim _ _ _ _ _ _ _ | .refl _ _ _
      | .identityElim _ _ _ _ _ _ _ | .wSup _ _ _
      | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
      | .conversion _ _ _ _ =>
          ⟨firstK1pDerivation premises, secondK1pDerivation premises⟩
      | .typeReflexivity _ _ =>
          let formation := firstK1pDerivation premises
          ⟨formation, formation⟩
      | .typeSymmetry _ _ _ | .typeTransitivity _ _ _ _ =>
          ⟨firstK1pDerivation premises, secondK1pDerivation premises⟩
      | .termReflexivity _ _ _ =>
          let typing := firstK1pDerivation premises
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
      | .betaPolynomialMapProduct _ _ _ _ _ _ _ =>
          ⟨firstK1pDerivation premises, secondK1pDerivation premises⟩

/-- Formation inversion on the exact derivation received. -/
def k1pFormationConsequenceOfDerivation
    {signature : K1pBindingSignature}
    {judgment : K1pJudgment signature}
    (derivation : Derivation signature judgment) :
    K1pFormationConsequence signature judgment :=
  match derivation with
  | .apply rule premises => k1pFormationConsequenceOfRule rule premises

/-- One checked derivation exposed without losing the exact conclusion
equation that indexes its stored rule application.  Keeping this equation
explicit avoids dependent elimination through the proof field of `Rule`. -/
structure K1pExposedDerivation (signature : K1pBindingSignature)
    (judgment : K1pJudgment signature) where
  rule : Rule signature
  conclusionExact :
    (k1pRuleSystem signature).conclusion rule = judgment
  premises : DerivationList signature
    ((k1pRuleSystem signature).premises rule)

/-- Expose the received application and its ordered stored premises. -/
def exposeK1pDerivation
    {signature : K1pBindingSignature}
    {judgment : K1pJudgment signature}
    (derivation : Derivation signature judgment) :
    K1pExposedDerivation signature judgment :=
  match derivation with
  | .apply rule premises => ⟨rule, rfl, premises⟩

/-- Exact domain and codomain formation receipts stored by a derivation of a
`Pi` type.  The rule code is identified from its explicit conclusion
equation before the dependent premise list is opened. -/
def k1pPiFormationPremises
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {domain : K1pRawType signature scope}
    {codomain : K1pRawType signature (scope + 1)}
    (derivation : Derivation signature
      (.wellFormedType context (.pi domain codomain))) :
    Derivation signature (.wellFormedType context domain) ×
      Derivation signature
        (.wellFormedType (context.append domain) codomain) := by
  let exposed := exposeK1pDerivation derivation
  rcases exposed with ⟨⟨code, accepted⟩, exact, premises⟩
  cases code <;>
    simp only [k1pRuleSystem, CheckedRuleSystem.conclusion,
      K1pRuleCode.conclusion] at exact
  all_goals cases exact
  case typePi =>
    cases premises with
    | cons _ remaining =>
        cases remaining with
        | cons domainFormation remaining =>
            cases remaining with
            | cons codomainFormation remaining =>
                exact ⟨domainFormation, codomainFormation⟩

/-- Public inversion interface of the reconstructible fragment. -/
structure K1pFormationInversion (signature : K1pBindingSignature) where
  contextOfType :
    {scope : Nat} → {context : K1pContext signature scope} →
      {type : K1pRawType signature scope} →
      Derivation signature (.wellFormedType context type) →
        Derivation signature (.wellFormedContext context)
  contextOfPolynomial :
    {scope : Nat} → {context : K1pContext signature scope} →
      {code : K1pPolynomialCode signature scope} →
      Derivation signature (.wellFormedPolynomial context code) →
        Derivation signature (.wellFormedContext context)
  contextOfTyping :
    {scope : Nat} → {context : K1pContext signature scope} →
      {term : K1pRawTerm signature scope} →
      {type : K1pRawType signature scope} →
      Derivation signature (.hasType context term type) →
        Derivation signature (.wellFormedContext context)
  typeOfTyping :
    {scope : Nat} → {context : K1pContext signature scope} →
      {term : K1pRawTerm signature scope} →
      {type : K1pRawType signature scope} →
      Derivation signature (.hasType context term type) →
        Derivation signature (.wellFormedType context type)
  leftTypeOfEquality :
    {scope : Nat} → {context : K1pContext signature scope} →
      {left right : K1pRawType signature scope} →
      Derivation signature (.equalType context left right) →
        Derivation signature (.wellFormedType context left)
  rightTypeOfEquality :
    {scope : Nat} → {context : K1pContext signature scope} →
      {left right : K1pRawType signature scope} →
      Derivation signature (.equalType context left right) →
        Derivation signature (.wellFormedType context right)
  leftTypingOfEquality :
    {scope : Nat} → {context : K1pContext signature scope} →
      {left right : K1pRawTerm signature scope} →
      {type : K1pRawType signature scope} →
      Derivation signature (.equalTerm context left right type) →
        Derivation signature (.hasType context left type)
  rightTypingOfEquality :
    {scope : Nat} → {context : K1pContext signature scope} →
      {left right : K1pRawTerm signature scope} →
      {type : K1pRawType signature scope} →
      Derivation signature (.equalTerm context left right type) →
        Derivation signature (.hasType context right type)
  extensionType :
    {scope : Nat} → {context : K1pContext signature scope} →
      {type : K1pRawType signature scope} →
      Derivation signature (.wellFormedContext (context.append type)) →
        Derivation signature (.wellFormedType context type)

def k1pFormationInversion
    (signature : K1pBindingSignature) : K1pFormationInversion signature where
  contextOfType derivation :=
    k1pFormationConsequenceOfDerivation derivation
  contextOfPolynomial derivation :=
    k1pFormationConsequenceOfDerivation derivation
  contextOfTyping derivation :=
    (k1pFormationConsequenceOfDerivation derivation).1
  typeOfTyping derivation :=
    (k1pFormationConsequenceOfDerivation derivation).2
  leftTypeOfEquality derivation :=
    (k1pFormationConsequenceOfDerivation derivation).1
  rightTypeOfEquality derivation :=
    (k1pFormationConsequenceOfDerivation derivation).2
  leftTypingOfEquality derivation :=
    (k1pFormationConsequenceOfDerivation derivation).1
  rightTypingOfEquality derivation :=
    (k1pFormationConsequenceOfDerivation derivation).2
  extensionType derivation :=
    k1pFormationConsequenceOfDerivation derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextFormationConsequence
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pFormationConsequence
#print axioms ConstitutiveSearch.TheoryReconstruction.firstK1pDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.secondK1pDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pFormationConsequenceOfRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pFormationConsequenceOfDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pExposedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.exposeK1pDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pPiFormationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pFormationInversion
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pFormationInversion
/- AXIOM_AUDIT_END -/
