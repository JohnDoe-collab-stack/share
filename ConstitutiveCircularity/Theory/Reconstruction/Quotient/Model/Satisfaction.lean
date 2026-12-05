import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.Interpretation

/-! # Proof-relevant satisfaction for quotient source and target rules -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

def K1qRuleSatisfaction
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (code : K1qRuleCode theory.signature) : Type v :=
  CheckedSatisfactionList (K1qJudgmentSatisfaction interpretation)
      code.premises →
    K1qJudgmentSatisfaction interpretation code.conclusion

/-- The two formation receipts retained by the internal presentation and
interpreted by the exact base model. -/
abbrev K1qFormationAuthority
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (symbol : Fin theory.signature.presentationCount) : Type v :=
  SourceJudgmentSatisfaction
      interpretation.algebra.baseModel.interpretation
      (.wellFormedType .empty
        (theory.signature.presentation symbol).source) ×
    SourceJudgmentSatisfaction
      interpretation.algebra.baseModel.interpretation
      (.wellFormedType .empty
        (theory.signature.presentation symbol).normal)

/-- The normalizer decoded from the exact terms retained by the selected
presentation. -/
abbrev K1qNormalizeAuthority
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (symbol : Fin theory.signature.presentationCount) : Type v :=
  (interpretation.presentation symbol).Source →
    (interpretation.presentation symbol).Normal

/-- The representative decoded from the exact terms retained by the selected
presentation. -/
abbrev K1qRepresentativeAuthority
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (symbol : Fin theory.signature.presentationCount) : Type v :=
  (interpretation.presentation symbol).Normal →
    (interpretation.presentation symbol).Source

/-- Exact normalization of every decoded representative. -/
abbrev K1qRepresentativeNormalizesAuthority
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (symbol : Fin theory.signature.presentationCount) : Prop :=
  (normal : (interpretation.presentation symbol).Normal) →
    (interpretation.presentation symbol).normalize
        ((interpretation.presentation symbol).representative normal) = normal

/-- Exact preservation of normalization by the decoded relation. -/
abbrev K1qRelatedNormalizesAuthority
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (symbol : Fin theory.signature.presentationCount) : Prop :=
  {left right : (interpretation.presentation symbol).Source} →
    (interpretation.presentation symbol).Related left right →
      (interpretation.presentation symbol).normalize left =
        (interpretation.presentation symbol).normalize right

/-- The complete effective quotient calculated from the retained terms and
their decoded laws. -/
abbrev K1qEffectiveAuthority
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (symbol : Fin theory.signature.presentationCount) :=
  ConstitutiveReconstruction.EffectiveQuotientPresentation
    (interpretation.presentation symbol).Source
    (interpretation.presentation symbol).Related
    (interpretation.presentation symbol).Normal

/-- Rule-specific relative semantic operations for the genuinely new
quotient rules.  There is deliberately no catch-all correction function:
each field receives the exact decoded operation or law that its rule family
must consume. -/
structure K1qNewRuleSemanticAlgebra
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory) where
  typeQuotient : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    K1qFormationAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation (.typeQuotient context symbol)
  quotientClass : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (source : K1qRawTerm theory.signature scope) →
    K1qNormalizeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation (.quotientClass context symbol source)
  quotientLift : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (normal : K1qRawTerm theory.signature scope) →
    K1qRepresentativeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation (.quotientLift context symbol normal)
  quotientRead : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (quotient : K1qRawTerm theory.signature scope) →
    K1qNormalizeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation (.quotientRead context symbol quotient)
  quotientElim : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (result : K1qRawType theory.signature scope) →
    (map respects quotient : K1qRawTerm theory.signature scope) →
    K1qEffectiveAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientElim context symbol result map respects quotient)
  quotientReadLift : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (normal : K1qRawTerm theory.signature scope) →
    K1qRepresentativeNormalizesAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientReadLift context symbol normal)
  quotientLiftRead : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (quotient : K1qRawTerm theory.signature scope) →
    K1qRepresentativeNormalizesAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientLiftRead context symbol quotient)
  quotientClassNormalize : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (source : K1qRawTerm theory.signature scope) →
    K1qNormalizeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientClassNormalize context symbol source)
  quotientRelated : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (left right witness : K1qRawTerm theory.signature scope) →
    K1qRelatedNormalizesAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientRelated context symbol left right witness)
  quotientElimCompute : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (result : K1qRawType theory.signature scope) →
    (map respects quotient : K1qRawTerm theory.signature scope) →
    K1qRepresentativeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientElimCompute context symbol result map respects quotient)
  quotientClassCongruence : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (left right : K1qRawTerm theory.signature scope) →
    K1qNormalizeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientClassCongruence context symbol left right)
  quotientLiftCongruence : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (left right : K1qRawTerm theory.signature scope) →
    K1qRepresentativeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientLiftCongruence context symbol left right)
  quotientReadCongruence : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (left right : K1qRawTerm theory.signature scope) →
    K1qNormalizeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientReadCongruence context symbol left right)
  quotientElimArgumentCongruence : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (result : K1qRawType theory.signature scope) →
    (map respects left right : K1qRawTerm theory.signature scope) →
    K1qRepresentativeAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientElimArgumentCongruence context symbol result map respects
          left right)
  quotientClassBetaIdentity : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (result : K1qRawType theory.signature scope) →
    (map respects source : K1qRawTerm theory.signature scope) →
    K1qRelatedNormalizesAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientClassBetaIdentity context symbol result map respects source)
  quotientFactorizationUnique : {scope : Nat} →
    (context : K1qContext theory.signature scope) →
    (symbol : Fin theory.signature.presentationCount) →
    (result : K1qRawType theory.signature scope) →
    (map candidate commutes normal : K1qRawTerm theory.signature scope) →
    K1qEffectiveAuthority interpretation symbol →
      K1qRuleSatisfaction interpretation
        (.quotientFactorizationUnique context symbol result map candidate
          commutes normal)

namespace K1qNewRuleSemanticAlgebra

/-- Exhaustive dispatcher for the quotient-specific rule codes.  Each branch
calculates the exact authority from the presentation stored in the received
interpretation before invoking its corresponding semantic operation. -/
def ruleCodeSound
    {theory : K1qTheory}
    {interpretation : K1qInterpretation.{v} theory}
    (semantics : K1qNewRuleSemanticAlgebra interpretation)
    (code : K1qRuleCode theory.signature)
    (noBase : eraseK1qBaseRuleCode theory.signature code = none) :
    K1qRuleSatisfaction interpretation code :=
  match code with
  | .typeQuotient context symbol =>
      semantics.typeQuotient context symbol
        ((interpretation.presentation symbol).sourceFormationWitness.1,
          (interpretation.presentation symbol).normalFormationWitness.1)
  | .quotientClass context symbol source =>
      semantics.quotientClass context symbol source
        (interpretation.presentation symbol).normalize
  | .quotientLift context symbol normal =>
      semantics.quotientLift context symbol normal
        (interpretation.presentation symbol).representative
  | .quotientRead context symbol quotient =>
      semantics.quotientRead context symbol quotient
        (interpretation.presentation symbol).normalize
  | .quotientElim context symbol result map respects quotient =>
      semantics.quotientElim context symbol result map respects quotient
        (interpretation.presentation symbol).toEffective
  | .quotientReadLift context symbol normal =>
      semantics.quotientReadLift context symbol normal
        (interpretation.presentation symbol).representativeNormalizes
  | .quotientLiftRead context symbol quotient =>
      semantics.quotientLiftRead context symbol quotient
        (interpretation.presentation symbol).representativeNormalizes
  | .quotientClassNormalize context symbol source =>
      semantics.quotientClassNormalize context symbol source
        (interpretation.presentation symbol).normalize
  | .quotientRelated context symbol left right witness =>
      semantics.quotientRelated context symbol left right witness
        (interpretation.presentation symbol).relatedNormalizes
  | .quotientElimCompute context symbol result map respects quotient =>
      semantics.quotientElimCompute context symbol result map respects
        quotient (interpretation.presentation symbol).representative
  | .quotientClassCongruence context symbol left right =>
      semantics.quotientClassCongruence context symbol left right
        (interpretation.presentation symbol).normalize
  | .quotientLiftCongruence context symbol left right =>
      semantics.quotientLiftCongruence context symbol left right
        (interpretation.presentation symbol).representative
  | .quotientReadCongruence context symbol left right =>
      semantics.quotientReadCongruence context symbol left right
        (interpretation.presentation symbol).normalize
  | .quotientElimArgumentCongruence context symbol result map respects left right =>
      semantics.quotientElimArgumentCongruence context symbol result map
        respects left right (interpretation.presentation symbol).representative
  | .quotientClassBetaIdentity context symbol result map respects source =>
      semantics.quotientClassBetaIdentity context symbol result map
        respects source (interpretation.presentation symbol).relatedNormalizes
  | .quotientFactorizationUnique context symbol result map candidate commutes normal =>
      semantics.quotientFactorizationUnique context symbol result map
        candidate commutes normal (interpretation.presentation symbol).toEffective
  | .contextEmpty | .contextExtend _ _ | .typeEmpty _ | .typeUnit _
  | .typePi _ _ _ | .typeSigma _ _ _ | .typeSum _ _ _
  | .typeIdentity _ _ _ _ | .typeRelation _ _ _
  | .polynomialConstant _ _ | .polynomialRecursive _
  | .polynomialSum _ _ _ | .polynomialProduct _ _ _ | .typeW _ _
  | .variable _ _ | .emptyElim _ _ _ | .unitIntro _
  | .unitElim _ _ _ _
  | .abstraction _ _ _ _ | .application _ _ _ _ _
  | .sigmaPair _ _ _ _ _ | .sigmaFirst _ _ _ _ | .sigmaSecond _ _ _ _
  | .sumLeft _ _ _ _ | .sumRight _ _ _ _ | .sumElim _ _ _ _ _ _ _
  | .refl _ _ _ | .identityElim _ _ _ _ _ _ _ | .wSup _ _ _
  | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
  | .typeReflexivity _ _ | .typeSymmetry _ _ _
  | .typeTransitivity _ _ _ _ | .termReflexivity _ _ _
  | .termSymmetry _ _ _ _ | .termTransitivity _ _ _ _ _
  | .conversion _ _ _ _ | .typeSigmaCongruence _ _ _ _
  | .sigmaPairCongruence _ _ _ _ _ _ | .typePiCongruence _ _ _ _
  | .piAbstractionCongruence _ _ _ _ _
  | .piApplicationCongruence _ _ _ _ _ _
  | .sumLeftCongruence _ _ _ _ _ | .sumRightCongruence _ _ _ _ _
  | .nondependentApplicationArgumentCongruence _ _ _ _ _ _
  | .betaUnit _ _ _
  | .betaPi _ _ _ _ _ | .betaPiTypedEndpoints _ _ _ _ _
  | .betaSigmaFirst _ _ _ _ _ | .betaSigmaSecond _ _ _ _ _
  | .betaSumLeft _ _ _ _ _ _ _ | .betaSumRight _ _ _ _ _ _ _
  | .betaIdentity _ _ _ _ _ | .betaW _ _ _ _ _
  | .betaPolynomialMapConstant _ _ _ _ _ _
  | .betaPolynomialMapRecursive _ _ _ _ _
  | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
  | .betaPolynomialMapSumRight _ _ _ _ _ _ _
  | .betaPolynomialMapProduct _ _ _ _ _ _ _ =>
      False.elim (by
        change some _ = none at noBase
        contradiction)

end K1qNewRuleSemanticAlgebra

/-- A relative source model receives one operation for each genuinely new
rule family.  The 60 base cases remain calculated by exact transport from the
retained base model. -/
structure K1qSourceModel (theory : K1qTheory) where
  interpretation : K1qInterpretation.{v} theory
  newRules : K1qNewRuleSemanticAlgebra interpretation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qFormationAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qNormalizeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRepresentativeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRepresentativeNormalizesAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelatedNormalizesAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qEffectiveAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qNewRuleSemanticAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qNewRuleSemanticAlgebra.ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSourceModel
/- AXIOM_AUDIT_END -/
