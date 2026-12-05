import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.Interpretation

/-! # Proof-relevant satisfaction for accepted canonical-universe rules -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

universe uCode uElement v

def K1uRuleSatisfaction
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    (code : K1uRuleCode theory.signature) :
    Type v :=
  CheckedSatisfactionList (K1uJudgmentSatisfaction interpretation)
      code.premises →
    K1uJudgmentSatisfaction interpretation code.conclusion

/-- Exact closure of the stage selected by the accepted bounded-level
receipt. -/
abbrev K1uStageClosureAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight) :=
  TarskiBasicClosure (interpretation.indexedTower.layer level receipt)

/-- Interpretation of one exact canonical code at every retained
environment. -/
abbrev K1uInterpretCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight)
    (_code : K1uCanonicalCode theory.signature scope level) :=
  (environment : interpretation.algebra.Environment scope) →
    (interpretation.indexedTower.layer level receipt).Code

/-- Conservative decoding law for one canonical code, exposed as a function
of its positive base-decoding receipt. -/
abbrev K1uBaseDecodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight)
    (code : K1uCanonicalCode theory.signature scope level) :=
  (baseDecoded : K1uBaseDecodedCanonicalCode code) →
    (environment : interpretation.algebra.Environment scope) →
      ExactTypeTransport
        ((interpretation.indexedTower.layer level receipt).El
          (interpretation.canonicalCodes.interpret level receipt environment
            code))
        (interpretation.algebra.decodeType
          (eraseK1uCanonicalCode theory.signature code) environment)

/-- Intrinsic decoding law of the lower-universe code. -/
abbrev K1uLowerUniverseDecodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (lower : TowerLevel)
    (receipt : TowerLevelWithin (.next lower)
      theory.signature.towerHeight) :=
  (environment : interpretation.algebra.Environment scope) →
    ExactTypeTransport
      ((interpretation.indexedTower.layer (.next lower) receipt).El
        (interpretation.canonicalCodes.interpret (.next lower) receipt
          environment (.lowerUniverse lower)))
      (interpretation.indexedTower.layer lower
        receipt.lowerInSameTower).Code

abbrev K1uEmptyCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight) : Prop :=
  (environment : interpretation.algebra.Environment scope) →
    interpretation.canonicalCodes.interpret level receipt environment
        (.empty) =
      (interpretation.indexedTower.closure level receipt).emptyUnit.emptyCode

abbrev K1uUnitCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight) : Prop :=
  (environment : interpretation.algebra.Environment scope) →
    interpretation.canonicalCodes.interpret level receipt environment
        (.unit) =
      (interpretation.indexedTower.closure level receipt).emptyUnit.unitCode

abbrev K1uSumCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight)
    (left right : K1uCanonicalCode theory.signature scope level) : Prop :=
  (environment : interpretation.algebra.Environment scope) →
    interpretation.canonicalCodes.interpret level receipt environment
        (.sum left right) =
      (interpretation.indexedTower.closure level receipt).sum.sumCode
        (interpretation.canonicalCodes.interpret level receipt environment left)
        (interpretation.canonicalCodes.interpret level receipt environment right)

abbrev K1uPiCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight)
    (domain : K1uCanonicalCode theory.signature scope level)
    (codomain : K1uCanonicalCode theory.signature (scope + 1) level) : Prop :=
  (environment : interpretation.algebra.Environment scope) →
    (domainDecoded : K1uBaseDecodedCanonicalCode domain) →
      interpretation.canonicalCodes.interpret level receipt environment
          (.pi domain codomain) =
        (interpretation.indexedTower.closure level receipt).piSigma.piCode
          (interpretation.canonicalCodes.interpret level receipt environment
            domain)
          (fun domainValue =>
            interpretation.canonicalCodes.interpret level receipt
              (interpretation.algebra.extendEnvironment environment
                (interpretation.algebra.decodeType
                  (eraseK1uCanonicalCode theory.signature domain) environment)
                ((interpretation.canonicalCodes.decodedExactly level receipt
                  environment domain domainDecoded).forward domainValue))
              codomain)

abbrev K1uSigmaCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight)
    (domain : K1uCanonicalCode theory.signature scope level)
    (codomain : K1uCanonicalCode theory.signature (scope + 1) level) : Prop :=
  (environment : interpretation.algebra.Environment scope) →
    (domainDecoded : K1uBaseDecodedCanonicalCode domain) →
      interpretation.canonicalCodes.interpret level receipt environment
          (.sigma domain codomain) =
        (interpretation.indexedTower.closure level receipt).piSigma.sigmaCode
          (interpretation.canonicalCodes.interpret level receipt environment
            domain)
          (fun domainValue =>
            interpretation.canonicalCodes.interpret level receipt
              (interpretation.algebra.extendEnvironment environment
                (interpretation.algebra.decodeType
                  (eraseK1uCanonicalCode theory.signature domain) environment)
                ((interpretation.canonicalCodes.decodedExactly level receipt
                  environment domain domainDecoded).forward domainValue))
              codomain)

abbrev K1uIdentityCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (level : TowerLevel)
    (receipt : TowerLevelWithin level theory.signature.towerHeight)
    (domain : K1uCanonicalCode theory.signature scope level)
    (left right : K1uRawTerm theory.signature scope) :=
  (environment : interpretation.algebra.Environment scope) →
    (baseDecoded : K1uBaseDecodedCanonicalCode domain) →
      Σ leftDecoded : interpretation.algebra.decodeTerm
          (eraseK1uTerm theory.signature left) environment,
        Σ rightDecoded : interpretation.algebra.decodeTerm
            (eraseK1uTerm theory.signature right) environment,
          PLift (interpretation.canonicalCodes.interpret level receipt
              environment (.identity domain left right) =
            (interpretation.indexedTower.closure level receipt).identity.identityCode
              (interpretation.canonicalCodes.interpret level receipt environment
                domain)
              ((interpretation.canonicalCodes.decodedExactly level receipt
                environment domain baseDecoded).backward
                  ((interpretation.algebra.termAtType environment
                    (eraseK1uCanonicalCode theory.signature domain)
                    (eraseK1uTerm theory.signature left)).forward leftDecoded))
              ((interpretation.canonicalCodes.decodedExactly level receipt
                environment domain baseDecoded).backward
                  ((interpretation.algebra.termAtType environment
                    (eraseK1uCanonicalCode theory.signature domain)
                    (eraseK1uTerm theory.signature right)).forward rightDecoded)))

abbrev K1uLiftCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (lower : TowerLevel)
    (receipt : TowerLevelWithin (.next lower)
      theory.signature.towerHeight)
    (code : K1uCanonicalCode theory.signature scope lower) : Prop :=
  (environment : interpretation.algebra.Environment scope) →
    interpretation.canonicalCodes.interpret (.next lower) receipt environment
        (.lift lower code) =
      (interpretation.indexedTower.successor lower receipt).liftCode
        (interpretation.canonicalCodes.interpret lower
          receipt.lowerInSameTower environment code)

abbrev K1uLowerUniverseCodeAuthority
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    {scope : Nat}
    (lower : TowerLevel)
    (receipt : TowerLevelWithin (.next lower)
      theory.signature.towerHeight) : Prop :=
  (environment : interpretation.algebra.Environment scope) →
    interpretation.canonicalCodes.interpret (.next lower) receipt environment
        (.lowerUniverse lower) =
      (interpretation.indexedTower.successor lower receipt).lowerUniverseCode

set_option linter.checkUnivs false in
/-- Rule-specific relative semantic operations for the canonical-universe
rules.  Every field is supplied the exact boundedness receipt and the exact
tower/code law corresponding to its constructor; there is no catch-all rule
correction. -/
structure K1uNewRuleSemanticAlgebra
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) :
    Type (max (max uCode uElement) v + 1) where
  typeUniverse : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uStageClosureAuthority interpretation level receipt →
      K1uRuleSatisfaction interpretation (.typeUniverse context level)
  typeEl : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (code : K1uCanonicalCode theory.signature scope level) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uInterpretCodeAuthority (scope := scope) interpretation level receipt code →
    K1uBaseDecodeAuthority (scope := scope) interpretation level receipt code →
      K1uRuleSatisfaction interpretation (.typeEl context level code)
  codeEmpty : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uEmptyCodeAuthority (scope := scope) interpretation level receipt →
      K1uRuleSatisfaction interpretation (.codeEmpty context level)
  codeUnit : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uUnitCodeAuthority (scope := scope) interpretation level receipt →
      K1uRuleSatisfaction interpretation (.codeUnit context level)
  codeSum : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (left right : K1uCanonicalCode theory.signature scope level) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uSumCodeAuthority (scope := scope) interpretation level receipt left right →
      K1uRuleSatisfaction interpretation (.codeSum context level left right)
  codePi : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (codomain : K1uCanonicalCode theory.signature (scope + 1) level) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uPiCodeAuthority (scope := scope) interpretation level receipt domain codomain →
      K1uRuleSatisfaction interpretation (.codePi context level domain codomain)
  codeSigma : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (codomain : K1uCanonicalCode theory.signature (scope + 1) level) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uSigmaCodeAuthority (scope := scope) interpretation level receipt domain codomain →
      K1uRuleSatisfaction interpretation
        (.codeSigma context level domain codomain)
  codeIdentity : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (left right : K1uRawTerm theory.signature scope) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uIdentityCodeAuthority (scope := scope) interpretation level receipt domain left right →
      K1uRuleSatisfaction interpretation
        (.codeIdentity context level domain left right)
  codeLift : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (lower : TowerLevel) →
    (code : K1uCanonicalCode theory.signature scope lower) →
    (receipt : TowerLevelWithin (.next lower) theory.signature.towerHeight) →
    K1uLiftCodeAuthority (scope := scope) interpretation lower receipt code →
      K1uRuleSatisfaction interpretation (.codeLift context lower code)
  codeLowerUniverse : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (lower : TowerLevel) →
    (receipt : TowerLevelWithin (.next lower) theory.signature.towerHeight) →
    K1uLowerUniverseCodeAuthority (scope := scope) interpretation lower receipt →
    K1uLowerUniverseDecodeAuthority (scope := scope) interpretation lower receipt →
      K1uRuleSatisfaction interpretation (.codeLowerUniverse context lower)
  quote : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (code : K1uCanonicalCode theory.signature scope level) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uInterpretCodeAuthority (scope := scope) interpretation level receipt code →
      K1uRuleSatisfaction interpretation (.quote context level code)
  elEmptyCompute : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uEmptyCodeAuthority (scope := scope) interpretation level receipt →
    K1uBaseDecodeAuthority (scope := scope) interpretation level receipt (.empty) →
      K1uRuleSatisfaction interpretation (.elEmptyCompute context level)
  elUnitCompute : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uUnitCodeAuthority (scope := scope) interpretation level receipt →
    K1uBaseDecodeAuthority (scope := scope) interpretation level receipt (.unit) →
      K1uRuleSatisfaction interpretation (.elUnitCompute context level)
  elSumCompute : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (left right : K1uCanonicalCode theory.signature scope level) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uSumCodeAuthority (scope := scope) interpretation level receipt left right →
    K1uBaseDecodeAuthority (scope := scope) interpretation level receipt (.sum left right) →
      K1uRuleSatisfaction interpretation (.elSumCompute context level left right)
  elPiCompute : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (codomain : K1uCanonicalCode theory.signature (scope + 1) level) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uPiCodeAuthority (scope := scope) interpretation level receipt domain codomain →
    K1uBaseDecodeAuthority (scope := scope) interpretation level receipt (.pi domain codomain) →
      K1uRuleSatisfaction interpretation
        (.elPiCompute context level domain codomain)
  elSigmaCompute : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (codomain : K1uCanonicalCode theory.signature (scope + 1) level) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uSigmaCodeAuthority (scope := scope) interpretation level receipt domain codomain →
    K1uBaseDecodeAuthority (scope := scope) interpretation level receipt (.sigma domain codomain) →
      K1uRuleSatisfaction interpretation
        (.elSigmaCompute context level domain codomain)
  elIdentityCompute : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (level : TowerLevel) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (left right : K1uRawTerm theory.signature scope) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    K1uIdentityCodeAuthority (scope := scope) interpretation level receipt domain left right →
    K1uBaseDecodeAuthority (scope := scope) interpretation level receipt
      (.identity domain left right) →
      K1uRuleSatisfaction interpretation
        (.elIdentityCompute context level domain left right)
  elLiftCompute : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (lower : TowerLevel) →
    (code : K1uCanonicalCode theory.signature scope lower) →
    (receipt : TowerLevelWithin (.next lower) theory.signature.towerHeight) →
    K1uLiftCodeAuthority (scope := scope) interpretation lower receipt code →
    K1uBaseDecodeAuthority (scope := scope) interpretation (.next lower) receipt (.lift lower code) →
      K1uRuleSatisfaction interpretation (.elLiftCompute context lower code)
  elLowerUniverseCompute : {scope : Nat} →
    (context : K1uContext theory.signature scope) →
    (lower : TowerLevel) →
    (receipt : TowerLevelWithin (.next lower) theory.signature.towerHeight) →
    K1uLowerUniverseCodeAuthority (scope := scope) interpretation lower receipt →
    K1uLowerUniverseDecodeAuthority (scope := scope) interpretation lower receipt →
      K1uRuleSatisfaction interpretation (.elLowerUniverseCompute context lower)

namespace K1uNewRuleSemanticAlgebra

/-- Exhaustive dispatcher for the universe-specific rule codes.  The accepted
rule supplies the boundedness receipt.  Each branch then passes the exact
stage, code equation and decoding law retained by the received
interpretation to the corresponding relative semantic operation. -/
def ruleCodeSound
    {theory : K1uTheory}
    {interpretation : K1uInterpretation.{uCode, uElement, v} theory}
    (semantics : K1uNewRuleSemanticAlgebra interpretation)
    (rule : (k1uRuleSystem theory.signature).Rule)
    (noBase : eraseK1uBaseRuleCode theory.signature rule.1 = none) :
    K1uRuleSatisfaction interpretation rule.1 := by
  rcases rule with ⟨code, accepted⟩
  cases code with
  | typeUniverse context level =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.typeUniverse context level receipt
        (interpretation.indexedTower.closure level receipt)
  | typeEl context level code =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.typeEl context level code receipt
        (fun environment =>
          interpretation.canonicalCodes.interpret level receipt environment code)
        (fun baseDecoded environment =>
          interpretation.canonicalCodes.decodedExactly level receipt environment
            code baseDecoded)
  | codeEmpty context level =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.codeEmpty context level receipt
        (interpretation.canonicalCodes.emptyCodeExact level receipt)
  | codeUnit context level =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.codeUnit context level receipt
        (interpretation.canonicalCodes.unitCodeExact level receipt)
  | codeSum context level left right =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.codeSum context level left right receipt
        (fun environment =>
          interpretation.canonicalCodes.sumCodeExact level receipt environment
            left right)
  | codePi context level domain codomain =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.codePi context level domain codomain receipt
        (fun environment domainDecoded =>
          interpretation.canonicalCodes.piCodeExact level receipt environment
            domain codomain domainDecoded)
  | codeSigma context level domain codomain =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.codeSigma context level domain codomain receipt
        (fun environment domainDecoded =>
          interpretation.canonicalCodes.sigmaCodeExact level receipt environment
            domain codomain domainDecoded)
  | codeIdentity context level domain left right =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.codeIdentity context level domain left right receipt
        (fun environment baseDecoded =>
          interpretation.canonicalCodes.identityCodeExact level receipt
            environment domain left right baseDecoded)
  | codeLift context lower code =>
      let receipt : TowerLevelWithin (.next lower)
          theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.codeLift context lower code receipt
        (fun environment =>
          interpretation.canonicalCodes.liftCodeExact lower receipt environment
            code)
  | codeLowerUniverse context lower =>
      let receipt : TowerLevelWithin (.next lower)
          theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.codeLowerUniverse context lower receipt
        (interpretation.canonicalCodes.lowerUniverseCodeExact lower receipt)
        (interpretation.canonicalCodes.lowerUniverseDecodedExactly lower receipt)
  | quote context level code =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.quote context level code receipt
        (fun environment =>
          interpretation.canonicalCodes.interpret level receipt environment code)
  | elEmptyCompute context level =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.elEmptyCompute context level receipt
        (interpretation.canonicalCodes.emptyCodeExact level receipt)
        (fun baseDecoded environment =>
          interpretation.canonicalCodes.decodedExactly level receipt environment
            (.empty) baseDecoded)
  | elUnitCompute context level =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.elUnitCompute context level receipt
        (interpretation.canonicalCodes.unitCodeExact level receipt)
        (fun baseDecoded environment =>
          interpretation.canonicalCodes.decodedExactly level receipt environment
            (.unit) baseDecoded)
  | elSumCompute context level left right =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.elSumCompute context level left right receipt
        (fun environment =>
          interpretation.canonicalCodes.sumCodeExact level receipt environment
            left right)
        (fun baseDecoded environment =>
          interpretation.canonicalCodes.decodedExactly level receipt environment
            (.sum left right) baseDecoded)
  | elPiCompute context level domain codomain =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.elPiCompute context level domain codomain receipt
        (fun environment domainDecoded =>
          interpretation.canonicalCodes.piCodeExact level receipt environment
            domain codomain domainDecoded)
        (fun baseDecoded environment =>
          interpretation.canonicalCodes.decodedExactly level receipt environment
            (.pi domain codomain) baseDecoded)
  | elSigmaCompute context level domain codomain =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.elSigmaCompute context level domain codomain receipt
        (fun environment domainDecoded =>
          interpretation.canonicalCodes.sigmaCodeExact level receipt environment
            domain codomain domainDecoded)
        (fun baseDecoded environment =>
          interpretation.canonicalCodes.decodedExactly level receipt environment
            (.sigma domain codomain) baseDecoded)
  | elIdentityCompute context level domain left right =>
      let receipt : TowerLevelWithin level theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.elIdentityCompute context level domain left right receipt
        (fun environment baseDecoded =>
          interpretation.canonicalCodes.identityCodeExact level receipt
            environment domain left right baseDecoded)
        (fun baseDecoded environment =>
          interpretation.canonicalCodes.decodedExactly level receipt environment
            (.identity domain left right) baseDecoded)
  | elLiftCompute context lower code =>
      let receipt : TowerLevelWithin (.next lower)
          theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.elLiftCompute context lower code receipt
        (fun environment =>
          interpretation.canonicalCodes.liftCodeExact lower receipt environment
            code)
        (fun baseDecoded environment =>
          interpretation.canonicalCodes.decodedExactly (.next lower) receipt
            environment (.lift lower code) baseDecoded)
  | elLowerUniverseCompute context lower =>
      let receipt : TowerLevelWithin (.next lower)
          theory.signature.towerHeight :=
        TowerLevelWithin.ofCheck accepted
      exact semantics.elLowerUniverseCompute context lower receipt
        (interpretation.canonicalCodes.lowerUniverseCodeExact lower receipt)
        (interpretation.canonicalCodes.lowerUniverseDecodedExactly lower receipt)
  | contextEmpty | contextExtend _ _ | typeEmpty _ | typeUnit _
  | typePi _ _ _ | typeSigma _ _ _ | typeSum _ _ _
  | typeIdentity _ _ _ _ | typeRelation _ _ _
  | polynomialConstant _ _ | polynomialRecursive _
  | polynomialSum _ _ _ | polynomialProduct _ _ _ | typeW _ _
  | «variable» _ _ | emptyElim _ _ _ | unitIntro _
  | unitElim _ _ _ _
  | abstraction _ _ _ _ | application _ _ _ _ _
  | sigmaPair _ _ _ _ _ | sigmaFirst _ _ _ _ | sigmaSecond _ _ _ _
  | sumLeft _ _ _ _ | sumRight _ _ _ _ | sumElim _ _ _ _ _ _ _
  | refl _ _ _ | identityElim _ _ _ _ _ _ _ | wSup _ _ _
  | polynomialMap _ _ _ _ _ _ | wRec _ _ _ _ _
  | typeReflexivity _ _ | typeSymmetry _ _ _
  | typeTransitivity _ _ _ _ | termReflexivity _ _ _
  | termSymmetry _ _ _ _ | termTransitivity _ _ _ _ _
  | conversion _ _ _ _ | typeSigmaCongruence _ _ _ _
  | sigmaPairCongruence _ _ _ _ _ _ | typePiCongruence _ _ _ _
  | piAbstractionCongruence _ _ _ _ _
  | piApplicationCongruence _ _ _ _ _ _
  | sumLeftCongruence _ _ _ _ _ | sumRightCongruence _ _ _ _ _
  | nondependentApplicationArgumentCongruence _ _ _ _ _ _
  | betaUnit _ _ _
  | betaPi _ _ _ _ _ | betaPiTypedEndpoints _ _ _ _ _
  | betaSigmaFirst _ _ _ _ _ | betaSigmaSecond _ _ _ _ _
  | betaSumLeft _ _ _ _ _ _ _ | betaSumRight _ _ _ _ _ _ _
  | betaIdentity _ _ _ _ _ | betaW _ _ _ _ _
  | betaPolynomialMapConstant _ _ _ _ _ _
  | betaPolynomialMapRecursive _ _ _ _ _
  | betaPolynomialMapSumLeft _ _ _ _ _ _ _
  | betaPolynomialMapSumRight _ _ _ _ _ _ _
  | betaPolynomialMapProduct _ _ _ _ _ _ _ =>
      exact False.elim (by
        change some _ = none at noBase
        cases noBase)

end K1uNewRuleSemanticAlgebra

set_option linter.checkUnivs false in
/-- A relative universe model contains a structured semantic algebra for the
new rules.  The accepted-rule boundedness receipt is still consumed by the
dispatcher, while inherited correction comes only from the base model. -/
structure K1uSourceModel (theory : K1uTheory) :
    Type (max (max uCode uElement) v + 1) where
  interpretation : K1uInterpretation.{uCode, uElement, v} theory
  newRules : K1uNewRuleSemanticAlgebra interpretation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uStageClosureAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uInterpretCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uBaseDecodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uLowerUniverseDecodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uEmptyCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uUnitCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSumCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uPiCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSigmaCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uIdentityCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uLiftCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uLowerUniverseCodeAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uNewRuleSemanticAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uNewRuleSemanticAlgebra.ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSourceModel
/- AXIOM_AUDIT_END -/
