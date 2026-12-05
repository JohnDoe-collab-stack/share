import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.TowerIndexing

/-!
# Receipt-indexed interpretation of canonical universe codes

The interpreter is semantic authority received together with exact laws.  It
can be called only with a bounded-level receipt, and its result belongs to the
exact retained stage selected by that receipt.  The equations below force the
empty, unit, sum, dependent-product, dependent-sum, identity, lift and
lower-universe constructors to consume the corresponding closure or successor
stored in the produced tower.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

universe uCode uElement v

/-- Positive evidence that a canonical code is decoded by the conservative
`K₁ᵖ` projection.  `lowerUniverse` has no constructor here: its semantic
meaning is instead the retained lower code carrier, recorded by the separate
exact field below. -/
inductive K1uBaseDecodedCanonicalCode
    {base : ReconstructibleTheory} {signature : K1uSignature base} :
    {scope : Nat} → {level : TowerLevel} →
      K1uCanonicalCode signature scope level → Type
  | empty {scope level} : K1uBaseDecodedCanonicalCode (.empty :
      K1uCanonicalCode signature scope level)
  | unit {scope level} : K1uBaseDecodedCanonicalCode (.unit :
      K1uCanonicalCode signature scope level)
  | sum {scope level}
      {left right : K1uCanonicalCode signature scope level} :
      K1uBaseDecodedCanonicalCode left →
      K1uBaseDecodedCanonicalCode right →
      K1uBaseDecodedCanonicalCode (.sum left right)
  | pi {scope level}
      {domain : K1uCanonicalCode signature scope level}
      {codomain : K1uCanonicalCode signature (scope + 1) level} :
      K1uBaseDecodedCanonicalCode domain →
      K1uBaseDecodedCanonicalCode codomain →
      K1uBaseDecodedCanonicalCode (.pi domain codomain)
  | sigma {scope level}
      {domain : K1uCanonicalCode signature scope level}
      {codomain : K1uCanonicalCode signature (scope + 1) level} :
      K1uBaseDecodedCanonicalCode domain →
      K1uBaseDecodedCanonicalCode codomain →
      K1uBaseDecodedCanonicalCode (.sigma domain codomain)
  | identity {scope level}
      {domain : K1uCanonicalCode signature scope level}
      {left right : K1uRawTerm signature scope} :
      K1uBaseDecodedCanonicalCode domain →
      K1uBaseDecodedCanonicalCode (.identity domain left right)
  | lift {scope} {lower : TowerLevel}
      {code : K1uCanonicalCode signature scope lower} :
      K1uBaseDecodedCanonicalCode code →
      K1uBaseDecodedCanonicalCode (.lift lower code)

structure K1uCanonicalCodeInterpretation
    (theory : K1uTheory)
    (algebra : K1uEnvironmentAlgebra.{v} theory)
    (indexed : IndexedClosedTarskiTower.{uCode, uElement} theory.signature) :
    Type (max (max uCode uElement) v + 1) where
  interpret : {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    algebra.Environment scope →
    K1uCanonicalCode theory.signature scope level →
      (indexed.layer level receipt).Code
  decodedExactly : {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
    (code : K1uCanonicalCode theory.signature scope level) →
    K1uBaseDecodedCanonicalCode code →
      ExactTypeTransport
        ((indexed.layer level receipt).El
          (interpret level receipt environment code))
        (algebra.decodeType
          (eraseK1uCanonicalCode theory.signature code) environment)
  lowerUniverseDecodedExactly : {scope : Nat} →
    (lower : TowerLevel) →
    (receipt : TowerLevelWithin (.next lower)
      theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
      ExactTypeTransport
        ((indexed.layer (.next lower) receipt).El
          (interpret (.next lower) receipt environment
            (.lowerUniverse lower)))
        (indexed.layer lower receipt.lowerInSameTower).Code
  emptyCodeExact : {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
      interpret level receipt environment (.empty) =
        (indexed.closure level receipt).emptyUnit.emptyCode
  unitCodeExact : {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
      interpret level receipt environment (.unit) =
        (indexed.closure level receipt).emptyUnit.unitCode
  sumCodeExact : {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
    (left right : K1uCanonicalCode theory.signature scope level) →
      interpret level receipt environment (.sum left right) =
        (indexed.closure level receipt).sum.sumCode
          (interpret level receipt environment left)
          (interpret level receipt environment right)
  piCodeExact : {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (codomain : K1uCanonicalCode theory.signature (scope + 1) level) →
    (domainDecoded : K1uBaseDecodedCanonicalCode domain) →
      interpret level receipt environment (.pi domain codomain) =
        (indexed.closure level receipt).piSigma.piCode
          (interpret level receipt environment domain)
          (fun domainValue =>
            interpret level receipt
              (algebra.extendEnvironment environment
                (algebra.decodeType
                  (eraseK1uCanonicalCode theory.signature domain) environment)
                ((decodedExactly level receipt environment domain
                  domainDecoded).forward domainValue))
              codomain)
  sigmaCodeExact : {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (codomain : K1uCanonicalCode theory.signature (scope + 1) level) →
    (domainDecoded : K1uBaseDecodedCanonicalCode domain) →
      interpret level receipt environment (.sigma domain codomain) =
        (indexed.closure level receipt).piSigma.sigmaCode
          (interpret level receipt environment domain)
          (fun domainValue =>
            interpret level receipt
              (algebra.extendEnvironment environment
                (algebra.decodeType
                  (eraseK1uCanonicalCode theory.signature domain) environment)
                ((decodedExactly level receipt environment domain
                  domainDecoded).forward domainValue))
              codomain)
  identityCodeExact : {scope : Nat} →
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
    (domain : K1uCanonicalCode theory.signature scope level) →
    (left right : K1uRawTerm theory.signature scope) →
    (baseDecoded : K1uBaseDecodedCanonicalCode domain) →
      Σ leftDecoded : algebra.decodeTerm
          (eraseK1uTerm theory.signature left) environment,
        Σ rightDecoded : algebra.decodeTerm
            (eraseK1uTerm theory.signature right) environment,
          PLift (interpret level receipt environment (.identity domain left right) =
            (indexed.closure level receipt).identity.identityCode
              (interpret level receipt environment domain)
              ((decodedExactly level receipt environment domain baseDecoded).backward
                ((algebra.termAtType environment
                  (eraseK1uCanonicalCode theory.signature domain)
                  (eraseK1uTerm theory.signature left)).forward leftDecoded))
              ((decodedExactly level receipt environment domain baseDecoded).backward
                ((algebra.termAtType environment
                  (eraseK1uCanonicalCode theory.signature domain)
                  (eraseK1uTerm theory.signature right)).forward rightDecoded)))
  liftCodeExact : {scope : Nat} →
    (lower : TowerLevel) →
    (receipt : TowerLevelWithin (.next lower)
      theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
    (code : K1uCanonicalCode theory.signature scope lower) →
      interpret (.next lower) receipt environment (.lift lower code) =
        (indexed.successor lower receipt).liftCode
          (interpret lower receipt.lowerInSameTower environment code)
  lowerUniverseCodeExact : {scope : Nat} →
    (lower : TowerLevel) →
    (receipt : TowerLevelWithin (.next lower)
      theory.signature.towerHeight) →
    (environment : algebra.Environment scope) →
      interpret (.next lower) receipt environment (.lowerUniverse lower) =
        (indexed.successor lower receipt).lowerUniverseCode

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uBaseDecodedCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uCanonicalCodeInterpretation
/- AXIOM_AUDIT_END -/
