import ConstitutiveCircularity.Reference.FinitaryDependent.Adapter
import ConstitutiveCircularity.Theory.Model.ContextualCoverage

/-!
# Certified comparison with the independent named calculation

The comparison receipt stores both directions.  Its forward component is the
actual adapter result.  Its return component is calculated from that result,
returns the identical de Bruijn code, and is alpha-equivalent to the named
source.  The same adapter is then consumed by the uniform derivational and
contextual coverage theorems.
-/

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def bindingNameAt? : List NamedBinding → Nat → Option Name
  | [], _ => none
  | binding :: _, 0 => some binding.name
  | _ :: tail, index + 1 => bindingNameAt? tail index

mutual
  def readbackNamedTypeCode? (scope : List NamedBinding) :
      RawSyntaxCode → Option NamedType
    | .typeBase _ => some .base
    | .typeFamily _ [] => none
    | .typeFamily _ [argument] =>
        match readbackNamedTermCode? scope argument with
        | none => none
        | some namedArgument => some (.family namedArgument)
    | .typeFamily _ (_ :: _ :: _) => none
    | .typePi domain codomain =>
        match readbackNamedTypeCode? scope domain with
        | none => none
        | some namedDomain =>
            let binder := freshNameFor
              (bindingNames scope ++ typeNames namedDomain)
            match readbackNamedTypeCode?
                (⟨binder, namedDomain⟩ :: scope) codomain with
            | none => none
            | some namedCodomain =>
                some (.pi binder namedDomain namedCodomain)
    | .termVariable _ => none
    | .termAbstraction _ _ => none
    | .termApplication _ _ => none

  def readbackNamedTermCode? (scope : List NamedBinding) :
      RawSyntaxCode → Option NamedTerm
    | .termVariable index =>
        match bindingNameAt? scope index with
        | none => none
        | some name => some (.variable name)
    | .termAbstraction domain body =>
        match readbackNamedTypeCode? scope domain with
        | none => none
        | some namedDomain =>
            let binder := freshNameFor
              (bindingNames scope ++ typeNames namedDomain)
            match readbackNamedTermCode?
                (⟨binder, namedDomain⟩ :: scope) body with
            | none => none
            | some namedBody =>
                some (.abstraction binder namedDomain namedBody)
    | .termApplication function argument =>
        match readbackNamedTermCode? scope function,
            readbackNamedTermCode? scope argument with
        | none, none => none
        | none, some _ => none
        | some _, none => none
        | some namedFunction, some namedArgument =>
            some (.application namedFunction namedArgument)
    | .typeBase _ => none
    | .typeFamily _ _ => none
    | .typePi _ _ => none
end

def readbackNamedType? (scope : List NamedBinding)
    (type : RawType referenceSignature scope.length) : Option NamedType :=
  readbackNamedTypeCode? scope (encodeRawType type)

def readbackNamedTerm? (scope : List NamedBinding)
    (term : RawTerm referenceSignature scope.length) : Option NamedTerm :=
  readbackNamedTermCode? scope (encodeRawTerm term)

structure NamedTypeComparison (scope : List NamedBinding)
    (source : NamedType) : Type where
  target : RawType referenceSignature scope.length
  forwardExact : adaptNamedType? scope source = some target
  returned : NamedType
  returnExact : adaptNamedType? scope returned = some target
  namedReturn : AlphaEquivalentType source returned

structure NamedTermComparison (scope : List NamedBinding)
    (source : NamedTerm) : Type where
  target : RawTerm referenceSignature scope.length
  forwardExact : adaptNamedTerm? scope source = some target
  returned : NamedTerm
  returnExact : adaptNamedTerm? scope returned = some target
  namedReturn : AlphaEquivalentTerm source returned

def compareNamedType? (scope : List NamedBinding) (source : NamedType) :
    Option (NamedTypeComparison scope source) :=
  match forwardExact : adaptNamedType? scope source with
  | none => none
  | some target =>
      match readbackNamedType? scope target with
      | none => none
      | some returned =>
          match returnExact : adaptNamedType? scope returned with
          | none => none
          | some returnedTarget =>
              match rawSyntaxCodeEquality
                  (encodeRawType returnedTarget) (encodeRawType target) with
              | isFalse _ => none
              | isTrue codeExact =>
                  have targetExact : returnedTarget = target :=
                    encodeRawType_injective codeExact
                  have returnedExact :
                      adaptNamedType? scope returned = some target :=
                    returnExact.trans (congrArg Option.some targetExact)
                  match decideAlphaEquivalentType source returned with
                  | none => none
                  | some alpha =>
                      some ⟨target, forwardExact, returned,
                        returnedExact, alpha⟩

def compareNamedTerm? (scope : List NamedBinding) (source : NamedTerm) :
    Option (NamedTermComparison scope source) :=
  match forwardExact : adaptNamedTerm? scope source with
  | none => none
  | some target =>
      match readbackNamedTerm? scope target with
      | none => none
      | some returned =>
          match returnExact : adaptNamedTerm? scope returned with
          | none => none
          | some returnedTarget =>
              match rawSyntaxCodeEquality
                  (encodeRawTerm returnedTarget) (encodeRawTerm target) with
              | isFalse _ => none
              | isTrue codeExact =>
                  have targetExact : returnedTarget = target :=
                    encodeRawTerm_injective codeExact
                  have returnedExact :
                      adaptNamedTerm? scope returned = some target :=
                    returnExact.trans (congrArg Option.some targetExact)
                  match decideAlphaEquivalentTerm source returned with
                  | none => none
                  | some alpha =>
                      some ⟨target, forwardExact, returned,
                        returnedExact, alpha⟩

structure CheckedDerivationComparison
    (source : CheckedNamedDerivation) : Type where
  adapted : AdaptedCheckedDerivation source
  conclusionExact : adaptNamedJudgment? source.conclusion =
    some adapted.checked.judgment

def compareCheckedDerivation? (source : CheckedNamedDerivation) :
    Option (CheckedDerivationComparison source) :=
  match adaptCheckedDerivation? source with
  | none => none
  | some adapted =>
      match exact : adaptNamedJudgment? source.conclusion with
      | none => none
      | some conclusion =>
          match referenceTheory.ruleSystem.judgmentEquality
              conclusion adapted.checked.judgment with
          | isFalse _ => none
          | isTrue conclusionExact =>
              have exactTarget : adaptNamedJudgment? source.conclusion =
                  some adapted.checked.judgment :=
                exact.trans (congrArg Option.some conclusionExact)
              some ⟨adapted, exactTarget⟩

def referenceDerivationalCoverage :
    ConservativeTranslation referenceTheory.toPresentation.ruleSystem
      (constitute referenceTheory).presentation.ruleSystem :=
  derivationalCoverage referenceTheory

def referenceContextualCoverage :
    ContextualCoverage referenceTheory.toPresentation
      (constitute referenceTheory).presentation :=
  contextualCoverage referenceTheory

def referenceConstitutiveTheory : ConstitutiveTheory referenceTheory :=
  constitute referenceTheory

theorem referenceCoverageDerivationRoundTrip
    {judgment : referenceTheory.toPresentation.Judgment}
    (derivation : referenceTheory.toPresentation.Derivation judgment) :
    referenceDerivationalCoverage.reflectDerivation
        (referenceDerivationalCoverage.forward.mapDerivation derivation) =
      derivation :=
  derivationalCoverageRoundTrip derivation

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.bindingNameAt?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.readbackNamedTypeCode?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.readbackNamedTermCode?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.readbackNamedType?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.readbackNamedTerm?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedTypeComparison
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedTermComparison
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.compareNamedType?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.compareNamedTerm?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.CheckedDerivationComparison
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.compareCheckedDerivation?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceDerivationalCoverage
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextualCoverage
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceConstitutiveTheory
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceCoverageDerivationRoundTrip
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
