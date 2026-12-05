import ConstitutiveCircularity.Foundation.ExactSortTransport
import ConstitutiveCircularity.Theory.Reconstruction.Model.Satisfaction
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Conservativity

/-!
# Positive semantic environment for the effective quotient extension

The extended semantics is relative to an already supplied `K1p` source
model.  Environments, decoding and the structural transports are positive
data; no semantics is extracted from the syntax alone.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- Semantic authority received by the quotient model.  The rule model of
the base is retained as a field, so inherited correction can only be
transported from that exact authority. -/
structure K1qEnvironmentAlgebra (theory : K1qTheory) where
  baseModel : K1pSourceModel.{v} theory.base
  Environment : Nat → Type v
  emptyEnvironment : Environment 0
  extendEnvironment : {scope : Nat} →
    (environment : Environment scope) →
    (extension : Type v) → extension → Environment (scope + 1)
  decodeType : {scope : Nat} →
    K1pRawType theory.base.signature scope → Environment scope → Type v
  decodeTerm : {scope : Nat} →
    K1pRawTerm theory.base.signature scope → Environment scope → Type v
  decodeTypedTerm : {scope : Nat} →
    {context : K1pContext theory.base.signature scope} →
    {term : K1pRawTerm theory.base.signature scope} →
    {type : K1pRawType theory.base.signature scope} →
    (derivation : K1pChecking.Derivation theory.base.signature
      (.hasType context term type)) →
    (environment : Environment scope) →
    SourceJudgmentSatisfaction baseModel.interpretation
      (.hasType context term type) →
      decodeTerm term environment
  weakening : {scope : Nat} →
    (environment : Environment scope) →
    (type : K1pRawType theory.base.signature scope) →
    (extension : Type v) →
    (extensionValue : extension) →
      ExactTypeTransport
        (decodeType type environment)
        (decodeType (type.rename (K1pRenaming.weaken scope))
          (extendEnvironment environment extension extensionValue))
  substitution : {scope : Nat} →
    (environment : Environment scope) →
    (body : K1pRawType theory.base.signature (scope + 1)) →
    (argument : K1pRawTerm theory.base.signature scope) →
    (argumentMeaning : Type v) →
    (argumentValue : argumentMeaning) →
      ExactTypeTransport
        (decodeType (body.instantiate argument) environment)
        (decodeType body
          (extendEnvironment environment argumentMeaning argumentValue))
  identityAsEquality : {scope : Nat} →
    (environment : Environment scope) →
    (type : K1pRawType theory.base.signature scope) →
    (left right : K1pRawTerm theory.base.signature scope) →
      ExactSortTransport
        (decodeType (.identity type left right) environment)
        (decodeTerm left environment = decodeTerm right environment)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qEnvironmentAlgebra
/- AXIOM_AUDIT_END -/
