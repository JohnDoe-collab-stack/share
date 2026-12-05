import ConstitutiveCircularity.Foundation.ExactSortTransport
import ConstitutiveCircularity.Theory.Reconstruction.Model.Satisfaction
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Conservativity

/-!
# Positive semantic environment for the canonical-universe extension

The extended semantics is relative to an actually supplied `K1p` source
model.  Context environments and structural transports are positive data;
the syntax alone never manufactures a semantic model.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

structure K1uEnvironmentAlgebra (theory : K1uTheory) where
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
  termAtType : {scope : Nat} →
    (environment : Environment scope) →
    (type : K1pRawType theory.base.signature scope) →
    (term : K1pRawTerm theory.base.signature scope) →
      ExactTypeTransport
        (decodeTerm term environment)
        (decodeType type environment)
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
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uEnvironmentAlgebra
/- AXIOM_AUDIT_END -/
