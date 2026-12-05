import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Foundation.ExactFormationProjection
import ConstitutiveCircularity.Theory.Model.SemanticObject

/-!
# Exact semantic algebras of positive grammars

The semantic carriers are proof-relevant objects.  A former consumes the
ordered values of its exact positive arity and preserves the supplied ordered
agreements.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uSort uFormer uSemantic

namespace SemanticObject

/-- Product of two proof-relevant semantic objects. -/
def product
    (left right : SemanticObject.{uSemantic}) : SemanticObject.{uSemantic} where
  Carrier := left.Carrier × right.Carrier
  Agreement := fun source target =>
    left.Agreement source.1 target.1 ×
      right.Agreement source.2 target.2
  reflexive := fun value =>
    (left.reflexive value.1, right.reflexive value.2)
  symmetric := fun same =>
    (left.symmetric same.1, right.symmetric same.2)
  transitive := fun first second =>
    (left.transitive first.1 second.1,
      right.transitive first.2 second.2)

end SemanticObject

/-- A proof-relevant predicate over a semantic object with exact transport and
pointwise coherence. -/
structure ExactPredicateFamily
    (domain : SemanticObject.{uSemantic}) where
  Witness : domain.Carrier → Type uSemantic
  transport :
    {left right : domain.Carrier} →
    domain.Agreement left right →
      ExactTypeTransport (Witness left) (Witness right)
  transportRefl :
    (value : domain.Carrier) →
    (witness : Witness value) →
      (transport (domain.reflexive value)).forward witness = witness
  transportTrans :
    {left middle right : domain.Carrier} →
    (leftMiddle : domain.Agreement left middle) →
    (middleRight : domain.Agreement middle right) →
    (witness : Witness left) →
      (transport middleRight).forward
          ((transport leftMiddle).forward witness) =
        (transport (domain.transitive leftMiddle middleRight)).forward witness
  transportParallel :
    {left right : domain.Carrier} →
    (first second : domain.Agreement left right) →
    (witness : Witness left) →
      (transport first).forward witness =
        (transport second).forward witness
  transportSymmetric :
    {left right : domain.Carrier} →
    (same : domain.Agreement left right) →
    (witness : Witness right) →
      (transport (domain.symmetric same)).forward witness =
        (transport same).backward witness

/-- Ordered pointwise semantic agreements between two value families of one
positive arity. -/
inductive PositiveValuesAgreement
    {SortCode : Type uSort}
    (Carrier : SortCode → SemanticObject.{max uSort uSemantic}) :
    {inputs : List SortCode} →
    PositiveArity.Values (fun sort => (Carrier sort).Carrier) inputs →
    PositiveArity.Values (fun sort => (Carrier sort).Carrier) inputs →
      Type (max uSort uSemantic)
  | nil : PositiveValuesAgreement Carrier .nil .nil
  | cons {sort rest} {leftHead rightHead : (Carrier sort).Carrier}
      {leftTail rightTail : PositiveArity.Values
        (fun code => (Carrier code).Carrier) rest} :
      (Carrier sort).Agreement leftHead rightHead →
      PositiveValuesAgreement Carrier leftTail rightTail →
        PositiveValuesAgreement Carrier
          (.cons leftHead leftTail) (.cons rightHead rightTail)

namespace PositiveValuesAgreement

/-- Reflexive ordered agreement. -/
def reflexive
    {SortCode : Type uSort}
    {Carrier : SortCode → SemanticObject.{max uSort uSemantic}} :
    {inputs : List SortCode} →
    (values : PositiveArity.Values
      (fun sort => (Carrier sort).Carrier) inputs) →
      PositiveValuesAgreement Carrier values values
  | [], .nil => .nil
  | _ :: _, .cons head tail =>
      .cons ((Carrier _).reflexive head) (reflexive tail)

/-- Reverse every ordered semantic agreement. -/
def symmetric
    {SortCode : Type uSort}
    {Carrier : SortCode → SemanticObject.{max uSort uSemantic}} :
    {inputs : List SortCode} →
    {left right : PositiveArity.Values
      (fun sort => (Carrier sort).Carrier) inputs} →
    PositiveValuesAgreement Carrier left right →
      PositiveValuesAgreement Carrier right left
  | [], _, _, .nil => .nil
  | _ :: _, _, _, .cons head tail =>
      .cons ((Carrier _).symmetric head) (symmetric tail)

/-- Compose two ordered semantic agreements pointwise. -/
def transitive
    {SortCode : Type uSort}
    {Carrier : SortCode → SemanticObject.{max uSort uSemantic}} :
    {inputs : List SortCode} →
    {left middle right : PositiveArity.Values
      (fun sort => (Carrier sort).Carrier) inputs} →
    PositiveValuesAgreement Carrier left middle →
    PositiveValuesAgreement Carrier middle right →
      PositiveValuesAgreement Carrier left right
  | [], _, _, _, .nil, .nil => .nil
  | _ :: _, _, _, _, .cons leftHead leftTail,
      .cons rightHead rightTail =>
      .cons ((Carrier _).transitive leftHead rightHead)
        (transitive leftTail rightTail)

end PositiveValuesAgreement

/-- An exact proof-relevant interpretation of every former of a positive
grammar. -/
structure ExactPositiveAlgebra
    (grammar : PositiveGrammar.{uSort, uFormer}) where
  Carrier : grammar.SortCode → SemanticObject.{max uSort uSemantic}
  algebra : PositiveAlgebra grammar (fun sort => (Carrier sort).Carrier)
  formRespects :
    (former : grammar.FormerCode) →
    {left right : PositiveArity.Values
      (fun sort => (Carrier sort).Carrier) (grammar.arity former).inputs} →
    PositiveValuesAgreement Carrier left right →
      (Carrier (grammar.output former)).Agreement
        (algebra.form former left) (algebra.form former right)

end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveValuesAgreement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.SemanticObject.product
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactPredicateFamily
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveValuesAgreement.reflexive
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveValuesAgreement.symmetric
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveValuesAgreement.transitive
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactPositiveAlgebra
/- AXIOM_AUDIT_END -/
