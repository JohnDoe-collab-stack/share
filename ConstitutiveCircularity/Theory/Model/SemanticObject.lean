/-!
# Semantic objects and dependent sections

Proof-relevant semantic carriers, their exact transports, and dependent
sections.  All agreements are positive data in Type.
-/

universe v

structure SemanticObject where
  Carrier : Type v
  Agreement : Carrier → Carrier → Type v
  reflexive : (value : Carrier) → Agreement value value
  symmetric :
    {left right : Carrier} → Agreement left right → Agreement right left
  transitive :
    {left middle right : Carrier} →
      Agreement left middle → Agreement middle right → Agreement left right

structure SemanticAgreementSquare
    (object : SemanticObject.{v})
    (sourceLeft sourceRight targetLeft targetRight : object.Carrier) : Type v where
  sourceEdge : object.Agreement sourceLeft sourceRight
  leftEdge : object.Agreement sourceLeft targetLeft
  targetEdge : object.Agreement targetLeft targetRight
  rightEdge : object.Agreement sourceRight targetRight

structure SemanticMap
    (source target : SemanticObject.{v}) where
  map : source.Carrier → target.Carrier
  respects :
    {left right : source.Carrier} →
      source.Agreement left right →
        target.Agreement (map left) (map right)

structure ExactSemanticTransport
    (source target : SemanticObject.{v}) where
  forward : source.Carrier → target.Carrier
  backward : target.Carrier → source.Carrier
  forwardRespects :
    {left right : source.Carrier} →
      source.Agreement left right →
        target.Agreement (forward left) (forward right)
  backwardRespects :
    {left right : target.Carrier} →
      target.Agreement left right →
        source.Agreement (backward left) (backward right)
  forwardBackward :
    (value : source.Carrier) →
      source.Agreement (backward (forward value)) value
  backwardForward :
    (value : target.Carrier) →
      target.Agreement (forward (backward value)) value

namespace ExactSemanticTransport

def reflexive (object : SemanticObject.{v}) :
    ExactSemanticTransport object object where
  forward := id
  backward := id
  forwardRespects := id
  backwardRespects := id
  forwardBackward := object.reflexive
  backwardForward := object.reflexive

def ofEquality
    {source target : SemanticObject.{v}}
    (exact : source = target) : ExactSemanticTransport source target := by
  cases exact
  exact reflexive source

def reverse {source target : SemanticObject.{v}}
    (transport : ExactSemanticTransport source target) :
    ExactSemanticTransport target source where
  forward := transport.backward
  backward := transport.forward
  forwardRespects := transport.backwardRespects
  backwardRespects := transport.forwardRespects
  forwardBackward := transport.backwardForward
  backwardForward := transport.forwardBackward

/-- A commuting square of exact semantic transports commutes in the reverse
direction as well.  The proof consumes the supplied forward square and the
four positive round-trip laws; it introduces no equality of carriers. -/
def squareBackward
    {upperLeft upperRight lowerLeft lowerRight : SemanticObject.{v}}
    (upper : ExactSemanticTransport upperLeft upperRight)
    (lower : ExactSemanticTransport lowerLeft lowerRight)
    (left : ExactSemanticTransport upperLeft lowerLeft)
    (right : ExactSemanticTransport upperRight lowerRight)
    (forwardSquare :
      (value : upperLeft.Carrier) →
        lowerRight.Agreement
          (right.forward (upper.forward value))
          (lower.forward (left.forward value)))
    (value : lowerRight.Carrier) :
    upperLeft.Agreement
      (left.backward (lower.backward value))
      (upper.backward (right.backward value)) := by
  let upperValue := upper.backward (right.backward value)
  let square := forwardSquare upperValue
  let rightReturn := right.backwardForward value
  let upperReturn := upper.backwardForward (right.backward value)
  let normalizedUpper :
      lowerRight.Agreement
        (right.forward (upper.forward upperValue)) value :=
    lowerRight.transitive
      (right.forwardRespects upperReturn) rightReturn
  let lowerComparison :
      lowerRight.Agreement
        (lower.forward (left.forward upperValue)) value :=
    lowerRight.transitive (lowerRight.symmetric square) normalizedUpper
  let pulledLower := lower.backwardRespects lowerComparison
  let normalizedLower :
      lowerLeft.Agreement
        (left.forward upperValue) (lower.backward value) :=
    lowerLeft.transitive
      (lowerLeft.symmetric (lower.forwardBackward (left.forward upperValue)))
      pulledLower
  let pulledLeft := left.backwardRespects normalizedLower
  exact
    upperLeft.transitive
      (upperLeft.symmetric pulledLeft)
      (left.forwardBackward upperValue)

/-- Exact semantic transports reflect agreements as well as preserving them. -/
def reflectsAgreement
    {source target : SemanticObject.{v}}
    (transport : ExactSemanticTransport source target)
    {left right : source.Carrier}
    (same : target.Agreement (transport.forward left)
      (transport.forward right)) :
    source.Agreement left right :=
  source.transitive
    (source.symmetric (transport.forwardBackward left))
    (source.transitive
      (transport.backwardRespects same)
      (transport.forwardBackward right))

def compose {source middle target : SemanticObject.{v}}
    (first : ExactSemanticTransport source middle)
    (second : ExactSemanticTransport middle target) :
    ExactSemanticTransport source target where
  forward := fun value => second.forward (first.forward value)
  backward := fun value => first.backward (second.backward value)
  forwardRespects := fun same =>
    second.forwardRespects (first.forwardRespects same)
  backwardRespects := fun same =>
    first.backwardRespects (second.backwardRespects same)
  forwardBackward := fun value =>
    source.transitive
      (first.backwardRespects (second.forwardBackward (first.forward value)))
      (first.forwardBackward value)
  backwardForward := fun value =>
    target.transitive
      (second.forwardRespects (first.backwardForward (second.backward value)))
      (second.backwardForward value)

end ExactSemanticTransport

structure SemanticFamily (domain : SemanticObject.{v}) where
  object : domain.Carrier → SemanticObject.{v}
  transport :
    {left right : domain.Carrier} → domain.Agreement left right →
      ExactSemanticTransport (object left) (object right)
  transportRefl :
    (value : domain.Carrier) →
    (member : (object value).Carrier) →
      (object value).Agreement
        ((transport (domain.reflexive value)).forward member) member
  transportTrans :
    {left middle right : domain.Carrier} →
    (leftMiddle : domain.Agreement left middle) →
    (middleRight : domain.Agreement middle right) →
    (member : (object left).Carrier) →
      (object right).Agreement
        ((transport middleRight).forward
          ((transport leftMiddle).forward member))
        ((transport (domain.transitive leftMiddle middleRight)).forward member)
  transportParallel :
    {left right : domain.Carrier} →
    (first second : domain.Agreement left right) →
    (member : (object left).Carrier) →
      (object right).Agreement
        ((transport first).forward member)
        ((transport second).forward member)
  transportSymmetric :
    {left right : domain.Carrier} →
    (same : domain.Agreement left right) →
    (member : (object right).Carrier) →
      (object left).Agreement
        ((transport (domain.symmetric same)).forward member)
        ((transport same).backward member)

namespace SemanticFamily

def forwardAtReflexiveProof
    {domain : SemanticObject.{v}}
    (family : SemanticFamily domain)
    (value : domain.Carrier)
    (same : domain.Agreement value value)
    (member : (family.object value).Carrier) :
    (family.object value).Agreement
      ((family.transport same).forward member) member :=
  (family.object value).transitive
    (family.transportParallel same (domain.reflexive value) member)
    (family.transportRefl value member)

def backwardAtReflexiveProof
    {domain : SemanticObject.{v}}
    (family : SemanticFamily domain)
    (value : domain.Carrier)
    (same : domain.Agreement value value)
    (member : (family.object value).Carrier) :
    (family.object value).Agreement
      ((family.transport same).backward member) member :=
  (family.object value).transitive
    ((family.object value).symmetric
      (family.forwardAtReflexiveProof value same
        ((family.transport same).backward member)))
    ((family.transport same).backwardForward member)

end SemanticFamily


structure DependentSection
    (domain : SemanticObject.{v})
    (family : SemanticFamily domain) : Type v where
  apply : (value : domain.Carrier) → (family.object value).Carrier
  respects :
    {left right : domain.Carrier} →
    (same : domain.Agreement left right) →
      (family.object right).Agreement
        ((family.transport same).forward (apply left))
        (apply right)

/- AXIOM_AUDIT_BEGIN -/
#print axioms SemanticObject
#print axioms SemanticAgreementSquare
#print axioms SemanticMap
#print axioms ExactSemanticTransport
#print axioms ExactSemanticTransport.reflexive
#print axioms ExactSemanticTransport.ofEquality
#print axioms ExactSemanticTransport.reverse
#print axioms ExactSemanticTransport.squareBackward
#print axioms ExactSemanticTransport.reflectsAgreement
#print axioms ExactSemanticTransport.compose
#print axioms SemanticFamily
#print axioms SemanticFamily.forwardAtReflexiveProof
#print axioms SemanticFamily.backwardAtReflexiveProof
#print axioms DependentSection
/- AXIOM_AUDIT_END -/
