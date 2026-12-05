import FirstOrderCompleteness.Syntax.Signature

/-!
# Tarski structures

Interpretations receive arity-indexed vectors, just as the syntax does.  The
carrier is explicitly nonempty.  No proof system is imported by this semantic
foundation.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation uCarrier

/-- An arity-indexed vector of semantic values. -/
inductive ValueVector (Carrier : Type uCarrier) : Nat → Type uCarrier where
  | nil : ValueVector Carrier 0
  | cons
      {arity : Nat}
      (head : Carrier)
      (tail : ValueVector Carrier arity) :
      ValueVector Carrier (Nat.succ arity)

/-- A Tarski structure for a first-order signature. -/
structure TarskiStructure
    (L : Signature.{uFunction, uRelation}) where
  Carrier : Type uCarrier
  carrierNonempty : Nonempty Carrier
  function : {arity : Nat} → L.Function arity → ValueVector Carrier arity → Carrier
  relation : {arity : Nat} → L.Relation arity → ValueVector Carrier arity → Prop

/-- A direct interpretation of a signature over the standard natural numbers.
    This is intentionally distinct from quantification over all Tarski
    structures. -/
structure StandardNaturalInterpretation
    (L : Signature.{uFunction, uRelation}) where
  function : {arity : Nat} → L.Function arity → ValueVector Nat arity → Nat
  relation : {arity : Nat} → L.Relation arity → ValueVector Nat arity → Prop

namespace StandardNaturalInterpretation

/-- Regard a standard-natural interpretation as one particular Tarski
    structure. -/
def toTarskiStructure
    {L : Signature.{uFunction, uRelation}}
    (interpretation : StandardNaturalInterpretation L) :
    TarskiStructure.{uFunction, uRelation, 0} L :=
  { Carrier := Nat
    carrierNonempty := ⟨0⟩
    function := interpretation.function
    relation := interpretation.relation }

end StandardNaturalInterpretation

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.ValueVector
#print axioms FirstOrderCompleteness.TarskiStructure
#print axioms FirstOrderCompleteness.StandardNaturalInterpretation
#print axioms FirstOrderCompleteness.StandardNaturalInterpretation.toTarskiStructure
/- AXIOM_AUDIT_END -/
