import FirstOrderCompleteness.Syntax.Substitution
import FirstOrderCompleteness.Semantics.Structure

/-!
# Evaluation and satisfaction

Terms are evaluated into the carrier and formulas are interpreted recursively
with ordinary Tarski clauses.  Quantifiers range over the carrier itself.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation uCarrier

/-- A valuation of the finite free-variable scope. -/
abbrev Assignment
    {L : Signature.{uFunction, uRelation}}
    (model : TarskiStructure.{uFunction, uRelation, uCarrier} L)
    (bound : Nat) :=
  Fin bound → model.Carrier

namespace Assignment

/-- Extend an assignment with the value of the newest de Bruijn variable. -/
def extend
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {bound : Nat}
    (assignment : Assignment model bound)
    (newest : model.Carrier) : Assignment model (Nat.succ bound)
  | ⟨0, _⟩ => newest
  | ⟨Nat.succ value, isLt⟩ =>
      assignment ⟨value, Nat.lt_of_succ_lt_succ isLt⟩

/-- The unique assignment for an empty variable scope. -/
def empty
    {L : Signature.{uFunction, uRelation}}
    (model : TarskiStructure.{uFunction, uRelation, uCarrier} L) :
    Assignment model 0 :=
  fun index => nomatch index

end Assignment

mutual

  /-- Evaluate a term under an assignment. -/
  def Term.evaluate
      {L : Signature.{uFunction, uRelation}}
      {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {bound : Nat}
      (assignment : Assignment model bound) :
      Term L bound → model.Carrier
    | .variable index => assignment index
    | .function symbol arguments =>
        model.function symbol (TermVector.evaluate assignment arguments)

  /-- Evaluate every component of an arity-indexed term vector. -/
  def TermVector.evaluate
      {L : Signature.{uFunction, uRelation}}
      {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {bound arity : Nat}
      (assignment : Assignment model bound) :
      TermVector L bound arity → ValueVector model.Carrier arity
    | .nil => .nil
    | .cons head tail =>
        .cons
          (Term.evaluate assignment head)
          (TermVector.evaluate assignment tail)

end

namespace Formula

/-- Tarski satisfaction of a scoped formula under an assignment. -/
def Satisfies
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {bound : Nat}
    (assignment : Assignment model bound) :
    Formula L bound → Prop
  | .falsum => False
  | .equal left right =>
      left.evaluate assignment = right.evaluate assignment
  | .relation symbol arguments =>
      model.relation symbol (arguments.evaluate assignment)
  | .conjunction left right =>
      Satisfies assignment left ∧ Satisfies assignment right
  | .disjunction left right =>
      Satisfies assignment left ∨ Satisfies assignment right
  | .implication left right =>
      Satisfies assignment left → Satisfies assignment right
  | .universal body =>
      ∀ value : model.Carrier,
        Satisfies (Assignment.extend assignment value) body
  | .existential body =>
      ∃ value : model.Carrier,
        Satisfies (Assignment.extend assignment value) body

end Formula

namespace TarskiStructure

/-- Satisfaction of a closed sentence; the empty assignment is canonical. -/
def Satisfies
    {L : Signature.{uFunction, uRelation}}
    (model : TarskiStructure.{uFunction, uRelation, uCarrier} L)
    (sentence : Sentence L) : Prop :=
  Formula.Satisfies (Assignment.empty model) sentence

end TarskiStructure

/-- Truth of a sentence in one explicitly supplied interpretation of the
    standard natural numbers. -/
def StandardNaturalTruth
    {L : Signature.{uFunction, uRelation}}
    (interpretation : StandardNaturalInterpretation L)
    (sentence : Sentence L) : Prop :=
  interpretation.toTarskiStructure.Satisfies sentence

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Assignment.extend
#print axioms FirstOrderCompleteness.Assignment.empty
#print axioms FirstOrderCompleteness.Term.evaluate
#print axioms FirstOrderCompleteness.TermVector.evaluate
#print axioms FirstOrderCompleteness.Formula.Satisfies
#print axioms FirstOrderCompleteness.TarskiStructure.Satisfies
#print axioms FirstOrderCompleteness.StandardNaturalTruth
/- AXIOM_AUDIT_END -/
