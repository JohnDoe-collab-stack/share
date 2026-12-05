import FirstOrderCompleteness.Derivation.Calculus

/-!
# Closed derivability

`Derivation T [] sentence` is the positive proof object.  `Provable` is only
its proposition-level projection and never replaces the stored derivation.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation uTheory

/-- Proposition-level derivability of a sentence from a theory. -/
def Provable
    {L : Signature.{uFunction, uRelation}}
    (T : Theory.{uFunction, uRelation, uTheory} L)
    (sentence : Sentence L) : Prop :=
  Nonempty (Derivation T [] sentence)

namespace Provable

/-- Project a positive derivation to proposition-level derivability without
    rebuilding it. -/
theorem ofDerivation
    {L : Signature.{uFunction, uRelation}}
    {T : Theory.{uFunction, uRelation, uTheory} L}
    {sentence : Sentence L}
    (derivation : Derivation T [] sentence) : Provable T sentence :=
  ⟨derivation⟩

end Provable

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Provable
#print axioms FirstOrderCompleteness.Provable.ofDerivation
/- AXIOM_AUDIT_END -/
