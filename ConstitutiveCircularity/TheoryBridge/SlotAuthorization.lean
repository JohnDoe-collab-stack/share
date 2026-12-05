import ConstitutiveCircularity.TheoryBridge.DerivationHistory

/-!
# Positive equality authorization for derivation slots

This module constructs the single decidable slot-equality evidence available
to downstream bridges, so they can consume one authority without redefining
slot equality.
-/

structure SlotAuthorization.{u} {count : Nat}
    (left right : Fin count) : Type u where
  exact : left = right

def slotAuthorizationDecision.{u} {count : Nat}
    (left right : Fin count) :
    PSum (SlotAuthorization.{u} left right)
      (SlotAuthorization.{u} left right → False) :=
  if exact : left = right then
    .inl ⟨exact⟩
  else
    .inr (fun authorization => exact authorization.exact)

/- AXIOM_AUDIT_BEGIN -/
#print axioms SlotAuthorization
#print axioms slotAuthorizationDecision
/- AXIOM_AUDIT_END -/
