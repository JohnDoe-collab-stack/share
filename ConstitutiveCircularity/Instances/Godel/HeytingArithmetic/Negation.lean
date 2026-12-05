import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Semantics

/-!
# Exact object-language negation for closed HA sentences

This additive layer constructs negation downstream of the frozen scoping and
semantics modules.  It preserves their historical sources while exposing both
directions of the semantic specification required by bilateral undecidability.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Instances.Godel
namespace HeytingArithmetic

/-- Object-language negation of a closed sentence. -/
def Sentence.neg (sentence : Sentence) : Sentence :=
  { raw := RawFormula.neg sentence.raw
    isScoped := And.intro sentence.isScoped trivial }

/-- Object-language negation is exactly semantic rejection. -/
theorem Sentence.neg_models (sentence : Sentence) :
    (Sentence.neg sentence).models ↔ (sentence.models → False) := by
  rfl

/-- The forward direction of exact object-language negation. -/
theorem Sentence.neg_models_forward
    (sentence : Sentence) :
    (Sentence.neg sentence).models → sentence.models → False :=
  (Sentence.neg_models sentence).mp

/-- The backward direction of exact object-language negation. -/
theorem Sentence.neg_models_backward
    (sentence : Sentence) :
    (sentence.models → False) → (Sentence.neg sentence).models :=
  (Sentence.neg_models sentence).mpr

end HeytingArithmetic
end ConstitutiveCircularity.Instances.Godel

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence.neg
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence.neg_models
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence.neg_models_forward
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence.neg_models_backward
/- AXIOM_AUDIT_END -/
