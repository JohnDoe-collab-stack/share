import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.BaseRuleProjection

/-!
# Conservative transport of P12 derivations

Every base derivation is transported by the canonical rule morphism.  The
implementation delegates recursively to `TheoryMorphism.mapDerivation`, so all
stored premise derivations are consumed in their original order.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Structural transport of an arbitrary verified P12 derivation. -/
def embedK1pInK1InfinityDerivation
    (theory : K1InfinityTheory)
    {judgment : K1pJudgment theory.base.signature}
    (derivation : K1pChecking.Derivation theory.base.signature judgment) :
    K1InfinityChecking.Derivation theory.signature
      (embedK1pInK1InfinityJudgment theory.signature judgment) :=
  (k1pK1InfinityRuleEmbedding theory).mapDerivation derivation

/-- The transported derivation is accepted by the extended checker and the
checker returns that exact derivation. -/
theorem check_embedK1pInK1InfinityDerivation
    (theory : K1InfinityTheory)
    {judgment : K1pJudgment theory.base.signature}
    (derivation : K1pChecking.Derivation theory.base.signature judgment) :
    K1InfinityChecking.checkDerivation theory.signature
        ((theory.ruleSystem).encodeDerivationCode
          (embedK1pInK1InfinityDerivation theory derivation)) =
      some ⟨embedK1pInK1InfinityJudgment theory.signature judgment,
        embedK1pInK1InfinityDerivation theory derivation⟩ :=
  K1InfinityChecking.checkDerivation_encode theory.signature _

/-- Transporting one accepted base rule selects its structurally reinstantiated
`K₁∞` constructor, rather than hiding the source code behind a wrapper. -/
theorem embedK1pInK1InfinityRule_exact
    (theory : K1InfinityTheory)
    (rule : K1pChecking.Rule theory.base.signature) :
    ((k1pK1InfinityRuleEmbedding theory).mapRule rule).1 =
      embedK1pInK1InfinityRuleCode theory.signature rule.1 :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.check_embedK1pInK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityRule_exact
/- AXIOM_AUDIT_END -/
