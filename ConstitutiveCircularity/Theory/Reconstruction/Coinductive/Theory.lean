import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.StructuralLaws
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.CoiterationFormationReceipt

/-!
# The coinductive extension generated from one closed base

The public datum retains the already closed reconstructible base and the finite
family of received, formed polynomial codes.  Grammar, rules, checker and
formation inversion are calculated from this datum.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Closed public datum for the relative coinductive fragment `K₁∞`. -/
structure K1InfinityTheory : Type 1 where
  base : ReconstructibleTheory
  signature : K1InfinitySignature base

namespace K1InfinityTheory

def ofSignature (base : ReconstructibleTheory)
    (signature : K1InfinitySignature base) : K1InfinityTheory where
  base := base
  signature := signature

def logicRegime (theory : K1InfinityTheory) : LogicRegime :=
  theory.base.logicRegime

theorem logicRegimeExact (theory : K1InfinityTheory) :
    theory.logicRegime = .constructive :=
  theory.base.logicRegimeExact

def universeRegime (theory : K1InfinityTheory) : UniverseRegime :=
  theory.base.universeRegime

theorem universeRegimeExact (theory : K1InfinityTheory) :
    theory.universeRegime = .smallNoncumulative :=
  theory.base.universeRegimeExact

def positiveGrammar (theory : K1InfinityTheory) :=
  K1InfinityFormerCode.positiveGrammar theory.signature

def ruleSystem (theory : K1InfinityTheory) :=
  k1InfinityRuleSystem theory.signature

def formationInversion (theory : K1InfinityTheory) :=
  k1InfinityFormationInversion theory.signature

/-- Apply one reified coinductive rule to derivations of exactly its calculated
premises. -/
def applyRule
    (theory : K1InfinityTheory)
    (code : K1InfinityRuleCode theory.signature)
    (premises : K1InfinityChecking.DerivationList theory.signature
      (K1InfinityRuleCode.premises code)) :
    K1InfinityChecking.Derivation theory.signature
      (K1InfinityRuleCode.conclusion code) :=
  .apply (K1InfinityChecking.acceptedRule theory.signature code) premises

def checkDerivation
    (theory : K1InfinityTheory)
    (code : K1InfinityChecking.RawDerivationCode theory.signature) :
    Option (K1InfinityChecking.CheckedDerivation theory.signature) :=
  K1InfinityChecking.checkDerivation theory.signature code

theorem checkAppliedRule
    (theory : K1InfinityTheory)
    (code : K1InfinityRuleCode theory.signature)
    (premises : K1InfinityChecking.DerivationList theory.signature
      (K1InfinityRuleCode.premises code)) :
    theory.checkDerivation
        ((theory.ruleSystem).encodeDerivationCode
          (theory.applyRule code premises)) =
      some ⟨K1InfinityRuleCode.conclusion code,
        theory.applyRule code premises⟩ :=
  K1InfinityChecking.checkDerivation_encode theory.signature
    (theory.applyRule code premises)

end K1InfinityTheory
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.ofSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.logicRegime
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.logicRegimeExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.universeRegime
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.universeRegimeExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.positiveGrammar
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.ruleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.formationInversion
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.applyRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.checkAppliedRule
/- AXIOM_AUDIT_END -/
