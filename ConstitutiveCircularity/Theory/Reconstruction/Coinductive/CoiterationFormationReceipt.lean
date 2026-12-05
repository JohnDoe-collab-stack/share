import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.FormationInversion

/-!
# Formation receipt for the canonical coiterator

The receipt is extracted from the ordered premises of the exact accepted
`coiter` rule.  It is not stored in raw syntax and it says nothing about an
infinite host computation: it records only the internal formation and typing
authorities consumed by that rule.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1InfinityRuleSupport K1InfinityChecking

/-- Exact ordered typing authorities needed by one canonical coiterator. -/
structure CoiterationFormationReceipt
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope) where
  carrierFormed : Derivation signature (.wellFormedType context carrier)
  stepTyped : Derivation signature (.hasType context step
    (stepType context symbol carrier))
  seedTyped : Derivation signature (.hasType context seed carrier)

/-- Extract the receipt by consuming the five premises calculated for the exact
coiteration rule. The first two form its conclusion; the last three are
precisely the carrier, step and seed authorities. -/
def coiterationFormationReceiptOfPremises
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope)
    (premises : DerivationList signature
      ((k1InfinityRuleSystem signature).premises
        (K1InfinityChecking.acceptedRule signature
          (.coiter context symbol carrier step seed)))) :
    CoiterationFormationReceipt context symbol carrier step seed :=
  match premises with
  | .cons _ (.cons _
      (.cons carrierFormed (.cons stepTyped (.cons seedTyped .nil)))) =>
      ⟨carrierFormed, stepTyped, seedTyped⟩

/-- A coiteration application and its formation receipt are produced from the
same ordered premise list.  This prevents an independently reconstructed
receipt from being substituted after checking. -/
def checkedCoiteration
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope)
    (premises : DerivationList signature
      ((k1InfinityRuleSystem signature).premises
        (K1InfinityChecking.acceptedRule signature
          (.coiter context symbol carrier step seed)))) :
    Derivation signature
        (.hasType context (.coiter symbol carrier step seed) (.nu symbol)) ×
      CoiterationFormationReceipt context symbol carrier step seed :=
  ⟨.apply
      (K1InfinityChecking.acceptedRule signature
        (.coiter context symbol carrier step seed)) premises,
    coiterationFormationReceiptOfPremises
      context symbol carrier step seed premises⟩

theorem checkedCoiteration_check_exact
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope)
    (premises : DerivationList signature
      ((k1InfinityRuleSystem signature).premises
        (K1InfinityChecking.acceptedRule signature
          (.coiter context symbol carrier step seed)))) :
    K1InfinityChecking.checkDerivation signature
        ((k1InfinityRuleSystem signature).encodeDerivationCode
          (checkedCoiteration context symbol carrier step seed premises).1) =
      some ⟨_, (checkedCoiteration context symbol carrier step seed premises).1⟩ :=
  K1InfinityChecking.checkDerivation_encode signature _

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.CoiterationFormationReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.coiterationFormationReceiptOfPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.checkedCoiteration
#print axioms ConstitutiveSearch.TheoryReconstruction.checkedCoiteration_check_exact
/- AXIOM_AUDIT_END -/
