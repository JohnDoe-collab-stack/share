import ConstitutiveCircularity.Theory.Core.CheckedDerivationHistory
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.RoundTrip

/-!
# Postfix histories of constituted `K1Infinity` derivations

The public producer consumes the target derivation actually returned by
`constituteK1InfinityDerivation`. The common history authority then stores every rule
application once, in postfix order, with proof-relevant references to the
already produced premise nodes.
-/

set_option autoImplicit false

open StrongPerimetralTurning

namespace ConstitutiveSearch
namespace TheoryReconstruction

open TheoryCore

abbrev K1InfinitySourceDerivationHistory
    (theory : K1InfinityTheory)
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) : Type :=
  CheckedDerivationHistory theory.ruleSystem derivation

def k1InfinitySourceDerivationHistory
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    K1InfinitySourceDerivationHistory theory derivation :=
  checkedDerivationHistory derivation

abbrev K1InfinityMappedSourceDerivationHistory
    (theory : K1InfinityTheory)
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) : Type :=
  MappedCheckedDerivationHistory (k1InfinityEncodingMorphism theory)
    (k1InfinitySourceDerivationHistory derivation)

/-- Exact image of the already produced source dependency presentation.  This
producer maps its stored nodes and premise slots; it does not rerun the target
history constructor. -/
def k1InfinityMappedSourceDerivationHistory
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    K1InfinityMappedSourceDerivationHistory theory derivation :=
  mapCheckedDerivationHistory (k1InfinityEncodingMorphism theory)
    (k1InfinitySourceDerivationHistory derivation)

theorem k1InfinityMappedSourceDerivationHistory_rootExact
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    HEq
      ((k1InfinityMappedSourceDerivationHistory derivation).nodes.get
        (k1InfinityMappedSourceDerivationHistory derivation).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteK1InfinityJudgment judgment)
        (constituteK1InfinityDerivation derivation)) :=
  mapCheckedDerivationHistory_rootExact
    (k1InfinityEncodingMorphism theory) (k1InfinitySourceDerivationHistory derivation)

def mapK1InfinitySourcePremiseReference
    {theory : K1InfinityTheory}
    {source : List theory.ruleSystem.CheckedDerivation}
    (reference : CheckedPremiseReference theory.ruleSystem source) :
    CheckedPremiseReference (k1InfinityConstitutedRuleSystem theory.objectSignature)
      (source.map (k1InfinityEncodingMorphism theory).mapCheckedDerivation) :=
  mapCheckedPremiseReference (k1InfinityEncodingMorphism theory) reference

theorem mapK1InfinitySourcePremiseReference_exact
    {theory : K1InfinityTheory}
    {source : List theory.ruleSystem.CheckedDerivation}
    (reference : CheckedPremiseReference theory.ruleSystem source) :
    HEq
      ((source.map (k1InfinityEncodingMorphism theory).mapCheckedDerivation).get
        (mapK1InfinitySourcePremiseReference reference).slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (@constituteK1InfinityJudgment theory.objectSignature reference.judgment)
        (@constituteK1InfinityDerivation theory reference.judgment
          reference.derivation)) :=
  mapCheckedDerivationHistory_premiseReferenceExact
    (k1InfinityEncodingMorphism theory) reference

abbrev K1InfinityConstitutedDerivationHistory
    (theory : K1InfinityTheory)
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) : Type :=
  CheckedDerivationHistory
    (k1InfinityConstitutedRuleSystem theory.objectSignature)
    (constituteK1InfinityDerivation derivation)

/-- Canonical history of the exact target derivation produced by the encoding
morphism. -/
def k1InfinityConstitutedDerivationHistory
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    K1InfinityConstitutedDerivationHistory theory derivation :=
  checkedDerivationHistory (constituteK1InfinityDerivation derivation)

theorem k1InfinityConstitutedDerivationHistory_rootExact
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    HEq
      ((k1InfinityConstitutedDerivationHistory derivation).nodeChecked
        (k1InfinityConstitutedDerivationHistory derivation).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteK1InfinityJudgment judgment)
        (constituteK1InfinityDerivation derivation)) :=
  (k1InfinityConstitutedDerivationHistory derivation).rootNodeExact

theorem k1InfinityConstitutedDerivationHistory_rootJudgmentProjects
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    projectK1InfinityJudgment
        ((k1InfinityConstitutedDerivationHistory derivation).nodeChecked
          (k1InfinityConstitutedDerivationHistory derivation).rootSlot).judgment =
      judgment := by
  have rootExact :=
    k1InfinityConstitutedDerivationHistory_rootExact derivation
  have judgmentExact :=
    checkedJudgmentExactOfHEq rootExact
  rw [judgmentExact, project_constituteK1InfinityJudgment]

theorem k1InfinityConstitutedDerivationHistory_rootReflects
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    reflectK1InfinityDerivation
        (TheoryMorphism.transportDerivation
          (checkedJudgmentExactOfHEq
            (k1InfinityConstitutedDerivationHistory_rootExact derivation))
          ((k1InfinityConstitutedDerivationHistory derivation).nodeChecked
            (k1InfinityConstitutedDerivationHistory derivation).rootSlot).derivation) =
      derivation := by
  have rootExact :=
    k1InfinityConstitutedDerivationHistory_rootExact derivation
  have derivationExact :=
    checkedDerivationExactOfHEq rootExact
  have transportedExact :=
    k1InfinityTransportedDerivation_eq_of_heq
      (checkedJudgmentExactOfHEq rootExact) _ _
      derivationExact
  rw [transportedExact]
  exact reflect_constituteK1InfinityDerivation derivation

theorem k1InfinityConstitutedPremiseReference_precedesFresh
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    {derivation : K1InfinityChecking.Derivation theory.signature judgment}
    (occurrence :
      History.Occurrence
        (k1InfinityConstitutedDerivationHistory derivation).history)
    (reference :
      CheckedPremiseReference
        (k1InfinityConstitutedRuleSystem theory.objectSignature)
        occurrence.locatedStep.source) :
    (occurrence.locatedStep.step.embedSourceSlot reference.slot).val <
      occurrence.locatedStep.step.freshSlot.val :=
  occurrence.locatedStep.step.sourceReferencePrecedesFresh reference

theorem k1InfinityConstitutedPremiseReference_checkedExact
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    {derivation : K1InfinityChecking.Derivation theory.signature judgment}
    (occurrence :
      History.Occurrence
        (k1InfinityConstitutedDerivationHistory derivation).history)
    (reference :
      CheckedPremiseReference
        (k1InfinityConstitutedRuleSystem theory.objectSignature)
        occurrence.locatedStep.source) :
    HEq
      (occurrence.locatedStep.source.get reference.slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        reference.judgment reference.derivation) :=
  reference.checkedExact

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityMappedSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityMappedSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityMappedSourceDerivationHistory_rootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.mapK1InfinitySourcePremiseReference
#print axioms ConstitutiveSearch.TheoryReconstruction.mapK1InfinitySourcePremiseReference_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedDerivationHistory_rootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedDerivationHistory_rootJudgmentProjects
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedDerivationHistory_rootReflects
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedPremiseReference_precedesFresh
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedPremiseReference_checkedExact
/- AXIOM_AUDIT_END -/
