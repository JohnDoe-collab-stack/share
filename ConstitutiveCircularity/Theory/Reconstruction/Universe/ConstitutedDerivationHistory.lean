import ConstitutiveCircularity.Theory.Core.CheckedDerivationHistory
import ConstitutiveCircularity.Theory.Reconstruction.Universe.RoundTrip

/-!
# Postfix histories of constituted `K1p` derivations

The public producer consumes the target derivation actually returned by
`constituteK1uDerivation`. The common history authority then stores every rule
application once, in postfix order, with proof-relevant references to the
already produced premise nodes.
-/

set_option autoImplicit false

open StrongPerimetralTurning

namespace ConstitutiveSearch
namespace TheoryReconstruction

open TheoryCore

abbrev K1uSourceDerivationHistory
    (theory : K1uTheory)
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) : Type :=
  CheckedDerivationHistory theory.ruleSystem derivation

def k1uSourceDerivationHistory
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    K1uSourceDerivationHistory theory derivation :=
  checkedDerivationHistory derivation

abbrev K1uMappedSourceDerivationHistory
    (theory : K1uTheory)
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) : Type :=
  MappedCheckedDerivationHistory (k1uEncodingMorphism theory)
    (k1uSourceDerivationHistory derivation)

/-- Exact image of the already produced source dependency presentation.  This
producer maps its stored nodes and premise slots; it does not rerun the target
history constructor. -/
def k1uMappedSourceDerivationHistory
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    K1uMappedSourceDerivationHistory theory derivation :=
  mapCheckedDerivationHistory (k1uEncodingMorphism theory)
    (k1uSourceDerivationHistory derivation)

theorem k1uMappedSourceDerivationHistory_rootExact
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    HEq
      ((k1uMappedSourceDerivationHistory derivation).nodes.get
        (k1uMappedSourceDerivationHistory derivation).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteK1uJudgment judgment)
        (constituteK1uDerivation derivation)) :=
  mapCheckedDerivationHistory_rootExact
    (k1uEncodingMorphism theory) (k1uSourceDerivationHistory derivation)

def mapK1uSourcePremiseReference
    {theory : K1uTheory}
    {source : List theory.ruleSystem.CheckedDerivation}
    (reference : CheckedPremiseReference theory.ruleSystem source) :
    CheckedPremiseReference (k1uConstitutedRuleSystem theory.objectSignature)
      (source.map (k1uEncodingMorphism theory).mapCheckedDerivation) :=
  mapCheckedPremiseReference (k1uEncodingMorphism theory) reference

theorem mapK1uSourcePremiseReference_exact
    {theory : K1uTheory}
    {source : List theory.ruleSystem.CheckedDerivation}
    (reference : CheckedPremiseReference theory.ruleSystem source) :
    HEq
      ((source.map (k1uEncodingMorphism theory).mapCheckedDerivation).get
        (mapK1uSourcePremiseReference reference).slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (@constituteK1uJudgment theory.objectSignature reference.judgment)
        (@constituteK1uDerivation theory reference.judgment
          reference.derivation)) :=
  mapCheckedDerivationHistory_premiseReferenceExact
    (k1uEncodingMorphism theory) reference

abbrev K1uConstitutedDerivationHistory
    (theory : K1uTheory)
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) : Type :=
  CheckedDerivationHistory
    (k1uConstitutedRuleSystem theory.objectSignature)
    (constituteK1uDerivation derivation)

/-- Canonical history of the exact target derivation produced by the encoding
morphism. -/
def k1uConstitutedDerivationHistory
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    K1uConstitutedDerivationHistory theory derivation :=
  checkedDerivationHistory (constituteK1uDerivation derivation)

theorem k1uConstitutedDerivationHistory_rootExact
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    HEq
      ((k1uConstitutedDerivationHistory derivation).nodeChecked
        (k1uConstitutedDerivationHistory derivation).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteK1uJudgment judgment)
        (constituteK1uDerivation derivation)) :=
  (k1uConstitutedDerivationHistory derivation).rootNodeExact

theorem k1uConstitutedDerivationHistory_rootJudgmentProjects
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    projectK1uJudgment
        ((k1uConstitutedDerivationHistory derivation).nodeChecked
          (k1uConstitutedDerivationHistory derivation).rootSlot).judgment =
      judgment := by
  have rootExact :=
    k1uConstitutedDerivationHistory_rootExact derivation
  have judgmentExact :=
    checkedJudgmentExactOfHEq rootExact
  rw [judgmentExact, project_constituteK1uJudgment]

theorem k1uConstitutedDerivationHistory_rootReflects
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    reflectK1uConstitutedDerivation
        (TheoryMorphism.transportDerivation
          (checkedJudgmentExactOfHEq
            (k1uConstitutedDerivationHistory_rootExact derivation))
          ((k1uConstitutedDerivationHistory derivation).nodeChecked
            (k1uConstitutedDerivationHistory derivation).rootSlot).derivation) =
      derivation := by
  have rootExact :=
    k1uConstitutedDerivationHistory_rootExact derivation
  have derivationExact :=
    checkedDerivationExactOfHEq rootExact
  have transportedExact :=
    k1uTransportedDerivation_eq_of_heq
      (checkedJudgmentExactOfHEq rootExact) _ _
      derivationExact
  rw [transportedExact]
  exact reflect_constituteK1uDerivation derivation

theorem k1uConstitutedPremiseReference_precedesFresh
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    {derivation : K1uChecking.Derivation theory.signature judgment}
    (occurrence :
      History.Occurrence
        (k1uConstitutedDerivationHistory derivation).history)
    (reference :
      CheckedPremiseReference
        (k1uConstitutedRuleSystem theory.objectSignature)
        occurrence.locatedStep.source) :
    (occurrence.locatedStep.step.embedSourceSlot reference.slot).val <
      occurrence.locatedStep.step.freshSlot.val :=
  occurrence.locatedStep.step.sourceReferencePrecedesFresh reference

theorem k1uConstitutedPremiseReference_checkedExact
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    {derivation : K1uChecking.Derivation theory.signature judgment}
    (occurrence :
      History.Occurrence
        (k1uConstitutedDerivationHistory derivation).history)
    (reference :
      CheckedPremiseReference
        (k1uConstitutedRuleSystem theory.objectSignature)
        occurrence.locatedStep.source) :
    HEq
      (occurrence.locatedStep.source.get reference.slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        reference.judgment reference.derivation) :=
  reference.checkedExact

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uMappedSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uMappedSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uMappedSourceDerivationHistory_rootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.mapK1uSourcePremiseReference
#print axioms ConstitutiveSearch.TheoryReconstruction.mapK1uSourcePremiseReference_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedDerivationHistory_rootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedDerivationHistory_rootJudgmentProjects
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedDerivationHistory_rootReflects
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedPremiseReference_precedesFresh
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedPremiseReference_checkedExact
/- AXIOM_AUDIT_END -/
