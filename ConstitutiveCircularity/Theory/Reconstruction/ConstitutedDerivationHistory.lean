import ConstitutiveCircularity.Theory.Core.CheckedDerivationHistory
import ConstitutiveCircularity.Theory.Reconstruction.RoundTrip

/-!
# Postfix histories of constituted `K1p` derivations

The public producer consumes the target derivation actually returned by
`constituteDerivation`. The common history authority then stores every rule
application once, in postfix order, with proof-relevant references to the
already produced premise nodes.
-/

set_option autoImplicit false

open StrongPerimetralTurning

namespace ConstitutiveSearch
namespace TheoryReconstruction

open TheoryCore

abbrev K1pSourceDerivationHistory
    (theory : ReconstructibleTheory)
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) : Type :=
  CheckedDerivationHistory theory.ruleSystem derivation

def sourceDerivationHistory
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    K1pSourceDerivationHistory theory derivation :=
  checkedDerivationHistory derivation

abbrev K1pMappedSourceDerivationHistory
    (theory : ReconstructibleTheory)
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) : Type :=
  MappedCheckedDerivationHistory (k1pEncodingMorphism theory)
    (sourceDerivationHistory derivation)

/-- Exact image of the already produced source dependency presentation.  This
producer maps its stored nodes and premise slots; it does not rerun the target
history constructor. -/
def mappedSourceDerivationHistory
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    K1pMappedSourceDerivationHistory theory derivation :=
  mapCheckedDerivationHistory (k1pEncodingMorphism theory)
    (sourceDerivationHistory derivation)

theorem mappedSourceDerivationHistory_rootExact
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    HEq
      ((mappedSourceDerivationHistory derivation).nodes.get
        (mappedSourceDerivationHistory derivation).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteJudgment judgment)
        (constituteDerivation derivation)) :=
  mapCheckedDerivationHistory_rootExact
    (k1pEncodingMorphism theory) (sourceDerivationHistory derivation)

def mapSourcePremiseReference
    {theory : ReconstructibleTheory}
    {source : List theory.ruleSystem.CheckedDerivation}
    (reference : CheckedPremiseReference theory.ruleSystem source) :
    CheckedPremiseReference (k1pConstitutedRuleSystem theory.signature)
      (source.map (k1pEncodingMorphism theory).mapCheckedDerivation) :=
  mapCheckedPremiseReference (k1pEncodingMorphism theory) reference

theorem mapSourcePremiseReference_exact
    {theory : ReconstructibleTheory}
    {source : List theory.ruleSystem.CheckedDerivation}
    (reference : CheckedPremiseReference theory.ruleSystem source) :
    HEq
      ((source.map (k1pEncodingMorphism theory).mapCheckedDerivation).get
        (mapSourcePremiseReference reference).slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteJudgment reference.judgment)
        (constituteDerivation reference.derivation)) :=
  mapCheckedDerivationHistory_premiseReferenceExact
    (k1pEncodingMorphism theory) reference

abbrev K1pConstitutedDerivationHistory
    (theory : ReconstructibleTheory)
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) : Type :=
  CheckedDerivationHistory
    (k1pConstitutedRuleSystem theory.signature)
    (constituteDerivation derivation)

/-- Canonical history of the exact target derivation produced by the encoding
morphism. -/
def constitutedDerivationHistory
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    K1pConstitutedDerivationHistory theory derivation :=
  checkedDerivationHistory (constituteDerivation derivation)

theorem constitutedDerivationHistory_rootExact
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    HEq
      ((constitutedDerivationHistory derivation).nodeChecked
        (constitutedDerivationHistory derivation).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteJudgment judgment)
        (constituteDerivation derivation)) :=
  (constitutedDerivationHistory derivation).rootNodeExact

theorem constitutedDerivationHistory_rootJudgmentProjects
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    projectJudgment
        ((constitutedDerivationHistory derivation).nodeChecked
          (constitutedDerivationHistory derivation).rootSlot).judgment =
      judgment := by
  have rootExact :=
    constitutedDerivationHistory_rootExact derivation
  have judgmentExact :=
    checkedJudgmentExactOfHEq rootExact
  rw [judgmentExact, project_constituteJudgment]

theorem constitutedDerivationHistory_rootReflects
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    reflectDerivation
        (TheoryMorphism.transportDerivation
          (checkedJudgmentExactOfHEq
            (constitutedDerivationHistory_rootExact derivation))
          ((constitutedDerivationHistory derivation).nodeChecked
            (constitutedDerivationHistory derivation).rootSlot).derivation) =
      derivation := by
  have rootExact :=
    constitutedDerivationHistory_rootExact derivation
  have derivationExact :=
    checkedDerivationExactOfHEq rootExact
  have transportedExact :=
    transportedDerivation_eq_of_heq
      (checkedJudgmentExactOfHEq rootExact) _ _
      derivationExact
  rw [transportedExact]
  exact reflect_constituteDerivation derivation

theorem constitutedPremiseReference_precedesFresh
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    {derivation : K1pChecking.Derivation theory.signature judgment}
    (occurrence :
      History.Occurrence
        (constitutedDerivationHistory derivation).history)
    (reference :
      CheckedPremiseReference
        (k1pConstitutedRuleSystem theory.signature)
        occurrence.locatedStep.source) :
    (occurrence.locatedStep.step.embedSourceSlot reference.slot).val <
      occurrence.locatedStep.step.freshSlot.val :=
  occurrence.locatedStep.step.sourceReferencePrecedesFresh reference

theorem constitutedPremiseReference_checkedExact
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    {derivation : K1pChecking.Derivation theory.signature judgment}
    (occurrence :
      History.Occurrence
        (constitutedDerivationHistory derivation).history)
    (reference :
      CheckedPremiseReference
        (k1pConstitutedRuleSystem theory.signature)
        occurrence.locatedStep.source) :
    HEq
      (occurrence.locatedStep.source.get reference.slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        reference.judgment reference.derivation) :=
  reference.checkedExact

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pMappedSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.mappedSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.mappedSourceDerivationHistory_rootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.mapSourcePremiseReference
#print axioms ConstitutiveSearch.TheoryReconstruction.mapSourcePremiseReference_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedDerivationHistory_rootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedDerivationHistory_rootJudgmentProjects
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedDerivationHistory_rootReflects
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedPremiseReference_precedesFresh
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedPremiseReference_checkedExact
/- AXIOM_AUDIT_END -/
