import ConstitutiveCircularity.Theory.Core.CheckedDerivationHistory
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.RoundTrip

/-!
# Postfix histories of constituted `K1p` derivations

The public producer consumes the target derivation actually returned by
`constituteK1qDerivation`. The common history authority then stores every rule
application once, in postfix order, with proof-relevant references to the
already produced premise nodes.
-/

set_option autoImplicit false

open StrongPerimetralTurning

namespace ConstitutiveSearch
namespace TheoryReconstruction

open TheoryCore

abbrev K1qSourceDerivationHistory
    (theory : K1qTheory)
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) : Type :=
  CheckedDerivationHistory theory.ruleSystem derivation

def k1qSourceDerivationHistory
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    K1qSourceDerivationHistory theory derivation :=
  checkedDerivationHistory derivation

abbrev K1qMappedSourceDerivationHistory
    (theory : K1qTheory)
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) : Type :=
  MappedCheckedDerivationHistory (k1qEncodingMorphism theory)
    (k1qSourceDerivationHistory derivation)

/-- Exact image of the already produced source dependency presentation.  This
producer maps its stored nodes and premise slots; it does not rerun the target
history constructor. -/
def k1qMappedSourceDerivationHistory
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    K1qMappedSourceDerivationHistory theory derivation :=
  mapCheckedDerivationHistory (k1qEncodingMorphism theory)
    (k1qSourceDerivationHistory derivation)

theorem k1qMappedSourceDerivationHistory_rootExact
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    HEq
      ((k1qMappedSourceDerivationHistory derivation).nodes.get
        (k1qMappedSourceDerivationHistory derivation).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteK1qJudgment judgment)
        (constituteK1qDerivation derivation)) :=
  mapCheckedDerivationHistory_rootExact
    (k1qEncodingMorphism theory) (k1qSourceDerivationHistory derivation)

def mapK1qSourcePremiseReference
    {theory : K1qTheory}
    {source : List theory.ruleSystem.CheckedDerivation}
    (reference : CheckedPremiseReference theory.ruleSystem source) :
    CheckedPremiseReference (k1qConstitutedRuleSystem theory.objectSignature)
      (source.map (k1qEncodingMorphism theory).mapCheckedDerivation) :=
  mapCheckedPremiseReference (k1qEncodingMorphism theory) reference

theorem mapK1qSourcePremiseReference_exact
    {theory : K1qTheory}
    {source : List theory.ruleSystem.CheckedDerivation}
    (reference : CheckedPremiseReference theory.ruleSystem source) :
    HEq
      ((source.map (k1qEncodingMorphism theory).mapCheckedDerivation).get
        (mapK1qSourcePremiseReference reference).slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (@constituteK1qJudgment theory.objectSignature reference.judgment)
        (@constituteK1qDerivation theory reference.judgment
          reference.derivation)) :=
  mapCheckedDerivationHistory_premiseReferenceExact
    (k1qEncodingMorphism theory) reference

abbrev K1qConstitutedDerivationHistory
    (theory : K1qTheory)
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) : Type :=
  CheckedDerivationHistory
    (k1qConstitutedRuleSystem theory.objectSignature)
    (constituteK1qDerivation derivation)

/-- Canonical history of the exact target derivation produced by the encoding
morphism. -/
def k1qConstitutedDerivationHistory
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    K1qConstitutedDerivationHistory theory derivation :=
  checkedDerivationHistory (constituteK1qDerivation derivation)

theorem k1qConstitutedDerivationHistory_rootExact
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    HEq
      ((k1qConstitutedDerivationHistory derivation).nodeChecked
        (k1qConstitutedDerivationHistory derivation).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (constituteK1qJudgment judgment)
        (constituteK1qDerivation derivation)) :=
  (k1qConstitutedDerivationHistory derivation).rootNodeExact

theorem k1qConstitutedDerivationHistory_rootJudgmentProjects
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    projectK1qJudgment
        ((k1qConstitutedDerivationHistory derivation).nodeChecked
          (k1qConstitutedDerivationHistory derivation).rootSlot).judgment =
      judgment := by
  have rootExact :=
    k1qConstitutedDerivationHistory_rootExact derivation
  have judgmentExact :=
    checkedJudgmentExactOfHEq rootExact
  rw [judgmentExact, project_constituteK1qJudgment]

theorem k1qConstitutedDerivationHistory_rootReflects
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    reflectK1qConstitutedDerivation
        (TheoryMorphism.transportDerivation
          (checkedJudgmentExactOfHEq
            (k1qConstitutedDerivationHistory_rootExact derivation))
          ((k1qConstitutedDerivationHistory derivation).nodeChecked
            (k1qConstitutedDerivationHistory derivation).rootSlot).derivation) =
      derivation := by
  have rootExact :=
    k1qConstitutedDerivationHistory_rootExact derivation
  have derivationExact :=
    checkedDerivationExactOfHEq rootExact
  have transportedExact :=
    k1qTransportedDerivation_eq_of_heq
      (checkedJudgmentExactOfHEq rootExact) _ _
      derivationExact
  rw [transportedExact]
  exact reflect_constituteK1qDerivation derivation

theorem k1qConstitutedPremiseReference_precedesFresh
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    {derivation : K1qChecking.Derivation theory.signature judgment}
    (occurrence :
      History.Occurrence
        (k1qConstitutedDerivationHistory derivation).history)
    (reference :
      CheckedPremiseReference
        (k1qConstitutedRuleSystem theory.objectSignature)
        occurrence.locatedStep.source) :
    (occurrence.locatedStep.step.embedSourceSlot reference.slot).val <
      occurrence.locatedStep.step.freshSlot.val :=
  occurrence.locatedStep.step.sourceReferencePrecedesFresh reference

theorem k1qConstitutedPremiseReference_checkedExact
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    {derivation : K1qChecking.Derivation theory.signature judgment}
    (occurrence :
      History.Occurrence
        (k1qConstitutedDerivationHistory derivation).history)
    (reference :
      CheckedPremiseReference
        (k1qConstitutedRuleSystem theory.objectSignature)
        occurrence.locatedStep.source) :
    HEq
      (occurrence.locatedStep.source.get reference.slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        reference.judgment reference.derivation) :=
  reference.checkedExact

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qMappedSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qMappedSourceDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qMappedSourceDerivationHistory_rootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.mapK1qSourcePremiseReference
#print axioms ConstitutiveSearch.TheoryReconstruction.mapK1qSourcePremiseReference_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedDerivationHistory_rootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedDerivationHistory_rootJudgmentProjects
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedDerivationHistory_rootReflects
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedPremiseReference_precedesFresh
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedPremiseReference_checkedExact
/- AXIOM_AUDIT_END -/
