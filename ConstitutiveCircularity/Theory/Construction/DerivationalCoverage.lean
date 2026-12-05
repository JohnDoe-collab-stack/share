import ConstitutiveCircularity.Theory.Construction.ConstitutiveEnrichment
import ConstitutiveCircularity.Theory.Construction.ConservativeTranslation

/-!
# Uniform derivational coverage of the constitutive enrichment

Every finitary contextual theory has a conservative translation into its
canonical constitutive target.  The theorem receives no representability,
runtime, grouping, continuation, model, or reference-calculation hypothesis.
-/

def derivationalCoverage (theory : FinitaryContextualTheory) :
    ConservativeTranslation theory.toPresentation.ruleSystem
      (constitute theory).presentation.ruleSystem where
  forward := encodeMorphism theory
  reflectDerivation := reflectConstitutiveDerivation

theorem derivationalCoverageRoundTrip
    {theory : FinitaryContextualTheory}
    {judgment : theory.toPresentation.Judgment}
    (derivation : theory.toPresentation.Derivation judgment) :
    (derivationalCoverage theory).reflectDerivation
        ((derivationalCoverage theory).forward.mapDerivation derivation) =
      derivation :=
  constitutiveSourceDerivationRoundTrip derivation

theorem encodeDerivation_injective
    {theory : FinitaryContextualTheory}
    {judgment : theory.toPresentation.Judgment} :
    Function.Injective (@encodeDerivation theory judgment) := by
  intro left right exact
  have reflected := congrArg
    (constitutiveDecodeMorphism theory).mapDerivation exact
  change
    (constitutiveDecodeMorphism theory).mapDerivation
        ((constitutiveEncodeMorphism theory).mapDerivation left) =
      (constitutiveDecodeMorphism theory).mapDerivation
        ((constitutiveEncodeMorphism theory).mapDerivation right) at reflected
  exact (constitutiveSourceDerivationRoundTrip left).symm.trans
    (reflected.trans (constitutiveSourceDerivationRoundTrip right))

/- AXIOM_AUDIT_BEGIN -/
#print axioms derivationalCoverage
#print axioms derivationalCoverageRoundTrip
#print axioms encodeDerivation_injective
/- AXIOM_AUDIT_END -/
