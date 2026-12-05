import ConstitutiveCircularity.Theory.Construction.ConstitutiveTheory
import ConstitutiveCircularity.Theory.Reconstruction.Compatibility.K0CompiledHistory

/-!
# Comparison of the two constitutive routes out of `K₀`

The established contextual enrichment and the new compilation into `K₁ᵖ`
have different target grammars.  This module therefore compares their exact
reflections and their common source provenance; it never asserts an equality
between the two target theories.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Exact data produced by the two routes from one received source
derivation. -/
structure K0ConstitutiveComparison
    (source : FinitaryContextualTheory)
    {judgment : RawJudgment source.signature}
    (derivation : (rawRuleSystem source.signature).Derivation judgment) :
    Type where
  private mk ::
  compiled : CompiledK0Derivation source judgment
  compiledExact : compiled = compileK0Derivation source derivation
  compiledHistory : K0CompiledHistory source compiled
  contextualTarget :
    (constitutiveRuleSystem source).Derivation (.encoded judgment)
  contextualTargetExact : contextualTarget =
    (constitutiveEncodeMorphism source).mapDerivation derivation
  reconstructedTarget :
    K1pConstitutedChecking.Derivation (k0TargetSignature source.signature)
      (constituteJudgment (encodeK0Judgment judgment))
  reconstructedTargetExact : reconstructedTarget =
    constituteCompiledK0Derivation source derivation
  sourceRootExact : HEq
    (compiledHistory.sourceHistory.nodeChecked
      compiledHistory.sourceHistory.rootSlot)
    (CheckedRuleSystem.CheckedDerivation.mk judgment derivation)

/-- Produce both routes from the same received source derivation. -/
def compareK0ConstitutiveRoutes
    (source : FinitaryContextualTheory)
    {judgment : RawJudgment source.signature}
    (derivation : (rawRuleSystem source.signature).Derivation judgment) :
    K0ConstitutiveComparison source derivation :=
  let compiled := compileK0Derivation source derivation
  { compiled := compiled
    compiledExact := rfl
    compiledHistory := K0CompiledHistory.ofCompiled compiled
    contextualTarget :=
      (constitutiveEncodeMorphism source).mapDerivation derivation
    contextualTargetExact := rfl
    reconstructedTarget :=
      constituteCompiledK0Derivation source derivation
    reconstructedTargetExact := rfl
    sourceRootExact :=
      compileK0History_sourceRootExact source derivation }

/-- The established contextual route reflects to the exact source
derivation. -/
theorem K0ConstitutiveComparison.contextualReflects
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {derivation : (rawRuleSystem source.signature).Derivation judgment}
    (comparison : K0ConstitutiveComparison source derivation) :
    (constitutiveDecodeMorphism source).mapDerivation
        comparison.contextualTarget = derivation := by
  rw [comparison.contextualTargetExact]
  exact constitutiveSourceDerivationRoundTrip derivation

/-- The P10 reflection of the reconstructed route is the exact compiled
`K₁ᵖ` derivation retained by the comparison. -/
theorem K0ConstitutiveComparison.reconstructedReflects
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {derivation : (rawRuleSystem source.signature).Derivation judgment}
    (comparison : K0ConstitutiveComparison source derivation) :
    reflectDerivation
        (theory := k0CompilationTargetTheory source)
        comparison.reconstructedTarget = comparison.compiled.target := by
  have compiledExact := congrArg CompiledK0Derivation.target
    comparison.compiledExact
  rw [comparison.reconstructedTargetExact,
    reflect_constituteCompiledK0Derivation source derivation]
  exact compiledExact.symm

/-- The comparison's source history is rooted at the exact received source
derivation. -/
theorem K0ConstitutiveComparison.sourceHistoryRootExact
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {derivation : (rawRuleSystem source.signature).Derivation judgment}
    (comparison : K0ConstitutiveComparison source derivation) :
    HEq
      (comparison.compiledHistory.sourceHistory.nodeChecked
        comparison.compiledHistory.sourceHistory.rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk judgment derivation) := by
  exact comparison.sourceRootExact

/-- Both routes therefore share the exact source postfix order exposed by the
compiled history; the target grammars remain intentionally distinct. -/
theorem K0ConstitutiveComparison.sourcePrecedencePreserved
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {derivation : (rawRuleSystem source.signature).Derivation judgment}
    (comparison : K0ConstitutiveComparison source derivation)
    {left right :
      comparison.compiledHistory.sourceHistory.DerivationNode}
    (precedes : left.val < right.val) :
    (comparison.compiledHistory.sourceTerminal left).owner.val <
      (comparison.compiledHistory.sourceTerminal right).owner.val :=
  comparison.compiledHistory.sourceTerminal_precedence precedes

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K0ConstitutiveComparison
#print axioms ConstitutiveSearch.TheoryReconstruction.compareK0ConstitutiveRoutes
#print axioms ConstitutiveSearch.TheoryReconstruction.K0ConstitutiveComparison.contextualReflects
#print axioms ConstitutiveSearch.TheoryReconstruction.K0ConstitutiveComparison.reconstructedReflects
#print axioms ConstitutiveSearch.TheoryReconstruction.K0ConstitutiveComparison.sourceRootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K0ConstitutiveComparison.sourceHistoryRootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K0ConstitutiveComparison.sourcePrecedencePreserved
/- AXIOM_AUDIT_END -/
