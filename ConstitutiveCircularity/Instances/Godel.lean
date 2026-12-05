import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgressionCommonRuntime
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgressionTransversal
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.OperationalClosure

/-!
# Gödel instance root

This downstream root exposes the complete Gödel instance, including
the Heyting arithmetic non-vacuity construction, without adding it to the
common `ConstitutiveCircularity` aggregator. Its three imports are the leaves
of the 99-module instance graph.
-/

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedCommonRuntimeTrace_separatesTerminalStage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgression_no_exact_realization_on_finite_memory
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticOperationalClosureRejected
/- AXIOM_AUDIT_END -/
