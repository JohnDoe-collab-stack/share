import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Godel
import ConstitutiveCircularity.Instances.Godel.OperationalClosure

/-! Specializations reuse the one arithmetic production and add no arithmetic
hypothesis. The realization remains universally quantified. -/
set_option genInjectivity false
namespace ConstitutiveCircularity.Instances.Godel.HeytingArithmetic
open StrongPerimetralTurning ConstitutiveSearch.ContinuationSignatures

abbrev heytingArithmeticClosureContract := godelClosureContract heytingArithmeticGodelExecution
def heytingArithmeticOpenRuntime (pole : ClosurePole) := godelOpenRuntime heytingArithmeticGodelExecution pole
def heytingArithmeticIdentityRuntime := godelIdentityRealization heytingArithmeticGodelExecution
def heytingArithmeticClosureContext := godelReceivedClosureContext heytingArithmeticGodelExecution
def heytingArithmeticOperationalSeparationPackage :=
  godelOperationalSeparationPackage heytingArithmeticGodelExecution
def heytingArithmeticOperationalGroupingWithoutRead :=
  godelOperationalGroupingWithoutRead heytingArithmeticGodelExecution
def heytingArithmeticOperationalRealization :=
  godelOperationalRealization heytingArithmeticGodelExecution
def heytingArithmeticExecutedOperationalGrouping :=
  godelExecutedOperationalGrouping heytingArithmeticGodelExecution
def heytingArithmeticComputedGroupingToProducedCompleteness
    (preservation : DirectedTerminalReadoutPreservation
      heytingArithmeticOperationalRealization
      heytingArithmeticOperationalGroupingWithoutRead.leftTerminal
      heytingArithmeticOperationalGroupingWithoutRead.rightTerminal) :
    ExecutedGodelProducedCompleteness heytingArithmeticGodelExecution.witness :=
  godelComputedGroupingToProducedCompleteness
    heytingArithmeticGodelExecution preservation
def heytingArithmeticRejectsDirectedTerminalPreservation
    (preservation : DirectedTerminalReadoutPreservation
      heytingArithmeticOperationalRealization
      heytingArithmeticOperationalGroupingWithoutRead.leftTerminal
      heytingArithmeticOperationalGroupingWithoutRead.rightTerminal) : Empty :=
  rejectGodelComputedGroupingToEmpty heytingArithmeticGodelExecution preservation
def heytingArithmeticGodelTerminalSeparator :=
  heytingArithmeticOperationalSeparationPackage.terminalSeparator

def heytingArithmeticTerminalReadExactToEmpty
    (reducedRead : GodelOperationalMemory heytingArithmeticGodelExecution → Type)
    (readExact : ∀ source,
      heytingArithmeticClosureContract.read source =
        reducedRead (godelOperationalProject heytingArithmeticGodelExecution source)) : Empty :=
  rejectGodelTerminalReadExactToEmpty heytingArithmeticGodelExecution reducedRead readExact

theorem heytingArithmeticExactRuntimeSeparates {Memory : Type}
    (realization : ExactRealization heytingArithmeticClosureContract Memory) :
    ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
        (realization.project (semanticSource heytingArithmeticGodelExecution))
        [godelCloseRequest heytingArithmeticGodelExecution] ≠
      ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
        (realization.project (syntacticSource heytingArithmeticGodelExecution))
        [godelCloseRequest heytingArithmeticGodelExecution] :=
  godelExactRuntimeRejectsCommonTerminalMemory heytingArithmeticGodelExecution realization

theorem heytingArithmeticEveryExactRealizationSeparatesGodelTerminals
    {Memory : Type}
    (realization : ExactRealization heytingArithmeticClosureContract Memory) :
    realization.project heytingArithmeticOperationalGroupingWithoutRead.leftTerminal ≠
      realization.project heytingArithmeticOperationalGroupingWithoutRead.rightTerminal :=
  godelEveryExactRealizationSeparatesTerminals heytingArithmeticGodelExecution realization

def heytingArithmeticOperationalClosureToEmpty {Memory : Type}
    {realization : ExactRealization heytingArithmeticClosureContract Memory}
    (closure : OperationalSameRegimeClosureAt heytingArithmeticGodelExecution realization) : Empty :=
  rejectGodelOperationalClosureToEmpty closure

theorem heytingArithmeticOperationalClosureRejected {Memory : Type}
    {realization : ExactRealization heytingArithmeticClosureContract Memory}
    (closure : OperationalSameRegimeClosureAt heytingArithmeticGodelExecution realization) : False :=
  rejectGodelOperationalClosure closure

end ConstitutiveCircularity.Instances.Godel.HeytingArithmetic
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticClosureContract
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticOpenRuntime
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticIdentityRuntime
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticClosureContext
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticOperationalSeparationPackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticOperationalGroupingWithoutRead
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticOperationalRealization
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticExecutedOperationalGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticComputedGroupingToProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticRejectsDirectedTerminalPreservation
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelTerminalSeparator
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticTerminalReadExactToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticExactRuntimeSeparates
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEveryExactRealizationSeparatesGodelTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticOperationalClosureToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticOperationalClosureRejected
/- AXIOM_AUDIT_END -/
