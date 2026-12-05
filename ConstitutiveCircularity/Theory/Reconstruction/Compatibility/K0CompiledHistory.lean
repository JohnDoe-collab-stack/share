import ConstitutiveCircularity.Theory.Core.CheckedDerivationHistory
import ConstitutiveCircularity.Theory.Reconstruction.Compatibility.K0DerivationCompilation

/-!
# Owner-indexed histories of compiled `K₀` derivations

The source history is calculated from the reflection of the private image
receipt.  Every source occurrence owns the complete postfix target history of
its compiled derivation.  Hence auxiliary target applications are represented
inside a segment carrying an explicit source owner; the terminal node of each
segment gives the canonical injection of source nodes.  The segment owned by
the source root is the canonical history of the compiled root derivation.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open TheoryCore

/-- Compile one existentially packaged checked source derivation. -/
def compileK0CheckedDerivation
    (source : FinitaryContextualTheory)
    (checked : (rawRuleSystem source.signature).CheckedDerivation) :
    (k1pRuleSystem (k0TargetSignature source.signature)).CheckedDerivation :=
  ⟨encodeK0Judgment checked.judgment,
    (compileK0Derivation source checked.derivation).target⟩

/-- Compilation respects proof-relevant equality of checked source nodes. -/
theorem compileK0CheckedDerivation_heq
    (source : FinitaryContextualTheory)
    {left right : (rawRuleSystem source.signature).CheckedDerivation}
    (exact : HEq left right) :
    HEq (compileK0CheckedDerivation source left)
      (compileK0CheckedDerivation source right) := by
  cases exact
  rfl

/-- Canonical target-history segment owned by one checked source node. -/
def compiledK0CheckedDerivationHistory
    (source : FinitaryContextualTheory)
    (checked : (rawRuleSystem source.signature).CheckedDerivation) :
    CheckedDerivationHistory
      (k1pRuleSystem (k0TargetSignature source.signature))
      (compileK0CheckedDerivation source checked).derivation :=
  checkedDerivationHistory (compileK0CheckedDerivation source checked).derivation

/-- The two root histories calculated from one compiled image package. -/
structure K0CompiledHistory
    (source : FinitaryContextualTheory)
    {judgment : RawJudgment source.signature}
    (compiled : CompiledK0Derivation source judgment) : Type where
  private mk ::
  sourceHistory : CheckedDerivationHistory
    (rawRuleSystem source.signature)
    (reflectK0ImageDerivation compiled.receipt)
  targetRootHistory : CheckedDerivationHistory
    (k1pRuleSystem (k0TargetSignature source.signature)) compiled.target

/-- Calculate both histories from the exact derivations retained by the image
package. -/
def K0CompiledHistory.ofCompiled
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    (compiled : CompiledK0Derivation source judgment) :
    K0CompiledHistory source compiled where
  sourceHistory := checkedDerivationHistory
    (reflectK0ImageDerivation compiled.receipt)
  targetRootHistory := checkedDerivationHistory compiled.target

/-- Compile a source derivation and immediately calculate its provenance
histories. -/
def compileK0History
    (source : FinitaryContextualTheory)
    {judgment : RawJudgment source.signature}
    (derivation : (rawRuleSystem source.signature).Derivation judgment) :
    K0CompiledHistory source (compileK0Derivation source derivation) :=
  K0CompiledHistory.ofCompiled (compileK0Derivation source derivation)

/-- One target node paired with the exact source node whose compiled segment
contains it.  Ownership is a field of the node type, so orphan auxiliary
nodes cannot be formed. -/
structure K0CompiledHistoryNode
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    (history : K0CompiledHistory source compiled) : Type where
  owner : history.sourceHistory.DerivationNode
  targetNode :
    (compiledK0CheckedDerivationHistory source
      (history.sourceHistory.nodes.get owner)).DerivationNode

/-- The terminal target node owned by a source node. -/
def K0CompiledHistory.sourceTerminal
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    (history : K0CompiledHistory source compiled)
    (node : history.sourceHistory.DerivationNode) :
    K0CompiledHistoryNode history where
  owner := node
  targetNode :=
    (compiledK0CheckedDerivationHistory source
      (history.sourceHistory.nodes.get node)).rootSlot

/-- The source root owns the terminal node of the canonical compiled-root
segment. -/
def K0CompiledHistory.rootNode
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    (history : K0CompiledHistory source compiled) :
    K0CompiledHistoryNode history :=
  history.sourceTerminal history.sourceHistory.rootSlot

/-- Source nodes inject into their owned terminal target nodes. -/
theorem K0CompiledHistory.sourceTerminal_injective
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    (history : K0CompiledHistory source compiled) :
    Function.Injective history.sourceTerminal := by
  intro left right exact
  exact congrArg K0CompiledHistoryNode.owner exact

/-- Ownership preserves the postfix precedence order of source nodes. -/
theorem K0CompiledHistory.sourceTerminal_precedence
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    (history : K0CompiledHistory source compiled)
    {left right : history.sourceHistory.DerivationNode}
    (precedes : left.val < right.val) :
    (history.sourceTerminal left).owner.val <
      (history.sourceTerminal right).owner.val :=
  precedes

/-- Every compiled node exposes its source owner by construction. -/
theorem K0CompiledHistoryNode.owner_coverage
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    {history : K0CompiledHistory source compiled}
    (node : K0CompiledHistoryNode history) :
    ∃ owner : history.sourceHistory.DerivationNode,
      node.owner = owner :=
  ⟨node.owner, rfl⟩

/-- The stored target-root history has the exact compiled derivation at its
root. -/
theorem K0CompiledHistory.targetRootExact
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    (history : K0CompiledHistory source compiled) :
    HEq
      (history.targetRootHistory.nodeChecked
        history.targetRootHistory.rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (encodeK0Judgment judgment) compiled.target) :=
  history.targetRootHistory.rootNodeExact

/-- The owner-indexed root node also denotes the exact compiled target.  This
connects the source-owned segment presentation to the canonical target-root
history. -/
theorem K0CompiledHistory.rootNodeExact
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    (history : K0CompiledHistory source compiled) :
    let rootChecked :=
      history.sourceHistory.nodes.get history.sourceHistory.rootSlot
    let segment := compiledK0CheckedDerivationHistory source rootChecked
    HEq (segment.nodeChecked history.rootNode.targetNode)
      (CheckedRuleSystem.CheckedDerivation.mk
        (encodeK0Judgment judgment) compiled.target) := by
  let rootChecked :=
    history.sourceHistory.nodes.get history.sourceHistory.rootSlot
  let segment := compiledK0CheckedDerivationHistory source rootChecked
  have segmentExact : HEq
      (segment.nodeChecked segment.rootSlot)
      (compileK0CheckedDerivation source rootChecked) :=
    segment.rootNodeExact
  have sourceRootExact : HEq rootChecked
      (CheckedRuleSystem.CheckedDerivation.mk judgment
        (reflectK0ImageDerivation compiled.receipt)) :=
    history.sourceHistory.rootExact
  have compiledSourceExact :=
    compileK0CheckedDerivation_heq source sourceRootExact
  have packageExact :=
    compile_reflectK0ImageDerivation compiled.receipt
  have targetExact := congrArg CompiledK0Derivation.target packageExact
  have finalExact : HEq
      (compileK0CheckedDerivation source
        (CheckedRuleSystem.CheckedDerivation.mk judgment
          (reflectK0ImageDerivation compiled.receipt)))
      (CheckedRuleSystem.CheckedDerivation.mk
        (encodeK0Judgment judgment) compiled.target) := by
    change HEq
      (CheckedRuleSystem.CheckedDerivation.mk
        (encodeK0Judgment judgment)
        (compileK0Derivation source
          (reflectK0ImageDerivation compiled.receipt)).target)
      (CheckedRuleSystem.CheckedDerivation.mk
        (encodeK0Judgment judgment) compiled.target)
    rw [targetExact]
  exact segmentExact.trans (compiledSourceExact.trans finalExact)

/-- For histories produced from a source derivation, the source root is that
exact received derivation, despite the mandatory detour through the image
receipt. -/
theorem compileK0History_sourceRootExact
    (source : FinitaryContextualTheory)
    {judgment : RawJudgment source.signature}
    (derivation : (rawRuleSystem source.signature).Derivation judgment) :
    HEq
      ((compileK0History source derivation).sourceHistory.nodeChecked
        (compileK0History source derivation).sourceHistory.rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk judgment derivation) := by
  have rootExact :=
    (compileK0History source derivation).sourceHistory.rootNodeExact
  have reflectedExact := reflect_compileK0Derivation source derivation
  have checkedExact : HEq
      (CheckedRuleSystem.CheckedDerivation.mk judgment
        (reflectK0ImageDerivation
          (compileK0Derivation source derivation).receipt))
      (CheckedRuleSystem.CheckedDerivation.mk judgment derivation) := by
    rw [reflectedExact]
  exact rootExact.trans checkedExact

/-- Premise references inside every owned target segment precede that
segment's fresh rule occurrence. -/
theorem K0CompiledHistory.segmentPremisePrecedesFresh
    {source : FinitaryContextualTheory}
    {judgment : RawJudgment source.signature}
    {compiled : CompiledK0Derivation source judgment}
    (history : K0CompiledHistory source compiled)
    (owner : history.sourceHistory.DerivationNode)
    (occurrence : StrongPerimetralTurning.History.Occurrence
      (compiledK0CheckedDerivationHistory source
        (history.sourceHistory.nodes.get owner)).history)
    (reference : CheckedPremiseReference
      (k1pRuleSystem (k0TargetSignature source.signature))
      occurrence.locatedStep.source) :
    (occurrence.locatedStep.step.embedSourceSlot reference.slot).val <
      occurrence.locatedStep.step.freshSlot.val :=
  occurrence.locatedStep.step.sourceReferencePrecedesFresh reference

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0CheckedDerivation_heq
#print axioms ConstitutiveSearch.TheoryReconstruction.compiledK0CheckedDerivationHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory.ofCompiled
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0History
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistoryNode
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory.sourceTerminal
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory.rootNode
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory.sourceTerminal_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory.sourceTerminal_precedence
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistoryNode.owner_coverage
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory.targetRootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory.rootNodeExact
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0History_sourceRootExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K0CompiledHistory.segmentPremisePrecedesFresh
/- AXIOM_AUDIT_END -/
