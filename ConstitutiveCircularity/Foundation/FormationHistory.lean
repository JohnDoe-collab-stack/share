import ConstitutiveCircularity.Foundation.FormationTree

/-!
# Canonical histories of positive formations

A formation history is the recursively generated receipt of a formation tree.
Every premise history is retained before the fresh root formation.  The
canonical history and its uniqueness are calculated from the tree; no history
or reference may be supplied independently.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uSort uFormer

mutual
  /-- The exact recursively generated history of one formation tree. -/
  inductive FormationHistory
      (grammar : PositiveGrammar.{uSort, uFormer}) :
      {sort : grammar.SortCode} →
      FormationTree grammar sort → Type (max uSort uFormer)
    | form {former arguments} :
        FormationArgumentHistories grammar arguments →
        FormationHistory grammar (.form former arguments)

  /-- Histories retained for every premise in their prescribed order. -/
  inductive FormationArgumentHistories
      (grammar : PositiveGrammar.{uSort, uFormer}) :
      {inputs : List grammar.SortCode} →
      FormationArguments grammar inputs → Type (max uSort uFormer)
    | nil : FormationArgumentHistories grammar .nil
    | cons {sort rest}
        {tree : FormationTree grammar sort}
        {tail : FormationArguments grammar rest} :
        FormationHistory grammar tree →
        FormationArgumentHistories grammar tail →
        FormationArgumentHistories grammar (.cons tree tail)
end

mutual
  /-- The canonical history calculated from a formation tree. -/
  def FormationTree.history
      {grammar : PositiveGrammar.{uSort, uFormer}} :
      {sort : grammar.SortCode} →
      (tree : FormationTree grammar sort) → FormationHistory grammar tree
    | _, .form _ arguments => .form arguments.histories

  /-- The canonical ordered histories calculated from an argument family. -/
  def FormationArguments.histories
      {grammar : PositiveGrammar.{uSort, uFormer}} :
      {inputs : List grammar.SortCode} →
      (arguments : FormationArguments grammar inputs) →
      FormationArgumentHistories grammar arguments
    | _, .nil => .nil
    | _, .cons tree tail => .cons tree.history tail.histories
end

namespace FormationArgumentHistories

variable {grammar : PositiveGrammar.{uSort, uFormer}}

/-- Retrieve the retained history designated by an exact premise position. -/
def childHistory :
    {inputs : List grammar.SortCode} →
    {arguments : FormationArguments grammar inputs} →
    FormationArgumentHistories grammar arguments →
    {sort : grammar.SortCode} →
    (position : PositiveArity.Position inputs sort) →
    FormationHistory grammar (arguments.child position)
  | _, _, .cons head _, _, .head => head
  | _, _, .cons _ tail, _, .tail position => tail.childHistory position

end FormationArgumentHistories

namespace FormationHistory

variable {grammar : PositiveGrammar.{uSort, uFormer}}

/-- The two sealed construction paths of a history occurrence. -/
inductive OccurrenceKind where
  | retained
  | premise

/-- An occurrence retained by a received history.  Its private constructor
prevents callers from attaching an invented historical origin to a tree-only
occurrence. -/
structure Occurrence
    {sort : grammar.SortCode}
    {tree : FormationTree grammar sort}
    (_history : FormationHistory grammar tree) : Type (max uSort uFormer) where
  private mk ::
  toTree : tree.Occurrence
  retainedHistory : FormationHistory grammar tree
  retainedExact : retainedHistory = _history
  kind : OccurrenceKind

/-- Retain a tree occurrence together with the exact history that licenses
its use at history level. -/
def Occurrence.retain
    {sort : grammar.SortCode}
    {tree : FormationTree grammar sort}
    (history : FormationHistory grammar tree)
    (occurrence : tree.Occurrence) : history.Occurrence :=
  Occurrence.mk occurrence history rfl .retained

/-- Seal a premise occurrence.  The public path is the dependent receipt
constructed below, so callers cannot invoke this helper. -/
private def Occurrence.ofPremise
    {sort : grammar.SortCode}
    {tree : FormationTree grammar sort}
    (history : FormationHistory grammar tree)
    (occurrence : tree.Occurrence) : history.Occurrence :=
  Occurrence.mk occurrence history rfl .premise

/-- The fresh root occurrence of the received history. -/
def fresh
    {sort : grammar.SortCode}
    {tree : FormationTree grammar sort}
    (history : FormationHistory grammar tree) : history.Occurrence :=
  Occurrence.retain history tree.fresh

/-- Forgetting the history index of the fresh occurrence recovers the fresh
tree occurrence. -/
theorem fresh_toTree
    {sort : grammar.SortCode}
    {tree : FormationTree grammar sort}
    (history : FormationHistory grammar tree) :
    history.fresh.toTree = tree.fresh :=
  rfl

/-- The exact postfix linearization calculated from the history's indexed
formation tree. -/
def postfixOccurrences
    {sort : grammar.SortCode}
    {tree : FormationTree grammar sort}
    (history : FormationHistory grammar tree) : List history.Occurrence :=
  tree.postfixOccurrences.map (Occurrence.retain history)

/-- The history-level postfix list retains the received history at every
tree occurrence. -/
theorem postfixOccurrences_exact
    {sort : grammar.SortCode}
    {tree : FormationTree grammar sort}
    (history : FormationHistory grammar tree) :
    history.postfixOccurrences =
      tree.postfixOccurrences.map (Occurrence.retain history) :=
  rfl

/-- A received root history retains the exact history of every premise. -/
def retainedArguments
    {sort : grammar.SortCode}
    {tree : FormationTree grammar sort}
    (history : FormationHistory grammar tree) :
    match tree with
    | .form _ arguments => FormationArgumentHistories grammar arguments :=
  match history with
  | .form histories => histories

/-- A received root history retains the exact history of every premise. -/
def premiseHistory
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) :
    FormationHistory grammar (arguments.child position) :=
  (retainedArguments history).childHistory position

/-- The sealed dependent receipt of a premise reference.  Its source history
is indexed by the designated child and tied to the history retrieved from the
received parent.  Its source occurrence is tied to the fresh occurrence
produced from that exact source history. -/
structure PremiseReferenceReceipt
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) : Type (max uSort uFormer) where
  private mk ::
  sourceHistory : FormationHistory grammar (arguments.child position)
  sourceHistoryExact : sourceHistory = history.premiseHistory position
  sourceOccurrence : sourceHistory.Occurrence
  sourceOccurrenceExact : sourceOccurrence = sourceHistory.fresh
  reference : history.Occurrence
  val : FormationTree.ArgumentOccurrence arguments
  property : reference.toTree = Sum.inl val
  valExact : val = FormationTree.embedArgumentOccurrence arguments position
    sourceOccurrence.toTree

/-- Retrieve the retained child history, produce its fresh occurrence, embed
that received occurrence, and only then seal the parent-level reference. -/
def premisePostfixPrefixReceipt
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) :
    PremiseReferenceReceipt history position :=
  let sourceHistory := history.premiseHistory position
  let sourceOccurrence := sourceHistory.fresh
  let embeddedOccurrence :=
    FormationTree.embedArgumentOccurrence arguments position
      sourceOccurrence.toTree
  { sourceHistory := sourceHistory
    sourceHistoryExact := rfl
    sourceOccurrence := sourceOccurrence
    sourceOccurrenceExact := rfl
    reference := Occurrence.ofPremise history (.inl embeddedOccurrence)
    val := embeddedOccurrence
    property := rfl
    valExact := rfl }

/-- The proof-relevant reference to a premise root is projected from the
sealed receipt that consumed its exact retained child history. -/
def premiseReference
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) : history.Occurrence :=
  (history.premisePostfixPrefixReceipt position).reference

/-- The stored source history is exactly the child history retrieved from the
received parent history. -/
theorem premisePostfixPrefixReceipt_sourceHistory
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) :
    (history.premisePostfixPrefixReceipt position).sourceHistory =
      history.premiseHistory position :=
  (history.premisePostfixPrefixReceipt position).sourceHistoryExact

/-- The stored source occurrence is the fresh occurrence produced from the
stored child history. -/
theorem premisePostfixPrefixReceipt_sourceOccurrence
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) :
    (history.premisePostfixPrefixReceipt position).sourceOccurrence =
      (history.premisePostfixPrefixReceipt position).sourceHistory.fresh :=
  (history.premisePostfixPrefixReceipt position).sourceOccurrenceExact

/-- The reference exposed by the sealed receipt is the public canonical
premise reference. -/
theorem premisePostfixPrefixReceipt_reference
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) :
    (history.premisePostfixPrefixReceipt position).reference =
      history.premiseReference position :=
  rfl

/-- After explicitly forgetting the history index, the retained reference has
the same location as the tree-level reference.  The equality is downstream of
the history-consuming construction, rather than its replacement. -/
theorem premiseReference_toTree
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) :
    (history.premiseReference position).toTree =
      FormationTree.premiseReference arguments position :=
  rfl

theorem premiseReference_ne_fresh
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) :
    history.premiseReference position ≠ history.fresh := by
  intro same
  apply FormationTree.premiseReference_ne_fresh arguments position
  rw [← history.premiseReference_toTree position,
    ← history.fresh_toTree]
  exact congrArg Occurrence.toTree same

/-- A reference built from the retained premise history cannot be replaced by
wrapping the tree-level reference in the received root history. -/
theorem premiseReference_ne_treeOnlyRetain
    {former : grammar.FormerCode}
    {arguments : FormationArguments grammar
      (grammar.arity former).inputs}
    (history : FormationHistory grammar (.form former arguments))
    {sort : grammar.SortCode}
    (position : PositiveArity.Position
      (grammar.arity former).inputs sort) :
    history.premiseReference position ≠
      Occurrence.retain history
        (FormationTree.premiseReference arguments position) := by
  intro same
  have sourceKind := congrArg Occurrence.kind same
  cases sourceKind

end FormationHistory

mutual
  /-- Every history of a fixed tree is the recursively calculated canonical
  history. -/
  theorem FormationHistory.canonical_unique
      {grammar : PositiveGrammar.{uSort, uFormer}} :
      {sort : grammar.SortCode} →
      {tree : FormationTree grammar sort} →
      (history : FormationHistory grammar tree) → history = tree.history
    | _, _, .form histories =>
        congrArg FormationHistory.form histories.canonical_unique

  /-- Pointwise uniqueness for the retained histories of an argument family. -/
  theorem FormationArgumentHistories.canonical_unique
      {grammar : PositiveGrammar.{uSort, uFormer}} :
      {inputs : List grammar.SortCode} →
      {arguments : FormationArguments grammar inputs} →
      (histories : FormationArgumentHistories grammar arguments) →
      histories = arguments.histories
    | _, _, .nil => rfl
    | _, _, .cons head tail => by
        rw [head.canonical_unique, tail.canonical_unique]
        change FormationArgumentHistories.cons
          _ _ = FormationArgumentHistories.cons _ _
        rfl
end

end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationArgumentHistories
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationTree.history
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationArguments.histories
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationArgumentHistories.childHistory
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.OccurrenceKind
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.Occurrence
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.Occurrence.retain
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.fresh
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.fresh_toTree
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.postfixOccurrences
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.postfixOccurrences_exact
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.retainedArguments
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premiseHistory
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.PremiseReferenceReceipt
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premisePostfixPrefixReceipt
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premiseReference
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premisePostfixPrefixReceipt_sourceHistory
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premisePostfixPrefixReceipt_sourceOccurrence
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premisePostfixPrefixReceipt_reference
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premiseReference_toTree
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premiseReference_ne_fresh
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.premiseReference_ne_treeOnlyRetain
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationHistory.canonical_unique
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FormationArgumentHistories.canonical_unique
/- AXIOM_AUDIT_END -/
