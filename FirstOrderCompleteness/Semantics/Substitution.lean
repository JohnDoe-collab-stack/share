import FirstOrderCompleteness.Semantics.Consequence

/-!
# Semantic renaming and substitution

These lemmas connect the executable syntactic operations with Tarski
evaluation.  All comparisons are pointwise; no function extensionality or
propositional extensionality is used.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation uCarrier

namespace Assignment

/-- Pull an assignment back along a variable renaming. -/
def pull
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {source target : Nat}
    (rho : BoundRenaming source target)
    (assignment : Assignment model target) : Assignment model source :=
  fun index => assignment (rho index)

/-- Interpret a syntactic substitution under a target assignment. -/
def afterSubstitution
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {source target : Nat}
    (sigma : BoundSubstitution L source target)
    (assignment : Assignment model target) : Assignment model source :=
  fun index => (sigma index).evaluate assignment

theorem pull_lift_extend_apply
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {source target : Nat}
    (rho : BoundRenaming source target)
    (assignment : Assignment model target)
    (newest : model.Carrier)
    (index : Fin (Nat.succ source)) :
    pull (BoundRenaming.lift rho) (extend assignment newest) index =
      extend (pull rho assignment) newest index := by
  cases index with
  | mk value isLt =>
      cases value <;> rfl

theorem extend_eq_of_pointwise
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {bound : Nat}
    (leftAssignment rightAssignment : Assignment model bound)
    (same : ∀ index, leftAssignment index = rightAssignment index)
    (newest : model.Carrier)
    (index : Fin (Nat.succ bound)) :
    extend leftAssignment newest index =
      extend rightAssignment newest index := by
  cases index with
  | mk value isLt =>
      cases value with
      | zero => rfl
      | succ older => exact same ⟨older, Nat.lt_of_succ_lt_succ isLt⟩

end Assignment

mutual

  theorem Term.evaluate_eq_of_assignment
      {L : Signature.{uFunction, uRelation}}
      {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {bound : Nat}
      (leftAssignment rightAssignment : Assignment model bound)
      (same : ∀ index, leftAssignment index = rightAssignment index)
      (term : Term L bound) :
      term.evaluate leftAssignment = term.evaluate rightAssignment := by
    cases term with
    | «variable» index => exact same index
    | function symbol arguments =>
        change model.function symbol (arguments.evaluate leftAssignment) =
          model.function symbol (arguments.evaluate rightAssignment)
        rw [TermVector.evaluate_eq_of_assignment
          leftAssignment rightAssignment same arguments]

  theorem TermVector.evaluate_eq_of_assignment
      {L : Signature.{uFunction, uRelation}}
      {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {bound arity : Nat}
      (leftAssignment rightAssignment : Assignment model bound)
      (same : ∀ index, leftAssignment index = rightAssignment index)
      (arguments : TermVector L bound arity) :
      arguments.evaluate leftAssignment = arguments.evaluate rightAssignment := by
    cases arguments with
    | nil => rfl
    | cons head tail =>
        change ValueVector.cons
            (head.evaluate leftAssignment)
            (tail.evaluate leftAssignment) =
          ValueVector.cons
            (head.evaluate rightAssignment)
            (tail.evaluate rightAssignment)
        rw [Term.evaluate_eq_of_assignment
          leftAssignment rightAssignment same head]
        rw [TermVector.evaluate_eq_of_assignment
          leftAssignment rightAssignment same tail]

end

mutual

  theorem Term.evaluate_rename
      {L : Signature.{uFunction, uRelation}}
      {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {source target : Nat}
      (rho : BoundRenaming source target)
      (assignment : Assignment model target)
      (term : Term L source) :
      (term.rename rho).evaluate assignment =
        term.evaluate (Assignment.pull rho assignment) := by
    cases term with
    | «variable» index => rfl
    | function symbol arguments =>
        change model.function symbol ((arguments.rename rho).evaluate assignment) =
          model.function symbol
            (arguments.evaluate (Assignment.pull rho assignment))
        rw [TermVector.evaluate_rename rho assignment arguments]

  theorem TermVector.evaluate_rename
      {L : Signature.{uFunction, uRelation}}
      {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {source target arity : Nat}
      (rho : BoundRenaming source target)
      (assignment : Assignment model target)
      (arguments : TermVector L source arity) :
      (arguments.rename rho).evaluate assignment =
        arguments.evaluate (Assignment.pull rho assignment) := by
    cases arguments with
    | nil => rfl
    | cons head tail =>
        change ValueVector.cons
            ((head.rename rho).evaluate assignment)
            ((tail.rename rho).evaluate assignment) =
          ValueVector.cons
            (head.evaluate (Assignment.pull rho assignment))
            (tail.evaluate (Assignment.pull rho assignment))
        rw [Term.evaluate_rename rho assignment head]
        rw [TermVector.evaluate_rename rho assignment tail]

end

namespace Assignment

theorem after_lift_extend_apply
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {source target : Nat}
    (sigma : BoundSubstitution L source target)
    (assignment : Assignment model target)
    (newest : model.Carrier)
    (index : Fin (Nat.succ source)) :
    afterSubstitution (BoundSubstitution.lift sigma)
        (extend assignment newest) index =
      extend (afterSubstitution sigma assignment) newest index := by
  cases index with
  | mk value isLt =>
      cases value with
      | zero => rfl
      | succ older =>
          change
            ((sigma ⟨older, Nat.lt_of_succ_lt_succ isLt⟩).rename Fin.succ).evaluate
                (extend assignment newest) =
              (sigma ⟨older, Nat.lt_of_succ_lt_succ isLt⟩).evaluate assignment
          rw [Term.evaluate_rename]
          apply Term.evaluate_eq_of_assignment
          intro index
          rfl

end Assignment

mutual

  theorem Term.evaluate_substitute
      {L : Signature.{uFunction, uRelation}}
      {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {source target : Nat}
      (sigma : BoundSubstitution L source target)
      (assignment : Assignment model target)
      (term : Term L source) :
      (term.substitute sigma).evaluate assignment =
        term.evaluate (Assignment.afterSubstitution sigma assignment) := by
    cases term with
    | «variable» index => rfl
    | function symbol arguments =>
        change model.function symbol
            ((arguments.substitute sigma).evaluate assignment) =
          model.function symbol
            (arguments.evaluate
              (Assignment.afterSubstitution sigma assignment))
        rw [TermVector.evaluate_substitute sigma assignment arguments]

  theorem TermVector.evaluate_substitute
      {L : Signature.{uFunction, uRelation}}
      {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {source target arity : Nat}
      (sigma : BoundSubstitution L source target)
      (assignment : Assignment model target)
      (arguments : TermVector L source arity) :
      (arguments.substitute sigma).evaluate assignment =
        arguments.evaluate
          (Assignment.afterSubstitution sigma assignment) := by
    cases arguments with
    | nil => rfl
    | cons head tail =>
        change ValueVector.cons
            ((head.substitute sigma).evaluate assignment)
            ((tail.substitute sigma).evaluate assignment) =
          ValueVector.cons
            (head.evaluate
              (Assignment.afterSubstitution sigma assignment))
            (tail.evaluate
              (Assignment.afterSubstitution sigma assignment))
        rw [Term.evaluate_substitute sigma assignment head]
        rw [TermVector.evaluate_substitute sigma assignment tail]

end

namespace Formula

theorem satisfies_eq_of_assignment
    {L : Signature.{uFunction, uRelation}}
    {bound : Nat}
    (formula : Formula L bound) :
    ∀ {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      (leftAssignment rightAssignment : Assignment model bound),
      (∀ index, leftAssignment index = rightAssignment index) →
      (Satisfies leftAssignment formula ↔
        Satisfies rightAssignment formula) := by
  induction formula with
  | falsum =>
      intro model leftAssignment rightAssignment same
      exact Iff.rfl
  | equal left right =>
      intro model leftAssignment rightAssignment same
      let leftSame := Term.evaluate_eq_of_assignment
        leftAssignment rightAssignment same left
      let rightSame := Term.evaluate_eq_of_assignment
        leftAssignment rightAssignment same right
      constructor
      · intro equality
        exact leftSame.symm.trans (equality.trans rightSame)
      · intro equality
        exact leftSame.trans (equality.trans rightSame.symm)
  | relation symbol arguments =>
      intro model leftAssignment rightAssignment same
      have argumentsSame := TermVector.evaluate_eq_of_assignment
        leftAssignment rightAssignment same arguments
      constructor
      · exact Eq.mp (congrArg (model.relation symbol) argumentsSame)
      · exact Eq.mp (congrArg (model.relation symbol) argumentsSame.symm)
  | conjunction left right leftIH rightIH =>
      intro model leftAssignment rightAssignment same
      exact and_congr
        (leftIH leftAssignment rightAssignment same)
        (rightIH leftAssignment rightAssignment same)
  | disjunction left right leftIH rightIH =>
      intro model leftAssignment rightAssignment same
      exact or_congr
        (leftIH leftAssignment rightAssignment same)
        (rightIH leftAssignment rightAssignment same)
  | implication left right leftIH rightIH =>
      intro model leftAssignment rightAssignment same
      constructor
      · intro implication semanticLeft
        exact (rightIH leftAssignment rightAssignment same).mp
          (implication
            ((leftIH leftAssignment rightAssignment same).mpr semanticLeft))
      · intro implication semanticLeft
        exact (rightIH leftAssignment rightAssignment same).mpr
          (implication
            ((leftIH leftAssignment rightAssignment same).mp semanticLeft))
  | universal body bodyIH =>
      intro model leftAssignment rightAssignment same
      constructor
      · intro universal newest
        exact (bodyIH
          (Assignment.extend leftAssignment newest)
          (Assignment.extend rightAssignment newest)
          (Assignment.extend_eq_of_pointwise
            leftAssignment rightAssignment same newest)).mp
          (universal newest)
      · intro universal newest
        exact (bodyIH
          (Assignment.extend leftAssignment newest)
          (Assignment.extend rightAssignment newest)
          (Assignment.extend_eq_of_pointwise
            leftAssignment rightAssignment same newest)).mpr
          (universal newest)
  | existential body bodyIH =>
      intro model leftAssignment rightAssignment same
      constructor
      · intro existential
        rcases existential with ⟨newest, semantic⟩
        exact ⟨newest, (bodyIH
          (Assignment.extend leftAssignment newest)
          (Assignment.extend rightAssignment newest)
          (Assignment.extend_eq_of_pointwise
            leftAssignment rightAssignment same newest)).mp
          semantic⟩
      · intro existential
        rcases existential with ⟨newest, semantic⟩
        exact ⟨newest, (bodyIH
          (Assignment.extend leftAssignment newest)
          (Assignment.extend rightAssignment newest)
          (Assignment.extend_eq_of_pointwise
            leftAssignment rightAssignment same newest)).mpr
          semantic⟩

theorem satisfies_rename
    {L : Signature.{uFunction, uRelation}}
    {source : Nat}
    (formula : Formula L source) :
    ∀ {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {target : Nat}
      (rho : BoundRenaming source target)
      (assignment : Assignment model target),
      (Satisfies assignment (formula.rename rho) ↔
        Satisfies (Assignment.pull rho assignment) formula) := by
  induction formula with
  | falsum =>
      intro model target rho assignment
      exact Iff.rfl
  | equal left right =>
      intro model target rho assignment
      let leftSame := Term.evaluate_rename rho assignment left
      let rightSame := Term.evaluate_rename rho assignment right
      constructor
      · intro equality
        exact leftSame.symm.trans (equality.trans rightSame)
      · intro equality
        exact leftSame.trans (equality.trans rightSame.symm)
  | relation symbol arguments =>
      intro model target rho assignment
      have argumentsSame :=
        TermVector.evaluate_rename rho assignment arguments
      constructor
      · exact Eq.mp (congrArg (model.relation symbol) argumentsSame)
      · exact Eq.mp (congrArg (model.relation symbol) argumentsSame.symm)
  | conjunction left right leftIH rightIH =>
      intro model target rho assignment
      exact and_congr (leftIH rho assignment) (rightIH rho assignment)
  | disjunction left right leftIH rightIH =>
      intro model target rho assignment
      exact or_congr (leftIH rho assignment) (rightIH rho assignment)
  | implication left right leftIH rightIH =>
      intro model target rho assignment
      constructor
      · intro implication semanticLeft
        exact (rightIH rho assignment).mp
          (implication ((leftIH rho assignment).mpr semanticLeft))
      · intro implication semanticLeft
        exact (rightIH rho assignment).mpr
          (implication ((leftIH rho assignment).mp semanticLeft))
  | universal body bodyIH =>
      intro model target rho assignment
      constructor
      · intro universal newest
        exact (satisfies_eq_of_assignment body
          (Assignment.pull (BoundRenaming.lift rho)
            (Assignment.extend assignment newest))
          (Assignment.extend (Assignment.pull rho assignment) newest)
          (Assignment.pull_lift_extend_apply rho assignment newest)).mp
          ((bodyIH (BoundRenaming.lift rho)
            (Assignment.extend assignment newest)).mp
            (universal newest))
      · intro universal newest
        exact (bodyIH (BoundRenaming.lift rho)
          (Assignment.extend assignment newest)).mpr
          ((satisfies_eq_of_assignment body
            (Assignment.pull (BoundRenaming.lift rho)
              (Assignment.extend assignment newest))
            (Assignment.extend (Assignment.pull rho assignment) newest)
            (Assignment.pull_lift_extend_apply rho assignment newest)).mpr
            (universal newest))
  | existential body bodyIH =>
      intro model target rho assignment
      constructor
      · intro existential
        rcases existential with ⟨newest, semantic⟩
        exact ⟨newest,
          (satisfies_eq_of_assignment body
            (Assignment.pull (BoundRenaming.lift rho)
              (Assignment.extend assignment newest))
            (Assignment.extend (Assignment.pull rho assignment) newest)
            (Assignment.pull_lift_extend_apply rho assignment newest)).mp
            ((bodyIH (BoundRenaming.lift rho)
              (Assignment.extend assignment newest)).mp semantic)⟩
      · intro existential
        rcases existential with ⟨newest, semantic⟩
        exact ⟨newest,
          (bodyIH (BoundRenaming.lift rho)
            (Assignment.extend assignment newest)).mpr
            ((satisfies_eq_of_assignment body
              (Assignment.pull (BoundRenaming.lift rho)
                (Assignment.extend assignment newest))
              (Assignment.extend (Assignment.pull rho assignment) newest)
              (Assignment.pull_lift_extend_apply rho assignment newest)).mpr
              semantic)⟩

theorem satisfies_substitute
    {L : Signature.{uFunction, uRelation}}
    {source : Nat}
    (formula : Formula L source) :
    ∀ {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
      {target : Nat}
      (sigma : BoundSubstitution L source target)
      (assignment : Assignment model target),
      (Satisfies assignment (formula.substitute sigma) ↔
        Satisfies (Assignment.afterSubstitution sigma assignment) formula) := by
  induction formula with
  | falsum =>
      intro model target sigma assignment
      exact Iff.rfl
  | equal left right =>
      intro model target sigma assignment
      let leftSame := Term.evaluate_substitute sigma assignment left
      let rightSame := Term.evaluate_substitute sigma assignment right
      constructor
      · intro equality
        exact leftSame.symm.trans (equality.trans rightSame)
      · intro equality
        exact leftSame.trans (equality.trans rightSame.symm)
  | relation symbol arguments =>
      intro model target sigma assignment
      have argumentsSame :=
        TermVector.evaluate_substitute sigma assignment arguments
      constructor
      · exact Eq.mp (congrArg (model.relation symbol) argumentsSame)
      · exact Eq.mp (congrArg (model.relation symbol) argumentsSame.symm)
  | conjunction left right leftIH rightIH =>
      intro model target sigma assignment
      exact and_congr (leftIH sigma assignment) (rightIH sigma assignment)
  | disjunction left right leftIH rightIH =>
      intro model target sigma assignment
      exact or_congr (leftIH sigma assignment) (rightIH sigma assignment)
  | implication left right leftIH rightIH =>
      intro model target sigma assignment
      constructor
      · intro implication semanticLeft
        exact (rightIH sigma assignment).mp
          (implication ((leftIH sigma assignment).mpr semanticLeft))
      · intro implication semanticLeft
        exact (rightIH sigma assignment).mpr
          (implication ((leftIH sigma assignment).mp semanticLeft))
  | universal body bodyIH =>
      intro model target sigma assignment
      constructor
      · intro universal newest
        exact (satisfies_eq_of_assignment body
          (Assignment.afterSubstitution (BoundSubstitution.lift sigma)
            (Assignment.extend assignment newest))
          (Assignment.extend
            (Assignment.afterSubstitution sigma assignment) newest)
          (Assignment.after_lift_extend_apply sigma assignment newest)).mp
          ((bodyIH (BoundSubstitution.lift sigma)
            (Assignment.extend assignment newest)).mp
            (universal newest))
      · intro universal newest
        exact (bodyIH (BoundSubstitution.lift sigma)
          (Assignment.extend assignment newest)).mpr
          ((satisfies_eq_of_assignment body
            (Assignment.afterSubstitution (BoundSubstitution.lift sigma)
              (Assignment.extend assignment newest))
            (Assignment.extend
              (Assignment.afterSubstitution sigma assignment) newest)
            (Assignment.after_lift_extend_apply sigma assignment newest)).mpr
            (universal newest))
  | existential body bodyIH =>
      intro model target sigma assignment
      constructor
      · intro existential
        rcases existential with ⟨newest, semantic⟩
        exact ⟨newest,
          (satisfies_eq_of_assignment body
            (Assignment.afterSubstitution (BoundSubstitution.lift sigma)
              (Assignment.extend assignment newest))
            (Assignment.extend
              (Assignment.afterSubstitution sigma assignment) newest)
            (Assignment.after_lift_extend_apply sigma assignment newest)).mp
            ((bodyIH (BoundSubstitution.lift sigma)
              (Assignment.extend assignment newest)).mp semantic)⟩
      · intro existential
        rcases existential with ⟨newest, semantic⟩
        exact ⟨newest,
          (bodyIH (BoundSubstitution.lift sigma)
            (Assignment.extend assignment newest)).mpr
            ((satisfies_eq_of_assignment body
              (Assignment.afterSubstitution (BoundSubstitution.lift sigma)
                (Assignment.extend assignment newest))
              (Assignment.extend
                (Assignment.afterSubstitution sigma assignment) newest)
              (Assignment.after_lift_extend_apply sigma assignment newest)).mpr
              semantic)⟩

theorem satisfies_instantiate
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {bound : Nat}
    (body : Formula L (Nat.succ bound))
    (term : Term L bound)
    (assignment : Assignment model bound) :
    Satisfies assignment (body.instantiate term) ↔
      Satisfies (Assignment.extend assignment (term.evaluate assignment)) body := by
  refine (satisfies_substitute body
    (BoundSubstitution.instantiate term) assignment).trans ?_
  apply satisfies_eq_of_assignment body
  intro index
  cases index with
  | mk value isLt =>
      cases value <;> rfl

theorem satisfies_weakenClosed
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {bound : Nat}
    (sentence : Sentence L)
    (assignment : Assignment model bound) :
    Satisfies assignment (weakenClosed sentence) ↔
      model.Satisfies sentence :=
  (satisfies_rename sentence Fin.elim0 assignment).trans
    (satisfies_eq_of_assignment sentence
      (Assignment.pull Fin.elim0 assignment)
      (Assignment.empty model)
      (fun index => Fin.elim0 index))

end Formula

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Assignment.pull
#print axioms FirstOrderCompleteness.Assignment.afterSubstitution
#print axioms FirstOrderCompleteness.Assignment.pull_lift_extend_apply
#print axioms FirstOrderCompleteness.Assignment.extend_eq_of_pointwise
#print axioms FirstOrderCompleteness.Term.evaluate_eq_of_assignment
#print axioms FirstOrderCompleteness.TermVector.evaluate_eq_of_assignment
#print axioms FirstOrderCompleteness.Term.evaluate_rename
#print axioms FirstOrderCompleteness.TermVector.evaluate_rename
#print axioms FirstOrderCompleteness.Assignment.after_lift_extend_apply
#print axioms FirstOrderCompleteness.Term.evaluate_substitute
#print axioms FirstOrderCompleteness.TermVector.evaluate_substitute
#print axioms FirstOrderCompleteness.Formula.satisfies_eq_of_assignment
#print axioms FirstOrderCompleteness.Formula.satisfies_rename
#print axioms FirstOrderCompleteness.Formula.satisfies_substitute
#print axioms FirstOrderCompleteness.Formula.satisfies_instantiate
#print axioms FirstOrderCompleteness.Formula.satisfies_weakenClosed
/- AXIOM_AUDIT_END -/
