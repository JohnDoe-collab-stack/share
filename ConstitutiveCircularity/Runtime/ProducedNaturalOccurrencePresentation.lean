import ConstitutiveCircularity.Foundation.HistoryOccurrencePresentation
import ConstitutiveCircularity.Runtime.ProducedNatural

/-!
# Exact occurrence presentations of produced naturals

The finite presentation is built from the prescribed roles and transported
through the exact realization into the occurrences that were actually
produced.  It remains distinct from the numerical length read from it later.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open StrongPerimetralTurning

namespace ProducedNatural

/-- Exact finite presentation of all prescribed roles. -/
def rolePresentation (source : ProducedNatural) :
    ExactFiniteCarrierPresentation source.deployment.Role :=
  HistoryOccurrencePresentation.exact source.deployment.roleHistory

/-- Exact finite presentation of all realized occurrences.  The construction
explicitly consumes the role/occurrence transport of the realization. -/
def occurrencePresentation (source : ProducedNatural) :
    ExactFiniteCarrierPresentation
      (History.Occurrence source.reached.history) :=
  source.rolePresentation.transport source.realization.roleOccurrence

@[simp] theorem occurrence_values_zero :
    zeroC.occurrencePresentation.values = [] :=
  rfl

@[simp] theorem role_values_succ (source : ProducedNatural) :
    source.succC.rolePresentation.values =
      source.deployment.freshRole ::
        source.rolePresentation.values.map source.deployment.oldRole :=
  rfl

/-- The successor carrier is exactly the old carrier plus the one occurrence
introduced by the same advance that constructs the successor state. -/
def occurrenceSplit_succ (source : ProducedNatural) :
    ExactTypeTransport
      (History.Occurrence source.reached.history ⊕ Unit)
      (History.Occurrence source.succC.reached.history) :=
  source.generation.lastAdvance.occurrenceSplit

/-- The complete successor presentation is exactly the freshly produced
occurrence followed by the prior presentation transported through the old
summand of the very same executed advance. -/
theorem occurrence_values_succ (source : ProducedNatural) :
    source.succC.occurrencePresentation.values =
      source.generation.lastAdvance.freshOccurrence ::
        source.occurrencePresentation.values.map
          source.generation.lastAdvance.oldOccurrence := by
  change
    source.succC.rolePresentation.values.map
        source.succC.realization.roleOccurrence.forward =
      source.generation.lastAdvance.freshOccurrence ::
        (source.rolePresentation.values.map
          source.realization.roleOccurrence.forward).map
            source.generation.lastAdvance.oldOccurrence
  rw [role_values_succ]
  have oldValuesExact :
      (roles : List source.deployment.Role) →
        (roles.map source.deployment.oldRole).map
            source.succC.realization.roleOccurrence.forward =
          (roles.map source.realization.roleOccurrence.forward).map
            source.generation.lastAdvance.oldOccurrence := by
    intro roles
    induction roles with
    | nil => rfl
    | cons role roles inductionHypothesis =>
        change
          source.generation.lastAdvance.oldOccurrence
                (source.realization.roleOccurrence.forward role) ::
              (roles.map source.deployment.oldRole).map
                source.succC.realization.roleOccurrence.forward =
            source.generation.lastAdvance.oldOccurrence
                (source.realization.roleOccurrence.forward role) ::
              (roles.map source.realization.roleOccurrence.forward).map
                source.generation.lastAdvance.oldOccurrence
        exact congrArg
          (List.cons (source.generation.lastAdvance.oldOccurrence
            (source.realization.roleOccurrence.forward role)))
          inductionHypothesis
  change
    source.generation.lastAdvance.freshOccurrence ::
        (source.rolePresentation.values.map source.deployment.oldRole).map
          source.succC.realization.roleOccurrence.forward =
      source.generation.lastAdvance.freshOccurrence ::
        (source.rolePresentation.values.map
          source.realization.roleOccurrence.forward).map
            source.generation.lastAdvance.oldOccurrence
  exact congrArg
    (List.cons source.generation.lastAdvance.freshOccurrence)
    (oldValuesExact source.rolePresentation.values)

/-- The fresh occurrence supplied by the successor advance occurs in the
complete successor presentation. -/
theorem fresh_mem_occurrence_values_succ (source : ProducedNatural) :
    source.generation.lastAdvance.freshOccurrence ∈
      source.succC.occurrencePresentation.values :=
  source.succC.occurrencePresentation.complete _

/-- Every old occurrence, transported by the successor advance, occurs in
the complete successor presentation. -/
theorem old_mem_occurrence_values_succ
    (source : ProducedNatural)
    (old : History.Occurrence source.reached.history) :
    source.generation.lastAdvance.oldOccurrence old ∈
      source.succC.occurrencePresentation.values :=
  source.succC.occurrencePresentation.complete _

theorem occurrence_cardinality_eq_role (source : ProducedNatural) :
    source.occurrencePresentation.cardinality =
      source.rolePresentation.cardinality :=
  ExactFiniteCarrierPresentation.transport_cardinality
    source.rolePresentation source.realization.roleOccurrence

@[simp] theorem occurrence_cardinality_zero :
    zeroC.occurrencePresentation.cardinality = 0 := by
  exact occurrence_cardinality_eq_role zeroC

@[simp] theorem occurrence_cardinality_succ (source : ProducedNatural) :
    source.succC.occurrencePresentation.cardinality =
      Nat.succ source.occurrencePresentation.cardinality := by
  calc
    source.succC.occurrencePresentation.cardinality =
        source.succC.rolePresentation.cardinality :=
      occurrence_cardinality_eq_role source.succC
    _ = Nat.succ source.rolePresentation.cardinality :=
      HistoryOccurrencePresentation.extend_cardinality
        source.deployment.roleHistory UnaryRoleStep.next
    _ = Nat.succ source.occurrencePresentation.cardinality :=
      congrArg Nat.succ (occurrence_cardinality_eq_role source).symm

/-- Every realized occurrence is positively present in the transported
presentation. -/
theorem occurrence_complete
    (source : ProducedNatural)
    (occurrence : History.Occurrence source.reached.history) :
    occurrence ∈ source.occurrencePresentation.values :=
  source.occurrencePresentation.complete occurrence

end ProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.rolePresentation
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.occurrencePresentation
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.occurrence_values_zero
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.role_values_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.occurrenceSplit_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.occurrence_values_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.fresh_mem_occurrence_values_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.old_mem_occurrence_values_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.occurrence_cardinality_eq_role
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.occurrence_cardinality_zero
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.occurrence_cardinality_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.occurrence_complete
/- AXIOM_AUDIT_END -/
