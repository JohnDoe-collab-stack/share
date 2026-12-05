/-!
# Constitutive and operational relations kept distinct

The constitutive generator produces a new constituted state.  Operational
relations arise only through candidate discovery after realization.  The
interface contains no map from a constitutive witness to an operational
relation, code, or action.
-/

namespace ConstitutiveSearch

universe u

structure ConstitutiveOperationalInterface where
  ConstitutiveState : Type u
  ConstitutiveGenerator : ConstitutiveState → ConstitutiveState → Type u
  OperationalState : Type u
  Candidate : Type u
  LocalState : OperationalState → Type u
  OperationalRelation : (operational : OperationalState) →
    LocalState operational → LocalState operational → Type u
  Continuation : (operational : OperationalState) →
    LocalState operational → Type u
  Accept : {operational : OperationalState} →
    {localState : LocalState operational} →
      Continuation operational localState → Prop
  generate : (source : ConstitutiveState) →
    Sigma fun target => ConstitutiveGenerator source target
  realize : ConstitutiveState → OperationalState
  extract : (operational : OperationalState) → List Candidate
  discover : (operational : OperationalState) → Candidate →
    Option
      (Sigma fun endpoints : LocalState operational × LocalState operational =>
        OperationalRelation operational endpoints.1 endpoints.2)
  act : {operational : OperationalState} →
    {source target : LocalState operational} →
    OperationalRelation operational source target →
    Continuation operational source → Continuation operational target
  actPreservesAccept : {operational : OperationalState} →
    {source target : LocalState operational} →
    (relation : OperationalRelation operational source target) →
    (continuation : Continuation operational source) →
    Accept continuation → Accept (act relation continuation)

end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveOperationalInterface
/- AXIOM_AUDIT_END -/
