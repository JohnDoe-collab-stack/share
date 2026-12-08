# Exact constitutive alignment

## Status

This document describes the formal connection between the constitutive theory
of latent representations and an exact notion of alignment relative to a
fixed contract. It proposes neither a procedure for choosing values, nor a
loss function, nor a statistical criterion. It determines what an
implementation must preserve once the contract and its realization resources
have been supplied.

The corresponding declarations live in:

- `ConstitutiveCircularity.Latent.ContractAlignment`;
- `ConstitutiveCircularity.Latent.FiniteAlignmentCertificate`;
- `ConstitutiveCircularity.Latent.AlignmentTransformation`;
- `ConstitutiveCircularity.Examples.Latent.FiniteAlignment`.

An independent Readback covered these four modules: 56 public declarations
were inventoried, and all 25 theorems received structured proofs pinned to the
Lean source lines. The other 48 upstream units in the dependency cone remain
explicitly marked as inputs not reread by this audit. The
[Readback report](audit-alignement-constitutif-exact/rapport-readback.fr.md)
separates this independent reading from the Lean elaborations already run.

## 1. Constitutive order

Alignment is not postulated as an additional primitive property. It is
obtained in the following order:

```text
continuation contract
→ exact realization of contract memory
→ positive coverage of sources
→ reachable latent dynamics
→ exact refinement
→ authorized executions
→ produced separators
→ optional faithful or dynamic transformations
→ optional finite certificate
```

The contract constitutes the distinctions. Its exact realization transports
observations, events, transitions, and admission types. The refinement then
relates latent seeds and predictions to this memory. No downstream reading,
score, or learned geometry becomes the source of the contract.

## 2. Structural definition

For an exact realization `q : Source → Memory`, a latent refinement supplies
an abstraction `α : Latent → Memory` such that:

```text
α (encode (modelInput source)) = q source
```

for every covered source, and then:

```text
α (predict latent input) = reduced.next (α latent) input
```

for every reachable latent.

Exact alignment in this document is precisely this realization relation. It
does not require the latent carrier to be minimal or isomorphic to contract
memory. Several latents may belong to one fiber of `α`. Their internal surplus
remains free as long as it receives no contractual authority and the dynamics
commutes after abstraction.

In the current Lean interfaces, `Source`, `Input`, `Memory`, `ModelInput`, and
`Latent` inhabit one universe `Type u`, while `Event` and `Observation`
inhabit `Type v`. Every phrase “every exact realization” below is relative to
this quantification. An inter-universe generalization would require additional
interfaces and is not claimed here.

## 3. End-to-end positive execution

`ExactAlignedRunProjection` joins three objects derived from the same history:

1. an `ExecutedRun` carrying the admission witnesses actually consumed;
2. its `ExactRunProjection`, constructed by the exact realization;
3. the terminal computed by the latent rollout over the same request list.

`Refinement.alignExecutedRun` does not reconstruct an independent terminal.
It successively consumes:

- `ExactRealization.mapExecutedRun`;
- `Refinement.run_from_source_exact`;
- `ExactContinuationBridge.run_exact`;
- `ExactRunProjection.terminalExact`.

The result is an exact equality between the abstraction of the latent terminal
and the projection of the terminal of the executed source run.

The same module also establishes:

- equality of every future outcome after a rollout;
- an `ExactTypeTransport` between admission types after the rollout;
- inequality of abstractions and latent rollouts when a `FutureSeparator` is
  supplied;
- the corresponding results when an `AdmissionWitnessSeparator` supplies a
  proof-relevant incompatibility.

The principal forms receive two `ExecutedRun` values. Their separator is thus
placed on two positively produced terminals, not merely on two postulated
states.

## 4. Bilateral admissions

Equality of all finite outcomes is not always sufficient to constitute exact
behavioral memory. Two sources may be `FutureEquivalent` while their admission
types for an action are incompatible.

`AdmissionWitnessSeparator.noBehavioralMinimality` establishes:

```text
FutureEquivalent left right
+ AdmissionWitnessSeparator left right
→ BehavioralMinimality contract Memory
→ False
```

The reason is bilateral. Behavioral minimality would assign the same memory to
the two sources, while admission exactness requires distinct memories.
`AdmissionWitnessSeparator.noContractAbstraction` transports this obstruction
to every contract abstraction built on such minimality.

An `AdmissionWitnessSeparator` therefore does not forbid the existence of an
`ExactRealization` in general. It forces the two sources to receive distinct
projected memories in every exact realization. The conjunction

```text
FutureEquivalent + AdmissionWitnessSeparator
```

contradicts `BehavioralMinimality`, and consequently every
`ContractAbstraction` based on that minimality.

This result does not turn impossibility into a transformation hypothesis. It
separates two branches exactly:

- when a contract abstraction exists, faithful transformations preserve the
  separators;
- when future equivalence contradicts admissions, that abstraction is
  rejected before any transformation.

## 5. Transformations

A `Transformation` preserves the common contract abstraction on reachable
latents. The theorems in `AlignmentTransformation` imply that it cannot merge
the images of two rollouts separated by a future or by incompatible
admissions.

A `DynamicTransformation` adds separate obligations:

- transport of model inputs;
- exactness of seeds;
- commutation with every reachable prediction;
- commutation with every finite rollout.

The dynamic theorems conclude inequality of the rollouts actually computed in
the target dynamics. Observational faithfulness is never presented as dynamic
commutation.

These results are conditional on a positively supplied `Transformation` or
`DynamicTransformation`. The module proves their consequences; it does not
construct these morphisms from the mere existence of two refinements.

## 6. Positive finite closure

`FiniteExactAlignmentCertificate` joins an exact refinement and a
`FiniteCertificate`. It additionally requires two positive data:

- for every reachable latent, a `PositiveMem` in the closed latent list;
- for every action, a `PositiveMem` in the action presentation.

This requirement is necessary. `List.Mem` lives in `Prop` and cannot in
general be eliminated into the executable witness `PositiveMem` in `Type`.
The certificate therefore uses neither classical choice nor a concealed
conversion.

From these resources, `positiveTransitionPairsIntro` constructs positive
membership of every reachable pair in `Z × A`. `receiptForReachable` produces
its receipt, and `reachablePairExact` establishes:

```text
α receipt.output = reduced.next (α latent) input
```

The result is exhaustive relative to the supplied finite closure and the two
positive presentations. It does not claim to make an arbitrary latent carrier
finite.

The certificate receives the already proved `Refinement` and both positive
enumeration functions. It exhaustively closes the receipts of that refinement;
it neither discovers nor independently verifies its faithfulness.

## 7. Finite example

The formal example has two branches.

In its behavioral branch, one contract is exactly realized by:

- a reduced latent `Bool`;
- an enriched latent `Bool × Bool` whose second component changes at every
  prediction.

Both systems realize the same contract memory exactly. The enriched latent
retains an additional internal phase. Forgetting this phase is a dynamic
transformation in this direction, whereas the reverse inclusion cannot
reproduce the enriched dynamics. Two nontrivial executions are separated by
their behavior, before and after the transformation. A finite closure
enumerates the two reduced latents and the two actions, then constructs an
exact receipt for every reachable pair.

The adaptation to the new abstraction explicitly consumes
`finiteForgetfulTransformation` and `finiteForgetfulDynamicTransformation`,
which were already produced upstream. It adds only the proof of agreement with
the new `ContractAbstraction`; it reconstructs neither their map, their
reachable scope, nor their dynamic commutation.

In the admission branch, `false` and `true` have the same finite outcomes, but
their admission types are respectively `Unit` and `Bool`. An identity exact
realization and an identity refinement positively show separation of their
rollouts. Nevertheless, no `BehavioralMinimality` and no `ContractAbstraction`
based only on future equivalence can exist for this contract.

## 8. Scope for alignment

The connection formalizes three classes of result.

**Preservation.** Exact contractual semantics is preserved by every reachable
rollout and by every positively supplied faithful transformation.

**Impossibility.** An input collision between two contractually separated
sources forbids an exact refinement of that deterministic interface. An
admission incompatibility forces distinct projected memories; combined with
`FutureEquivalent`, it forbids `BehavioralMinimality` and then
`ContractAbstraction`. A faithful transformation cannot merge two already
distinct contractual fibers. Downstream processing cannot recover a
distinction definitionally erased by its deterministic interface.

**Finite exhaustive audit.** When reachable latents and actions are positively
enumerated, every transition receives a computable receipt connected to the
contract transition.

These results concern the constitution of semantics and its computational
realization. They do not choose a human contract, resolve value conflicts, or
establish generalization outside the covered scope.

## 9. Encoding impossibilities

The upstream theorem `no_refinement_of_input_collision` gives an obstruction
independent of learning. If two covered sources have the same model input,
every deterministic encoder assigns them the same seed. If a contractual
future nevertheless separates them, no exact refinement of that interface can
exist.

This diagnosis concerns the interface: truncated context, erased provenance,
missing authority, or insufficient observation. Increasing capacity, changing
the optimizer, or extending training cannot restore a distinction
definitionally removed upstream.

## 10. Lean concordance

| Mathematical result | Lean declaration |
| --- | --- |
| Exact future outcome after rollout | `Refinement.futureOutcomeExact` |
| Bilateral transport of admissions after rollout | `Refinement.allowTransportAfterRun` |
| Joining an execution, its projection, and its latent terminal | `ExactAlignedRunProjection` and `Refinement.alignExecutedRun` |
| Separation of rollouts by a produced future | `Refinement.executedRunsDistinctOfFutureSeparator` |
| Separation of rollouts by admissions | `Refinement.executedRunsDistinctOfAdmissionSeparator` |
| Incompatibility of future equivalence with proof-relevant minimality | `AdmissionWitnessSeparator.noBehavioralMinimality` |
| Preservation by faithful transformation | `Transformation.executedRunsDistinctOfFutureSeparator` and `Transformation.executedRunsDistinctOfAdmissionSeparator` |
| Preservation by dynamic morphism | `DynamicTransformation.executedRunsDistinctOfFutureSeparator` and `DynamicTransformation.executedRunsDistinctOfAdmissionSeparator` |
| Rejection of an incompatible contract abstraction | `AdmissionWitnessSeparator.noContractAbstraction` |
| Positive membership in the finite product | `positiveTransitionPairsIntro` and `FiniteExactAlignmentCertificate.checkedPairMember` |
| Receipt for every reachable pair | `FiniteExactAlignmentCertificate.receiptForReachable` |
| Exhaustive exactness of a pair | `FiniteExactAlignmentCertificate.reachablePairExact` |
| Behavioral, dynamic, and proof-relevant instantiation | `ConstitutiveCircularity.Examples.Latent.FiniteAlignment` |

## 11. Relation to classical components

Behavioral minimization, simulations of transition systems, coalgebra
morphisms, dependent types, and finite model checking each have their own
literature. The present result does not rely on any of these components being
individually new.

The object to evaluate is their articulation in one constitutive order:

```text
proof-relevant contract
→ exact memory
→ reachable latent refinement
→ authorized execution
→ produced separator
→ transformational preservation
→ optional exhaustive finite receipt
```

This articulation combines three guarantees without conflating them. An
`ExactRealization` and a `Refinement` provide outcome exactness and transport
of admission types. A positively supplied `Transformation` preserves
contractual distinctions. Only a positively supplied `DynamicTransformation`
adds commutation of computations and rollouts. Admission-related
transformation theorems preserve the inequality forced by incompatible
witnesses; they do not construct a transport of witnesses between two latent
dynamics.

The [specific comparison of the complete articulation with the state of the
art](comparaison-alignement-constitutif-exact-etat-art.fr.md) covers minimal
automata, predictive states, coalgebras, simulations, abstract
interpretation, dependent types, proof-carrying code, verified compilation,
model checking, and CIRL. It supports a contribution of formal synthesis and
constructive integration within the reviewed corpus, without claiming
historical priority or universal irreducibility.

## 12. Synthetic statement

For a fixed and exactly realized contract, a latent is aligned in this
framework when its seeds and all its reachable predictions project exactly to
the contract dynamics. Every authorized execution preserves this projection.
Every produced separator then forces a distinction between latent rollouts,
and every positively supplied faithful or dynamic transformation preserves
that distinction. Under positively presented finiteness, every reachable
transition additionally receives an exact receipt.
