# Constitutive Theory of Latent Representation - Standalone Exposition

## Status and scope

This document presents the constitutive theory of latent representation
independently of any particular learning architecture. It is derived from a
historical document that preserves the connection with a neural instance and
remains outside the strict scope of this publication.

The present text has a stricter scope. It describes only:

- the behavioral contract that constitutes distinctions;
- exact and minimal behavioral memory when a presentation of future classes
  and a compatible exact presentation of admissions are supplied;
- the latent representation as a computational refinement of that memory;
- the positive scope of reachable latent states;
- observational and dynamic factorizations;
- the connection to generic reconstructive authority and effective quotient
  presentations;
- faithful transformations and dynamic morphisms;
- constitutive persistence of memory along actually produced histories of
  dynamic morphisms;
- constructive finite closure when a finite carrier is provided;
- the generic connection to productions and grouping;
- the consequences of this architecture for geometry and localization.

It fixes no network, loss function, weights, dataset, executable, or training
protocol. A concrete realization comes downstream and must provide the
resources required by the generic interfaces; it does not constitute the
theory.

The existence of exact and minimal memory is not derived from an arbitrary
contract. It positively requires two compatible resources: a behavioral
presentation of future classes and an exact presentation of admission types.
The kernel determines what follows when these resources exist; it does not
claim to manufacture them for every contract.

Statements presented as implemented refer to the Lean modules of the common
kernel. Geometric and categorical readings that go beyond these types are
explicitly identified as consequences or research criteria, not as already
compiled Lean theorems.

The connection that formulates alignment as exact realization, preserves its
proof-relevant branch, and closes its finite case is presented separately in
[Exact constitutive alignment](exact-constitutive-alignment.en.md).

## 1. Central thesis

A latent representation does not acquire authority because it is compact,
predictive, stable, geometrically regular, or learned. Its authority comes
from an independent contract that determines what finite continuations make
observable.

When a presentation of future classes and a compatible exact presentation of
admissions are supplied, they constitute exact and minimal behavioral memory.
The latent representation then comes as a computational refinement of that
memory.

The raw latent representation may:

- change coordinates;
- contain details that affect no contractual future;
- contain several distinct states representing the same behavior;
- evolve within a single behavioral fiber;
- admit several geometries compatible with the same contract.

A faithful transformation nevertheless cannot merge two distinctions that
the contract makes necessary.

The thesis can be summarized as follows:

> Internal latent details remain free within the fibers of contractual
> memory; separation between fibers remains necessary through every faithful
> transformation.

This thesis is relational. It seeks neither an absolute latent carrier nor a
universal geometry. It fixes what must be preserved when different carriers,
coordinates, or computational mechanisms realize the same contract.

## 2. Constitutive order of the theory

The dependency order is part of the theory. It is not a presentational
convention.

The behavioral foundation follows this order:

```text
Continuation.Contract
→ Continuation.Behavior
→ Continuation.FiniteBasis
→ Continuation.Signature
→ Continuation.Minimality
→ Continuation.ExactSeparation
```

The operational branch independently follows:

```text
Runtime
→ Grouping
→ Grouping.Production
```

The two branches meet only after their resources have actually been produced:

```text
Grouping.Production
+ Continuation.Execution
+ Continuation.ExactSeparation
→ Continuation.ProducedGroupingSeparation
```

The latent kernel is then constructed from the behavioral foundation:

```text
future contract
→ source coverage
→ scope of reachable latent states
→ latent refinement
→ rollout exactness
→ faithful transformations
→ dynamic morphisms
→ produced histories
→ constitutive persistence
→ optional finite closure
```

This order is partial. Two branches with no import path between them remain
independent. Their later meeting does not authorize moving downstream data
into the foundation.

At each passage, four questions must remain separate:

1. What indexes the type?
2. What data is actually constructed?
3. What proof consumes that data?
4. What information may the projection or transport forget?

A stored resource that is never consumed does not constitute an executed
dependency. An independently reconstructed output does not replace the output
produced upstream.

## 3. Future contract and complete behavior

The module
[Continuation.Behavior](../../ConstitutiveCircularity/Continuation/Behavior.lean)
defines a `FutureContract` containing:

```text
next     : Source → Input → Source
event    : Source → Input → Event
read     : Source → Observation
Allow    : Source → Input → Type
decision : witness of Allow or refutation
```

The contract is total. A rejected input still has a determined contractual
outcome; rejection is part of the observation rather than leaving the
transition undefined.

For every finite list of inputs, `Outcome` retains:

- the initial reading;
- the Boolean admission verdict;
- the produced event;
- the computed continuation;
- the terminal reading.

Two sources are `FutureEquivalent` when all their finite outcomes are equal.

This equivalence is not a heuristic resemblance. It quantifies over all
finite continuations of the contract and preserves:

- readings;
- admission verdicts;
- events;
- stability after the same input;
- a computable transport of an admission witness to the other source.

This last transport follows from equality of the verdicts and the admission
decision. It does not yet carry the two pointwise round-trip laws of an
`ExactTypeTransport`. That stronger obligation belongs to exact realizations.

The module
[Continuation.FiniteBasis](../../ConstitutiveCircularity/Continuation/FiniteBasis.lean)
also defines `FutureSeparator` as a finite experiment that produces two
different outcomes. It is positive separation data: it does not merely state
abstractly that two sources are not equivalent.

## 4. Finite presentation of futures

The module
[Continuation.FiniteBasis](../../ConstitutiveCircularity/Continuation/FiniteBasis.lean)
defines a `FiniteFutureBasis`: a finite list of tests accompanied by a proof
that agreement on these tests implies agreement on all futures.

The module
[Continuation.Signature](../../ConstitutiveCircularity/Continuation/Signature.lean)
actually evaluates these tests and constructs `producedSignature`.

When the basis is complete:

```text
producedSignature(left) = producedSignature(right)
↔ FutureEquivalent(left, right)
```

Finiteness is therefore not assumed from an empirical bound. It is provided
by a list of tests and a constructive proof of completeness.

A finite presentation may be used to construct a canonical behavioral key.
This key does not precede the tests that constitute it and cannot be injected
as hidden information into a latent input.

## 5. Exact realization and necessity of distinctions

The module
[Continuation.Minimality](../../ConstitutiveCircularity/Continuation/Minimality.lean)
defines an `ExactRealization` composed of:

- a reduced-memory type;
- a reduced contract on that memory;
- a projection from source to memory;
- transition exactness;
- event exactness;
- reading exactness;
- exact forward and backward transports of admission types, with their
  pointwise round-trip laws.

Every memory collision implies future equivalence:

```text
project(left) = project(right)
→ FutureEquivalent(left, right)
```

The module
[Continuation.ExactSeparation](../../ConstitutiveCircularity/Continuation/ExactSeparation.lean)
provides its constructive contrapositive:

```text
¬ FutureEquivalent(left, right)
→ project(left) ≠ project(right)
```

Thus a distinction produced by a finite continuation remains necessary in
every exact realization of the contract.

An exact realization may nevertheless preserve more distinctions than the
contract. Exactness is not yet minimality.

## 6. Minimal behavioral memory

A projection `q : Source → Memory` is behaviorally minimal when its fibers
coincide exactly with the future-equivalence classes:

```text
q(left) = q(right)
↔ FutureEquivalent(left, right)
```

The left-to-right direction follows from `ExactRealization`. The converse
requires an additional construction of the memory.

The modules:

- [BehavioralPresentation](../../ConstitutiveCircularity/Latent/BehavioralPresentation.lean);
- [AdmissionPresentation](../../ConstitutiveCircularity/Latent/AdmissionPresentation.lean);
- [BehavioralMinimality](../../ConstitutiveCircularity/Latent/BehavioralMinimality.lean)

separate three resources:

1. a positive presentation of future-equivalence classes;
2. a canonical and exact presentation of admission types;
3. the combination of these presentations with an exact realization whose
   fibers are exactly behavioral.

This separation is necessary because equality of outcomes compares the
Boolean admission verdict, whereas an exact realization transports the full
type of `Allow` witnesses.

Two sources may have the same Boolean verdict while carrying non-isomorphic
admission types. For example:

```text
Allow(left, input)  = Unit
Allow(right, input) = Bool
```

Both inputs are admitted, but no `ExactTypeTransport Unit Bool` can satisfy
exact round-trip laws. Behavioral minimality must therefore never erase the
structure of admissions.

## 7. The four levels of latent representation

The theory distinguishes four levels:

```text
CoveredSource ── source ──→ Source
                              ↓ modelInput
Deterministic input
    ↓ encode
Latent
    ↓ abstract
Behavioral memory
```

The contractual projection is:

```text
q : Source → Memory
```

Coverage is a positive family:

```text
Covered : Source → Type

structure CoveredSource where
  source   : Source
  evidence : Covered source
```

It must not be replaced by a propositional predicate when the downstream
construction must consume the witness.

The module [Coverage](../../ConstitutiveCircularity/Latent/Coverage.lean)
constructs the covered transition:

```text
nextCovered : CoveredSource → Input → CoveredSource

nextCovered_exact :
  (nextCovered covered input).source
  = contract.next covered.source input
```

The deterministic input depends only on the source:

```text
modelInput : Source → ModelInput
```

It does not receive the `evidence` field. A coverage witness therefore cannot
become an auxiliary channel into the encoder.

The latent functions are:

```text
encode   : ModelInput → Latent
predict  : Latent → Input → Latent
abstract : Latent → Memory
```

The required initial law is:

```text
abstract(encode(modelInput(covered.source)))
= q(covered.source)
```

The reduced contract provides:

```text
reduced.next : Memory → Input → Memory
```

The required dynamic law on the reachable scope is:

```text
abstract(predict(z, input))
= reduced.next(abstract(z), input)
```

## 8. The raw latent representation as refinement

The theory does not require:

```text
encode(modelInput(next(source, input)))
= predict(encode(modelInput(source)), input)
```

This equality of raw latent states would be too strong. Two computations may
produce distinct latent states while representing exactly the same memory.

The necessary law holds after abstraction:

```text
abstract(encode(modelInput(next(source, input))))
= abstract(predict(encode(modelInput(source)), input))
= reduced.next(q(source), input)
```

The module [Refinement](../../ConstitutiveCircularity/Latent/Refinement.lean)
formalizes this refinement. The latent representation is therefore neither
identified with minimal memory nor allowed to contradict it. It is a
computational space above it.

This structure is a semiconjugacy on the reachable scope:

```text
Latent --predict--> Latent
  |                  |
abstract          abstract
  |                  |
  v                  v
Memory --next-----> Memory
```

## 9. Positive scope of reachable latent states

The module
[Reachability](../../ConstitutiveCircularity/Latent/Reachability.lean) defines
`ReachableLatent` as an inductive family in `Type`:

```text
seed : (covered : CoveredSource)
       → ReachableLatent(encode(modelInput(covered.source)))

step : ReachableLatent(z)
       → (input : Input)
       → ReachableLatent(predict(z, input))
```

This family is the smallest closure containing the seeds actually produced by
the encoder and stable under the predictor.

It preserves the construction path of every latent state. It cannot be
replaced by:

- a membership Boolean;
- a set supplied without provenance;
- a chosen maximum depth;
- an independent reconstruction of the outputs of `encode` and `predict`.

The module
[ReachableRepresentation](../../ConstitutiveCircularity/Latent/ReachableRepresentation.lean)
associates every reachable latent state with an actually constructed terminal
source whose contractual projection is its abstraction.

## 10. Rollout exactness

The module [Rollout](../../ConstitutiveCircularity/Latent/Rollout.lean)
extends the semiconjugacy to every finite list of inputs.

For every reachable latent state `z` and every finite list `inputs`:

```text
abstract(run predict z inputs)
= run reduced.next (abstract z) inputs
```

At every step, the proof consumes:

- the current reachability witness;
- the predictor's exact law;
- the witness produced by `ReachableLatent.step`.

From a covered source:

```text
abstract(
  run predict
    (encode(modelInput(covered.source)))
    inputs)
= q(run contract.next covered.source inputs)
```

Events, readings, and admissions become exact only by passing through
`abstract` and contractual memory. The raw latent representation does not
receive authority that the proof has not constructed.

The module
[DirectHorizon](../../ConstitutiveCircularity/Latent/DirectHorizon.lean)
further requires every claimed direct multi-horizon predictor to equal the
certified iteration of the one-step predictor.

## 11. Input sufficiency

The determinism of the encoder imposes a necessary condition:

```text
modelInput(left) = modelInput(right)
→ q(left) = q(right)
```

Its contrapositive is a constructive obstruction:

```text
q(left) ≠ q(right)
→ modelInput(left) ≠ modelInput(right)
```

If two contractually separated sources produce exactly the same input, no
deterministic encoder can satisfy the initial law.

The module
[ModelInputSufficiency](../../ConstitutiveCircularity/Latent/ModelInputSufficiency.lean)
formalizes this necessity. The theory does not prescribe the concrete content
of the input; it requires the input to be sufficient for every distinction
that the projection `q` must preserve.

This condition precedes every performance measurement. No empirical rate can
repair a definitional collision in the input.

## 12. Observational factorization

For a finite basis, every `ExactRealization` makes it possible to evaluate the
tests directly in its reduced contract:

```text
signatureOfMemory(memory)
= evaluateTests(realization.reduced, basis.tests, memory)
```

The module
[ObservationalFactorization](../../ConstitutiveCircularity/Latent/ObservationalFactorization.lean)
constructs this function and proves:

```text
signatureOfMemory(realization.project(source))
= producedSignature(basis, source)
```

No representative of the fiber is chosen. The signature is computed in the
reduced contract.

Under `PositiveCoverage`, every candidate function that recovers the produced
signature on source projections agrees pointwise with this factorization on
all memories.

This observational equality is not yet a dynamic morphism. It does not
automatically provide:

- a computable transition on signatures;
- commutation with the reduced transition;
- preservation of events and readings;
- exact transports of admissions.

## 13. Dynamic factorization

A `SignatureDynamics` positively provides the missing transition on
signatures. It is not derived from an `ExactRealization` alone.

The module
[DynamicFactorization](../../ConstitutiveCircularity/Latent/DynamicFactorization.lean)
then constructs two scopes:

- `CoveredDynamicFactorization`, global when every memory has a positive
  representative;
- `ImageDynamicFactorization`, restricted to memories equipped with their
  covered-image witness.

In both cases, the morphism preserves:

- the transition;
- events;
- readings;
- exact transports of admissions;
- admission verdicts;
- all finite outcomes.

The result is conditional on a positively supplied `DynamicFactorization`.
The generic kernel constructs the morphism when it receives this resource; it
does not claim to obtain signature dynamics for free from observational
equality.

The global and on-image versions remain two specialized interfaces. A future
unification under one dynamic-morphism structure would reorganize the code;
it would not constitute a new theoretical foundation.

## 14. Equivalence and projection of memories

Two covered minimal memories of the same contract must not receive an
equivalence as an opaque hypothesis.

The module
[CoveredExactMemory](../../ConstitutiveCircularity/Latent/CoveredExactMemory.lean)
positively provides a covered representative of every memory:

```text
coverMemory : (memory : Memory)
              → Σ covered : CoveredSource,
                  q(covered.source) = memory
```

The module
[CoveredContractMemory](../../ConstitutiveCircularity/Latent/CoveredContractMemory.lean)
combines this coverage with behavioral minimality.

The module
[ContractMemoryEquivalence](../../ConstitutiveCircularity/Latent/ContractMemoryEquivalence.lean)
constructs the maps:

```text
forward(memory₁)
= q₂(representative₁(memory₁).source)

backward(memory₂)
= q₁(representative₂(memory₂).source)
```

The round-trip laws, dynamic commutation, and admission transports are
derived from the two exact realizations and their positive representatives.

The maps are functionally canonical: every map commuting with source
projections agrees pointwise with the constructed map. Identity and
composition laws follow for the carrier maps.

Uniqueness does not claim to identify every proof structure or every
`ExactTypeTransport`. It fixes the memory map determined by the behavioral
fibers.

If coverage exists only on the image of sources, the module
[ContractMemoryEquivalenceOnImage](../../ConstitutiveCircularity/Latent/ContractMemoryEquivalenceOnImage.lean)
explicitly restricts the laws to that image. No global conclusion is extended
to memories without a witness.

A finer exact memory projects to minimal memory through
[ContractMemoryProjection](../../ConstitutiveCircularity/Latent/ContractMemoryProjection.lean).
The projection positively chooses a representative of the fine memory and
then applies `q`. Exactness of the fine memory and minimality of `q` ensure
behavioral independence from the representative.

The variant
[ContractMemoryProjectionOnImage](../../ConstitutiveCircularity/Latent/ContractMemoryProjectionOnImage.lean)
carries the same construction only on values actually equipped with an image
witness.

## 15. Common contractual abstraction

Two latent refinements may legitimately be compared in two ways:

1. their covered minimal memories are exactly equivalent;
2. their finer exact memories project to the same minimal behavioral memory.

The modules:

- [EquivalentContractAbstraction](../../ConstitutiveCircularity/Latent/EquivalentContractAbstraction.lean);
- [ProjectedContractAbstraction](../../ConstitutiveCircularity/Latent/ProjectedContractAbstraction.lean);
- [ContractAbstraction](../../ConstitutiveCircularity/Latent/ContractAbstraction.lean)

construct these two paths and then preserve their provenance in a tagged sum:

```text
inductive ContractAbstraction
| equivalent : EquivalentContractAbstraction → ContractAbstraction
| projected  : ProjectedContractAbstraction  → ContractAbstraction
```

No transformation should receive both paths simultaneously as hypotheses. No
third opaque abstraction is admitted.

Elimination provides a common minimal memory `CommonMemory` and two maps:

```text
toContract₁ : Memory₁ → CommonMemory
toContract₂ : Memory₂ → CommonMemory
```

The comparison then concerns:

```text
toContract₁(abstract₁(z₁))
toContract₂(abstract₂(z₂))
```

not an arbitrary equality between latent carriers.

## 16. Faithful transformations

The module
[Transformation](../../ConstitutiveCircularity/Latent/Transformation.lean)
defines a transformation `f : Latent₁ → Latent₂` that is faithful relative to
a common contractual abstraction.

It must preserve:

```text
Reachable₁(z) → Reachable₂(f(z))
```

and:

```text
contractAbstract₂(f(z))
= contractAbstract₁(z)
```

for every reachable latent state.

It follows that:

```text
contractAbstract₁(left) ≠ contractAbstract₁(right)
→ f(left) ≠ f(right)
```

A faithful transformation may merge distinct latent states within one
contractual fiber. It cannot merge two distinct contractual fibers.

The module
[TransformationNecessity](../../ConstitutiveCircularity/Latent/TransformationNecessity.lean)
connects this necessity to separations produced by sources and to actually
constructed rollouts.

The module
[TransformationAlgebra](../../ConstitutiveCircularity/Latent/TransformationAlgebra.lean)
constructs identity and composition on certified reachable views. For every
reachable latent state, these views preserve a positive witness of its image
in behavioral memory.

## 17. Strict dynamic morphisms

Contractual faithfulness does not require equality of raw computations. When
a map must also transport inputs and commute with latent dynamics, a stronger
structure is required.

The module
[DynamicTransformation](../../ConstitutiveCircularity/Latent/DynamicTransformation.lean)
adds:

- a computable `inputMap` between input types;
- its commutation with `modelInput`;
- equality of encoded seeds after transport;
- predictor commutation on every reachable latent state.

The laws are:

```text
inputMap(modelInput₁(source))
= modelInput₂(source)

f(encode₁(modelInput₁(covered.source)))
= encode₂(inputMap(modelInput₁(covered.source)))

f(predict₁(z, input))
= predict₂(f(z), input)
```

Induction gives commutation of every finite rollout.

Identity, composition, units, and associativity are constructed pointwise for:

- latent transformations;
- input maps;
- terminal states of transported finite rollouts.

The theory therefore distinguishes:

- a behavioral transformation preserving abstraction;
- a strict dynamic morphism also preserving the produced computations.

The latter is stronger and must not be required when only contractual
faithfulness is needed.

### 17.1 Constitutive persistence of contractual determination

Dynamic transformations now have an explicit action in the foundation of
directed identity. The module
[ConstitutivePersistence](../../ConstitutiveCircularity/Latent/ConstitutivePersistence.lean)
takes heterogeneous latent nodes as states, `DynamicTransformation` values as
generators, and their ordered finite histories as passages.

A realization is indexed by the behavioral memory it realizes and preserves
three data in their constitutive order: the latent state, its
`ReachableLatent` witness in `Type`, and then the exactness of its abstraction.
The action of one step calculates the target through the supplied
transformation, transports reachability through `faithful.reachable`, and
preserves memory by consuming `faithful.contract_exact`. The action of a
history repeats this production; it chooses no independent target
representative.

Persistence is the following positive datum:

```text
source realization of one memory
+ produced history of dynamic transformations
+ target calculated by the action of that history
+ exact equality between this action and the target
```

Seeds and rollouts calculated by the target dynamics are then connected to
this target by `seed_target_exact` and `run_from_source_exact`. Generic
composition consumes the intermediate realization produced by the first
passage. `composedConstitutiveLatentPersistence_passage_exact` and
`composedConstitutiveLatentPersistence_carry_append` establish canonical
agreement with `History.append`. The stronger theorem
`composedConstitutiveLatentPersistence_target_exact` receives explicit
intermediate and terminal realizations together with the two persistences; it
consumes both `targetExact` fields and both passage equations to reach the
supplied target. No step is erased and no target is recalculated in place of
the one received.

A `PersistentLatentRunTarget` receives a target realization, the persistence
claimed to produce it, and the equality between its passage and the expected
dynamic step. Its theorem `target_run_exact` first consumes
`persistence.targetExact`, then `passageExact`, before using
`run_from_source_exact`. An arbitrary target in the correct fiber therefore
cannot replace the rollout that was actually produced.

The terminal module
[ConstitutivePersistenceAlignment](../../ConstitutiveCircularity/Latent/ConstitutivePersistenceAlignment.lean)
connects this production to future and admission separators. It receives two
`PersistentLatentRunTarget` values, obtains their target rollouts by consuming
their persistences and exact passages, and only then applies the existing
separation theorems. Two separated contractual memories therefore cannot
share the certified targets of those produced passages.

This boundary remains exactly relative to memory. The finite instance keeps
as a positive result the possible collapse of hidden phases inside one fiber,
while separating distinct fibers. It also rejects the aligned reverse dynamic
passage. More generally, a history containing a generating step cannot be
contracted into the empty history by concatenation: persistence is directed,
with no added symmetry.

The levels are now formally distinguished:

| Level | Preserved resource |
| --- | --- |
| coexistence | two realizations only |
| faithfulness | common contractual memory |
| strict dynamics | seed, prediction, and rollout computations |
| history | order and provenance of produced steps |
| persistence | target actually calculated for the same determination |
| boundary | impossibility of identifying separated determinations |

This connection instantiates no learned model. It supplies the autonomous
interface that such an instance must realize positively.

## 18. Constructive finite closure

The general theory does not require the latent carrier to be finite. When a
finite presentation is provided, the reachable closure can be computed and
certified.

The required resources are:

- decidable equality on latent states;
- an injective encoding into `Fin capacity`;
- a complete duplicate-free list of transition inputs;
- a complete duplicate-free list of covered inputs;
- positive provenance for every enumerated input;
- deterministic `encode` and `predict` functions.

The module
[FiniteModelInputs](../../ConstitutiveCircularity/Latent/FiniteModelInputs.lean)
provides completeness, duplicate freedom, and provenance of inputs.

The module
[FiniteCarrier](../../ConstitutiveCircularity/Latent/FiniteCarrier.lean)
provides finite capacity without requiring an enumeration of the ambient
latent carrier.

The module
[FiniteClosure](../../ConstitutiveCircularity/Latent/FiniteClosure.lean)
runs a worklist composed of:

```text
processed : latent states already expanded
pending   : reachable latent states still to expand
```

Every entry retains its `ReachableLatent` witness. The state maintains:

- duplicate freedom;
- disjointness of `processed` and `pending`;
- equality of `seen` with their concatenation;
- closure of every processed latent state under all transition inputs.

One step removes the head of `pending`, computes all of its predictions,
eliminates values already seen, adds the new outputs with their reachability
witnesses, and then moves the head into `processed`.

Termination is constructive. Every nonterminal step increases the length of
`processed`, whose distinct values inject into `Fin capacity`. The fuel
`capacity + 1` therefore cannot be exhausted while the queue remains
nonempty.

The final list `allReachableLatents` is:

- sound: every enumerated element is reachable;
- complete: every reachable latent state is present;
- stable: all of its predictions are present;
- duplicate-free;
- obtained from a terminated execution of the worklist.

The module
[FiniteCertificate](../../ConstitutiveCircularity/Latent/FiniteCertificate.lean)
then enumerates without duplicates:

```text
transitionPairs(
  closure.allReachableLatents,
  closure.actions.values)
```

If `Z` is the number of reachable latent states and `I` is the number of
transition inputs, the certificate establishes exactly:

```text
P = Z × I
```

The Lean field `closure.actions` retains its historical name, but its type is
the finite presentation of the generic parameter `Input`. The standalone
theory therefore does not require every contractual input to be interpreted
as an action in the sense of a particular instance.

Every pair has an abstract receipt indexed by its reachability witness, the
positive membership of the input, and equality of its output with `predict`.

This certificate concerns the supplied mathematical dynamics. By itself, it
does not certify the identity of an external executable.

## 19. Generic connection to productions and grouping

Grouping founds neither the future contract nor behavioral memory. It comes
downstream of executions and productions that have actually taken place.

The connection follows this order:

```text
certified execution
→ production with a receipt dependent on its source
→ preserved occurrences
→ executed grouping
→ disagreement constructed from the preserved productions
→ different finite experiment
→ FutureSeparator
→ distinction in every ExactRealization
```

The module
[Grouping.Production](../../ConstitutiveCircularity/Grouping/Production.lean)
preserves the origin of every target in the type of its receipt.

The module
[Continuation.ProducedGroupingSeparation](../../ConstitutiveCircularity/Continuation/ProducedGroupingSeparation.lean)
eliminates an already constructed disagreement into:

- the corresponding contractual executions;
- a finite experiment carrying their difference;
- a `FutureSeparator`;
- a necessary distinction in every exact realization.

The generic module does not manufacture disagreement from opaque receipts. A
concrete application must consume the productions actually retained by its
grouping in order to construct that disagreement.

The module
[Continuation.CommonMemoryGrouping](../../ConstitutiveCircularity/Continuation/CommonMemoryGrouping.lean)
separately handles the case in which the executions reach the same terminal
memory and derives future equivalence of their terminal states.

A production preserved in a structure but ignored by the proof is not
sufficient. The constitutive dependency lies in the effective consumption of
the produced receipt.

## 20. Consequence for latent geometry

Behavioral memory is constituted before any latent geometry.

The order is:

```text
contract
→ continuations and outcomes
→ finite separators
→ behavioral memory
→ computational latent representation
→ optional latent geometry
```

A geometry may organize latent states through distances, neighborhoods,
paths, or coordinates. It remains free within a contractual fiber and may
preserve additional information.

It cannot, however, become the authority that retroactively decides which
distinctions were constitutive. That authority belongs to the contract and to
the separators produced upstream.

The Lean result is precisely necessity under faithful transformation: if two
reachable latent states belong to distinct contractual fibers, a faithful
transformation cannot identify them. Reading this result as a constraint on
latent geometry is an interpretive consequence: it assumes that geometric
operations claimed to be faithful are represented by such transformations.

The theory therefore chooses no canonical metric. It supplies a criterion for
every candidate geometry: operations presented as faithful must respect the
contractual abstraction and preserve separations between fibers.

This position distinguishes:

- geometric compatibility;
- completeness of a global representation;
- identification of two distinctions;
- faithfulness to the contract that produced them.

Descriptive completeness of a geometry alone therefore does not prove its
exactness relative to the contract. Such exactness separately requires
preservation of the fibers distinguished by the contract.

## 21. Localization criterion

Categorical localization is not yet a formalized object in the `Latent`
modules. The following reading is therefore a research criterion derived from
the theory, not an already declared Lean theorem.

Let `C` be a category, `W` a class of morphisms of `C`, and `F` a comparison
from contractual sources or memories to objects of `C`. Localization at `W`
means formally making the morphisms of `W` invertible. The localized theory
then retains only observations invariant under `W`.

For a fixed future contract, the constitutive question is:

```text
Outcome(left, experiment) ≠ Outcome(right, experiment)
→ do F(left) and F(right) remain non-isomorphic in C[W⁻¹]?
```

The contract and the class `W` are defined independently. The condition is
therefore not a tautology:

- the contract determines the produced separators;
- `F` determines the comparison with geometric objects;
- `W` determines the morphisms made reversible;
- their comparison determines whether localization remains faithful to the
  observations that the representation claims to realize.

The forgetting produced by localization is not an absolute defect. It becomes
relevant when an interpretation claims to realize exactly a contract whose
separators are made invisible by that localization.

Turning this criterion into a theorem of the kernel would still require:

- a category of realizations and transformations;
- a precise class `W`;
- the functor connecting sources or memories to that category;
- the notion of isomorphic images in the localization;
- the connection between this isomorphism and finite separators.

The current kernel provides the upstream part: contract, separators, exact
realizations, and faithful transformations.

## 22. Relation to existing theories

### 22.1 Myhill-Nerode

Equivalence under all continuations and minimal memory are reminiscent of
Myhill-Nerode. The present contract, however, observes readings, events,
transitions, and typed admissions rather than only acceptance of a word.

### 22.2 Predictive state representations

A behavioral signature describes a state through the results of future
experiments. The constructive specificity is that a finite basis must carry
its proof of completeness and that its signature is actually produced.

### 22.3 Bisimulation and homomorphisms

Commutation of transitions, events, and readings is close to homomorphisms and
bisimulations of systems. The theory adds exact transports of admissions,
positive provenance, and the distinction between contractual faithfulness and
equality of raw latent computation.

### 22.4 Coalgebraic reading

A deterministic contract can be read as an output machine whose states are
compared by their complete behavior. Final semantics illuminates
`FutureEquivalent`, while the local theory insists on the positive
construction of presentations, representatives, and transports.

### 22.5 Specific scope of the articulation

Neither the behavioral quotient, predictive representation, nor bisimulation
is new in isolation.

The specific contribution sought lies in their constructive articulation:

- independent contract;
- produced finite outcomes;
- positive separators;
- exact and minimal memory;
- exactly transported admissions in `Type`;
- the latent representation as reachable refinement;
- observational and then dynamic factorization;
- equivalences and projections constructed from positive representatives;
- faithful transformations and dynamic morphisms;
- dynamic histories, persistence of determination, and boundaries on produced
  targets;
- executed finite closure;
- operational provenance consumed through to separation;
- necessity of distinctions through every faithful transformation.

The scientific object is this entire chain, not the mere resemblance of its
conclusion to a classical result.

## 23. Implemented formal architecture

The common kernel now contains forty-three `Latent` modules, to which the
connection adds two generic upstream `Continuation` modules. Their principal
order is:

```text
BehavioralPresentation
Coverage
AdmissionPresentation
CoveredExactMemory
EffectiveRealizationQuotient
Reachability
BehavioralMinimality
FoundationAdapter
MemoryImage
Refinement
ReachableRepresentation
ModelInputSufficiency
CoveredContractMemory
EffectiveBehavioralQuotient
Rollout
DirectHorizon
ContractMemoryEquivalenceOnImage
ContractMemoryProjectionOnImage
ContractMemoryEquivalence
ContractMemoryProjection
FoundationCompatibility
EquivalentContractAbstraction
ProjectedContractAbstraction
CoveredContractMemoryProjectionAdapter
ContractAbstraction
Transformation
TransformationAlgebra
DynamicTransformation
TransformationNecessity
AlignmentTransformation
ConstitutivePersistence
ConstitutivePersistenceAlignment
ContractAlignment
ObservationalFactorization
DynamicFactorization
FoundationCompatibilityOnImage
FiniteBehaviorKey
FiniteCarrier
FiniteCarrierAdapter
FiniteModelInputs
FiniteClosure
FiniteCertificate
FiniteAlignmentCertificate
```

This list is a linearization of the partial graph, not a claim that every
module depends on its predecessor.

The principal owners are:

| Resource | Owning module |
| --- | --- |
| positive coverage | `Latent.Coverage` |
| reachable scope | `Latent.Reachability` |
| minimal realization | `Latent.BehavioralMinimality` |
| generic fiber relation | `Continuation.EffectiveProjectionQuotient` |
| exact historical adapter | `Continuation.Reconstruction.HistoricalExactnessAdapter` |
| effective presentation of a covered memory | `Latent.EffectiveRealizationQuotient` |
| effective behavioral presentation | `Latent.EffectiveBehavioralQuotient` |
| reconstructive sufficiency | `Latent.FoundationAdapter` |
| global agreement with factorizations | `Latent.FoundationCompatibility` |
| agreement strictly on the image | `Latent.FoundationCompatibilityOnImage` |
| covered image of a memory | `Latent.MemoryImage` |
| semiconjugacy | `Latent.Refinement` |
| rollout exactness | `Latent.Rollout` |
| input sufficiency | `Latent.ModelInputSufficiency` |
| memory equivalence | `Latent.ContractMemoryEquivalence` |
| projection to minimal memory | `Latent.ContractMemoryProjection` |
| common abstraction | `Latent.ContractAbstraction` |
| faithful transformation | `Latent.Transformation` |
| transformation algebra | `Latent.TransformationAlgebra` |
| strict dynamic morphism | `Latent.DynamicTransformation` |
| necessity of distinctions | `Latent.TransformationNecessity` |
| persistence along produced histories | `Latent.ConstitutivePersistence` |
| connection from persistences to separators | `Latent.ConstitutivePersistenceAlignment` |
| observational factorization | `Latent.ObservationalFactorization` |
| dynamic factorization | `Latent.DynamicFactorization` |
| finite closure | `Latent.FiniteClosure` |
| exact product `Z × I` | `Latent.FiniteCertificate` |

The modules are integrated into the repository's stratification, import
boundaries, and public aggregator. Their direct import order follows the
constitutive graph.

## 24. What the theory asserts

Results that use exact and behaviorally minimal memory are conditional on the
compatible construction of a `BehavioralPresentation` and an
`AdmissionPresentation`.

The formalized kernel establishes in particular:

1. the necessity of every future distinction in every exact realization;
2. the distinction between exactness and minimality;
3. the necessity of an exact presentation of admissions;
4. the semiconjugacy from reachable latent states to memory;
5. exactness of every finite rollout;
6. the obstruction created by a deterministic input that merges two classes;
7. observational factorization through every exact realization;
8. dynamic factorization when signature dynamics is supplied;
9. the constructed equivalence of two covered minimal memories;
10. the constructed projection of every covered finer exact memory;
11. functional canonicity of these maps;
12. preservation of fibers by every faithful transformation;
13. identity and composition of faithful transformations;
14. strict transport of inputs, seeds, predictions, and rollouts by dynamic
    morphisms;
15. persistence of contractual memory along every finite history of produced
    dynamic morphisms;
16. exactness of the persisted target and its separation by future or
    admission boundaries;
17. constructive computation of the finite reachable closure;
18. exact duplicate-free enumeration of the `Z × I` transitions;
19. effective presentation of the fibers of every globally covered
    realization from one positively constructed section;
20. bidirectional agreement between positive behavioral fiber and equivalence
    of all futures;
21. canonical descent and pointwise uniqueness of invariant maps;
22. agreement of that descent with the existing latent equivalences and
    projections, globally or on their exact image.

## 25. What the theory does not assert

The standalone theory does not claim:

- that every system has a finite future basis;
- that every latent carrier is finite;
- that an exact realization is automatically minimal;
- that future equivalence suffices to transport `Allow` types;
- that observational equality automatically supplies signature dynamics;
- that every memory is globally covered by a source;
- that two latent carriers must be isomorphic;
- that a canonical geometry or metric is imposed;
- that a particular localization actually erases a separator;
- that an external executable realizes mathematical dynamics without an
  additional certificate;
- that a concrete application inherits the theorems without constructing all
  required resources.

These limits are not hidden gaps. They fix the exact interfaces between the
common theory and its possible realizations.

## 26. Criterion for theoretical closure

A realization of the theory satisfies the common kernel when:

- a presentation of future classes is positively supplied;
- a compatible exact presentation of admission types is positively supplied;
- `q` is an `ExactRealization`;
- the fibers of `q` are exactly the future-equivalence classes;
- admissions are transported by `ExactTypeTransport`;
- covered sources are closed under every contract transition;
- deterministic input does not depend on the coverage witness and remains
  sufficient;
- abstraction of every seed equals the contractual projection;
- prediction commutes with the reduced transition throughout the reachable
  scope;
- every finite rollout is exact;
- memory equivalences or projections are constructed from positive
  representatives;
- every global effective presentation consumes a positively constructed
  section, while an on-image result preserves its witness;
- every admissible identification consumes a `RepresentationSufficient` and
  preserves exact transports of the `Allow` types;
- every factorization of an invariant map consumes the common presentation
  and its pointwise uniqueness without reconstructing representatives;
- every faithful transformation preserves the common contractual abstraction;
- every claimed dynamic morphism transports inputs and commutes with the
  produced computations;
- every claimed persistence preserves the produced history, transports the
  reachability witness, and calculates its target realization exactly;
- every boundary on two persisted targets receives two
  `PersistentLatentRunTarget` values and consumes both their `targetExact` and
  `passageExact` fields before applying the corresponding separator;
- every dynamic factorization has its `SignatureDynamics`;
- every claimed finite closure is sound, complete, stable, duplicate-free,
  and constructively terminated;
- no hidden selection, opaque quotient, or forbidden axiom intervenes.

The generic kernel supplies the types, constructors, and theorems expressing
these obligations. An application becomes a realization only by positively
providing their data.

## 27. Conclusion

The constitutive theory of latent representation is autonomous with respect
to any particular family of models.

It starts from a contract that produces continuations, outcomes, and
separators. When a presentation of future classes and a compatible exact
presentation of admissions are positively supplied, they constitute a
behavioral memory whose fibers are exactly the future-equivalence classes.
The latent representation comes as a computational refinement above that
memory; its dynamics is exact after abstraction throughout its reachable
scope.

Coordinate changes, internal details, and latent geometries remain free
within fibers. Separation between fibers is necessary. Faithful
transformations may forget the surplus; they cannot erase what the contract
has distinguished.

The final constitutive order is:

```text
contract
→ observable finite behavior
→ separators
→ behavioral presentation
→ compatible exact presentation of admissions
→ exact and minimal memory
→ effective presentation and reconstructive authority
→ reachable latent representation
→ abstraction and rollout
→ faithful transformations
→ dynamic morphisms and produced histories
→ constitutive persistence of determination
→ optional geometry or localization
```

A computed, learned, or deployed application may subsequently realize this
structure. It remains its instance, never its foundation.
