# Criteria for a Constitutive Foundation

## Purpose

This document establishes the criteria for evaluating whether the common core
of `constitutive-circularity` constitutes:

1. a coherent architecture for organizing mathematical developments;
2. a foundation relative to Lean's type theory;
3. an internal language whose degree of autonomy is explicitly established;
4. a general foundation for an explicitly defined class of mathematical
   theories;
5. foundational coverage containing all mathematics claimed to be covered.

The evaluation concerns the common framework exclusively. It takes the generic
modules, their complete signatures, their proof bodies, and their dependency
graph as its authority.

### Status of the November 30, 2026 Revision

This revision integrates the P0–P17 reconstructive work and the constructive
closure of U07 and U24 into `main`, through the signed commits of the
`codex/reconstruction-main-integration` integration branch. It distinguishes
three statuses:

- the Lean theorems actually elaborated in this revision;
- their foundational scope relative to the Lean host kernel;
- their scientific registration, fixed against the signed technical commit
  `8630159aa75023c9245f0461ac7545ce8ecba22c`, with review statuses explicitly
  preserved in the repository registry.

`K₀` retains its historical status. The class evaluated for verdict `C` is now
`K₁ᵖ`, precisely defined in §4.1. The `K₁ᑫ`, `K₁ᵁ`, and `K₁∞` extensions are
registered separately and do not receive that verdict by documentary
transport.

## 1. Guiding Principle

A constitutive foundation organizes mathematics according to the order in
which it is formed:

```text
relational primitives and positive witnesses
→ constructed resources and supports
→ constituted histories and occurrences
→ passages actually produced
→ realized relational globalities
→ strictly positive grammars
→ formations and formation histories
→ constituted objects, judgments, and derivations
→ checkers, models, and interpretations
→ contracts, exact realizations, and boundaries
→ classical projections and representational authority
→ downstream measures and readouts
```

Each layer consumes objects that have already been produced. Dependent types
preserve provenance, projections expose determined readings, and measures
intervene after the constitution of the objects they measure.

## 2. A Common Basis and Two Axes to Distinguish

### 2.1 Organizational Foundation

The framework has this status when its constitutive order provides a precise
place for the relations, proofs, executions, representations, equalities,
boundaries, and measures of a formal development.

### 2.2 Relative Foundation

The framework has this status when its constructions and theorems are
formalized in a fixed host logic, here Lean's type theory, and within that logic
they provide a common metatheory of constitution and representation.

### 2.3 Autonomy Axis

Autonomy measures how the language and its proofs are represented and
verified. A reified syntax, an internal verifier for its judgments, and an
explicit metatheory constitute a controlled internal language. A formalization
whose verification kernel depends on Lean retains a status relative to Lean.
An additional autonomous status requires a verifier whose authority of
execution and validation is defined independently of that host kernel,
together with a certified comparison between the two.

### 2.4 Coverage Axis

The framework has this status for a class of theories `K` when it provides its
own generic language of theories and a certified translation of every theory
in `K`, with preservation and reflection of the relevant judgments.

Coverage measures the extent of the class `K`. It remains distinct from
autonomy: a relative foundation may cover a broad class, while an autonomous
foundation may target a narrow class. Every final result therefore states its
autonomy status and its coverage status separately.

The claim “foundation for all mathematics” consequently requires an explicit
definition of `K` and a universal representation theorem.

## 3. Criteria for the Common Constitutive Core

### C01 — Relational Primitives

The framework receives or constructs proof-relevant relations whose positive
witnesses belong to `Type`. Relations carry the authority of the passage and
remain distinct from their propositional or numerical readings.

### C02 — Typed Dependencies

The outputs of one step index the types consumed by the next step. The order
of formation appears both in signatures and in the bodies of constructions.

### C03 — Positive Production

A productive operation jointly returns:

```text
produced target
+ witness of the exact passage
+ dependent data formed during that passage
```

The result preserves the authority of its execution.

### C04 — Histories and Occurrences

A history is formed by oriented passages. An occurrence belongs to a precise
history and preserves the step that constituted it. Structural chronology
precedes its natural-number measure.

### C05 — Resources and Supports

References, values, ports, and formations preserve their indices. A support
extension transports old references and produces new ones together with their
reading laws.

### C06 — Exact Transport

An exact transport provides two functions and their two pointwise round-trip
laws. It expresses a constructive correspondence between data while
preserving the distinction between their types and statuses.

### C07 — Constitutive Runtime

The runtime receives a reached history and an advance actually produced. It
provides:

- the next history;
- the next reached state;
- the exact transport of prior occurrences;
- the fresh occurrence;
- an exhaustive classification of the next occurrences;
- preservation of the locations of old occurrences.

The current signature expresses a sequential step that adds exactly one fresh
occurrence.

### C08 — Executed Search

`SearchSystem` separates state, continuations, and their acceptance without
assuming decidability or viability. The executable sublayers add finite lists
of candidates, decisions, boundaries, codes, and transports. In these
sublayers, success preserves its positive witness. A computed failure
preserves its execution equality and feeds only constructions for which it
actually constitutes a premise.

### C09 — Operational Grouping

For every source, an operational image produces a target and a dependent
production. `ProducedTargetOccurrence` preserves a source, a target, and a
production receipt indexed by that source and target. The canonical
construction `image.produce source` actually uses `image.execute source`. An
occurrence of the same type may also be supplied with its own receipt; its
equality to the canonical output then constitutes an additional law.

A grouping preserves two such typed occurrences and attests to their
convergence through:

```text
left target = right target
```

This equality constitutes a globality at the target level. The sources and
their productions remain present in the complete grouping. Provenance typed
by the receipt and provenance executed by `image.produce` thus remain
explicitly distinguished.

### C10 — Action and Coherence

A relational action transports dependent payloads and proves their
preservation. The coherence of multiple paths constitutes data or a theorem
distinct from the mere convergence of their endpoints.

### C11 — Continuation Contract

A contract fixes:

- the next transition;
- events;
- observations;
- the dependent types of authorization witnesses;
- the constructive decision procedure for those authorizations.

It determines the relevant finite future experiments and their outcomes.

### C12 — Exact Realization

An exact realization provides:

- a memory and its reduced contract;
- a projection from sources to memory;
- an exact transport of authorization witnesses;
- exactness of transitions;
- exactness of events;
- exactness of observations.

Equality of two projected memories entails equality of their futures and
exact transport of their authorization witnesses.

### C13 — Representational Necessity

A positively certified distinction produces a universal obligation:

```text
separation certificate relative to contract C
→ distinction in every exact realization of C
```

Two generic routes already participate in this necessity: separation of
observable futures and exact incompatibility of authorization-witness types.

### C14 — Factorization Obstruction

On the same occurrences, the framework connects:

```text
equality of operational targets
+ produced contractual separation
→ distinct exact memories
→ obstruction to factorization through the target alone
```

An inhabitant of the grouping attests to and preserves the operational
equality. The generic contractual semantics is indexed by the dependent
productions carried by those same occurrences. This indexing guarantees that
the types connect; it does not require every generic component to inspect the
internal content of the receipt. The contract and exactness then fix the
representational scope of their separation.

A concrete realization claiming constitutive consumption separately proves
that its readouts and comparisons actually use the stored receipts. A claim of
provenance from canonical execution additionally supplies the equalities
connecting the retained occurrences to `image.produce` on their sources.

### C15 — Families and Representational Infinity

A pairwise-separated family constructively establishes:

```text
i ≠ j → memory(i) ≠ memory(j)
```

A positive decidable equality on the index type converts this law into
`Function.Injective`. A countable family indexed by `Nat` has this
decidability and produces an injection from `Nat` into every exact memory. It
therefore rules out every positively finite presentation of that memory.

### C16 — Segmentation and Residual Role

The framework distinguishes:

- already realized internal roles;
- old occurrences;
- new occurrences;
- the residual role;
- the canonical boundary;
- maintenance of the same regime.

The rich route receives:

- an exact realization of the internal roles;
- embeddings of old and new occurrences;
- their disjointness;
- injectivity of the new embedding;
- a labeling of the combined occurrences;
- preservation of internal labels;
- injectivity of this labeling;
- a contractible residual role;
- a positive new occurrence.

From these it derives a `ResidualDeterminationCore` whose fields are the
injectivity of the new label and the impossibility of reusing an internal
role. This core, the contractible residual role, and the positive new
occurrence direct every additional occurrence toward the center of the
residual role and establish uniqueness of the new occurrence in the core
under consideration.

### C17 — Obstructed Regime

A canonical boundary, a distinguished continuation, a positive extension
witness, irreflexivity of that extension, a canonical inhabitant of the
regime, an analysis of every admitted candidate, and rejection of residual
attempts produce an exact classification. This classification excludes the
distinguished continuation and every extension of the boundary carrying the
same regime.

### C18 — Constitutive Circularity

A `CircularPresentation` constitutes:

- a relational spine;
- the positions from which internal roles are derived;
- two separated endpoints;
- an initial difference and its provenance;
- a type of total loop;
- the construction of a loop from an identification of the endpoints;
- the contraction of the poles produced by every total loop;
- rejection of the contraction of the poles.

These data separate three interfaces: the relational spine, the compatible
terminal junction, and endpoint closure. The canonical witness
`junctionWithSeparatedEndpoints` retains the terminal junction together with
the separation of the endpoints. Their non-substitution is explicit:

```text
rejectFinalJunctionAsIdentification P :
  (FinalJunctionCompatibility P →
    P.leftEndpoint = P.rightEndpoint) → Empty
```

Thus terminal compatibility cannot uniformly be consumed as endpoint
identification inside the same presentation. This does not redefine equality.
It exposes the exact point at which a closing identification would create a
total loop, contract the initial difference, and be rejected.

The exact realization then structurally quantifies the roles and occurrences.
For a positive continuation carrying a `CircularRefinement`, the
`realizesFinal` field provides a `BilateralClosureAttemptAt`. This attempt
contains the explicit and implicit totalizations. Each produces a contraction
of the initial difference. The direct rejections consume the obstruction
carried by the attachment. The interpretive layer additionally constructs the
certificate connecting this obstruction to the transported initial
obstruction, then provides the two rejection readouts that consume this
connection.

The presentation, exact realization, refinement, and bilateral attempt thus
form four distinct stages of the circular chain.

The resulting exact classification is internalized as a based identity
system. For every generated history `H`, the kernel constructs:

```text
ExactSortTransport
  (perimeterDeployment P = H)
  (ConstitutedCircularRefinement P H)
```

with explicit maps in both directions and both round-trip laws. The
constituted circular-admission receipt is therefore exactly the identity
fiber at the canonical perimeter deployment; the raw `CircularRefinement`
continues to retain its richer proof data.

### C19 — Persistence of a Determination

A produced passage transports the same indexing determination into a new
layer. The determination persists while the witnesses specific to each layer
are renewed. The common core provides the generic
`ConstitutiveDeterminationTransport` interface. Its currently established
realization transports the closure obstruction and historical origin along
produced perimeter steps.

The canonical definition is therefore: **constitutive identity is the
persistence of the same determination despite a change of layer, under the
composed action of the passages actually produced.** The source and target
layers remain distinct; the determination, not the layers, is what remains
identical.

These passages also form a directed `ConstitutiveIdentitySystem`: they have an
identity, a composition, both unit laws, and associativity. Histories are the
free system generated by the produced steps. Every interpretation of the
steps extends canonically to histories, and this extension is pointwise
unique. The action on a determination satisfies its identity and composition
laws and is likewise the unique pointwise extension of the elementary action.

The public relation
`ConstitutivePersistence action sourceRealization targetRealization` reifies
this result. It retains the produced passage and the equation establishing
that its action on the source realization yields exactly the target
realization. The same determination index occurs in both realizations while
the layers remain distinct.

The `realizations` projection forgets that passage and exactness and retains
only the pair of realizations. This projection is not invertible in general: a
constructive two-layer countermodel realizes the same determination in both
layers but contains no passage from source to target. Coexistence therefore
contains strictly less data than realized constitutive persistence.

For a circular presentation, the terminal certificate retains together the
actions on obstruction and provenance, finite occurrence alignment, the
positive terminal junction, and endpoint separation. The same boundary
rejects every function that would uniformly turn this junction into endpoint
equality.

The `closurePersistence` and `provenancePersistence` projections directly
consume the actions already stored in that certificate. They retain the
produced history as the passage and independently reconstruct neither the
obstruction nor provenance.

The persistence of the obstruction is now connected all the way to both
bilateral closure boundaries. `rootedClosurePersistence` constructs it along
the exact rooted history. `RootedClosurePersistenceTarget` receives an
explicit terminal realization; `target_exact` consumes
`persistence.targetExact` and `passageExact` to prove that it proceeds from
that history. `FinalBoundaryClosurePersistence` retains this production, the
realization reindexed to the target of the final interpretation, and its
exactness. `transported_is_produced` consumes both the production equality and
the reindexing equality. `TerminalPersistenceIndex` retains the historical
passage, the terminal realization, and its boundary transport. The passage in
`Type` is the discriminating component; the two obstruction realizations
remain connected by the exactness equations. `storedIndex` projects them from the certificate, whereas `producedIndex`
computes them from the actual history. The theorem `index_is_produced`
identifies all three fields by consuming `passageExact`, `targetIsProduced`,
and `transported_is_produced`.
`PersistenceIndexedBilateralClosureAttemptAt` indexes the attempt by this
complete triple, and `producedAttempt` transports its dependent type from the
stored index to the produced index. Since the passage is a history in `Type`,
this transport cannot disappear by proof irrelevance. Both rejections consume
only `producedIndex`; `storedIndex` cannot reach them directly. They consume
the boundary realization carried by that produced index before reaching the
contradiction.
The theorems
`rejectExplicitAttemptThroughClosurePersistence` and
`rejectImplicitAttemptThroughClosurePersistence` construct this terminal
certificate and invoke those certified rejections. Constitutive provenance
therefore remains in the same terminal
object; it is not reconstructed from the verdict.

The result is parameterized by every circular presentation. It therefore
applies to the perimetral presentation of the Gödel instance, which already
constructs the required history, final interpretation, and bilateral attempt.
The public Gödel modules do not yet expose the two specialized corollaries;
that instance bridge remains distinct from the generic circular theorem now
established.

This constitutive identity remains distinct from internal equality, the based
identity of `BasedIdentitySystem`, contractual identification, and
observational equality. Extending this status to all productive layers
requires a realization specific to their passages.

### C20 — Specification and Interpretation

Specification states the conditions applicable to objects that have already
been formed. Interpretation connects constituted representations and
preserves their exact agreements. Admission, satisfaction, realization, and
adequacy remain distinct statuses.

### C21 — Downstream Measures

Length, width, cardinality, depth, and cost measure objects already
constituted. Each measure identifies the measured object, the fixed
parameters, and the reading it performs.

### C22 — Executable Architecture

The file tree, namespaces, imports, and progression of proofs express the same
order. Each declaration has a unique authority. A layer imports only its
foundations or prior layers.

### C23 — Constructive Discipline

Constitutive data is constructed positively. Recursions are compilable.
Axiomatic audits expose the actual dependencies of declarations. Logical
readouts remain consequences of richer data.

### C24 — Prescribed, Produced, and Realized Globality

The production regime, exhaustive specification of roles, canonical
generation, and exact realization are distinct authorities. Precedence,
adjacency, location, and persistence are constituted before any numerical
reading.

### C25 — Constituted Quantity and Quantitative Exactness

The constituted natural number is produced from an already realized
globality. Its origin, successor, induction, and recursion precede its
comparison with `Nat`. An exact finite presentation then connects occurrences
to their cardinality and establishes the invariance of this determination
under exact transport.

### C26 — Constructive Authority of Split Projections

For a contract, source, memory, and split projection, exact fiber laws
construct an exact realization. Conversely, an exact realization whose
projection is fixed extracts these laws. Both directions are positive
transformations in `Type`.

### C27 — Contract-Relative Representational Authority

The same globality and the same quantitative reading may provide an exact
memory for one contract and be insufficient for another. Sufficiency or
obstruction depends on the transitions, events, observations, and admissions
that the contract requires to be preserved.

### C28 — Generic Positive Formation and Premise Provenance

A strictly positive grammar produces its trees, histories, occurrences, and
premise references before their projections. A historical reference consumes
the retained child history and preserves its exact embedding into the parent
history; its authority constructors remain private.

## 4. Criteria for a General Foundation of Theories

### U01 — Theory as an Internal Object

The framework defines a generic `ConstitutiveTheory` structure or its
equivalent, explicitly containing the components on which a theory depends.
This authority includes reified codes for signatures and rules. A mere
structure parameterized by already interpreted host types describes an
interface or a model; it does not suffice to constitute the internal language.

### U02 — Contexts and Scopes

The structure represents contexts, context extensions, variables, and
well-formedness conditions. Syntax is intrinsically scoped or accompanied by
an explicit and decidable scoping judgment.

### U03 — Sorts, Terms, and Propositions

It represents sorts or types, terms, propositions, and their contextual
indices.

### U04 — Judgments and Derivations

It distinguishes judgments of formation, typing, equality, proof, and
admissibility. Derivations are positive data whose provenance is preserved and
whose validity can be checked from the reified rules. Syntax, derivation, and
model form three distinct authorities.

### U05 — Substitution and Weakening

Substitution, renaming, weakening, exchange, contraction, and composition are
defined constructively in the regimes that admit them, together with their
coherence laws.

### U06 — Internal Equality

The theory specifies definitional equality, propositional equality,
congruences, definitional extensions, and the associated transports. The
levels of equality retain their respective statuses. These judgments are
constituted in the theory layer before any realization through normalization,
convergence, or grouping.

### U07 — Mathematical Formers

The target class declares the formers it requires: dependent functions,
dependent pairs, sums, identities, inductive types, coinductive types,
admissible quotients, universes, or other relevant objects. Each former
exposes its formation, introduction, elimination, and computation rules, as
well as the claimed uniqueness laws.

### U08 — Semantics and Models

The structure defines its interpretations, models, and morphisms. The
conditions of theoretical faithfulness cover the relevant contexts,
substitutions, types, terms, and judgments. Any stated soundness and
completeness theorems specify their language, class of models, and direction.

When an interpretation supplies an exact operational package, a bridge can
derive a `FutureContract` and an `ExactRealization` from it. This package
contains:

- the operational readout;
- the reduced contract;
- forward and backward transports of authorizations;
- their two pointwise round-trip laws;
- exactness of `next`, `event`, and `read`.

The readout is therefore a component of the connection, not its complete
authority. The resulting realization remains the authority for operational,
contractual, and proof-relevant faithfulness to that contract; it does not
replace the general notion of a model or interpretation of a theory.

### U09 — Constitutive Translation

For every theory `T` in the class `K`, a translation constructs:

```text
T
→ constitutive theory C(T)
```

This translation preserves the selected contexts, terms, judgments,
derivations, equalities, and models within its scope.

### U10 — Preservation

Every judgment derivable in `T` has a constituted derivation in `C(T)`.

### U11 — Reflection

For every source judgment `j`, every constitutive derivation whose conclusion
is exactly `encodeJudgment j` produces a source derivation of `j`. Reflection
thus applies to every derivation of the encoded conclusion, not only to terms
already constructed by `encodeDerivation`.

### U12 — Conservativity

The translation preserves the stated proof-theoretic strength. Every
proposition of the source language obtained through the constitutive passage
has a proof in the source theory, according to the fixed scope of
conservativity. Conservativity at the judgment level rests on the following
two functions:

```text
encodeJudgment : JudgmentT → JudgmentC

encodeDerivation : DerivationT j → DerivationC (encodeJudgment j)
reflectDerivation : DerivationC (encodeJudgment j) → DerivationT j
```

The totality of `reflectDerivation` on the encoded conclusion prevents an
additional constitutive derivation from proving a source judgment without a
corresponding source proof.

The additional law:

```text
reflectDerivation (encodeDerivation d) = d
```

expresses a faithful retraction of source derivations. It strengthens
conservativity of judgments without being a necessary condition for it.

### U13 — Faithfulness of Equalities

The translation specifies which equalities are preserved, reflected, or read
by projection. It separately treats operational equality, representational
equality, behavioral equality, and the internal equality of the source
theory.

### U14 — Constitutive Theorems

The framework formalizes the chain:

```text
formation of the contract
→ production of objects and certificates
→ derivation of the theorem
→ scope over all transformations satisfying the explicitly fixed
  faithfulness contract
```

The theorem's content and the provenance of its proof remain distinguished
and connected.

### U15 — Generality of the Runtime

The runtime represents the modes of production required by `K`. Either a
normalization proof into the current sequential runtime or a generalization of
the authority handles the multiple, dependent, parallel, infinitary, or
coinductive productions present in the target class.

For the first finitary class, a derivation receives a positive computable
representation. Two presentations are admissible:

- a finite inductive tree traversed in postorder;
- a positively enumerated finite graph, equipped with decidable equality on
  its nodes and a computable dependency relation.

In the second case, the expected connection takes the form:

```text
positively enumerated, finite, and acyclic derivation graph
with a unique conclusion
→ topological order of its rule applications
→ sequential history
→ one fresh occurrence per derived judgment
→ exact references to the premises
```

The first implementation may retain the inductive tree and directly derive
its sequential traversal; it must then prove that every premise precedes the
conclusion that references it. In both presentations, the linearization
theorem constitutes a separate obligation. Infinitary, coinductive, parallel,
or multiple-conclusion rules remain outside this initial scope until an exact
encoding or a generalized authority is constructed.

### U16 — Generality of Grouping

The internal judgments of the theory determine the forms of identification
relevant to `K`. Grouping then realizes the selected operational convergences,
normalizations, or identifications: common targets, admissible quotients,
congruences, or diagrams. Each realization preserves the sources and
witnesses required by its exact scope.

The current grouping establishes a Lean equality between the targets of two
preserved occurrences. The current normalizer covers a finite, terminating,
and locally confluent class. General quotients, propositional equality, and
higher coherences require additional authorities; they are not obtained from
target equality alone.

### U17 — Higher Coherences

When `K` contains homotopical or higher categorical structures, the framework
represents equalities between witnesses, their compositions, and their
coherence laws.

### U18 — Finite, Infinite, and Coinductive

The scope specifies the admitted finitary, countable, infinitary, and
coinductive constructions. Every passage to infinity has an identified
construction or formal principle.

### U19 — Computation and Adequacy

The framework's executable operations compute the announced objects. An
adequacy result connects execution, semantics, and the internal judgments of
the translated theory.

### U20 — Independence of Downstream Readings

A measure, readout, or selected representation exposes a consequence of the
constituted whole. Faithfulness theorems characterize exactly what that
reading preserves.

### U21 — Relation to the Host Logic

The framework documents the primitives received from Lean and separately
classifies its verification authority: foundation relative to the host,
reified internal language verified by the host, or autonomous verification
equipped with a certified comparison. Closing this criterion requires an
explicit status; by itself it does not require the maximal autonomous level.
The generality of the covered class is evaluated on the other axis.

### U22 — Preservation of Well-Formedness and Typing

Structural operations and internal reductions preserve well-formed contexts,
term typing, and the validity of judgments. The corresponding theorems specify
the forms of reduction and substitution to which they apply.

### U23 — Reduction, Normalization, and Canonicity

For each computational subclass of `K`, the metatheory fixes the required
properties among progress, type preservation, weak or strong normalization,
confluence, canonicity, and decidability of judgment. Each property has a
separate scope and theorem.

### U24 — Relative Consistency and Non-Triviality

The foundation constructs a relative model or interpretation establishing
consistency or non-triviality of the internal theory, according to the claimed
strength. The assumptions of the host logic and the transferred principles
are enumerated in the statement.

### U25 — Universes, Sizes, and Cumulativity

The class `K` explicitly declares its universe and size regime. An initial
small finitary class may fix one universe, exclude cumulativity, and construct
the pointwise lifts required by its translation. A class carrying multiple
levels handles size constraints, cumulativity, and passages between small and
large objects; its translations preserve those levels or provide the required
certified lifts.

The foundational layer does not infer this generality from current downstream
interfaces: some of them still share a universe level among sources, inputs,
and memories, and some descriptions are small.

### U26 — Morphisms and Composition of Theories

The framework represents morphisms of signatures or theories, their
composition, theory extensions, and modular imports. Constitutive translation
respects identities and composition, with the stated coherences.

### U27 — Explicit Logical Regimes

The class `K` declares its admitted logical principles: constructive
reasoning, classical reasoning, choice, extensionality, quotients, and
additional principles. Each regime has an explicit contract and a distinct
scope.

### U28 — Comparison with a Reference Foundation

The general scope is tested through a translation of an explicitly selected
reference foundation, for example a dependent type theory or a set theory.
The comparison establishes the claimed preservation, reflection, and
conservativity properties. It supplies a coverage criterion independent of
the mere choice of the class `K`.

### U29 — Coverage Theorem

The universal claim takes the form of a quantified theorem:

```text
∀ T ∈ K,
  there exists C(T) such that
  the objects, judgments, derivations, equalities, and models of T
  are preserved and reflected according to the announced scope.
```

The definition of `K` belongs to the statement. The preserved and reflected
properties also belong to the statement.

### 4.1 Covered Class: `K₁ᵖ`

`K₁ᵖ` denotes exactly the family of inhabitants of
`ReconstructibleTheory`:

- the variable datum is a `K1pBindingSignature`, composed of a finite number
  of relational symbols and their arities;
- the logical regime is constructive and the universe regime is small and
  noncumulative;
- contexts, types, terms, relational arguments, and polynomials are
  intrinsically indexed by their De Bruijn scopes;
- the closed inventory contains 29 syntactic formers: eight type formers,
  seventeen term formers, and four polynomial formers; the two context
  formers bring the object inventory to 31;
- judgments belong to six families: well-formed context, well-formed type,
  well-formed polynomial, typing, type equality, and term equality;
- the 60 rule families have computed finite premises and one computed
  conclusion;
- the constituted target, checkers, formations, projections, and returns are
  computed from the signature rather than stored as replaceable authorities.

The `unit` type exposes formation, introduction, nondependent elimination,
and `β` computation. `polynomialMap` exposes the computations of the four
polynomial codes, including product. No `η` law for `unit`, general
normalization, confluence, or general canonicity is added to this definition.

### 4.2 U01–U29 Matrix for `K₁ᵖ`

| Criterion | Status | Authority or exact scope |
| --- | --- | --- |
| U01 | established | `ReconstructibleTheory` computes the theory from its signature and its two regimes |
| U02 | established | intrinsic contexts and scopes, De Bruijn variables |
| U03 | established | strictly positive types, terms, relations, and polynomials |
| U04 | established | six judgments, 60 computed rules, positive derivations |
| U05 | established within the declared scope | renaming, weakening, and substitution with typed receipts |
| U06 | established within the intended scope | type and term equalities, congruences, identity, and declared transports |
| U07 | established | 31 object formers; `unitElim`, `betaUnit`, and `betaPolynomialMapProduct` close the announced inventory |
| U08 | established relative to received algebras | satisfaction, soundness, transports, and round-trip laws; no general semantic completeness |
| U09 | established | distinct, nonidentity constituted target |
| U10 | established | every source derivation is transported to the target |
| U11 | established | reflection of derivations whose conclusion is exactly encoded |
| U12 | established | conservative translation and proof-relevant retractions |
| U13 | established within the declared scope | round trips, naturality, and exact transports |
| U14 | established for the translation | derived content and provenance of its production are connected |
| U15 | established within the finitary scope | postorder histories, premises before the conclusion |
| U16 | closed by delimitation | internal equality is that of the reified system; no grouping is imposed |
| U17 | outside the class | no higher homotopical or categorical coherence is claimed |
| U18 | closed by the class boundary | finite derivations and premise lists; coinduction belongs to `K₁∞` |
| U19 | established within the declared scope | executable checker of a received code and relative soundness |
| U20 | established | projections, quantity, and representational sufficiency are separated |
| U21 | closed by status `I` | reified internal language, still verified by Lean |
| U22 | established | formation inversions and structural admissibilities |
| U23 | closed by explicit scope | reified computation rules; no general decision procedure for derivability |
| U24 | established relative to Lean | concrete Boolean model, obstruction `BooleanTyping true false`, source and target underivability |
| U25 | established for the class | small, noncumulative regime; `K₁ᵁ` remains a separate extension |
| U26 | established at the level of verified systems | identity, composition, and transport of derivations |
| U27 | established | explicit constructive regime |
| U28 | established for `K₁ᵖ` | total independent reference for 31 object formers, six judgments, and 60 rules |
| U29 | established for `K₁ᵖ` | quantified structural and semantic coverage for every `ReconstructibleTheory` |

The U24 theorem is a relative non-triviality result: for every reconstructible
theory, the Boolean model satisfies all 60 rules and makes the closed judgment
`⊢ unitIntro : Empty` impossible. The semantic obstruction is consumed by the
generic soundness theorem, then transported to the constituted target. It
states neither an absolute consistency independent of Lean nor semantic
completeness.

## 5. Architectural Criteria for the Implemented Reconstructive Layer

### A01 — Common Authority

The foundational layer has its own common modules and remains independent of
every specialization.

### A02 — Downward Dependencies

Generic theory modules depend only on `Foundation` and the required common
primitives. Bridge modules jointly import the theory and the relevant
downstream authority to construct their connections. The current runtimes,
groupings, contracts, and interpretations thus retain their generic autonomy
and do not receive a direct mandatory dependency on `ConstitutiveTheory`.

The implemented order is:

```text
Foundation
→ Theory.Syntax / Theory.Judgment / Theory.Derivation
→ dedicated bridges to Runtime, Grouping, and Continuation
```

### A03 — One Declaration, One Authority

Every generic notion has a unique authority module. Other modules use that
declaration or provide an explicit adapter.

### A04 — Rich Interfaces Before Projections

Rich structures preserve provenance, indices, and witnesses. Minimal
projections are derived and precisely document what they forget.

### A05 — Common Conditional Theorems

The core proves universal results from generic hypotheses. Concrete
constructions separately provide inhabitants of those hypotheses.

### A06 — Rejection Tests

Every forbidden confusion has a rejection test when Lean can detect it:
parallel reconstruction, upward import, loss of index, unjustified
factorization, or substitution of a readout for the producing witness.

### A07 — Scope Audit

Every major theorem identifies:

- the quantified objects;
- the fixed contracts;
- the consumed hypotheses;
- the obtained conclusions;
- the established converses;
- the readings left open.

## 6. Status Matrices for the Common Core

### 6.1 Historical `K₀` Matrix

The following table preserves the historical state that preceded the
reconstructive work. On its own, it no longer describes the current coverage.

| Domain | Status of the common core | Expected authority |
| --- | --- | --- |
| positive relations and histories | established | `Foundation`, `Relation`, `Execution` |
| dependent resources and supports | established | `Resources` |
| old-plus-fresh sequential runtime | established | `Runtime` |
| generic search and executed finitary sublayers | established with distinct scopes | `Search` |
| grouping with preserved sources and production receipts | established; equality to `image.produce` conditional | `Grouping` |
| future contracts and operational, contractual, and proof-relevant faithfulness | established | `Continuation` |
| directed representational necessity | established | `Continuation` |
| boundaries and obstructed regimes | established | `Segmented` |
| conditional constitutive circularity | established | `Perimeter` |
| directed constitutive identity and determination transport | established; laws, pointwise universal properties, and circular certificate established | `Foundation`, `Interpretation` |
| downstream quantitative measures | established | `Measure` |
| reified syntax, contexts, and judgments | established for the finitary class `K₀` | `Theory/Core`, `Theory/Contextual` |
| substitution and internal metatheory | established for `K₀` | `Theory/Contextual` |
| models, interpretations, and theory morphisms | established for `K₀` | `Theory/Model`, `Theory/Contextual` |
| bridges to runtime, grouping, and continuation | established for `K₀` | `TheoryBridge` |
| universal translation of `K₀` | established | `Theory/Construction`, `Theory/Model/ContextualCoverage` |
| preservation, reflection, and conservativity | established for the common translation of `K₀`; named reference comparison limited to the computed domain | common metatheory and `Reference/FinitaryDependent` |
| infinitary coverage and higher coherences | to be delimited and constructed | generic extensions |
| well-formedness, reduction, and canonicity | well-formedness and reduction established in `K₀`; general canonicity open | internal metatheory |
| relative consistency or non-triviality | common conditional theorem and concrete `Πβ` witness established | reference model and interpretation |
| universe regime, sizes, and possible cumulativity | small fixed regime of `K₀` established; extensions open | `Theory/Class/UniverseRegime` |
| morphisms and composition of theories | established for `K₀` | common modular layer |
| explicit logical regimes | established for `K₀` | `Theory/Class/LogicRegime` |
| comparison with a reference foundation | partial `Πβ` computation implemented; benchmark gate and global U28 coverage open | `Reference/FinitaryDependent` |
| autonomy from the host logic | relative status `R` explicit; autonomous status `V` open | foundational metatheory |

### 6.2 Current Reconstructive Matrix

| Domain | Status | Principal authority |
| --- | --- | --- |
| prescribed and realized globality | established | `Foundation/UnaryDeploymentSpecification`, `Runtime/UnaryDeploymentRealization` |
| constituted natural number | established | `Runtime/ProducedNatural`, `Runtime/ProducedNaturalRecursion` |
| quantitative exactness | established | finite presentations, cardinality, and exact comparison |
| authority of projections | established | `SplitProjection`, `ContractFiberExact`, `RepresentationSufficient` |
| contractual relativity | established | quantity and provenance contracts on the same histories |
| generic positive grammar | established | `PositiveGrammar`, `FormationTree`, `FormationHistory` |
| `K₁ᵖ` reconstruction | established | nonidentity target, round trips, derivations, models, and histories |
| announced computation of `K₁ᵖ` | established | 31 object formers and 60 rules, including the U07 closures |
| concrete non-triviality of `K₁ᵖ` | established relative to Lean | Boolean model, concrete obstruction, source and target underivability |
| compilation of `K₀` | established | recursive compilation and private receipts |
| effective `K₁ᑫ` quotients | established within their scope | quotient branch |
| `K₁ᵁ` Tarski universes | established within their scope | universe branch |
| `K₁∞` coinductive production | established within its scope | coinductive branch, 34 object formers and 67 rules |
| independent comparisons | established for `K₁ᵖ` and `K₁∞` | dependent and coinductive reconstructive references |
| terminal integration | established | five P17 certificates and global coverage |

### 6.3 Correspondence Between Established Criteria and Common Code

| Criterion | Principal formal authorities | Controlled scope |
| --- | --- | --- |
| C01 | `Relation/Grouping/Traces.lean`, `Relation/Grouping/Rules.lean` | proof-relevant relations and paths |
| C02 | `Foundation/History.lean`, `Resources/ConstructedSupport.lean`, `Perimeter/FreeConstruction.lean` | dependent indices produced before consumption |
| C03 | `Resources/ConstructedSupport.lean`, `Search/Constitutive/OperationalInterface.lean`, `Grouping/Production.lean` | producer, target, and exact-receipt pattern |
| C04 | `Foundation/History.lean`, `Execution/ExecutedRelationalOccurrence.lean` | histories, occurrences, and locations |
| C05 | `Resources/TypedReferences.lean`, `Resources/ConstructedSupport.lean` | references, ports, supports, and extensions |
| C06 | `Foundation/ExactTypeTransport.lean` | two functions and two round-trip laws |
| C07 | `Runtime/Authority.lean` | reached advance and old-plus-fresh decomposition |
| C08 | `Search/Core/SearchSystem.lean`, `Search/Constitutive/Traversal.lean`, `Search/Code/ClosureSearch.lean` | general search and distinct finitary realizations |
| C09 | `Grouping/Production.lean`, `Grouping/FanGrouping.lean` | occurrence with receipt, grouping, and convergent fan |
| C10 | `Relation/Grouping/AcceptanceAction.lean`, `Grouping/Dynamics.lean` | action, preservation, transport, and additional coherence |
| C11 | `Continuation/Behavior.lean`, `Continuation/Execution.lean` | contract, outcomes, and finite executions |
| C12 | `Continuation/Minimality.lean` | projection, reduced contract, and dependent exactness |
| C13 | `Continuation/ExactSeparation.lean`, `Continuation/RepresentationNecessity.lean` | behavioral and dependent routes to necessity |
| C14 | `Continuation/ProducedGroupingSeparation.lean`, `Continuation/ProducedGroupingNonFactorization.lean` | grouping-indexed separation and non-factorization |
| C15 | `Continuation/ProducedGroupingFamilySeparation.lean`, `Continuation/CountableFutureSeparation.lean`, `Continuation/FiniteMemoryPresentation.lean` | family separation, decidable injection, and finite obstruction |
| C16 | `Segmented/ResidualRole.lean`, `Segmented/ResidualBoundary.lean` | determination and uniqueness of the residual under explicit hypotheses |
| C17 | `Segmented/Regime.lean`, `Segmented/ResidualCoupling.lean` | classification and exclusion of the same regime |
| C18 | `Perimeter/Presentation.lean`, `Perimeter/ExactPerimeter.lean`, `Perimeter/CircularRefinement.lean`, `Perimeter/BilateralClosure.lean` | four distinct stages of constituted circularity |
| C19 | `Foundation/ConstitutiveIdentity.lean`, `Interpretation/ConstitutiveTransport.lean`, `Interpretation/CircularConstitutiveIdentity.lean` | free directed system, unique action on determinations, and circular boundary |
| C20 | `Semantics/OperationalImage.lean`, `Specification/Circular.lean`, `Specification/Correspondence.lean`, `Interpretation/RegimeExit.lean` | separate semantic and interpretive statuses |
| C21 | `Measure/` | downstream quantitative readings |
| C22 | `ConstitutiveCircularity.lean`, common import graph | public surface and downward stratification |
| C23 | `AXIOM_AUDIT` blocks of common modules | axiomatic dependencies exposed by elaboration |
| C24 | `Foundation/UnaryDeploymentSpecification.lean`, `Runtime/UnaryDeploymentRealization.lean` | separate prescription, generation, and realization |
| C25 | `Runtime/ProducedNatural.lean`, `Foundation/ExactFiniteCardinality.lean` | quantity produced and then compared |
| C26 | `Continuation/Reconstruction/GeneralContract.lean`, `Continuation/SplitProjection.lean`, `Continuation/RepresentationSufficiency.lean` | constructive characterization of split projections within reconstruction's own authority |
| C27 | `Continuation/Reconstruction/HistoricalAdapter.lean`, `TheoryBridge/ProducedNaturalAuthority.lean`, `Continuation/RepresentationNecessity.lean` | exact connection to historical authority, sufficiency and obstruction relative to the contract |
| C28 | `Foundation/PositiveGrammar.lean`, `Foundation/FormationHistory.lean` | positive formation and private premise provenance |

## 7. Validation Gates

### Gate F0 — Integrity of the Current Core

- complete inventory of common modules;
- reading of decisive signatures and bodies;
- no import from a specialization;
- downward stratification;
- axiomatic audits;
- verification of the producer → consumer order.

### Gate F1 — Generic Language of Theories

- reified signatures and rules;
- complete `ConstitutiveTheory`, distinct from its models;
- contexts, terms, judgments, and derivations;
- intrinsic scope or explicit scoping judgment;
- substitution and structural laws;
- equalities and congruences;
- model semantics;
- universe and size regime, including cumulativity when it belongs to `K`;
- morphisms and composition of theories.

### Gate F2 — Connection to Runtime and Grouping

- positive representation of finite derivations by an inductive tree or a
  positively enumerated graph with computable decisions;
- linearization theorem for derivations of the finitary class;
- derivations represented as produced histories;
- occurrences connected to the exact derivations;
- equality judgments constituted in `Theory`;
- groupings realizing selected convergences or normalizations without defining
  internal equality by themselves;
- continuation contracts derived from theory objects;
- exact operational packages containing a reduced contract, inverse
  authorization transports, round-trip laws, and exactness of `next`, `event`,
  and `read`;
- `ExactRealization` values derived as operational, contractual, and
  proof-relevant faithfulness of determined readouts;
- models, interpretations, and morphisms preserved as distinct theoretical
  authorities.

### Gate F3 — Representation Theorem

- defined class `K`;
- constructive translation `T ↦ C(T)`;
- `encode` for source derivations;
- `reflectDerivation` defined on every constitutive derivation whose conclusion
  is an encoded source judgment;
- retraction `reflectDerivation (encodeDerivation d) = d` when proof-relevant
  faithfulness of derivations is claimed;
- preservation of judgments;
- reflection of the claimed judgments;
- faithfulness of equalities;
- adequacy of models;
- preservation of well-formedness and typing;
- comparison with a reference foundation.

### Gate F4 — Conservativity and Scope

- relative conservativity proved;
- relative consistency or non-triviality proved;
- logical strength compared;
- received primitives identified;
- logical regimes made explicit;
- finitary, infinitary, and higher scope made explicit;
- reduction, normalization, and canonicity delimited according to `K`.

### Gate F5 — Reproducibility

- complete compilation;
- constructive audits;
- positive tests and rejection tests;
- scientific registry;
- canonical passages;
- independent audit of the scope of claims.

### Application of the Gates to `K₁ᵖ`

In the November 30, 2026 working tree, F0 through F4 and the technical
component of F5 are closed for the class exactly defined in §4.1:

- the complete build finishes with 935 jobs;
- stratification validates 760 modules and nine roots;
- import boundaries validate 109 manifests;
- the constructive audit covers 1,140 core files and 35 `conLeche` adapter
  files, for a total of 1,175 `AXIOM_AUDIT` blocks;
- all 197 rejection tests produce their expected diagnostic and site;
- the exhaustive inventory examines 72,914 constants in 843 modules, with
  2,249 generated exceptions and no handwritten exception;
- the public-surface audit covers 1,168 active files and four aggregators.

Historical integrity is checked separately: Lean proof sources and tests
already present in `main` remain byte-identical. The continuation and
derivation-history generalizations reside in new files of the reconstructive
layer. The only modified preexisting Lean file is the public aggregator
`ConstitutiveCircularity.lean`, which exposes the new modules without
rewriting historical authorities.

This closure is fixed by the signed technical commit
`8630159aa75023c9245f0461ac7545ce8ecba22c`. The canonical registry records U07
and U24 against this revision; review statuses remain separate scientific data
and are explicitly tracked.

## 8. Two-Axis Verdict Rule

The verdict first states the acquired basis, then separately states autonomy
status and coverage status. No coverage level by itself entails an autonomy
level.

### 8.1 Acquired Basis

#### Verdict A — Constitutive Architecture

Criteria C01 through C28 are closed within their announced scope. The
framework constructively organizes production, execution, grouping,
representation, and downstream readings.

#### Verdict B — Relative Foundation

Verdict A is acquired and the relation to Lean's type theory is explicit. The
framework constitutes a relative metatheory of mathematical production and
representation.

### 8.2 Autonomy Axis

#### Status R — Foundation Relative to the Host

The host logic, its verification kernel, and the received primitives are
explicitly documented. The foundational theorems remain relative to this
authority.

#### Status I — Reified Internal Language

Signatures, rules, judgments, and derivations are reified. An internal
verifier decides or positively checks the judgments of the announced class,
and its metatheory is formalized in the host logic. The system remains relative
to the kernel that verifies this formalization.

#### Status V — Autonomous Verification

A verifier has an authority of execution and validation independent of the
initial host kernel. A certified comparison connects its judgments to the
reference formalization. This status requires a dedicated delivery and audit;
it does not follow from status I alone.

### 8.3 Coverage Axis

#### Verdict C — General Foundation for a Class `K`

Criteria U01 through U29 and A01 through A07 are closed for a defined class
`K`, with translation, preservation, reflection, conservativity, and reference
comparison. U21 is closed by the explicit statement of status R, I, or V;
verdict C does not require autonomous status V.

The first closed class is `K₁ᵖ`, defined in §4.1. It contains 29 syntactic
formers, 31 object formers, six forms of judgment, and 60 computed families of
finitary rules. It has reified syntax and derivations, formation and derivation
histories, a constitutive translation with returns, model semantics, a
concrete relative non-triviality result, and a total independent comparison on
this inventory. The technical result is therefore `I × C` for this precisely
delimited class. The quotiented `K₁ᑫ`, universe-bearing `K₁ᵘ`, and coinductive
`K₁∞` extensions retain their own boundaries; their presence does not
automatically include them in the verdict for `K₁ᵖ`.

#### Verdict D — Foundation for All Targeted Mathematics

Verdict C covers a class `K` whose definition actually contains all the
claimed mathematical forms. A reference translation establishes this coverage
independently of the mere choice of `K`. The coverage theorem fixes the exact
scope of the word “all.”

### 8.4 Form of the Complete Verdict

The final result is a pair:

```text
autonomy status × coverage status
```

For example, `I × C` denotes a reified internal language that is still
relative to its host kernel, together with demonstrated coverage for a class
`K`. Moving to `V × C` requires only autonomous closure; extending to `I × D`
requires only the broader coverage theorem.

For the technical state described here, the applicable verdict is `I × C` for
`K₁ᵖ`. Status V, verdict D, and scientific publication are not claimed.

## 9. Instance-Free Study Protocol

For each common module, the audit records:

1. the received types;
2. the positively constructed data;
3. the dependent indices;
4. the proofs actually consumed;
5. the projections and what they forget;
6. the transports and their direction;
7. the available round-trip laws;
8. the conditional hypotheses;
9. the downstream measures;
10. the imports and consumers;
11. the axioms reported by Lean;
12. the exact scope of the result.

The study then produces a criterion → formal declarations matrix. A criterion
receives the status “established” when common declarations close it
constructively. A criterion receives the status “to be constructed” when the
core provides only its components or a narrower specialization.

## Conclusion

The common core no longer merely describes the constitutive order: it
constructs globalities, quantities, positive grammars, objects, judgments,
derivations, histories, models, and projections whose provenance remains
explicit. `K₀` remains the historical basis; it is now compiled into a
strictly specified reconstructive class.

For `K₁ᵖ`, the repository reifies 29 syntactic formers, 31 object formers, six
forms of judgment, and 60 rule families. It establishes source → target
transports and the corresponding returns, reconstruction of derivations,
their positive formation, their historical execution, their interpretation in
models, and their comparison with an independent reference over the same
inventory.

The U24 non-triviality result is concrete and relative to Lean. The Boolean
model satisfies the 60 generic rules; the `BooleanTyping true false`
obstruction refutes a determined judgment; source and target underivability
theorems consume this semantic obstruction. This result is neither a mere
syntactic inequality nor an absolute assertion of consistency detached from
the host logic.

The technical verdict is therefore `I × C` for the exact class `K₁ᵖ`. It
claims neither an autonomous V verifier, nor D coverage of all mathematics,
nor general semantic completeness, nor normalization or canonicity of every
extension. The quotiented `K₁ᑫ`, universe-bearing `K₁ᵘ`, and coinductive
`K₁∞` layers remain separate extensions with their own obligations.

Finally, technical closure and scientific registration remain two distinct
acts. The code and its controls close the announced gates; the signed
technical commit and the canonical registry entries fix this revision. Review
statuses separately preserve the effective state of the scientific readings.
