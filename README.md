# Constitutive Circularity

[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-315F83)](lean-toolchain)
[![Build and formal checks](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml)
[Français](README.fr.md) · **English**

**A constitutive architecture for the foundations of mathematics, formalized in Lean 4.**

[Results](#main-results) · [Documentation](#scientific-documentation) · [Verify the proofs](#formal-verification)

## Overview

Constitutive Circularity studies how mathematical objects are formed,
which distinctions a representation must preserve, and how to certify
these obligations. Share publishes the constructive kernel, the generic
layer, the theory of latent representation, and the Gödel instance.

**When two executions converge, does their common target retain everything
the contract requires?**

## Foundations

Share’s triadic design makes the three poles interdependent while
preserving the irreducible role of each. Execution presupposes neither
predictability nor a finite closure fixed in advance.

1. **Syntax and explicit execution.** Free grammars, derivations, and
   transitions retain the history of formation without quotient types
   or equality reflection rules.
2. **Identity and admissibility.** Outside syntax, reversible transports,
   directed persistence, proof-relevant congruences and bisimulations
   specify what is preserved. Continuation contracts and their families
   specify observations and authorization witnesses (`Allow`).
3. **Certification at each stratum.** Certificates relate derivations and
   executions to their semantics in the models under consideration. They
   also establish obstructions, separations, and failures of factorization.

### Grouping and convergence without quotients

When two executions converge, [grouping](ConstitutiveCircularity/Grouping/Production.lean)
retains each origin and its production witness. Equality of targets does
not decide the identity of origins.

```mermaid
flowchart TD
    S["1 · Syntax and execution"]
    S --> A["Origin A and witness A"]
    S --> B["Origin B and witness B"]
    A --> G(["Grouping · Common target"])
    B --> G
    I["2 · Identity and admissibility"]
    G -->|Retained productions| C["3 · Certification by stratum"]
    I -->|Contract and authorizations| C
    C -->|Exact projection| M["Shared memory"]
    C -->|Certified separation| D["Distinct memory states"]
    classDef pole fill:#174664,stroke:#174664,color:#fff
    classDef grouping fill:#FFE7AD,stroke:#996015,color:#392704
    classDef dataNode fill:#EDF5F7,stroke:#548093,color:#153F51
    class S,I,C pole
    class A,B,M,D dataNode
    class G grouping
```

The target can serve as shared memory when the projection onto it realizes
the contract exactly. A [certified separator](ConstitutiveCircularity/Continuation/ProducedGroupingSeparation.lean)
forces every exact realization to distinguish the two terminal states.
Its memory then cannot depend on the common target alone.

## Main results

| Area | Result and Lean proof |
| --- | --- |
| Exactness, productive completeness, and totalization | In Share’s positive grammar, every exact representation satisfying `formExact` [preserves factorization of totalization through the prior correspondence](CompletenessTotalization/FoundationalPriority.lean#L466-L478). |
| Incompleteness in Heyting arithmetic | For the same sentence G, Share constructs a witness of truth in the standard model and [rules out internal proofs of both G and its negation](ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/Undecidability.lean). |
| Theory of latent representation | A presentation of future equivalence classes and a compatible exact presentation of admissions yield an [exact, minimal contract memory](ConstitutiveCircularity/Latent/BehavioralMinimality.lean). |
| Exact alignment | An [exact refinement](ConstitutiveCircularity/Latent/ContractAlignment.lean) preserves observations and authorization witnesses. The [finite example](ConstitutiveCircularity/Examples/Latent/FiniteAlignment.lean) certifies every reachable latent state–action pair. |

**The Gödel instance.** One branch reads the type of truth witnesses for G,
the other the type of internal proofs of G. Both authorized executions of
`close` produce the same events and converge in reduced memory.
Yet the [closure contract](ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/OperationalClosure.lean#L22-L61)
requires their terminals to remain distinct. Identifying them would turn a
truth witness into an internal proof of G.

With G added as an axiom, the [extended theory](docs/exactness-completeness-totalization.en.md#theory-progression)
proves G and produces a new sentence unprovable at that stage. For the
contract that observes the produced sentence and the terminal readout at
each stage, [no finite memory realizes the entire progression exactly](ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgressionTransversal.lean#L670-L714).

## Scientific documentation

| Topic | Français | English |
| --- | --- | --- |
| Constitutive foundation | [Lire](fondation.md) | [Read](foundation.md) |
| Gödel, exactness, and totalization | [Lire](docs/exactitude-completude-totalisation.fr.md) | [Read](docs/exactness-completeness-totalization.en.md) |
| Constitutive theory of latent representation | [Lire](docs/latent/theorie-constitutive-du-latent-autonome.fr.md) · [PDF](docs/latent/theorie-constitutive-du-latent-auditee.pdf) | [Read](docs/latent/constitutive-latent-theory-standalone.en.md) · [PDF](docs/latent/constitutive-latent-theory-audited.en.pdf) |
| Exact constitutive alignment | [Lire](docs/latent/alignement-constitutif-exact.fr.md) · [PDF](docs/latent/alignement-constitutif-exact.fr.pdf) | [Read](docs/latent/exact-constitutive-alignment.en.md) · [PDF](docs/latent/exact-constitutive-alignment.en.pdf) |

## Formal verification

Prerequisites — Git, Python 3, and [Lean with Elan](https://lean-lang.org/install/).
The repository pins the [Lean version](lean-toolchain) and the [Foundation revision](lakefile.toml).

```bash
git clone https://github.com/JohnDoe-collab-stack/share.git
cd share
python3 -B scripts/check-public-scope.py
python3 -B scripts/check-constructive-source.py --self-test
python3 -B scripts/check-constructive-source.py
python3 -B scripts/stratification_check.py --self-test
python3 -B scripts/stratification_check.py
lake -K 'moreLeanArgs=["-M=8192"]' build
```

The [verification workflow](.github/workflows/lean.yml) also checks axiom
dependencies and expected failures.

## Repository structure

| Path | Contents |
| --- | --- |
| [ConstitutiveCircularity](ConstitutiveCircularity/) | [Kernel](ConstitutiveCircularity/Foundation/), generic layer, [latent theory](ConstitutiveCircularity/Latent/), and [Gödel instance](ConstitutiveCircularity/Instances/Godel/) |
| [CompletenessTotalization](CompletenessTotalization/) | Formation grammar and priority of correspondence |
| [FirstOrderCompleteness](FirstOrderCompleteness/) | Self-contained first-order language and calculus |
| [Classical adapter](case-studies/classical-first-order-completeness/adapter/) | Isolated connection to Foundation |
| [Tests/Godel](Tests/Godel/) | Instance regression tests |

## Provenance and license

Import order follows the constitutive order. The autonomous kernel and the
Gödel instance do not import the classical adapter. Only that adapter permits
the inventoried uses of `Classical.choice`, `propext`, `Quot.sound`, and
`noncomputable`.

[Source provenance](PROVENANCE.md) · [AI authorship](AI_AUTHORSHIP.md) · [Cite this project](CITATION.cff)

The repository currently includes no license. Public availability alone
does not grant permission to reuse the work.
