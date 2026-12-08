# Constitutive Circularity — public core, latent theory, and Gödel instance

[![Lean build and formal checks](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml)

This is the public sharing repository for the `constitutive-circularity`
project. It makes an autonomous, verifiable part of the work available without
publishing the entire development repository.

In its current state, this repository shares the kernel, the generic layer,
the autonomous constitutive theory of latent representation and exact
alignment, and our formal work around Gödel.

## Scientific documentation on Gödel

- **[Read the English document: Exactness, completeness, and totalization](docs/exactness-completeness-totalization.en.md)**
- **[Lire le document en français : Exactitude, complétude et totalisation](docs/exactitude-completude-totalisation.fr.md)**

## Constitutive foundation

- **[Read the foundational document in English: Criteria for a Constitutive Foundation](foundation.md)**
- **[Lire le document fondateur en français : Critères d’une fondation constitutive](fondation.md)**

## Constitutive latent theory and exact alignment

- **[Read the standalone latent theory in English](docs/latent/constitutive-latent-theory-standalone.en.md)**
- **[Lire la théorie autonome du latent en français](docs/latent/theorie-constitutive-du-latent-autonome.fr.md)**
- **[Read the exact constitutive alignment document in English](docs/latent/exact-constitutive-alignment.en.md)**
- **[Lire le document d’alignement constitutif exact en français](docs/latent/alignement-constitutif-exact.fr.md)**
- **[PDF français : théorie constitutive auditée du latent](docs/latent/theorie-constitutive-du-latent-auditee.pdf)**
- **[PDF français : alignement constitutif exact](docs/latent/alignement-constitutif-exact.fr.pdf)**
- **[English PDF: audited constitutive latent theory](docs/latent/constitutive-latent-theory-audited.en.pdf)**
- **[English PDF: exact constitutive alignment](docs/latent/exact-constitutive-alignment.en.pdf)**

The associated finite example is published under
`ConstitutiveCircularity.Examples.Latent`. It constructs two genuinely
different latent refinements of the same contract, distinguishes behavioral
fidelity from dynamic commutation, exhibits input-collision and
proof-relevant admission obstructions, and produces exhaustive finite
alignment receipts.

The published scope contains only:

- the constructive kernel and the generic theory layer;
- the autonomous constitutive latent theory, exact alignment, and its finite
  constructive example;
- the generic theory of exactness, productive completeness, and totalization;
- the Gödel instance, including Heyting arithmetic and the bilateral
  production obstructions;
- the strictly isolated classical first-order completeness boundary;
- the tests, documents, and gates required by these results.

## Published latent result

A continuation contract first determines which distinctions are behavioral
and proof-relevantly admissible. When the required behavioral and admission
presentations are positively supplied, the theory constructs exact minimal
contract memory. A latent system is aligned exactly when its reachable
dynamics refines that memory: encoding and prediction commute with the
contractual projection, executed runs retain their outcomes and admission
witnesses, and faithful transformations cannot merge distinctions separated
by the contract.

The finite layer turns these obligations into an exhaustive certificate over
all reachable latent-action pairs. The published example realizes this chain
constructively; it is not a statistical benchmark and introduces no learned
architecture, weights, dataset, or training procedure.

## Published central result

The contribution separates relational exactness, productive completeness, and
totalization. Exact correspondence is constituted before the totalization that
consumes it. Readback may recover the same content without retroactively
becoming its source.

For the formalized positive grammar, every exact representation satisfying
`formExact` preserves this factorization through the prior correspondence. The
complete regime realizes totalization; the Gödel regime positively constructs
the obstruction when the required production is impossible.

## Layout

```text
ConstitutiveCircularity/Foundation        positive kernel and exact transports
ConstitutiveCircularity/...               generic layer
ConstitutiveCircularity/Latent             constitutive latent theory and alignment
ConstitutiveCircularity/Examples/Latent    finite constructive realization
ConstitutiveCircularity/Instances/Godel   sole published instance
CompletenessTotalization                  generic formation theory
FirstOrderCompleteness                    autonomous complete-regime language
case-studies/classical-first-order-completeness/adapter
                                           isolated classical boundary
Tests/Godel                               instance regressions
```

The import order is the constitutive order of the theory. The public-scope gate
rejects every other instance, unresolved local import, dependency cycle, and
textual inversion between direct imports.

## Reproduction

Lean is pinned by `lean-toolchain`, and Foundation by an exact revision.

```bash
lake update
python3 -B scripts/check-public-scope.py
python3 -B scripts/check-constructive-source.py --self-test
python3 -B scripts/check-constructive-source.py
python3 -B scripts/stratification_check.py --self-test
python3 -B scripts/stratification_check.py
lake -K 'moreLeanArgs=["-M=8192"]' build
```

The classical adapter is the sole boundary locally authorized to use
`Classical.choice`, `propext`, `Quot.sound`, and the inventoried
`noncomputable` selections. No autonomous kernel or Gödel module may import it.

## Provenance

The original public corpus and the latent extension retain byte-level source
provenance from their respective signed development revisions. The exact
revisions, export-only integration changes, document origins, and publication
exclusions are recorded in [PROVENANCE.md](PROVENANCE.md).

Generation provenance is disclosed in [AI_AUTHORSHIP.md](AI_AUTHORSHIP.md).
No usage license is currently included; public visibility alone does not grant
one.
