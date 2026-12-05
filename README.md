# Constitutive Circularity — public core and Gödel instance

This repository publishes an autonomous, verifiable subset of
`constitutive-circularity`. It contains only:

- the constructive kernel and the generic theory layer;
- the generic theory of exactness, productive completeness, and totalization;
- the Gödel instance, including Heyting arithmetic and the bilateral
  production obstructions;
- the strictly isolated classical first-order completeness boundary;
- the tests, documents, and gates required by these results.

SAT, Collatz, ConLeche, JEPA, experiments, working plans, and every other
development-repository instance are absent.

## Published central result

The contribution separates relational exactness, productive completeness, and
totalization. Exact correspondence is constituted before the totalization that
consumes it. Readback may recover the same content without retroactively
becoming its source.

For the formalized positive grammar, every exact representation satisfying
`formExact` preserves this factorization through the prior correspondence. The
complete regime realizes totalization; the Gödel regime positively constructs
the obstruction when the required production is impossible.

Canonical document:

- [Exactitude, complétude et totalisation — français](docs/exactitude-completude-totalisation.fr.md)
- [Exactness, completeness, and totalization — English](docs/exactness-completeness-totalization.en.md)

## Layout

```text
ConstitutiveCircularity/Foundation        positive kernel and exact transports
ConstitutiveCircularity/...               generic layer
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

The Lean sources are exported without modification from signed development
commit `f3dde612df73358764514b60c6a271dd9e1da6bd`. The exact source revision and
publication exclusions are recorded in [PROVENANCE.md](PROVENANCE.md).

Generation provenance is disclosed in [AI_AUTHORSHIP.md](AI_AUTHORSHIP.md).
No usage license is currently included; public visibility alone does not grant
one.
