# Publication provenance

This repository is a scope-restricted public export of
`JohnDoe-collab-stack/constitutive-circularity`.

## Source authority

- source repository: `JohnDoe-collab-stack/constitutive-circularity`;
- source branch: `main`;
- source commit: `f3dde612df73358764514b60c6a271dd9e1da6bd`;
- source tree: `b2292e8ca97b8064fad285b1f634f53ef873d17c`;
- source commit status on GitHub: cryptographically verified;
- export date: 2026-12-05.

The published Lean source files are byte-for-byte copies of that revision.
Only repository metadata, build roots, public-scope gates, and the public
README files are specific to this export.

## Included scope

- the complete public closure of `ConstitutiveCircularity.lean`;
- the complete `ConstitutiveCircularity.Instances.Godel` subtree, with
  `ConstitutiveCircularity.Instances.Godel.Bilateral` as an additional root;
- `CompletenessTotalization` and its regressions;
- `FirstOrderCompleteness`;
- the isolated classical first-order completeness adapter;
- the Gödel regression suite;
- the canonical scientific document in French and English.

## Explicit exclusions

- every SAT and Collatz module and test;
- ConLeche and all unrelated external case studies;
- JEPA material;
- historical compatibility modules;
- experimental and example modules outside the generic public aggregator;
- working plans, temporary material, generated artifacts, private attachments,
  and local execution data.

`scripts/check-public-scope.py` makes this boundary executable: publication
fails if a forbidden instance appears, a local import is unresolved, a module
falls outside the declared roots, the graph becomes cyclic, or direct imports
violate their dependency order.
