# Publication provenance

This repository is a scope-restricted public export of
`JohnDoe-collab-stack/constitutive-circularity`.

## Source authorities

### Initial public corpus

- source repository: `JohnDoe-collab-stack/constitutive-circularity`;
- source branch: `main`;
- source commit: `f3dde612df73358764514b60c6a271dd9e1da6bd`;
- source tree: `b2292e8ca97b8064fad285b1f634f53ef873d17c`;
- source commit status on GitHub: cryptographically verified;
- export date: 2026-12-05.

### Latent theory and exact alignment extension

- source repository: `JohnDoe-collab-stack/constitutive-circularity`;
- source branch: `main`;
- source commit: `383c066b09a0b6a9e7858d1d001e86d05c53c052`;
- source tree: `1c1e9260ff6c565071a389df9616af34ccea0b92`;
- signing key: `SHA256:tTk6aJsjsAPscEzblIA31ZnI1bmyAbliPxCzjSqq/mY`;
- local signature status: good SSH signature;
- export date: 2026-12-07.

The 41 files under `ConstitutiveCircularity/Latent`, the four files under
`ConstitutiveCircularity/Examples/Latent`, their import-only aggregator, and
the two added continuation dependencies are byte-for-byte copies of the
latent source revision. The 24 pre-existing files in their transitive closure
are byte-for-byte identical between the initial public corpus and that
revision.

`ConstitutiveCircularity.lean` is the sole Lean source modified specifically
for this export: its declarations remain unchanged and its import header now
exposes the copied latent modules in constitutive order. The finite example
remains an independent downstream Lake root. Repository metadata, build roots,
the stratification manifest, public-scope gates, provenance, and public README
files are likewise export-specific.

The alignment documents, the French latent PDF, and both alignment PDFs are
byte-for-byte copies of the latent source revision. The French standalone
latent Markdown differs only by removing a link to the unpublished historical
JEPA document; its mathematical content is unchanged. The English standalone
latent Markdown and its audited PDF are public-export translations produced in
the latent Readback workspace. Their source hashes before the public link
adaptation are:

- Markdown: `9ca1ac80658b00afe3abc2dc0bc9edd6640a7f523b0098d68f4ca5c48aace4aa`;
- PDF: `e7ec4326771289148ecd9468c1b6891dd74b3256c2a505cb870c0799bcbcc505`.

Published PDF SHA-256 values:

- French latent theory: `f6e8bc6f6553236ae00ac0cd2fd55ce03298e9c5274065ad3c68a60966947ce4`;
- English latent theory: `e7ec4326771289148ecd9468c1b6891dd74b3256c2a505cb870c0799bcbcc505`;
- French exact alignment: `79deb3c325e7e9853b9027161a01966d023bdceaf950d15ec39393d5b52eef67`;
- English exact alignment: `050acfccde90636e0f1df7e24bc8245e838788ca01268defc5e040dad30755cd`.

The French foundational document remains a byte-for-byte copy of the initial
revision; its English translation is specific to this public export.

## Included scope

- the complete public closure of `ConstitutiveCircularity.lean`;
- the autonomous constitutive latent theory and exact alignment;
- the finite latent example and its exhaustive alignment certificate;
- the complete `ConstitutiveCircularity.Instances.Godel` subtree, with
  `ConstitutiveCircularity.Instances.Godel.Bilateral` as an additional root;
- `CompletenessTotalization` and its regressions;
- `FirstOrderCompleteness`;
- the isolated classical first-order completeness adapter;
- the Gödel regression suite;
- the canonical scientific document in French and English;
- the latent and alignment documents and PDFs in French and English;
- the foundational criteria document in French and English at repository
  root.

`scripts/check-public-scope.py` makes this boundary executable: publication
fails if a module falls outside the declared scope, a local import is
unresolved, the graph becomes cyclic, or direct imports violate their
dependency order.
