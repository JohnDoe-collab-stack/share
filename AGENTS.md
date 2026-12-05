# Public repository rules

## Scope

This repository publishes only the constructive kernel, the generic layer,
the Gödel instance, and the directly associated completeness boundary.

- Do not add SAT, Collatz, ConLeche, JEPA, experimental instances, or working
  plans.
- Preserve the byte-level provenance of exported Lean sources unless a public
  change is explicitly requested and independently audited.
- Do not weaken definitions, quantifiers, theorem scopes, or positive witness
  requirements to obtain a successful build.

## Constitutive dependency order

For local modules `M` and `D`, an import from `M` to `D` makes `D`
theoretically prior to `M`. The transitive import closure is the partial order
of the theory and must remain acyclic. If two direct imports are comparable,
the prior module must occur first in the header.

Before interpreting a theorem, read its full dependency closure in topological
order and follow the witnesses actually constructed, transported, and
consumed. A stored witness or an alternative proof does not establish that the
implemented term follows the constitutive path.

Run:

```bash
python3 -B scripts/check-public-scope.py
python3 -B scripts/stratification_check.py --self-test
python3 -B scripts/stratification_check.py
```

## Lean discipline

Autonomous Lean sources must not use `axiom`, `sorry`, `noncomputable`,
`Classical`, `propext`, `Quot.sound`, `native_decide`, or `unsafe`. Every Lean
file ends in exactly one `AXIOM_AUDIT` block.

The sole exception is
`case-studies/classical-first-order-completeness/adapter/`. It may use
`Classical.choice`, `propext`, `Quot.sound`, and only the inventoried
`noncomputable` declarations required for the pinned Foundation boundary. It
may not be imported by autonomous `ConstitutiveCircularity`,
`CompletenessTotalization`, or `FirstOrderCompleteness` modules.

Before a build, ensure no other Lean or Lake process is running in this
repository. Use an 8192 MB elaboration limit and build the smallest relevant
target before the final complete build.

## Delivery

Inspect the branch and diff before writing. Do not change branches, commit,
push, merge, tag, or publish a release without explicit human authorization.
Every requested commit must be cryptographically signed and verified by
GitHub; a sign-off is not a signature.
