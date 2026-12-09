#!/usr/bin/env python3
"""Audit the published constitutive latent persistence raccord."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys
import unittest

sys.dont_write_bytecode = True
from lean_imports import imports, lean_code

ROOT = Path(__file__).resolve().parent.parent


class PersistenceViolation(ValueError):
    pass


MODULES = {
    "ConstitutiveCircularity/Latent/ConstitutivePersistence.lean": (
        "ConstitutiveCircularity.Foundation.ConstitutiveIdentity",
        "ConstitutiveCircularity.Latent.TransformationNecessity",
        "ConstitutiveCircularity.Latent.DynamicTransformation",
    ),
    "ConstitutiveCircularity/Latent/ConstitutivePersistenceAlignment.lean": (
        "ConstitutiveCircularity.Latent.ConstitutivePersistence",
        "ConstitutiveCircularity.Latent.AlignmentTransformation",
    ),
    "ConstitutiveCircularity/Examples/Latent/FiniteConstitutivePersistence.lean": (
        "ConstitutiveCircularity.Latent.ConstitutivePersistenceAlignment",
        "ConstitutiveCircularity.Examples.Latent.FiniteAlignment",
    ),
}

REQUIRED = {
    "ConstitutiveCircularity/Latent/ConstitutivePersistence.lean": (
        "step.faithful.reachable realized.latent realized.reachable",
        "step.faithful.contract_exact realized.latent realized.reachable",
        "ConstitutivePersistence.ofCarry",
        "ConstitutivePersistence.identity",
        "ConstitutivePersistence.compose",
        "composedConstitutiveLatentPersistence_passage_exact",
        "composedConstitutiveLatentPersistence_carry_append",
        "composedConstitutiveLatentPersistence_target_exact",
        "step.seed_target_exact covered",
        "step.run_from_source_exact covered inputs",
        "structure PersistentLatentRunTarget",
        "persistent.persistence.targetExact",
        "persistent.passageExact",
        "PersistentLatentRunTarget.target_run_exact",
        "leftPersistence.targetExact",
        "rightPersistence.targetExact",
        "singleConstitutiveLatentPassage_noLeftInverse",
        "singleConstitutiveLatentPassage_noRightInverse",
    ),
    "ConstitutiveCircularity/Latent/ConstitutivePersistenceAlignment.lean": (
        "leftPersistent : PersistentLatentRunTarget",
        "rightPersistent : PersistentLatentRunTarget",
        "leftPersistent.target_run_exact",
        "rightPersistent.target_run_exact",
        "targetRunsDistinctOfFutureSeparator",
        "targetRunsDistinctOfAdmissionSeparator",
    ),
    "ConstitutiveCircularity/Examples/Latent/FiniteConstitutivePersistence.lean": (
        "finiteForgetfulCollapsesPhases memory",
        "composedConstitutiveLatentPersistence",
        "composedConstitutiveLatentPersistence_passage_exact",
        "composedConstitutiveLatentPersistence_target_exact",
        "finiteFalsePersistentFutureRun",
        "finiteTruePersistentFutureRun",
        "finiteFalsePersistentAdmissionRun",
        "finiteTruePersistentAdmissionRun",
        "finiteNoDynamicEmbedding (finiteAlignedReverseToSimple reverse)",
        "finiteNoExactTypeTransportUnitBool",
        "finitePersistentAdmissionSeparatedTargets",
    ),
}

FORBIDDEN = (
    r"\baxiom\b",
    r"\bsorry\b",
    r"\bnoncomputable\b",
    r"\bClassical\b",
    r"\bpropext\b",
    r"\bQuot\.sound\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise PersistenceViolation(message)


def check_sources(sources: dict[str, str]) -> None:
    require(set(sources) == set(MODULES), "module inventory mismatch")
    for relative, expected_imports in MODULES.items():
        source = sources[relative]
        require(tuple(imports(source)) == expected_imports,
                f"{relative}: direct imports differ")
        require(source.count("/- AXIOM_AUDIT_BEGIN -/") == 1,
                f"{relative}: expected one AXIOM_AUDIT_BEGIN")
        require(source.count("/- AXIOM_AUDIT_END -/") == 1,
                f"{relative}: expected one AXIOM_AUDIT_END")
        require(source.rstrip().endswith("/- AXIOM_AUDIT_END -/"),
                f"{relative}: AXIOM_AUDIT is not terminal")
        active = lean_code(source)
        for pattern in FORBIDDEN:
            require(re.search(pattern, active) is None,
                    f"{relative}: forbidden mechanism matches {pattern}")
        for fragment in REQUIRED[relative]:
            require(fragment in active,
                    f"{relative}: missing live authority {fragment}")
    alignment = lean_code(
        sources["ConstitutiveCircularity/Latent/ConstitutivePersistenceAlignment.lean"])
    require("have leftStored" not in alignment and "have rightStored" not in alignment,
            "alignment boundary reintroduces a decorative targetExact round trip")
    require("have sameStored" not in alignment,
            "alignment boundary reintroduces a self-cancelling stored equality")
    core = lean_code(
        sources["ConstitutiveCircularity/Latent/ConstitutivePersistence.lean"])
    composition = core.split(
        "theorem composedConstitutiveLatentPersistence_target_exact", 1)[1].split(
            "/-- The reachable seed realizes", 1)[0]
    for fragment in (
        "middleRealization : ReachableContractRealization",
        "targetRealization : ReachableContractRealization",
        "firstPersistence : ConstitutivePersistence",
        "secondPersistence : ConstitutivePersistence",
        "firstPassageExact : firstPersistence.passage = first",
        "secondPassageExact : secondPersistence.passage = second",
        "firstPersistence.targetExact",
        "secondPersistence.targetExact",
    ):
        require(fragment in composition,
                "generic composition does not consume explicit targets: " + fragment)
    require("composedConstitutiveLatentPersistence first second realized).targetExact"
            not in composition,
            "generic composition regressed to the canonical self-calculated target")


def repository_sources() -> dict[str, str]:
    return {
        relative: (ROOT / relative).read_text(encoding="utf-8")
        for relative in MODULES
    }


def check_repository() -> None:
    check_sources(repository_sources())
    public_root = (ROOT / "ConstitutiveCircularity.lean").read_text(encoding="utf-8")
    example_root = (
        ROOT / "ConstitutiveCircularity/Examples/Latent.lean"
    ).read_text(encoding="utf-8")
    stratification = (ROOT / "scripts/stratification.tsv").read_text(encoding="utf-8")
    for module in (
        "ConstitutiveCircularity.Latent.ConstitutivePersistence",
        "ConstitutiveCircularity.Latent.ConstitutivePersistenceAlignment",
    ):
        require(f"import {module}\n" in public_root,
                f"public root omits {module}")
        require(f"{module}\tLATENT\tenforced\t" in stratification,
                f"stratification omits {module}")
    finite = "ConstitutiveCircularity.Examples.Latent.FiniteConstitutivePersistence"
    require(f"import {finite}\n" in example_root,
            "finite example root omits persistence instance")
    require(f"{finite}\tEXAMPLE\tenforced\t" in stratification,
            "stratification omits finite persistence instance")


class SelfTests(unittest.TestCase):
    def setUp(self) -> None:
        self.sources = repository_sources()

    def test_live_sources(self) -> None:
        check_sources(self.sources)

    def test_every_authority_is_required(self) -> None:
        for relative, fragments in REQUIRED.items():
            for fragment in fragments:
                with self.subTest(relative=relative, fragment=fragment):
                    mutated = dict(self.sources)
                    mutated[relative] = mutated[relative].replace(
                        fragment, "removed_authority")
                    with self.assertRaises(PersistenceViolation):
                        check_sources(mutated)

    def test_direct_import_order_is_required(self) -> None:
        relative = "ConstitutiveCircularity/Latent/ConstitutivePersistence.lean"
        mutated = dict(self.sources)
        mutated[relative] = mutated[relative].replace(
            "import ConstitutiveCircularity.Latent.TransformationNecessity\n"
            "import ConstitutiveCircularity.Latent.DynamicTransformation",
            "import ConstitutiveCircularity.Latent.DynamicTransformation\n"
            "import ConstitutiveCircularity.Latent.TransformationNecessity",
            1,
        )
        with self.assertRaises(PersistenceViolation):
            check_sources(mutated)

    def test_classical_escape_is_rejected(self) -> None:
        relative = "ConstitutiveCircularity/Latent/ConstitutivePersistence.lean"
        mutated = dict(self.sources)
        mutated[relative] = mutated[relative].replace(
            "set_option autoImplicit false",
            "set_option autoImplicit false\n#check Classical.choice",
            1,
        )
        with self.assertRaises(PersistenceViolation):
            check_sources(mutated)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(SelfTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful():
            raise PersistenceViolation("self-test failed")
        print("LATENT_CONSTITUTIVE_PERSISTENCE_SELFTEST_OK")
        return
    check_repository()
    print("LATENT_CONSTITUTIVE_PERSISTENCE_OK modules=3")


if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeError, PersistenceViolation) as error:
        print(f"LATENT_CONSTITUTIVE_PERSISTENCE_FAILED: {error}", file=sys.stderr)
        sys.exit(1)
