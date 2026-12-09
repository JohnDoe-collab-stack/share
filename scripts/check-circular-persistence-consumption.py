#!/usr/bin/env python3
"""Audit the positive consumption of closure persistence at the circular boundary."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys
import unittest

sys.dont_write_bytecode = True
from lean_imports import imports, lean_code

ROOT = Path(__file__).resolve().parent.parent
RELATIVE = "ConstitutiveCircularity/Interpretation/CircularConstitutiveIdentity.lean"
EXPECTED_FAILURES = (
    (
        "Tests/Common/ExpectedFailure/"
        "BareClosureObstructionCannotSupplyProducedBoundaryAttempt.lean.fail"
    ),
    (
        "Tests/Common/ExpectedFailure/"
        "StoredPassageCannotMasqueradeAsProducedHistory.lean.fail"
    ),
    (
        "Tests/Common/ExpectedFailure/"
        "ProducedBoundaryAttemptCannotBeForged.lean.fail"
    ),
    (
        "Tests/Common/ExpectedFailure/"
        "StoredBoundaryAttemptCannotReachProducedRejection.lean.fail"
    ),
)
EXPECTED_IMPORTS = (
    "ConstitutiveCircularity.Interpretation.ConstitutiveTransport",
)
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
REQUIRED = (
    "structure RootedClosurePersistenceTarget",
    "targetRealization :",
    "persistence : ConstitutivePersistence",
    "passageExact : persistence.passage = history.history",
    "theorem RootedClosurePersistenceTarget.target_exact",
    "target.persistence.targetExact",
    "rw [target.passageExact]",
    "structure FinalBoundaryClosurePersistence",
    "rootedTarget : RootedClosurePersistenceTarget",
    "targetIsProduced :",
    "transportedFromTarget :",
    "targetIsProduced := target.target_exact",
    "transportedFromTarget := rfl",
    "theorem transported_is_produced",
    "terminal.transportedFromTarget",
    "terminal.targetIsProduced.symm",
    "structure TerminalPersistenceIndex",
    "passage : History (@GeneratedStep P)",
    "targetRealization :",
    "theorem TerminalPersistenceIndex.ext",
    "def storedIndex",
    "def producedIndex",
    "theorem index_is_produced",
    "apply TerminalPersistenceIndex.ext",
    "exact terminal.rootedTarget.passageExact",
    "exact terminal.targetIsProduced.symm",
    "exact terminal.transported_is_produced",
    "structure PersistenceIndexedBilateralClosureAttemptAt",
    "index : TerminalPersistenceIndex certificate interpretation",
    "(producedIndex certificate interpretation).transported result.attempt",
    "def storedAttempt",
    "def producedAttempt",
    "terminal.index_is_produced ▸ terminal.storedAttempt attempt",
    "let target := certificate.rootedClosurePersistenceTarget history",
    "let terminal := certificate.finalBoundaryClosureObstructionFromPersistence",
    "(terminal.producedAttempt attempt).rejectExplicit",
    "(terminal.producedAttempt attempt).rejectImplicit",
)


class CircularPersistenceViolation(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise CircularPersistenceViolation(message)


def check_source(source: str) -> None:
    require(tuple(imports(source)) == EXPECTED_IMPORTS, "direct imports differ")
    require(source.count("/- AXIOM_AUDIT_BEGIN -/") == 1,
            "expected one AXIOM_AUDIT_BEGIN")
    require(source.count("/- AXIOM_AUDIT_END -/") == 1,
            "expected one AXIOM_AUDIT_END")
    require(source.rstrip().endswith("/- AXIOM_AUDIT_END -/"),
            "AXIOM_AUDIT is not terminal")
    active = lean_code(source)
    for pattern in FORBIDDEN:
        require(re.search(pattern, active) is None,
                "forbidden mechanism matches " + pattern)
    for fragment in REQUIRED:
        require(fragment in active, "missing live authority " + fragment)

    target_block = active.split(
        "theorem RootedClosurePersistenceTarget.target_exact", 1)[1].split(
            "/--\nThe exact terminal product", 1)[0]
    require("target.persistence.targetExact" in target_block,
            "target exactness no longer consumes persistence.targetExact")
    require("target.passageExact" in target_block,
            "target exactness no longer consumes passageExact")

    terminal_block = active.split(
        "def finalBoundaryClosureObstructionFromPersistence", 1)[1].split(
            "/--\nThe explicit terminal closure boundary", 1)[0]
    require("target : RootedClosurePersistenceTarget" in terminal_block,
            "terminal construction accepts a bare or canonical carry")
    require("targetIsProduced := target.target_exact" in terminal_block,
            "terminal certificate does not retain productive exactness")
    require("rootedClosureObstructionAt" not in terminal_block,
            "terminal certificate reconstructs the upstream obstruction")

    produced_block = active.split(
        "theorem transported_is_produced", 1)[1].split(
            "/--\nThe three products", 1)[0]
    require("terminal.transportedFromTarget" in produced_block,
            "produced transport no longer consumes transportedFromTarget")
    require("terminal.targetIsProduced.symm" in produced_block,
            "produced transport no longer consumes targetIsProduced")

    index_block = active.split("theorem index_is_produced", 1)[1].split(
        "/--\nAn attempt indexed", 1)[0]
    require("terminal.rootedTarget.passageExact" in index_block,
            "produced index no longer consumes the proof-relevant passage")
    require("terminal.targetIsProduced.symm" in index_block,
            "produced index no longer consumes the carried target equation")
    require("terminal.transported_is_produced" in index_block,
            "produced index no longer consumes the boundary transport")

    terminal_index_structure = active.split(
        "structure TerminalPersistenceIndex", 1)[1].split(
            "/-- Equality of terminal indices", 1)[0]
    require("private mk ::" in terminal_index_structure,
            "terminal persistence indices can be forged externally")

    indexed_attempt_structure = active.split(
        "structure PersistenceIndexedBilateralClosureAttemptAt", 1)[1].split(
            "namespace PersistenceIndexedBilateralClosureAttemptAt", 1)[0]
    require("private mk ::" in indexed_attempt_structure,
            "persistence-indexed attempts can be forged externally")

    explicit_reject_block = active.split("theorem rejectExplicit", 1)[1].split(
        "/-- Consume the same dependent index", 1)[0]
    implicit_reject_block = active.split("theorem rejectImplicit", 1)[1].split(
        "end PersistenceIndexedBilateralClosureAttemptAt", 1)[0]
    for label, block in (("explicit", explicit_reject_block),
                         ("implicit", implicit_reject_block)):
        require("(producedIndex certificate interpretation)" in block,
                label + " rejection accepts an unproduced index")
        require("{index : TerminalPersistenceIndex" not in block,
                label + " rejection remains polymorphic over stored indices")

    produced_attempt_block = active.split("def producedAttempt", 1)[1].split(
        "end FinalBoundaryClosurePersistence", 1)[0]
    require("terminal.index_is_produced ▸" in produced_attempt_block,
            "attempt index is not transported by the complete produced index")
    require("terminal.storedAttempt attempt" in produced_attempt_block,
            "produced attempt reconstructs an independent boundary value")
    require("PersistenceIndexedBilateralClosureAttemptAt" in produced_attempt_block,
            "produced attempt has lost its proof-relevant persistence index")

    rejection_block = active.split(
        "theorem rejectExplicitAttemptThroughClosurePersistence", 1)[1].split(
            "/--\nConsume the positively stored junction", 1)[0]
    require("finalBoundaryClosureObstructionAt" not in rejection_block,
            "terminal rejection bypasses the persistence certificate")
    require("rejectExplicitWithTransport terminal.transported" not in rejection_block,
            "explicit rejection projects transported without exactness")
    require("rejectImplicitWithTransport terminal.transported" not in rejection_block,
            "implicit rejection projects transported without exactness")


def repository_source() -> str:
    return (ROOT / RELATIVE).read_text(encoding="utf-8")


def check_repository() -> None:
    check_source(repository_source())
    registry = (ROOT / "scripts/expected-failures.tsv").read_text(
        encoding="utf-8")
    for expected_failure in EXPECTED_FAILURES:
        require((ROOT / expected_failure).is_file(),
                "missing expected failure " + expected_failure)
        require(expected_failure + "\t" in registry,
                "expected failure is not inventoried")


class SelfTests(unittest.TestCase):
    def setUp(self) -> None:
        self.source = repository_source()

    def test_live_source(self) -> None:
        check_source(self.source)

    def test_every_authority_is_required(self) -> None:
        for fragment in REQUIRED:
            with self.subTest(fragment=fragment):
                self.assertIn(fragment, self.source)
                mutated = self.source.replace(fragment, "removed_authority")
                with self.assertRaises(CircularPersistenceViolation):
                    check_source(mutated)

    def test_direct_reconstruction_is_rejected(self) -> None:
        mutated = self.source.replace(
            "targetIsProduced := target.target_exact",
            "targetIsProduced := by rfl",
            1)
        with self.assertRaises(CircularPersistenceViolation):
            check_source(mutated)

    def test_terminal_equalities_cannot_be_bypassed(self) -> None:
        for original, replacement in (
            ("terminal.transportedFromTarget", "by rfl"),
            ("terminal.targetIsProduced.symm", "by rfl"),
            ("terminal.rootedTarget.passageExact", "by rfl"),
            ("terminal.transported_is_produced", "by rfl"),
            ("terminal.index_is_produced ▸ terminal.storedAttempt attempt",
             "terminal.storedAttempt attempt"),
        ):
            with self.subTest(original=original):
                mutated = self.source.replace(original, replacement)
                with self.assertRaises(CircularPersistenceViolation):
                    check_source(mutated)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        result = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(SelfTests))
        if not result.wasSuccessful():
            raise CircularPersistenceViolation(
                "CIRCULAR_PERSISTENCE_CONSUMPTION_SELFTEST_FAILED")
        print("CIRCULAR_PERSISTENCE_CONSUMPTION_SELFTEST_OK")
        return
    check_repository()
    print("CIRCULAR_PERSISTENCE_CONSUMPTION_OK modules=1")


if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeError, CircularPersistenceViolation) as error:
        print("CIRCULAR_PERSISTENCE_CONSUMPTION_FAILED: " + str(error),
              file=sys.stderr)
        sys.exit(1)
