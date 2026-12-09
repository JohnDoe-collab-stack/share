#!/usr/bin/env python3
"""Validate the exact public Lean scope and its constitutive import order."""

from __future__ import annotations

import argparse
from collections import deque
import hashlib
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

from lean_imports import imports


ROOT = Path(__file__).resolve().parent.parent
ADAPTER_PREFIX = "case-studies/classical-first-order-completeness/adapter/"
EXTERNAL_EXACT = {"Init", "Init.Omega", "Lean"}
EXTERNAL_PREFIXES = ("Foundation.",)
FORBIDDEN_PATH_PARTS = {
    "SAT",
    "Collatz",
    "ConLeche",
    "Experimental",
    "Examples",
}
FIXED_ROOTS = {
    "ConstitutiveCircularity",
    "ConstitutiveCircularity.Examples.Latent",
    "ConstitutiveCircularity.Instances.Godel",
    "ConstitutiveCircularity.Instances.Godel.Bilateral",
    "CompletenessTotalization",
    "CompletenessTotalizationTests",
    "FirstOrderCompleteness",
    "ClassicalFirstOrderCompleteness",
}
EXPECTED_DOCUMENTS = {
    "docs/exactitude-completude-totalisation.fr.md",
    "docs/exactness-completeness-totalization.en.md",
    "docs/latent/alignement-constitutif-exact.fr.md",
    "docs/latent/alignement-constitutif-exact.fr.pdf",
    "docs/latent/audit-alignement-constitutif-exact/rapport-readback.fr.md",
    "docs/latent/comparaison-alignement-constitutif-exact-etat-art.fr.md",
    "docs/latent/constitutive-latent-theory-audited.en.pdf",
    "docs/latent/constitutive-latent-theory-standalone.en.md",
    "docs/latent/exact-constitutive-alignment.en.md",
    "docs/latent/exact-constitutive-alignment.en.pdf",
    "docs/latent/theorie-constitutive-du-latent-auditee.pdf",
    "docs/latent/theorie-constitutive-du-latent-autonome.fr.md",
}
EXPECTED_DOCUMENT_SHA256 = {
    "docs/latent/alignement-constitutif-exact.fr.pdf":
        "79deb3c325e7e9853b9027161a01966d023bdceaf950d15ec39393d5b52eef67",
    "docs/latent/constitutive-latent-theory-audited.en.pdf":
        "e7ec4326771289148ecd9468c1b6891dd74b3256c2a505cb870c0799bcbcc505",
    "docs/latent/exact-constitutive-alignment.en.pdf":
        "050acfccde90636e0f1df7e24bc8245e838788ca01268defc5e040dad30755cd",
    "docs/latent/theorie-constitutive-du-latent-auditee.pdf":
        "f6e8bc6f6553236ae00ac0cd2fd55ce03298e9c5274065ad3c68a60966947ce4",
}
EXPECTED_FOUNDATION_DOCUMENTS = {
    "fondation.md",
    "foundation.md",
}
ALLOWED_EXAMPLE_ROOT = "ConstitutiveCircularity.Examples.Latent"
EXPECTED_COMMON_FAILURES = {
    "Tests/Common/ExpectedFailure/"
    "BareClosureObstructionCannotSupplyProducedBoundaryAttempt.lean.fail",
    "Tests/Common/ExpectedFailure/"
    "StoredPassageCannotMasqueradeAsProducedHistory.lean.fail",
    "Tests/Common/ExpectedFailure/"
    "ProducedBoundaryAttemptCannotBeForged.lean.fail",
    "Tests/Common/ExpectedFailure/"
    "StoredBoundaryAttemptCannotReachProducedRejection.lean.fail",
}


class ScopeError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ScopeError(message)


def lean_files() -> list[Path]:
    return sorted(
        path
        for path in ROOT.rglob("*.lean")
        if ".git" not in path.parts and ".lake" not in path.parts
    )


def expected_failure_files() -> list[Path]:
    return sorted(
        path
        for path in ROOT.rglob("*.lean.fail")
        if ".git" not in path.parts and ".lake" not in path.parts
    )


def module_name(path: Path) -> str:
    relative = path.relative_to(ROOT).as_posix()
    if relative.startswith(ADAPTER_PREFIX):
        relative = relative[len(ADAPTER_PREFIX):]
    return Path(relative).with_suffix("").as_posix().replace("/", ".")


def module_inventory() -> dict[str, Path]:
    inventory: dict[str, Path] = {}
    for path in lean_files():
        module = module_name(path)
        require(module not in inventory, f"duplicate module {module}")
        inventory[module] = path
    return inventory


def is_external(module: str) -> bool:
    return module in EXTERNAL_EXACT or module.startswith(EXTERNAL_PREFIXES)


def is_allowed_example(module: str) -> bool:
    return module == ALLOWED_EXAMPLE_ROOT or module.startswith(
        ALLOWED_EXAMPLE_ROOT + "."
    )


def test_roots(inventory: dict[str, Path]) -> set[str]:
    return {
        module
        for module in inventory
        if module.startswith("Tests.Godel.")
    }


def build_graph(
    inventory: dict[str, Path],
) -> tuple[dict[str, list[str]], dict[str, list[str]]]:
    local: dict[str, list[str]] = {}
    direct: dict[str, list[str]] = {}
    for module, path in inventory.items():
        header = imports(path.read_text(encoding="utf-8-sig"))
        direct[module] = header
        local[module] = []
        for dependency in header:
            if dependency in inventory:
                local[module].append(dependency)
            else:
                require(
                    is_external(dependency),
                    f"{module}: unresolved or excluded import {dependency}",
                )
    return local, direct


def transitive_closure(graph: dict[str, list[str]]) -> dict[str, set[str]]:
    closure: dict[str, set[str]] = {}
    for start in graph:
        reached: set[str] = set()
        queue = deque([start])
        while queue:
            current = queue.popleft()
            for dependency in graph[current]:
                require(
                    dependency != start,
                    f"dependency cycle reaches {start}",
                )
                if dependency not in reached:
                    reached.add(dependency)
                    queue.append(dependency)
        closure[start] = reached
    return closure


def check_direct_import_order(
    direct: dict[str, list[str]],
    closure: dict[str, set[str]],
    inventory: dict[str, Path],
) -> None:
    for module, dependencies in direct.items():
        local_dependencies = [d for d in dependencies if d in inventory]
        for earlier_index, earlier in enumerate(local_dependencies):
            for later in local_dependencies[earlier_index + 1:]:
                require(
                    later not in closure[earlier],
                    f"{module}: {later} must precede dependent import {earlier}",
                )


def check_expected_failures(
    inventory: dict[str, Path],
    closure: dict[str, set[str]],
) -> int:
    fixtures = expected_failure_files()
    for path in fixtures:
        relative = path.relative_to(ROOT).as_posix()
        require(
            relative.startswith("Tests/Godel/ExpectedFailure/") or
            relative in EXPECTED_COMMON_FAILURES,
            f"expected-failure fixture outside public scope: {relative}",
        )
        dependencies = imports(path.read_text(encoding="utf-8-sig"))
        local_dependencies: list[str] = []
        for dependency in dependencies:
            if dependency in inventory:
                local_dependencies.append(dependency)
            else:
                require(
                    is_external(dependency),
                    f"{relative}: unresolved or excluded import {dependency}",
                )
        for earlier_index, earlier in enumerate(local_dependencies):
            for later in local_dependencies[earlier_index + 1:]:
                require(
                    later not in closure[earlier],
                    f"{relative}: {later} must precede dependent import {earlier}",
                )
    return len(fixtures)


def check_document_scope() -> None:
    actual = {
        path.relative_to(ROOT).as_posix()
        for path in (ROOT / "docs").rglob("*")
        if path.is_file()
    }
    require(
        actual == EXPECTED_DOCUMENTS,
        "public document scope differs: "
        f"missing={sorted(EXPECTED_DOCUMENTS - actual)} "
        f"extra={sorted(actual - EXPECTED_DOCUMENTS)}",
    )
    for relative, expected in EXPECTED_DOCUMENT_SHA256.items():
        actual_hash = hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()
        require(
            actual_hash == expected,
            f"public document hash differs: {relative}",
        )
    missing_foundation = {
        path for path in EXPECTED_FOUNDATION_DOCUMENTS if not (ROOT / path).is_file()
    }
    require(
        not missing_foundation,
        f"missing root foundational documents: {sorted(missing_foundation)}",
    )


def check_paths(inventory: dict[str, Path]) -> None:
    for module, path in inventory.items():
        relative = path.relative_to(ROOT).as_posix()
        parts = set(path.relative_to(ROOT).parts)
        forbidden = sorted(parts & FORBIDDEN_PATH_PARTS)
        if "Examples" in forbidden:
            require(
                is_allowed_example(module),
                f"foreign example in public scope: {module}",
            )
            forbidden.remove("Examples")
        require(not forbidden, f"forbidden public path {relative}: {forbidden}")
        if module.startswith("ConstitutiveCircularity.Instances."):
            require(
                module == "ConstitutiveCircularity.Instances.Godel"
                or module.startswith("ConstitutiveCircularity.Instances.Godel."),
                f"foreign instance in public scope: {module}",
            )


def check_adapter_boundary(graph: dict[str, list[str]]) -> None:
    adapter = "ClassicalFirstOrderCompleteness"
    for module, dependencies in graph.items():
        if module == adapter or module.startswith(adapter + "."):
            continue
        for dependency in dependencies:
            require(
                dependency != adapter and not dependency.startswith(adapter + "."),
                f"autonomous module imports classical boundary: {module} -> {dependency}",
            )


def check_reachability(
    inventory: dict[str, Path],
    closure: dict[str, set[str]],
) -> set[str]:
    roots = FIXED_ROOTS | test_roots(inventory)
    missing_roots = sorted(roots - inventory.keys())
    require(not missing_roots, f"missing public roots: {missing_roots}")
    reached = set(roots)
    for root in roots:
        reached.update(closure[root])
    unreachable = sorted(inventory.keys() - reached)
    require(not unreachable, f"Lean modules outside public roots: {unreachable}")
    return roots


def check() -> None:
    inventory = module_inventory()
    check_paths(inventory)
    graph, direct = build_graph(inventory)
    closure = transitive_closure(graph)
    check_direct_import_order(direct, closure, inventory)
    fixture_count = check_expected_failures(inventory, closure)
    check_document_scope()
    check_adapter_boundary(graph)
    roots = check_reachability(inventory, closure)
    generic = {
        module
        for module in inventory
        if module.startswith("ConstitutiveCircularity.")
        and not module.startswith("ConstitutiveCircularity.Instances.")
    }
    godel = {
        module
        for module in inventory
        if module == "ConstitutiveCircularity.Instances.Godel"
        or module.startswith("ConstitutiveCircularity.Instances.Godel.")
    }
    print(
        "PUBLIC_SCOPE_OK "
        f"modules={len(inventory)} roots={len(roots)} "
        f"generic={len(generic)} godel={len(godel)} "
        f"expectedFailures={fixture_count} documents={len(EXPECTED_DOCUMENTS)} "
        f"documentHashes={len(EXPECTED_DOCUMENT_SHA256)} "
        f"foundationDocuments={len(EXPECTED_FOUNDATION_DOCUMENTS)} "
        "foreignInstances=0 cycles=0 directOrder=valid"
    )


class SelfTests(unittest.TestCase):
    def test_cycle_is_rejected(self) -> None:
        with self.assertRaises(ScopeError):
            transitive_closure({"A": ["B"], "B": ["A"]})

    def test_acyclic_closure_is_exact(self) -> None:
        closure = transitive_closure({"A": ["B"], "B": ["C"], "C": []})
        self.assertEqual(closure["A"], {"B", "C"})

    def test_external_authorities_are_explicit(self) -> None:
        self.assertTrue(is_external("Init.Omega"))
        self.assertTrue(is_external("Foundation.FirstOrder.Completeness.CounterModel"))
        self.assertFalse(is_external("ConstitutiveCircularity.Instances.SAT"))

    def test_only_latent_examples_are_public(self) -> None:
        self.assertTrue(is_allowed_example("ConstitutiveCircularity.Examples.Latent"))
        self.assertTrue(
            is_allowed_example("ConstitutiveCircularity.Examples.Latent.FiniteAlignment")
        )
        self.assertFalse(is_allowed_example("ConstitutiveCircularity.Examples.Basic"))
        self.assertFalse(
            is_allowed_example("ConstitutiveCircularity.Examples.LatentOther")
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        result = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(SelfTests)
        )
        require(result.wasSuccessful(), "PUBLIC_SCOPE_SELF_TEST_FAILED")
        print("PUBLIC_SCOPE_SELF_TEST_OK")
        return
    check()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ScopeError, UnicodeError, ValueError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
