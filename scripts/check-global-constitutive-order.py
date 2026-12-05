#!/usr/bin/env python3
"""Validate the constitutive dependency order of every Lean module in the repository."""

from collections import deque
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True

from lean_imports import imports
import stratification_check as base


ROOT = Path(__file__).resolve().parent.parent
BASE_MANIFEST = ROOT / "scripts/stratification.tsv"
ADDITIVE_MANIFEST = ROOT / "scripts/completeness-stratification.tsv"
ADDITIVE_LEVEL = {
    "CompletenessTotalization.SemanticRegime": 0,
    "CompletenessTotalization.ExactLogicalCorrespondence": 1,
    "CompletenessTotalization.RelationalTotalization": 2,
    "CompletenessTotalization.ConstitutedRelationalTotalization": 3,
    "CompletenessTotalization.FoundationalPriority": 4,
    "CompletenessTotalization.RelationalCompletenessContrast": 4,
    "CompletenessTotalization.ConstitutedRelationalCompletenessContrast": 5,
    "CompletenessTotalization": 6,
}
ADDITIVE_TESTS = {
    "CompletenessTotalizationTests.SemanticRegimeRegression",
    "CompletenessTotalizationTests.RelationalTotalizationRegression",
    "CompletenessTotalizationTests.RelationalCompletenessContrastRegression",
    "CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression",
    "CompletenessTotalizationTests.FoundationalPriorityRegression",
    "CompletenessTotalizationTests",
}
ADDITIVE_BASE_IMPORTS = {
    "CompletenessTotalization.FoundationalPriority": {
        "ConstitutiveCircularity.Foundation.ExactFormationProjection",
    },
}
FIRST_ORDER_LEVEL = {
    "FirstOrderCompleteness.Syntax.Signature": 0,
    "FirstOrderCompleteness.Syntax.Term": 1,
    "FirstOrderCompleteness.Syntax.Formula": 2,
    "FirstOrderCompleteness.Syntax.Renaming": 3,
    "FirstOrderCompleteness.Syntax.Substitution": 4,
    "FirstOrderCompleteness.Semantics.Structure": 1,
    "FirstOrderCompleteness.Semantics.Evaluation": 5,
    "FirstOrderCompleteness.Semantics.Consequence": 6,
    "FirstOrderCompleteness.Semantics.Substitution": 7,
    "FirstOrderCompleteness.Derivation.Context": 5,
    "FirstOrderCompleteness.Semantics.Context": 8,
    "FirstOrderCompleteness.Derivation.Calculus": 8,
    "FirstOrderCompleteness.Derivation.Provable": 9,
    "FirstOrderCompleteness": 10,
}
EXTERNAL_CLASSICAL_LEVEL = {
    "ClassicalFirstOrderCompleteness.Soundness": 0,
    "ClassicalFirstOrderCompleteness.FoundationCompleteness": 0,
    "ClassicalFirstOrderCompleteness.GodelContrast": 1,
    "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast": 2,
    "ClassicalFirstOrderCompleteness.Regression": 3,
    "ClassicalFirstOrderCompleteness": 4,
}
EXTERNAL_CLASSICAL_PREFIX = (
    "case-studies/classical-first-order-completeness/adapter/"
)


class GlobalOrderError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise GlobalOrderError(message)


def read_base_layers() -> dict[str, str]:
    layers: dict[str, str] = {}
    for number, raw in enumerate(
        BASE_MANIFEST.read_text(encoding="utf-8-sig").splitlines(), 1
    ):
        if not raw or raw.startswith("#"):
            continue
        parts = raw.split("\t")
        require(len(parts) == 4, f"{BASE_MANIFEST}:{number}: malformed entry")
        module, layer, status, responsibility = parts
        require(status == "enforced" and responsibility.strip(), f"{BASE_MANIFEST}:{number}: inactive entry")
        require(module not in layers, f"{BASE_MANIFEST}:{number}: duplicate {module}")
        layers[module] = layer
    return layers


def check_additive_manifest() -> None:
    expected = {
        **{module: f"RELATIONAL_{level}" for module, level in ADDITIVE_LEVEL.items()},
        **{module: "RELATIONAL_TEST" for module in ADDITIVE_TESTS},
        **{module: f"FIRST_ORDER_{level}" for module, level in FIRST_ORDER_LEVEL.items()},
        **{module: f"EXTERNAL_{level}" for module, level in EXTERNAL_CLASSICAL_LEVEL.items()},
    }
    actual: dict[str, str] = {}
    for number, raw in enumerate(
        ADDITIVE_MANIFEST.read_text(encoding="utf-8-sig").splitlines(), 1
    ):
        if not raw or raw.startswith("#"):
            continue
        parts = raw.split("\t")
        require(len(parts) == 4, f"{ADDITIVE_MANIFEST}:{number}: malformed entry")
        module, layer, status, responsibility = parts
        require(module not in actual, f"{ADDITIVE_MANIFEST}:{number}: duplicate {module}")
        require(status == "enforced" and responsibility.strip(),
                f"{ADDITIVE_MANIFEST}:{number}: inactive entry")
        actual[module] = layer
    require(actual == expected, "additive stratification manifest differs from code")


def listed_lean_files() -> list[Path]:
    result = subprocess.run(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.lean"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    )
    return sorted(ROOT / relative for relative in result.stdout.splitlines() if (ROOT / relative).is_file())


def module_name(path: Path) -> str:
    relative = path.relative_to(ROOT).as_posix()
    adapter_prefix = "case-studies/con-leche/adapter/"
    if relative.startswith(adapter_prefix):
        return path.stem
    if relative.startswith(EXTERNAL_CLASSICAL_PREFIX):
        return Path(relative[len(EXTERNAL_CLASSICAL_PREFIX):]).with_suffix(
            ""
        ).as_posix().replace("/", ".")
    return Path(relative).with_suffix("").as_posix().replace("/", ".")


def classify(module: str, base_layers: dict[str, str]) -> str:
    if module in ADDITIVE_LEVEL:
        return "ADDITIVE"
    if module in ADDITIVE_TESTS:
        return "ADDITIVE_TEST"
    if module in FIRST_ORDER_LEVEL:
        return "FIRST_ORDER"
    if module in EXTERNAL_CLASSICAL_LEVEL:
        return "EXTERNAL_CLASSICAL"
    if module in base_layers:
        return "BASE"
    if module == "Tests" or module.startswith("Tests."):
        return "TEST"
    if module.startswith("ConLeche"):
        return "ADAPTER"
    raise GlobalOrderError(f"unclassified Lean module: {module}")


def build_graph(files: dict[str, Path]) -> tuple[dict[str, list[str]], dict[str, list[str]]]:
    local_edges: dict[str, list[str]] = {}
    direct_all: dict[str, list[str]] = {}
    for module, path in files.items():
        direct = imports(path.read_text(encoding="utf-8-sig"))
        direct_all[module] = direct
        local_edges[module] = [dependency for dependency in direct if dependency in files]
    return local_edges, direct_all


def transitive_closure(graph: dict[str, list[str]]) -> dict[str, set[str]]:
    closures: dict[str, set[str]] = {}
    for start in graph:
        seen: set[str] = set()
        queue = deque([start])
        while queue:
            current = queue.popleft()
            for dependency in graph[current]:
                if dependency == start:
                    raise GlobalOrderError(f"dependency cycle reaches {start}")
                if dependency not in seen:
                    seen.add(dependency)
                    queue.append(dependency)
        closures[start] = seen
    return closures


def validate_direct_import_order(
    graph: dict[str, list[str]],
    direct_all: dict[str, list[str]],
    closures: dict[str, set[str]],
    categories: dict[str, str] | None = None,
) -> None:
    for module, direct in direct_all.items():
        # The separately checked ConLeche adapter retains its pinned external
        # headers.  Production modules and every local test header obey the
        # same direct-import linearization rule.
        if categories is not None and categories[module] == "ADAPTER":
            continue
        local = [dependency for dependency in direct if dependency in graph]
        for index, dependency in enumerate(local):
            for later in local[index + 1 :]:
                require(
                    later not in closures[dependency],
                    f"direct imports are reversed: {module}: {dependency} appears before its dependency {later}",
                )


def validate_edges(
    graph: dict[str, list[str]],
    categories: dict[str, str],
    base_layers: dict[str, str],
) -> None:
    for module, dependencies in graph.items():
        category = categories[module]
        for dependency in dependencies:
            dependency_category = categories[dependency]
            if category == "BASE":
                require(
                    dependency_category == "BASE",
                    f"historical module imports a later branch: {module} -> {dependency}",
                )
                module_layer = base_layers[module]
                dependency_layer = base_layers[dependency]
                require(
                    dependency_layer in base.ALLOWED[module_layer],
                    f"forbidden historical layer edge: {module} ({module_layer}) -> {dependency} ({dependency_layer})",
                )
            elif category == "ADDITIVE":
                if dependency_category == "BASE":
                    require(
                        dependency in ADDITIVE_BASE_IMPORTS.get(module, set()),
                        "additive production imports an undeclared base resource: "
                        f"{module} -> {dependency}",
                    )
                else:
                    require(
                        dependency_category == "ADDITIVE",
                        f"additive production imports another regime: {module} -> {dependency}",
                    )
                    require(
                        ADDITIVE_LEVEL[dependency] < ADDITIVE_LEVEL[module],
                        f"additive downstream dependency rises into {module}: {dependency}",
                    )
            elif category == "TEST":
                require(
                    dependency_category in {"BASE", "TEST"},
                    f"historical test imports foreign branch: {module} -> {dependency}",
                )
            elif category == "ADDITIVE_TEST":
                require(
                    dependency_category in {"ADDITIVE", "ADDITIVE_TEST"},
                    f"additive test imports foreign branch: {module} -> {dependency}",
                )
            elif category == "FIRST_ORDER":
                require(
                    dependency_category == "FIRST_ORDER",
                    f"first-order core imports another regime: {module} -> {dependency}",
                )
                require(
                    FIRST_ORDER_LEVEL[dependency] < FIRST_ORDER_LEVEL[module],
                    f"first-order downstream dependency rises into {module}: {dependency}",
                )
            elif category == "ADAPTER":
                require(
                    dependency_category in {"BASE", "ADAPTER"},
                    f"external adapter imports foreign branch: {module} -> {dependency}",
                )
            elif category == "EXTERNAL_CLASSICAL":
                require(
                    dependency_category in {
                        "BASE", "ADDITIVE", "FIRST_ORDER", "EXTERNAL_CLASSICAL"
                    },
                    "classical completeness adapter imports a forbidden branch: "
                    f"{module} -> {dependency}",
                )
                if dependency_category == "EXTERNAL_CLASSICAL":
                    require(
                        EXTERNAL_CLASSICAL_LEVEL[dependency] <
                        EXTERNAL_CLASSICAL_LEVEL[module],
                        "classical completeness dependency rises upstream: "
                        f"{module} -> {dependency}",
                    )


def validate_inventory(files: dict[str, Path], categories: dict[str, str], base_layers: dict[str, str]) -> None:
    present_base = {module for module, category in categories.items() if category == "BASE"}
    expected_base = set(base_layers) - set(ADDITIVE_LEVEL) - ADDITIVE_TESTS
    require(
        present_base == expected_base,
        "historical manifest/source mismatch: "
        f"missing={sorted(expected_base - present_base)!r} "
        f"extra={sorted(present_base - expected_base)!r}",
    )
    require(
        {module for module, category in categories.items() if category == "ADDITIVE"}
        == set(ADDITIVE_LEVEL),
        "additive production inventory mismatch",
    )
    require(
        {module for module, category in categories.items() if category == "ADDITIVE_TEST"}
        == ADDITIVE_TESTS,
        "additive test inventory mismatch",
    )
    require(
        {module for module, category in categories.items()
         if category == "EXTERNAL_CLASSICAL"}
        == set(EXTERNAL_CLASSICAL_LEVEL),
        "external classical completeness inventory mismatch",
    )
    require(
        {module for module, category in categories.items()
         if category == "FIRST_ORDER"}
        == set(FIRST_ORDER_LEVEL),
        "first-order inventory mismatch",
    )
    require(len(files) == len(categories), "not every Lean file was classified")


def self_test() -> None:
    graph = {"Earlier": [], "Later": ["Earlier"]}
    closures = transitive_closure(graph)
    validate_direct_import_order(graph, {"Earlier": [], "Later": ["Earlier"]}, closures)
    test_graph = {
        "Earlier": [],
        "LaterDependency": ["Earlier"],
        "TestHeader": ["LaterDependency", "Earlier"],
    }
    test_closures = transitive_closure(test_graph)
    try:
        validate_direct_import_order(
            test_graph,
            test_graph,
            test_closures,
            {"Earlier": "BASE", "LaterDependency": "BASE", "TestHeader": "TEST"},
        )
    except GlobalOrderError:
        pass
    else:
        raise GlobalOrderError("self-test accepted a reversed local test header")
    try:
        transitive_closure({"Earlier": ["Later"], "Later": ["Earlier"]})
    except GlobalOrderError:
        pass
    else:
        raise GlobalOrderError("self-test accepted a cycle")
    print("GLOBAL_CONSTITUTIVE_ORDER_SELFTEST_OK")


def main() -> None:
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    require(not sys.argv[1:], "usage: check-global-constitutive-order.py [--self-test]")
    check_additive_manifest()
    base_layers = read_base_layers()
    paths = listed_lean_files()
    files: dict[str, Path] = {}
    for path in paths:
        module = module_name(path)
        require(module not in files, f"duplicate module identity: {module}")
        files[module] = path
    categories = {module: classify(module, base_layers) for module in files}
    graph, direct_all = build_graph(files)
    closures = transitive_closure(graph)
    validate_inventory(files, categories, base_layers)
    validate_edges(graph, categories, base_layers)
    validate_direct_import_order(graph, direct_all, closures, categories)
    print(
        "GLOBAL_CONSTITUTIVE_ORDER_OK "
        f"modules={len(files)} edges={sum(len(value) for value in graph.values())} "
        "testHeaders=checked"
    )


if __name__ == "__main__":
    try:
        main()
    except (GlobalOrderError, OSError, UnicodeError, ValueError, subprocess.SubprocessError) as error:
        print("GLOBAL_CONSTITUTIVE_ORDER_FAILED: " + str(error), file=sys.stderr)
        raise SystemExit(1)
