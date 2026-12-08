#!/usr/bin/env python3
"""Verify that the source tree and the local Lean dependency graph agree."""

from __future__ import annotations

import argparse
from collections import deque
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from lean_imports import imports

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "scripts/stratification.tsv"

COMMON = {
    "FOUNDATION", "THEORY", "RECONSTRUCTIVE_REFERENCE_RAW",
    "RECONSTRUCTIVE_REFERENCE_ADAPTER", "RECONSTRUCTIVE_REFERENCE_ANALYSIS",
    "REFERENCE_RAW", "RESOURCES", "SEMANTICS",
    "RELATION", "EXECUTION", "RUNTIME", "SEARCH", "GROUPING",
    "CONTINUATION", "LATENT", "THEORYBRIDGE", "REFERENCE_ADAPTER",
    "REFERENCE_ANALYSIS", "REFERENCE_APPLICATION", "SEGMENTED", "PERIMETER",
    "SPECIFICATION", "INTERPRETATION", "MEASURE",
}
INSTANCES = {"GODEL", "SAT", "COLLATZ"}
LAYERS = [
    "FOUNDATION", "THEORY", "RECONSTRUCTIVE_REFERENCE_RAW",
    "RECONSTRUCTIVE_REFERENCE_ADAPTER", "RECONSTRUCTIVE_REFERENCE_ANALYSIS",
    "REFERENCE_RAW", "RESOURCES", "SEMANTICS",
    "RELATION", "EXECUTION", "RUNTIME", "SEARCH", "GROUPING",
    "CONTINUATION", "LATENT", "THEORYBRIDGE", "REFERENCE_ADAPTER",
    "REFERENCE_ANALYSIS", "REFERENCE_APPLICATION", "SEGMENTED", "PERIMETER",
    "SPECIFICATION", "INTERPRETATION", "MEASURE", "INTEGRATION", "ROOT",
    "GODEL", "SAT", "COLLATZ", "FACADE", "COMPATIBILITY", "EXAMPLE",
    "EXPERIMENTAL", "HISTORICAL",
]

ALLOWED = {
    "FOUNDATION": {"FOUNDATION"},
    "THEORY": {"FOUNDATION", "THEORY"},
    "RECONSTRUCTIVE_REFERENCE_RAW": {"RECONSTRUCTIVE_REFERENCE_RAW"},
    "RECONSTRUCTIVE_REFERENCE_ADAPTER": {
        "FOUNDATION", "THEORY", "RECONSTRUCTIVE_REFERENCE_RAW",
        "RECONSTRUCTIVE_REFERENCE_ADAPTER",
    },
    "RECONSTRUCTIVE_REFERENCE_ANALYSIS": {
        "FOUNDATION", "THEORY", "RECONSTRUCTIVE_REFERENCE_RAW",
        "RECONSTRUCTIVE_REFERENCE_ADAPTER",
        "RECONSTRUCTIVE_REFERENCE_ANALYSIS",
    },
    "REFERENCE_RAW": {"FOUNDATION", "REFERENCE_RAW"},
    "RESOURCES": {"RESOURCES"},
    "SEMANTICS": set(),
    "RELATION": {"FOUNDATION", "RELATION"},
    "EXECUTION": {"EXECUTION"},
    "RUNTIME": {"FOUNDATION", "EXECUTION", "RUNTIME"},
    "SEARCH": {"FOUNDATION", "SEARCH"},
    "GROUPING": {"FOUNDATION", "RELATION", "RUNTIME", "SEARCH",
                 "SEMANTICS", "GROUPING"},
    "CONTINUATION": {"FOUNDATION", "RELATION", "GROUPING", "CONTINUATION"},
    "LATENT": {"FOUNDATION", "CONTINUATION", "LATENT"},
    "THEORYBRIDGE": {
        "FOUNDATION", "THEORY", "RESOURCES", "SEMANTICS", "RELATION",
        "EXECUTION", "RUNTIME", "SEARCH", "GROUPING", "CONTINUATION",
        "THEORYBRIDGE",
    },
    "REFERENCE_ADAPTER": {
        "FOUNDATION", "THEORY", "REFERENCE_RAW", "REFERENCE_ADAPTER",
    },
    "REFERENCE_ANALYSIS": {
        "FOUNDATION", "THEORY", "REFERENCE_RAW", "REFERENCE_ADAPTER",
        "REFERENCE_ANALYSIS",
    },
    "REFERENCE_APPLICATION": {
        "FOUNDATION", "THEORY", "REFERENCE_RAW", "RESOURCES", "SEMANTICS",
        "RELATION", "EXECUTION", "RUNTIME", "SEARCH", "GROUPING",
        "CONTINUATION", "THEORYBRIDGE", "REFERENCE_ADAPTER",
        "REFERENCE_ANALYSIS", "REFERENCE_APPLICATION",
    },
    "SEGMENTED": {"FOUNDATION", "SEGMENTED"},
    "PERIMETER": {"FOUNDATION", "SEGMENTED", "RUNTIME", "GROUPING",
                  "PERIMETER"},
    "SPECIFICATION": {"PERIMETER", "SPECIFICATION"},
    "INTERPRETATION": {"FOUNDATION", "SEGMENTED", "PERIMETER",
                       "SPECIFICATION", "INTERPRETATION"},
    "MEASURE": {"FOUNDATION", "SEARCH", "PERIMETER", "MEASURE"},
    "INTEGRATION": COMMON | {"INTEGRATION"},
    "ROOT": COMMON | {"INTEGRATION"},
    "GODEL": COMMON | {"GODEL"},
    "SAT": COMMON | {"SAT"},
    "COLLATZ": COMMON | {"COLLATZ"},
    "FACADE": COMMON | {"FACADE"},
    "COMPATIBILITY": COMMON | {"FACADE", "COMPATIBILITY"},
    "EXAMPLE": COMMON | INSTANCES | {"EXAMPLE"},
    "EXPERIMENTAL": COMMON | INSTANCES | {"EXAMPLE", "EXPERIMENTAL"},
    "HISTORICAL": {"HISTORICAL"},
}

ROOTS = {
    "common": ("ConstitutiveCircularity", COMMON | {"INTEGRATION", "ROOT"}, None),
    "latent-example": (
        "ConstitutiveCircularity.Examples.Latent", {"EXAMPLE"}, None),
    "godel": ("ConstitutiveCircularity.Instances.Godel.Bilateral", {"GODEL"}, None),
}


class StratificationError(ValueError):
    pass


def module_of(path: Path) -> str:
    return path.with_suffix("").as_posix().replace("/", ".")


def layer_of(module: str) -> str:
    if module == "ConstitutiveCircularity":
        return "ROOT"
    if module.startswith("Historical."):
        return "HISTORICAL"
    prefix = "ConstitutiveCircularity."
    if not module.startswith(prefix):
        raise StratificationError(f"unclassified production namespace: {module}")
    parts = module[len(prefix):].split(".")
    if parts[0] == "Instances":
        if len(parts) < 2 or parts[1] not in ("Godel", "SAT", "Collatz"):
            raise StratificationError(f"unknown instance namespace: {module}")
        return parts[1].upper()
    if parts[0] == "Reference":
        if len(parts) >= 2 and parts[1] == "ReconstructiveCoinductive":
            if len(parts) == 2:
                return "RECONSTRUCTIVE_REFERENCE_ANALYSIS"
            if len(parts) != 3:
                raise StratificationError(
                    f"unknown coinductive reference namespace: {module}")
            if parts[2] in {
                    "Signature", "FormerRegime", "ScopedSyntax", "Context",
                    "Substitution", "BaseEmbedding", "RawJudgment",
                    "RawSyntax", "RawRuleCode", "RawDerivation",
            }:
                return "RECONSTRUCTIVE_REFERENCE_RAW"
            if parts[2] in {
                    "Adapter", "RuleAdapter", "Readback",
                    "BaseEmbeddingCompatibility", "StructuralCompatibility",
                    "DerivationAdapter", "CheckerComparison",
                    "DerivationRoundTrip",
            }:
                return "RECONSTRUCTIVE_REFERENCE_ADAPTER"
            if parts[2] == "Comparison":
                return "RECONSTRUCTIVE_REFERENCE_ANALYSIS"
            raise StratificationError(
                f"unknown coinductive reference authority: {module}")
        if len(parts) >= 2 and parts[1] == "ReconstructiveDependent":
            if len(parts) == 2:
                return "RECONSTRUCTIVE_REFERENCE_ANALYSIS"
            if len(parts) != 3:
                raise StratificationError(
                    f"unknown reconstructive reference namespace: {module}")
            if parts[2] in {
                    "RawSignature", "ScopedSyntax", "Context", "Substitution",
                    "RawJudgment", "RawSyntax", "RawRuleCode", "RawDerivation",
            }:
                return "RECONSTRUCTIVE_REFERENCE_RAW"
            if parts[2] in {
                    "Adapter", "RuleAdapter", "Readback",
                    "StructuralCompatibility", "DerivationAdapter",
                    "CheckerComparison", "DerivationRoundTrip",
            }:
                return "RECONSTRUCTIVE_REFERENCE_ADAPTER"
            if parts[2] in {"Comparison", "Nontriviality"}:
                return "RECONSTRUCTIVE_REFERENCE_ANALYSIS"
            raise StratificationError(
                f"unknown reconstructive reference authority: {module}")
        if len(parts) != 3 or parts[1] != "FinitaryDependent":
            raise StratificationError(f"unknown reference namespace: {module}")
        if parts[2] in {"RawSyntax", "AlphaEquivalence", "RawJudgment",
                        "RawDerivation"}:
            return "REFERENCE_RAW"
        if parts[2] == "Adapter":
            return "REFERENCE_ADAPTER"
        if parts[2] in {"Comparison", "Nontriviality"}:
            return "REFERENCE_ANALYSIS"
        if parts[2] in {
                "ClosedBetaHistory",
                "ClosedBetaNodes",
                "ProducedSeparation",
                "ExecutableClosedBetaNodes",
                "ExecutableClosedBetaIndicator",
                "ExecutableClosedBetaModel",
                "ExecutableClosedBetaEnvironment",
                "ExecutableClosedBetaScope",
                "ExecutableClosedBetaSourceConfiguration",
                "ExecutableClosedBetaTargetConfiguration",
                "ExecutableClosedBetaSourceExact",
                "ExecutableClosedBetaTargetExact",
                "ExecutableClosedBetaContextExact",
                "ExecutableClosedBetaEnvironmentExact",
                "ExecutableClosedBetaCertification",
                "ExecutableClosedBeta",
        }:
            return "REFERENCE_APPLICATION"
        raise StratificationError(f"unknown reference authority: {module}")
    mapping = {
        "Foundation": "FOUNDATION", "Resources": "RESOURCES",
        "Theory": "THEORY", "TheoryBridge": "THEORYBRIDGE",
        "Semantics": "SEMANTICS", "Relation": "RELATION",
        "Execution": "EXECUTION", "Runtime": "RUNTIME",
        "Search": "SEARCH", "Grouping": "GROUPING",
        "Continuation": "CONTINUATION", "Latent": "LATENT",
        "Segmented": "SEGMENTED",
        "Perimeter": "PERIMETER", "Specification": "SPECIFICATION",
        "Interpretation": "INTERPRETATION", "Measure": "MEASURE",
        "Integration": "INTEGRATION",
        "Facades": "FACADE", "Compatibility": "COMPATIBILITY",
        "Examples": "EXAMPLE", "Experimental": "EXPERIMENTAL",
    }
    try:
        return mapping[parts[0]]
    except KeyError as error:
        raise StratificationError(f"unknown source layer: {module}") from error


def source_files() -> dict[str, Path]:
    listed = subprocess.run(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard",
         "--", "*.lean"], cwd=ROOT, capture_output=True, encoding="utf-8",
        check=True).stdout.splitlines()
    result = {}
    for relative in listed:
        normalized = relative.replace("\\", "/")
        if (normalized.startswith("Tests/") or
                normalized.startswith("case-studies/con-leche/adapter/") or
                normalized == "CompletenessTotalization.lean" or
                normalized.startswith("CompletenessTotalization/") or
                normalized == "CompletenessTotalizationTests.lean" or
                normalized.startswith("CompletenessTotalizationTests/") or
                normalized == "FirstOrderCompleteness.lean" or
                normalized.startswith("FirstOrderCompleteness/") or
                normalized.startswith(
                    "case-studies/classical-first-order-completeness/adapter/")):
            continue
        path = ROOT / relative
        if not path.is_file():
            continue
        result[module_of(Path(normalized))] = path
    return result


def graph(files: dict[str, Path]) -> dict[str, list[str]]:
    result = {}
    for module, path in files.items():
        direct = imports(path.read_text(encoding="utf-8-sig"))
        for dependency in direct:
            if dependency == "Tests" or dependency.startswith("Tests."):
                raise StratificationError(
                    f"production module imports a test: {module} -> {dependency}")
        result[module] = [dependency for dependency in direct if dependency in files]
    return result


def topological_by_layer(files: dict[str, Path], edges: dict[str, list[str]]) -> list[str]:
    ordered = []
    for layer in LAYERS:
        members = sorted(module for module in files if layer_of(module) == layer)
        pending = set(members)
        while pending:
            ready = sorted(module for module in pending
                           if all(dependency not in pending for dependency in edges[module]
                                  if layer_of(dependency) == layer))
            if not ready:
                raise StratificationError(
                    f"cycle inside {layer}: {', '.join(sorted(pending))}")
            ordered.extend(ready)
            pending.difference_update(ready)
    return ordered


def read_manifest() -> tuple[list[str], dict[str, str]]:
    order, layers = [], {}
    for number, raw in enumerate(MANIFEST.read_text(encoding="utf-8-sig").splitlines(), 1):
        if not raw or raw.startswith("#"):
            continue
        parts = raw.split("\t")
        if len(parts) != 4:
            raise StratificationError(f"{MANIFEST}:{number}: expected four fields")
        module, layer, status, responsibility = parts
        if module in layers:
            raise StratificationError(f"{MANIFEST}:{number}: duplicate {module}")
        if layer not in ALLOWED or status != "enforced" or not responsibility.strip():
            raise StratificationError(f"{MANIFEST}:{number}: invalid entry")
        order.append(module)
        layers[module] = layer
    return order, layers


def reachable(root: str, edges: dict[str, list[str]]) -> set[str]:
    if root not in edges:
        raise StratificationError(f"missing public root: {root}")
    seen, queue = {root}, deque([root])
    while queue:
        current = queue.popleft()
        for dependency in edges[current]:
            if dependency not in seen:
                seen.add(dependency)
                queue.append(dependency)
    return seen


def validate_direct_import_order(edges: dict[str, list[str]]) -> None:
    closures = {module: reachable(module, edges) for module in edges}
    for module, dependencies in edges.items():
        for index, dependency in enumerate(dependencies):
            for later in dependencies[index + 1:]:
                if later in closures[dependency]:
                    raise StratificationError(
                        f"direct imports are not dependency-ordered: {module}: "
                        f"{dependency} appears before its dependency {later}")


def modules_owned_by(layers: dict[str, str], owned_layers: set[str],
                     owned_prefix: str | None) -> set[str]:
    return {
        module for module, layer in layers.items()
        if layer in owned_layers and (
            owned_prefix is None or module == owned_prefix or
            module.startswith(owned_prefix + "."))
    }


def validate(order: list[str], layers: dict[str, str], files: dict[str, Path],
             edges: dict[str, list[str]]) -> None:
    missing = sorted(set(files) - set(layers))
    stale = sorted(set(layers) - set(files))
    if missing:
        raise StratificationError("unclassified production modules: " + ", ".join(missing))
    if stale:
        raise StratificationError("manifest modules without source: " + ", ".join(stale))
    position = {module: index for index, module in enumerate(order)}
    for module, dependencies in edges.items():
        actual_layer = layer_of(module)
        if layers[module] != actual_layer:
            raise StratificationError(
                f"tree/manifest disagreement: {module}: {layers[module]} != {actual_layer}")
        for dependency in dependencies:
            dependency_layer = layers[dependency]
            if dependency_layer not in ALLOWED[actual_layer]:
                raise StratificationError(
                    f"forbidden layer edge: {module} ({actual_layer}) -> "
                    f"{dependency} ({dependency_layer})")
            if dependency_layer == actual_layer and position[dependency] >= position[module]:
                raise StratificationError(
                    f"same-layer dependency is not earlier: {module} -> {dependency}")
    validate_direct_import_order(edges)
    for label, (root, owned_layers, owned_prefix) in ROOTS.items():
        closure = reachable(root, edges)
        expected = modules_owned_by(layers, owned_layers, owned_prefix)
        absent = sorted(expected - closure)
        if absent:
            raise StratificationError(
                f"{label} modules unreachable from {root}: {', '.join(absent)}")


def self_test() -> None:
    if "GODEL" in ALLOWED["SAT"] or "SAT" in ALLOWED["GODEL"]:
        raise StratificationError("cross-instance edge accepted")
    if "SAT" in ALLOWED["FOUNDATION"] or "FACADE" in ALLOWED["PERIMETER"]:
        raise StratificationError("upstream layer accepts a downstream edge")
    if "EXAMPLE" in ALLOWED["SAT"]:
        raise StratificationError("instance accepts an example dependency")
    synthetic_edges = {
        "Root": ["Downstream", "Upstream"],
        "Downstream": ["Upstream"],
        "Upstream": [],
    }
    try:
        validate_direct_import_order(synthetic_edges)
    except StratificationError as error:
        if "direct imports are not dependency-ordered" not in str(error):
            raise
    else:
        raise StratificationError("reversed direct imports accepted")
    validate_direct_import_order({
        "Root": ["Upstream", "Downstream"],
        "Downstream": ["Upstream"],
        "Upstream": [],
    })
    synthetic_reference_layers = {
        "Reference.Dependent": "RECONSTRUCTIVE_REFERENCE_ANALYSIS",
        "Reference.Dependent.Raw": "RECONSTRUCTIVE_REFERENCE_RAW",
        "Reference.Coinductive": "RECONSTRUCTIVE_REFERENCE_ANALYSIS",
        "Reference.Coinductive.Raw": "RECONSTRUCTIVE_REFERENCE_RAW",
    }
    if modules_owned_by(
            synthetic_reference_layers,
            {"RECONSTRUCTIVE_REFERENCE_RAW",
             "RECONSTRUCTIVE_REFERENCE_ANALYSIS"},
            "Reference.Dependent") != {
                "Reference.Dependent", "Reference.Dependent.Raw"}:
        raise StratificationError(
            "separate reconstructive reference roots were conflated")
    if "CONTINUATION" in ALLOWED["THEORY"] or "THEORYBRIDGE" in ALLOWED["THEORY"]:
        raise StratificationError("theory accepts a downstream dependency")
    if "THEORYBRIDGE" not in ALLOWED["INTEGRATION"] or \
            "RECONSTRUCTIVE_REFERENCE_ANALYSIS" not in ALLOWED["INTEGRATION"]:
        raise StratificationError("integration cannot consume both terminal branches")
    for upstream in ("FOUNDATION", "THEORYBRIDGE",
                     "RECONSTRUCTIVE_REFERENCE_ANALYSIS", "GODEL"):
        if "INTEGRATION" in ALLOWED[upstream]:
            raise StratificationError(
                f"upstream layer accepts integration: {upstream}")
    if "THEORY" in ALLOWED["REFERENCE_RAW"] or \
            "THEORYBRIDGE" in ALLOWED["REFERENCE_RAW"]:
        raise StratificationError("raw reference accepts theory infrastructure")
    if "THEORYBRIDGE" in ALLOWED["REFERENCE_ADAPTER"]:
        raise StratificationError("reference adapter accepts application infrastructure")
    if "REFERENCE_ANALYSIS" in ALLOWED["REFERENCE_ADAPTER"]:
        raise StratificationError("reference adapter accepts downstream analysis")
    if "REFERENCE_ADAPTER" not in ALLOWED["REFERENCE_ANALYSIS"]:
        raise StratificationError("reference analysis cannot consume its adapter")
    if "THEORYBRIDGE" in ALLOWED["REFERENCE_ANALYSIS"]:
        raise StratificationError("reference analysis accepts application infrastructure")
    if "REFERENCE_ANALYSIS" not in ALLOWED["REFERENCE_APPLICATION"]:
        raise StratificationError("reference application cannot consume its analysis")
    if "THEORYBRIDGE" not in ALLOWED["REFERENCE_APPLICATION"]:
        raise StratificationError("reference application cannot consume its bridge")
    if "THEORY" in ALLOWED["RECONSTRUCTIVE_REFERENCE_RAW"]:
        raise StratificationError(
            "raw reconstructive reference accepts theory infrastructure")
    if "RECONSTRUCTIVE_REFERENCE_RAW" not in \
            ALLOWED["RECONSTRUCTIVE_REFERENCE_ADAPTER"]:
        raise StratificationError(
            "reconstructive adapter cannot consume its raw reference")
    if "RECONSTRUCTIVE_REFERENCE_ANALYSIS" in \
            ALLOWED["RECONSTRUCTIVE_REFERENCE_ADAPTER"]:
        raise StratificationError(
            "reconstructive adapter accepts downstream analysis")
    expected_reference_layers = {
        "ConstitutiveCircularity.Reference.FinitaryDependent.RawSyntax":
            "REFERENCE_RAW",
        "ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalence":
            "REFERENCE_RAW",
        "ConstitutiveCircularity.Reference.FinitaryDependent.RawJudgment":
            "REFERENCE_RAW",
        "ConstitutiveCircularity.Reference.FinitaryDependent.RawDerivation":
            "REFERENCE_RAW",
        "ConstitutiveCircularity.Reference.FinitaryDependent.Adapter":
            "REFERENCE_ADAPTER",
        "ConstitutiveCircularity.Reference.FinitaryDependent.Comparison":
            "REFERENCE_ANALYSIS",
        "ConstitutiveCircularity.Reference.FinitaryDependent.Nontriviality":
            "REFERENCE_ANALYSIS",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ClosedBetaHistory":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ClosedBetaNodes":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ProducedSeparation":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaNodes":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaIndicator":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaModel":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaEnvironment":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaScope":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaSourceConfiguration":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaTargetConfiguration":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaSourceExact":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaTargetExact":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaContextExact":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaEnvironmentExact":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBetaCertification":
            "REFERENCE_APPLICATION",
        "ConstitutiveCircularity.Reference.FinitaryDependent.ExecutableClosedBeta":
            "REFERENCE_APPLICATION",
    }
    for module, expected in expected_reference_layers.items():
        if layer_of(module) != expected:
            raise StratificationError(
                f"reference authority classified incorrectly: {module}")
    expected_reconstructive_layers = {
        "ConstitutiveCircularity.Reference.ReconstructiveDependent.RawSignature":
            "RECONSTRUCTIVE_REFERENCE_RAW",
        "ConstitutiveCircularity.Reference.ReconstructiveDependent.RawDerivation":
            "RECONSTRUCTIVE_REFERENCE_RAW",
        "ConstitutiveCircularity.Reference.ReconstructiveDependent.Adapter":
            "RECONSTRUCTIVE_REFERENCE_ADAPTER",
        "ConstitutiveCircularity.Reference.ReconstructiveDependent.DerivationRoundTrip":
            "RECONSTRUCTIVE_REFERENCE_ADAPTER",
        "ConstitutiveCircularity.Reference.ReconstructiveDependent.Comparison":
            "RECONSTRUCTIVE_REFERENCE_ANALYSIS",
        "ConstitutiveCircularity.Reference.ReconstructiveDependent.Nontriviality":
            "RECONSTRUCTIVE_REFERENCE_ANALYSIS",
        "ConstitutiveCircularity.Reference.ReconstructiveDependent":
            "RECONSTRUCTIVE_REFERENCE_ANALYSIS",
    }
    for module, expected in expected_reconstructive_layers.items():
        if layer_of(module) != expected:
            raise StratificationError(
                f"reconstructive reference classified incorrectly: {module}")
    print("STRATIFICATION_SELFTEST_OK: cross-instance, upward, reversed direct, "
          "theory, reference-authority edges and conflated reference roots rejected")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--inventory", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    files = source_files()
    edges = graph(files)
    if args.inventory:
        print("# module\tstratum\tstatus\tresponsibility")
        for module in topological_by_layer(files, edges):
            print(f"{module}\t{layer_of(module)}\tenforced\t"
                  f"authority {module.rsplit('.', 1)[-1]}")
        return
    order, layers = read_manifest()
    validate(order, layers, files, edges)
    print(f"STRATIFICATION_OK modules={len(files)} roots={len(ROOTS)} "
          "tree-and-dependency-order-aligned")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print("STRATIFICATION_FAILED: " + str(error), file=sys.stderr)
        raise SystemExit(1)
