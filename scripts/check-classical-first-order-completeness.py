#!/usr/bin/env python3
"""Gate the isolated, pinned classical first-order completeness boundary."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
import unittest

sys.dont_write_bytecode = True

from lean_imports import imports, lean_code


ROOT = Path(__file__).resolve().parent.parent
ADAPTER = (
    ROOT / "case-studies" / "classical-first-order-completeness" / "adapter"
)
FOUNDATION_COMMIT = "653e94fe1cb16eae9eb66b4202398c04844fd9e0"
FOUNDATION_URL = "https://github.com/FormalizedFormalLogic/Foundation.git"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_SOURCE = (
    "admit",
    "axiom",
    "native_decide",
    "sorry",
    "sorryAx",
    "unsafe",
)

MODULES = {
    "ClassicalFirstOrderCompleteness": (
        "ClassicalFirstOrderCompleteness.Soundness",
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
        "ClassicalFirstOrderCompleteness.GodelContrast",
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast",
        "ClassicalFirstOrderCompleteness.Regression",
    ),
    "ClassicalFirstOrderCompleteness.Soundness": (
        "FirstOrderCompleteness.Derivation.Provable",
        "FirstOrderCompleteness.Semantics.Context",
    ),
    "ClassicalFirstOrderCompleteness.FoundationCompleteness": (
        "CompletenessTotalization.RelationalTotalization",
        "CompletenessTotalization.ConstitutedRelationalTotalization",
        "Foundation.FirstOrder.Completeness.CounterModel",
    ),
    "ClassicalFirstOrderCompleteness.GodelContrast": (
        "CompletenessTotalization.RelationalCompletenessContrast",
        "CompletenessTotalization.ConstitutedRelationalCompletenessContrast",
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
        "ConstitutiveCircularity.Instances.Godel.Diagonal",
        "ConstitutiveCircularity.Instances.Godel.PerimetralCorrespondence",
    ),
    "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast": (
        "ClassicalFirstOrderCompleteness.GodelContrast",
        "ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Godel",
    ),
    "ClassicalFirstOrderCompleteness.Regression": (
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast",
    ),
}

NONCOMPUTABLE_DECLARATIONS = {
    "externalFoundationFirstOrderCompletenessWitness",
    "externalFoundationFirstOrderExactEvidence",
    "externalFoundationFirstOrderRelationalTotalization",
    "externalFirstOrderCompletenessWitness",
    "externalFirstOrderExactEvidence",
    "externalFirstOrderRelationalTotalization",
}

REQUIRED_DECLARATION_OWNERS = {
    "FirstOrderCompleteness.ExternalClassical.firstOrderSoundness":
        "ClassicalFirstOrderCompleteness.Soundness",
    "FirstOrderCompleteness.ExternalClassical.externalFirstOrderSoundnessWitness":
        "ClassicalFirstOrderCompleteness.Soundness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderSoundness":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderCompleteness":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderExact":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderExactCorrespondence":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderConstitutedTotalization":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderRelationalTotalization":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderSoundness":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderCompleteness":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderExact":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderExactCorrespondence":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderRelationalTotalization":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderSoundnessWitness":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderCompletenessWitness":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderExactEvidence":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderRelationalTotalization":
        "ClassicalFirstOrderCompleteness.FoundationCompleteness",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectGodelRelationalTotalization":
        "ClassicalFirstOrderCompleteness.GodelContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.godelConstitutedCompletenessContrast":
        "ClassicalFirstOrderCompleteness.GodelContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.godelCompletenessContrast":
        "ClassicalFirstOrderCompleteness.GodelContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection":
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectHeytingArithmeticRelationalTotalization":
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedSentence":
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedTruth":
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedUnprovability":
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticConstitutedCompletenessContrast":
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_boundary_is_exact":
        "ClassicalFirstOrderCompleteness.Regression",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_totalization_rejected":
        "ClassicalFirstOrderCompleteness.Regression",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.positive_totalization_from_semantics_produces_derivation":
        "ClassicalFirstOrderCompleteness.Regression",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_witness_is_exposed":
        "ClassicalFirstOrderCompleteness.Regression",
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.terminal_complete_case_retains_foundation_correspondence":
        "ClassicalFirstOrderCompleteness.Regression",
}

KEY_AXIOM_SETS = {
    "FirstOrderCompleteness.ExternalClassical.externalFirstOrderSoundnessWitness":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.firstOrderSoundness":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderSoundness":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderCompleteness":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderExact":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderExactCorrespondence":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderRelationalTotalization":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderSoundness":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderCompleteness":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderExact":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderExactCorrespondence":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderRelationalTotalization":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderConstitutedTotalization":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderSoundnessWitness":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderCompletenessWitness":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderExactEvidence":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderRelationalTotalization":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.godelConstitutedCompletenessContrast":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.godelCompletenessContrast":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectGodelRelationalTotalization":
        set(),
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectHeytingArithmeticRelationalTotalization":
        set(),
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedSentence":
        set(),
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedTruth":
        set(),
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedUnprovability":
        set(),
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_witness_is_exposed":
        set(),
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_boundary_is_exact":
        set(),
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.concrete_heyting_arithmetic_totalization_rejected":
        set(),
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.positive_totalization_from_semantics_produces_derivation":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.Regression.terminal_complete_case_retains_foundation_correspondence":
        ALLOWED_AXIOMS,
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticConstitutedCompletenessContrast":
        ALLOWED_AXIOMS,
}

GENERATED_STRUCTURE_CONSTRUCTORS = {
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationTarskiConsequenceEvidence":
        {"mk"},
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationFirstOrderExactEvidence":
        {"mk"},
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationRelationalInput":
        {"fromDerivation", "fromSemantics"},
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationRelationalEvidence":
        {"mk"},
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection":
        {"mk"},
}

GENERATED_MATCH_ROOTS = {
    "FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFoundationFirstOrderRelationalTotalization",
}

GENERATED_STRUCTURE_DIRECT_SUFFIXES = {
    "_sizeOf_1",
    "_sizeOf_inst",
    "casesOn",
    "ctorElim",
    "ctorElimType",
    "ctorIdx",
    "noConfusion",
    "noConfusionType",
    "recOn",
}

GENERATED_CONSTRUCTOR_SUFFIXES = {
    "_flat_ctor",
    "elim",
    "inj",
    "injEq",
    "noConfusion",
    "sizeOf_spec",
}


class GateFailure(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise GateFailure(message)


def source_path(module: str) -> Path:
    return ADAPTER.joinpath(*module.split(".")).with_suffix(".lean")


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8-sig")


def token_hits(code: str, token: str) -> list[int]:
    pattern = re.compile(
        rf"(?<![A-Za-z0-9_']){re.escape(token)}(?![A-Za-z0-9_'])"
    )
    return [code.count("\n", 0, match.start()) + 1 for match in pattern.finditer(code)]


def audit_names(source: str) -> set[str]:
    return set(re.findall(
        r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_'.?]+)\s*$", source
    ))


def has_reserved_compiler_proof_name(code: str) -> bool:
    return re.search(r"(?<![A-Za-z0-9_'])_proof_[A-Za-z0-9_']*", code) is not None


def has_sorry_diagnostic(output: str) -> bool:
    return re.search(r"declaration uses\s+[`']sorry[`']", output) is not None


def parse_axiom_output(output: str) -> dict[str, set[str]]:
    result: dict[str, set[str]] = {}
    pattern = re.compile(
        r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*?)\])",
        re.DOTALL,
    )
    for match in pattern.finditer(output):
        if match.group(2) == "does not depend on any axioms":
            axioms: set[str] = set()
        else:
            axioms = {
                item.strip()
                for item in match.group(3).replace("\n", " ").split(",")
                if item.strip()
            }
        result[match.group(1)] = axioms
    return result


def validate_foundation_pin(
    lake_git: str | None,
    lake_revision: str | None,
    manifest_url: str | None,
    manifest_revision: str | None,
    manifest_input_revision: str | None,
) -> None:
    require(
        lake_git == FOUNDATION_URL and lake_revision == FOUNDATION_COMMIT,
        "Foundation lakefile dependency is not pinned to the reviewed commit",
    )
    require(
        manifest_url == FOUNDATION_URL and
        manifest_revision == FOUNDATION_COMMIT and
        manifest_input_revision == FOUNDATION_COMMIT,
        "Foundation manifest resolution differs from the reviewed commit",
    )


def check_pin() -> None:
    with (ROOT / "lakefile.toml").open("rb") as stream:
        lake = tomllib.load(stream)
    requires = [
        dependency for dependency in lake.get("require", [])
        if dependency.get("name") == "Foundation"
    ]
    require(len(requires) == 1, "lakefile must contain one Foundation dependency")

    manifest = json.loads(read(ROOT / "lake-manifest.json"))
    packages = [
        package for package in manifest.get("packages", [])
        if package.get("name") == "Foundation"
    ]
    require(len(packages) == 1, "manifest must contain one Foundation package")
    validate_foundation_pin(
        requires[0].get("git"),
        requires[0].get("rev"),
        packages[0].get("url"),
        packages[0].get("rev"),
        packages[0].get("inputRev"),
    )


def validate_noncomputable(module: str, code: str) -> None:
    command = re.compile(
        r"(?m)^[ \t]*noncomputable[ \t]+def[ \t]+"
        r"(?P<name>[A-Za-z0-9_']+)(?=[ \t\n({:])"
    )
    matches = list(command.finditer(code))
    scrubbed = command.sub("", code)
    require(
        not token_hits(scrubbed, "noncomputable"),
        f"{module} contains noncomputable outside an exact noncomputable def",
    )
    found = {match.group("name") for match in matches}
    expected = (
        NONCOMPUTABLE_DECLARATIONS
        if module == "ClassicalFirstOrderCompleteness.FoundationCompleteness"
        else set()
    )
    require(
        found == expected and len(matches) == len(expected),
        f"noncomputable declarations in {module} differ from the closed owner list: "
        f"{sorted(found)!r}",
    )


def check_sources() -> dict[str, set[str]]:
    actual_files = {
        path for path in ADAPTER.rglob("*.lean") if path.is_file()
    }
    expected_files = {source_path(module) for module in MODULES}
    require(
        actual_files == expected_files,
        "external source inventory mismatch: "
        f"missing={sorted(str(path) for path in expected_files - actual_files)!r} "
        f"extra={sorted(str(path) for path in actual_files - expected_files)!r}",
    )

    audits_by_module: dict[str, set[str]] = {}
    for module, expected_imports in MODULES.items():
        path = source_path(module)
        source = read(path)
        code = lean_code(source)
        require(
            tuple(imports(source)) == expected_imports,
            f"unexpected imports in {module}: {imports(source)!r}",
        )
        require(
            source.count("/- AXIOM_AUDIT_BEGIN -/") == 1 and
            source.count("/- AXIOM_AUDIT_END -/") == 1 and
            source.rstrip().endswith("/- AXIOM_AUDIT_END -/"),
            f"{module} does not have one terminal AXIOM_AUDIT block",
        )
        for token in FORBIDDEN_SOURCE:
            require(
                not token_hits(code, token),
                f"{module} contains forbidden source mechanism {token}",
            )
        require(
            not has_reserved_compiler_proof_name(code),
            f"{module} contains a reserved compiler proof name",
        )
        names = re.findall(
            r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_'.?]+)\s*$", source
        )
        require(
            len(names) == len(set(names)),
            f"{module} repeats an AXIOM_AUDIT declaration",
        )
        audits_by_module[module] = set(names)
        validate_noncomputable(module, code)

    foundation_source = lean_code(read(source_path(
        "ClassicalFirstOrderCompleteness.FoundationCompleteness"
    )))

    require(
        "FFL.FirstOrder.Theory.Proof.complete_iff" in foundation_source,
        "the external correspondence does not consume the pinned completeness theorem",
    )
    godel = lean_code(read(source_path(
        "ClassicalFirstOrderCompleteness.GodelContrast"
    )))
    for required in ("witness.trueWitness", "witness.unprovable"):
        require(required in godel, f"Gödel contrast does not consume {required}")
    ha = lean_code(read(source_path(
        "ClassicalFirstOrderCompleteness.HeytingArithmeticContrast"
    )))
    for required in (
        "heytingArithmeticGodelExecution.witness",
        "HeytingArithmetic.haProofCheck",
        "HeytingArithmetic.haTruth",
        "foundationFirstOrderConstitutedTotalization",
    ):
        require(required in ha, f"concrete HA contrast does not consume {required}")
    for declaration, owner in REQUIRED_DECLARATION_OWNERS.items():
        require(
            declaration in audits_by_module[owner],
            f"required declaration {declaration} is not audited by owner {owner}",
        )
    return audits_by_module


def validate_upstream_import(relative: str, imported: str) -> None:
    require(
        imported != "ClassicalFirstOrderCompleteness" and
        not imported.startswith("ClassicalFirstOrderCompleteness.") and
        not imported.startswith("Foundation."),
        f"external classical authority imported upstream: {relative} -> {imported}",
    )


def check_no_upstream_import() -> None:
    listed = subprocess.run(
        [
            "git", "ls-files", "--cached", "--others", "--exclude-standard",
            "--", "*.lean",
        ],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.splitlines()
    adapter_relative = ADAPTER.relative_to(ROOT).as_posix() + "/"
    for relative in listed:
        normalized = relative.replace("\\", "/")
        path = ROOT / normalized
        if not path.is_file() or normalized.startswith(adapter_relative):
            continue
        for imported in imports(read(path)):
            validate_upstream_import(normalized, imported)


def check_static() -> dict[str, set[str]]:
    check_pin()
    audits = check_sources()
    check_no_upstream_import()
    agents = read(ROOT / "AGENTS.md")
    for authority in sorted(ALLOWED_AXIOMS):
        require(authority in agents, f"AGENTS.md omits allowed authority {authority}")
    return audits


def inventory_source() -> str:
    return """import Lean
import ClassicalFirstOrderCompleteness

set_option maxHeartbeats 0
open Lean

run_cmd do
  let env ← Lean.getEnv
  for moduleName in env.header.moduleNames do
    if moduleName.toString == \"ClassicalFirstOrderCompleteness\" ||
        moduleName.toString.startsWith \"ClassicalFirstOrderCompleteness.\" then
      logInfo m!\"ADAPTER_MODULE\\t{moduleName}\"
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := getElem! env.header.moduleNames index.toNat
    unless moduleName.toString == \"ClassicalFirstOrderCompleteness\" ||
        moduleName.toString.startsWith \"ClassicalFirstOrderCompleteness.\" do
      continue
    let category :=
      if name.getString!.startsWith \"_proof_\" then
        \"compiler-proof\"
      else
        match info with
        | .ctorInfo _ => \"constructor\"
        | .recInfo _ => \"recursor\"
        | _ => \"authored\"
    logInfo m!\"ADAPTER_INVENTORY\\t{moduleName}\\t{name}\\t{category}\"
"""


def compiled_inventory() -> tuple[set[str], dict[str, dict[str, str]]]:
    with tempfile.TemporaryDirectory(prefix="classical-completeness-inventory-") as raw:
        source = Path(raw) / "AdapterInventory.lean"
        source.write_text(inventory_source(), encoding="utf-8")
        process = subprocess.run(
            ["lake", "env", "lean", "-M", "8192", str(source)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
    output = process.stdout + process.stderr
    require(process.returncode == 0, "compiled inventory failed:\n" + output[-6000:])
    modules = set(re.findall(r"ADAPTER_MODULE\s+([^\s]+)", output))
    inventory: dict[str, dict[str, str]] = {}
    for module, name, category in re.findall(
        r"ADAPTER_INVENTORY\s+([^\s]+)\s+([^\s]+)\s+([^\s]+)", output
    ):
        require(
            category in {"authored", "constructor", "recursor", "compiler-proof"},
            f"unclassified generated declaration {name}: {category}",
        )
        inventory.setdefault(module, {})[name] = category
    return modules, inventory


def compare_compiled_inventory(
    audits_by_module: dict[str, set[str]],
    modules: set[str],
    inventory: dict[str, dict[str, str]],
) -> None:
    require(
        modules == set(MODULES),
        "compiled adapter module inventory differs from the closed source list: "
        f"{sorted(modules)!r}",
    )
    for module in MODULES:
        compiler_proofs = {
            name for name, category in inventory.get(module, {}).items()
            if category == "compiler-proof"
        }
        for name in compiler_proofs:
            owner = compiler_proof_owner(name)
            require(
                owner is not None and owner in audits_by_module[module],
                f"unowned compiler proof declaration in {module}: {name}",
            )
        authored = {
            name for name, category in inventory.get(module, {}).items()
            if category == "authored" and not is_closed_generated_name(name)
        }
        audited = audits_by_module[module]
        require(
            authored == audited,
            f"AXIOM_AUDIT inventory mismatch in {module}: "
            f"missing={sorted(authored - audited)!r} "
            f"extra_or_wrong_owner={sorted(audited - authored)!r}",
        )
    for declaration, owner in REQUIRED_DECLARATION_OWNERS.items():
        require(
            inventory.get(owner, {}).get(declaration) == "authored",
            f"required compiled declaration {declaration} is absent from {owner}",
        )


def compiler_proof_owner(name: str) -> str | None:
    if "." not in name:
        return None
    owner, leaf = name.rsplit(".", 1)
    if re.fullmatch(r"_proof_[0-9]+", leaf) is None:
        return None
    return owner


def is_closed_generated_name(name: str) -> bool:
    for root, constructors in GENERATED_STRUCTURE_CONSTRUCTORS.items():
        prefix = root + "."
        if not name.startswith(prefix):
            continue
        suffix = name[len(prefix):]
        if suffix in GENERATED_STRUCTURE_DIRECT_SUFFIXES:
            return True
        if "." not in suffix:
            return False
        constructor, leaf = suffix.split(".", 1)
        return (
            constructor in constructors and
            leaf in GENERATED_CONSTRUCTOR_SUFFIXES
        )
    for root in GENERATED_MATCH_ROOTS:
        prefix = root + "."
        if name.startswith(prefix):
            suffix = name[len(prefix):]
            return re.fullmatch(r"match_[0-9]+", suffix) is not None
    return False


def validate_axiom_sets(
    parsed: dict[str, set[str]], audits: set[str]
) -> None:
    missing = audits - set(parsed)
    require(not missing, f"compiled AXIOM_AUDIT output missing: {sorted(missing)!r}")
    for declaration in audits:
        unexpected = parsed[declaration] - ALLOWED_AXIOMS
        require(
            not unexpected,
            f"{declaration} depends on forbidden axioms: {sorted(unexpected)!r}",
        )
    for declaration, expected in KEY_AXIOM_SETS.items():
        require(
            parsed.get(declaration) == expected,
            f"{declaration} axiom set is {sorted(parsed.get(declaration, set()))!r}, "
            f"expected {sorted(expected)!r}",
        )


def check_lean(audits_by_module: dict[str, set[str]]) -> None:
    process = subprocess.run(
        ["lake", "-K", 'moreLeanArgs=["-M=8192"]',
         "build", "ClassicalFirstOrderCompleteness"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    output = process.stdout + process.stderr
    require(process.returncode == 0, "external Lean build failed:\n" + output[-6000:])
    require(not has_sorry_diagnostic(output), "Lean reported a sorry dependency")
    parsed = parse_axiom_output(output)
    audits = set().union(*audits_by_module.values())
    validate_axiom_sets(parsed, audits)
    modules, inventory = compiled_inventory()
    compare_compiled_inventory(audits_by_module, modules, inventory)


class SelfTests(unittest.TestCase):
    def assertGateFailure(self, action) -> None:
        with self.assertRaises(GateFailure):
            action()

    def test_axiom_parser(self) -> None:
        output = (
            "'A' does not depend on any axioms\n"
            "'B' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
        )
        self.assertEqual(parse_axiom_output(output)["A"], set())
        self.assertEqual(parse_axiom_output(output)["B"], ALLOWED_AXIOMS)

    def test_unexpected_axiom_is_visible(self) -> None:
        output = "'B' depends on axioms: [propext, sorryAx]\n"
        self.assertEqual(
            parse_axiom_output(output)["B"] - ALLOWED_AXIOMS,
            {"sorryAx"},
        )

    def test_sorry_diagnostic_with_quotes_is_detected(self) -> None:
        self.assertTrue(has_sorry_diagnostic("declaration uses 'sorry'"))

    def test_sorry_diagnostic_with_backticks_is_detected(self) -> None:
        self.assertTrue(has_sorry_diagnostic("declaration uses `sorry`"))

    def test_reserved_compiler_proof_name_is_detected(self) -> None:
        self.assertTrue(has_reserved_compiler_proof_name(
            "theorem _proof_hidden : False := by contradiction",
        ))

    def test_noncomputable_section_is_rejected(self) -> None:
        self.assertGateFailure(lambda: validate_noncomputable(
            "ClassicalFirstOrderCompleteness.Soundness",
            "noncomputable section",
        ))

    def test_noncomputable_abbrev_is_rejected(self) -> None:
        self.assertGateFailure(lambda: validate_noncomputable(
            "ClassicalFirstOrderCompleteness.Soundness",
            "noncomputable abbrev hidden := Nat",
        ))

    def test_unlisted_noncomputable_definition_is_rejected(self) -> None:
        self.assertGateFailure(lambda: validate_noncomputable(
            "ClassicalFirstOrderCompleteness.FoundationCompleteness",
            "noncomputable def invented : Nat := 0",
        ))

    def test_listed_noncomputable_in_wrong_module_is_rejected(self) -> None:
        self.assertGateFailure(lambda: validate_noncomputable(
            "ClassicalFirstOrderCompleteness.GodelContrast",
            "noncomputable def externalFirstOrderCompletenessWitness : Nat := 0",
        ))

    def test_public_declaration_missing_from_audit_is_rejected(self) -> None:
        self.assertGateFailure(lambda: compare_compiled_inventory(
            {module: set() for module in MODULES},
            set(MODULES),
            {"ClassicalFirstOrderCompleteness.Soundness": {
                "FirstOrderCompleteness.ExternalClassical.invented": "authored"
            }},
        ))

    def test_required_declaration_and_audit_removed_together_is_rejected(self) -> None:
        audits = {module: set() for module in MODULES}
        inventory = {module: {} for module in MODULES}
        for declaration, owner in REQUIRED_DECLARATION_OWNERS.items():
            audits[owner].add(declaration)
            inventory[owner][declaration] = "authored"
        target = (
            "FirstOrderCompleteness.ExternalClassical.FoundationBoundary."
            "externalFirstOrderSoundnessWitness"
        )
        owner = REQUIRED_DECLARATION_OWNERS[target]
        audits[owner].remove(target)
        del inventory[owner][target]
        self.assertGateFailure(lambda: compare_compiled_inventory(
            audits, set(MODULES), inventory,
        ))

    def test_nonexistent_audit_name_is_rejected(self) -> None:
        audits = {module: set() for module in MODULES}
        audits["ClassicalFirstOrderCompleteness.Soundness"] = {
            "FirstOrderCompleteness.ExternalClassical.absent"
        }
        self.assertGateFailure(lambda: compare_compiled_inventory(
            audits, set(MODULES), {},
        ))

    def test_forbidden_axiom_is_rejected(self) -> None:
        self.assertGateFailure(lambda: validate_axiom_sets(
            {"declaration": {"sorryAx"}}, {"declaration"},
        ))

    def test_upstream_boundary_import_is_rejected(self) -> None:
        self.assertGateFailure(lambda: validate_upstream_import(
            "FirstOrderCompleteness.lean",
            "ClassicalFirstOrderCompleteness.FoundationCompleteness",
        ))

    def test_foundation_pin_drift_is_rejected(self) -> None:
        self.assertGateFailure(lambda: validate_foundation_pin(
            FOUNDATION_URL,
            "0000000000000000000000000000000000000000",
            FOUNDATION_URL,
            FOUNDATION_COMMIT,
            FOUNDATION_COMMIT,
        ))

    def test_closed_generated_structure_name_is_classified(self) -> None:
        self.assertTrue(is_closed_generated_name(
            "FirstOrderCompleteness.ExternalClassical.FoundationBoundary."
            "FoundationTarskiConsequenceEvidence.mk.injEq"
        ))

    def test_nested_generated_lookalike_is_not_classified(self) -> None:
        self.assertFalse(is_closed_generated_name(
            "FirstOrderCompleteness.ExternalClassical.FoundationBoundary."
            "FoundationTarskiConsequenceEvidence.shadow.inj"
        ))

    def test_exact_compiler_proof_owner_is_classified(self) -> None:
        self.assertEqual(
            compiler_proof_owner("Namespace.audited._proof_12"),
            "Namespace.audited",
        )

    def test_non_numeric_compiler_proof_has_no_owner(self) -> None:
        self.assertIsNone(compiler_proof_owner(
            "Namespace.audited._proof_hidden"
        ))

    def test_unowned_compiler_proof_is_rejected(self) -> None:
        self.assertGateFailure(lambda: compare_compiled_inventory(
            {module: set() for module in MODULES},
            set(MODULES),
            {"ClassicalFirstOrderCompleteness.Soundness": {
                "FirstOrderCompleteness.ExternalClassical.hidden._proof_1":
                    "compiler-proof"
            }},
        ))

    def test_unlisted_generated_name_is_not_classified(self) -> None:
        self.assertFalse(is_closed_generated_name(
            "FirstOrderCompleteness.ExternalClassical.FoundationBoundary."
            "FoundationTarskiConsequenceEvidence.invented"
        ))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--self-test", action="store_true")
    group.add_argument("--static", action="store_true")
    group.add_argument("--lean", action="store_true")
    arguments = parser.parse_args()
    if arguments.self_test:
        result = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(SelfTests)
        )
        require(result.wasSuccessful(), "external gate self-test failed")
        print("CLASSICAL_FIRST_ORDER_COMPLETENESS_SELFTEST_OK")
        return
    audits = check_static()
    if arguments.lean:
        check_lean(audits)
        print(
            "CLASSICAL_FIRST_ORDER_COMPLETENESS_LEAN_OK "
            f"modules={len(audits)} "
            f"declarations={sum(len(names) for names in audits.values())} "
            "allowedAxioms=3"
        )
    else:
        print(
            "CLASSICAL_FIRST_ORDER_COMPLETENESS_STATIC_OK "
            f"modules={len(MODULES)} pin={FOUNDATION_COMMIT}"
        )


if __name__ == "__main__":
    try:
        main()
    except (GateFailure, OSError, UnicodeError, ValueError,
            subprocess.SubprocessError) as error:
        print(f"CLASSICAL_FIRST_ORDER_COMPLETENESS_FAILED: {error}", file=sys.stderr)
        raise SystemExit(1)
