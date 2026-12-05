#!/usr/bin/env python3
"""Adversarial gate for the additive completeness/totalization branch."""

from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True

from lean_imports import imports, lean_code


ROOT = Path(__file__).resolve().parent.parent
CHAIN = (
    "CompletenessTotalization.SemanticRegime",
    "CompletenessTotalization.ExactLogicalCorrespondence",
    "CompletenessTotalization.RelationalTotalization",
    "CompletenessTotalization.ConstitutedRelationalTotalization",
    "CompletenessTotalization.FoundationalPriority",
    "CompletenessTotalization.RelationalCompletenessContrast",
    "CompletenessTotalization.ConstitutedRelationalCompletenessContrast",
)

SOURCE = {
    module: ROOT / (module.replace(".", "/") + ".lean")
    for module in CHAIN
}

TESTS = (
    ROOT / "CompletenessTotalizationTests/SemanticRegimeRegression.lean",
    ROOT / "CompletenessTotalizationTests/RelationalTotalizationRegression.lean",
    ROOT / "CompletenessTotalizationTests/RelationalCompletenessContrastRegression.lean",
    ROOT / "CompletenessTotalizationTests/ConstitutedRelationalTotalizationRegression.lean",
    ROOT / "CompletenessTotalizationTests/FoundationalPriorityRegression.lean",
)

REMOVED_DERIVATION = (
    ROOT / "ConstitutiveCircularity/Perimeter/NeutralPresentation.lean",
    ROOT / "ConstitutiveCircularity/Perimeter/NeutralExactPerimeter.lean",
    ROOT / "ConstitutiveCircularity/Perimeter/ObstructionEnrichment.lean",
    ROOT / "ConstitutiveCircularity/Instances/Godel/SemanticCompletenessObstruction.lean",
    ROOT / "ConstitutiveCircularity/Instances/Godel/ContractingFoundationRefutation.lean",
)

FORBIDDEN = (
    "axiom",
    "sorry",
    "noncomputable",
    "Classical",
    "propext",
    "Quot.sound",
    "native_decide",
    "unsafe",
)

GLOBAL_BEFORE_TOTAL_FIELDS = (
    "priorPremise :",
    "priorOccurrenceDistinct :",
    "noReverseFormation :",
    "canonicalTotalization :",
    "representationFactorization :",
)

GLOBAL_BEFORE_TOTAL_CONSTRUCTION = (
    "priorPremise := correspondencePriorityReceipt source",
    "correspondenceReference_ne_totalizationFresh source",
    "noReverseFormation := noTotalizationPremiseOfCorrespondence source",
    "congrArg RelationalTotalizationData.totalization",
    "every_exact_representation_factors_through_correspondence representation",
)

class AuditFailure(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditFailure(message)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8-sig")


def local_imports(path: Path) -> tuple[str, ...]:
    return tuple(module for module in imports(read(path)) if module in CHAIN)


def check_order(graph: dict[str, tuple[str, ...]]) -> None:
    index = {module: position for position, module in enumerate(CHAIN)}
    for module, dependencies in graph.items():
        require(module in index, f"unknown module in graph: {module}")
        for dependency in dependencies:
            require(dependency in index, f"unknown dependency: {dependency}")
            require(
                index[dependency] < index[module],
                f"downstream dependency rises into {module}: {dependency}",
            )


def check_global_before_total_certificate(source: str) -> None:
    for field in GLOBAL_BEFORE_TOTAL_FIELDS:
        require(
            len(re.findall(rf"(?m)^\s*{re.escape(field)}(?![=])", source)) == 1,
            f"global-before-total certificate lost or duplicated field {field}",
        )
    for construction in GLOBAL_BEFORE_TOTAL_CONSTRUCTION:
        require(
            construction in source,
            f"global-before-total certificate bypasses constitutive path: {construction}",
        )


def check_document_heading_order(source: str, headings: tuple[str, ...]) -> None:
    positions = []
    for heading in headings:
        marker = f"## {heading}\n"
        require(
            source.count(marker) == 1,
            f"scientific document lost or duplicated section: {heading}",
        )
        positions.append(source.index(marker))
    require(
        positions == sorted(positions),
        "scientific document violates constitutive section order",
    )


def check_subheading_between(
    source: str, before: str, subheading: str, after: str
) -> None:
    markers = (f"## {before}\n", f"### {subheading}\n", f"## {after}\n")
    for marker in markers:
        require(
            source.count(marker) == 1,
            f"scientific document lost or duplicated heading: {marker.strip()}",
        )
    require(
        [source.index(marker) for marker in markers]
        == sorted(source.index(marker) for marker in markers),
        "scientific document misplaced constitutive-causality definition",
    )


def self_test() -> None:
    check_order(
        {
            CHAIN[0]: (),
            CHAIN[1]: (CHAIN[0],),
            CHAIN[2]: (CHAIN[1],),
            CHAIN[3]: (CHAIN[2],),
            CHAIN[4]: (CHAIN[3],),
            CHAIN[5]: (CHAIN[2],),
            CHAIN[6]: (CHAIN[3], CHAIN[5]),
        }
    )
    try:
        check_order({CHAIN[0]: (CHAIN[5],)})
    except AuditFailure:
        pass
    else:
        raise AuditFailure("self-test accepted a downstream-to-upstream edge")
    certificate_fixture = "\n".join(
        (*GLOBAL_BEFORE_TOTAL_FIELDS, *GLOBAL_BEFORE_TOTAL_CONSTRUCTION)
    )
    check_global_before_total_certificate(certificate_fixture)
    mutations = 0
    for required in (
        *GLOBAL_BEFORE_TOTAL_FIELDS,
        *GLOBAL_BEFORE_TOTAL_CONSTRUCTION,
    ):
        mutations += 1
        try:
            check_global_before_total_certificate(
                certificate_fixture.replace(required, "removed", 1)
            )
        except AuditFailure:
            pass
        else:
            raise AuditFailure(
                f"self-test accepted missing certificate path {required}"
            )
    heading_fixture = "## Upstream\n\nsource\n\n## Downstream\n\ntarget\n"
    check_document_heading_order(heading_fixture, ("Upstream", "Downstream"))
    mutations += 1
    try:
        check_document_heading_order(
            heading_fixture, ("Downstream", "Upstream")
        )
    except AuditFailure:
        pass
    else:
        raise AuditFailure("self-test accepted inverted document sections")
    subheading_fixture = (
        "## Theorem\n\nproof\n\n"
        "### Constitutive causality\n\ndefinition\n\n"
        "## Instance\n\napplication\n"
    )
    check_subheading_between(
        subheading_fixture, "Theorem", "Constitutive causality", "Instance"
    )
    mutations += 1
    try:
        check_subheading_between(
            subheading_fixture, "Instance", "Constitutive causality", "Theorem"
        )
    except AuditFailure:
        pass
    else:
        raise AuditFailure("self-test accepted misplaced constitutive causality")
    print(f"COMPLETENESS_TOTALIZATION_SELFTEST_OK mutations={mutations}")


def check_sources() -> None:
    expected = {
        CHAIN[0]: (),
        CHAIN[1]: (CHAIN[0],),
        CHAIN[2]: (CHAIN[1],),
        CHAIN[3]: (CHAIN[2],),
        CHAIN[4]: (CHAIN[3],),
        CHAIN[5]: (CHAIN[2],),
        CHAIN[6]: (CHAIN[3], CHAIN[5]),
    }
    actual = {module: local_imports(path) for module, path in SOURCE.items()}
    require(actual == expected, f"unexpected additive import graph: {actual!r}")
    check_order(actual)

    for path in (*SOURCE.values(), *TESTS):
        require(path.is_file(), f"missing additive source: {path.relative_to(ROOT)}")
        source = read(path)
        code = lean_code(source)
        require(
            source.count("/- AXIOM_AUDIT_BEGIN -/") == 1
            and source.count("/- AXIOM_AUDIT_END -/") == 1,
            f"{path.relative_to(ROOT)} does not have exactly one AXIOM_AUDIT",
        )
        for token in FORBIDDEN:
            require(
                re.search(rf"(?<![A-Za-z0-9_]){re.escape(token)}(?![A-Za-z0-9_])", code)
                is None,
                f"{path.relative_to(ROOT)} contains forbidden mechanism {token}",
            )

    totalization = lean_code(read(SOURCE[CHAIN[2]]))
    for declaration in (
        "ofCorrespondence",
        "toCorrespondence",
        "correspondence_roundTrip_sound",
        "correspondence_roundTrip_complete",
        "totalization_roundTrip_fromDerivation_semantic",
        "totalization_roundTrip_fromSemantics_derivable",
        "relationalTotalization_nonempty_iff_correspondence_nonempty",
    ):
        require(
            re.search(rf"\b{re.escape(declaration)}\b", totalization) is not None,
            f"missing relational law {declaration}",
        )

    constituted = lean_code(read(SOURCE[CHAIN[3]]))
    for declaration in (
        "ConstitutedRelationalTotalization",
        "asTotalization",
        "fromDerivation_derivable",
        "fromDerivation_semantic",
        "fromSemantics_derivable",
        "fromSemantics_semantic",
        "asTotalization_toCorrespondence_sound",
        "asTotalization_toCorrespondence_complete",
    ):
        require(
            re.search(rf"\b{re.escape(declaration)}\b", constituted) is not None,
            f"missing constituted provenance law {declaration}",
        )
    require(
        constituted.count("correspondence :") == 1,
        "constituted totalization must have correspondence as its sole field",
    )

    foundational = lean_code(read(SOURCE[CHAIN[4]]))
    for declaration in (
        "relationalConstructionGrammar",
        "correspondencePriorityReceipt",
        "noTotalizationPremiseOfCorrespondence",
        "readback",
        "formationSource",
        "project_factors_through_source",
        "every_exact_representation_factors_through_correspondence",
        "GlobalExactnessBeforeTotalizationCertificate",
        "globalExactnessBeforeTotalization",
        "formationOfConstituted_project",
    ):
        require(
            re.search(rf"\b{re.escape(declaration)}\b", foundational) is not None,
            f"missing foundational-priority law {declaration}",
        )
    check_global_before_total_certificate(foundational)
    require(
        "import ConstitutiveCircularity.Foundation.ExactFormationProjection"
        in read(SOURCE[CHAIN[4]]),
        "foundational priority does not consume the generic formation foundation",
    )

    foundational_regression = lean_code(read(TESTS[4]))
    for declaration in (
        "certificate_retains_prior_premise",
        "certificate_distinguishes_prior_occurrence",
        "certificate_excludes_reverse_formation",
        "certificate_computes_canonical_totalization",
        "certificate_factors_alternate_representation",
    ):
        require(
            re.search(rf"\b{re.escape(declaration)}\b", foundational_regression)
            is not None,
            f"missing direct terminal-certificate regression {declaration}",
        )

    contrast = lean_code(read(SOURCE[CHAIN[5]]))
    require(
        "RelationalCompletenessContrast" in contrast and ": Type _ where" in contrast,
        "contrast is not positive data in Type",
    )
    require("Nonempty" not in contrast, "contrast hides its complete witness in Nonempty")

    constituted_contrast = lean_code(read(SOURCE[CHAIN[6]]))
    require(
        "ConstitutedRelationalCompletenessContrast" in constituted_contrast
        and "eraseProvenance" in constituted_contrast,
        "strong contrast or its explicit provenance erasure is missing",
    )


def check_removed_derivation() -> None:
    for path in REMOVED_DERIVATION:
        require(
            not path.exists(),
            f"forbidden core-reorganization derivative remains: {path.relative_to(ROOT)}",
        )


def check_document() -> None:
    scientific = read(
        ROOT
        / "docs/exactitude-completude-totalisation.fr.md"
    )
    scientific_en = read(
        ROOT
        / "docs/exactness-completeness-totalization.en.md"
    )
    french_headings = (
        "Introduction",
        "Distinctions fondamentales",
        "Thèse centrale et contribution",
        "Le changement fondationnel : le global n’est pas le total",
        "Théorème d'impossibilité sous représentation exacte",
        "Cas de la complétude",
        "Cas de l’incomplétude — constitution initiale",
        "Rôles constitutifs de l'instance de Gödel",
        "Extension bilatérale du cas incomplet",
        "Correspondance, production et décision",
        "Raccord terminal des régimes complet et incomplet",
        "Portée de la formalisation",
        "Conclusion",
    )
    english_headings = (
        "Introduction",
        "Fundamental Distinctions",
        "Central thesis and contribution",
        "The foundational change: global is not total",
        "Impossibility theorem under exact representation",
        "The Complete Case",
        "The Incomplete Case — initial constitution",
        "Constitutive roles in the Gödel instance",
        "Bilateral extension of the incomplete case",
        "Correspondence, production, and decision",
        "Terminal connection of the complete and incomplete regimes",
        "Scope of the Formalization",
        "Conclusion",
    )
    check_document_heading_order(scientific, french_headings)
    check_document_heading_order(scientific_en, english_headings)
    check_subheading_between(
        scientific,
        "Théorème d'impossibilité sous représentation exacte",
        "Causalité constitutive de formation",
        "Cas de la complétude",
    )
    check_subheading_between(
        scientific_en,
        "Impossibility theorem under exact representation",
        "Formation-theoretic constitutive causality",
        "The Complete Case",
    )
    for required in (
        "La complétude est la condition de réussite de la totalisation",
        "Thèse centrale et contribution",
        "l’exactitude, la complétude\nproductive et la totalisation sont trois niveaux distincts",
        "Le changement fondationnel : le global n’est pas le total",
        "Le caractère global qualifie la portée de la correspondance",
        "Le caractère total qualifie une opération",
        "globalExactnessBeforeTotalization",
        "grammaire positive déclarée qui satisfait\n`formExact`",
        "toCorrespondence` récupère le contenu relationnel",
        "La constitution est donc fondationnellement antérieure à la totalisation.",
        "Théorème d'impossibilité sous représentation exacte",
        "every_exact_representation_factors_through_correspondence",
        "noTotalizationPremiseOfCorrespondence",
        "Causalité constitutive de formation",
        "prémisse typée requise et effectivement consommée",
        "une cause\nconstitutive de la totalisation",
        "Le `False` terminal procède de l'affirmatif",
        "Rejets périmétraux explicite et implicite",
        "Obstructions bilatérales de production",
        "forment deux branches indépendantes du graphe d'imports",
        "Raccord terminal des régimes complet et incomplet",
        "Rôles constitutifs de l'instance de Gödel",
        "La cible formelle classique est atteinte",
        "firstOrderCompleteness",
        "firstOrderExact",
        "firstOrderRelationalTotalization",
    ):
        require(required in scientific, f"scientific document lost statement: {required}")
    for required in (
        "Formation-theoretic constitutive causality",
        "typed premise that is actually consumed",
        "constitutive cause of\ntotalization",
        "Explicit and implicit perimetral rejections",
        "Bilateral production obstructions",
        "Terminal `False` proceeds from the affirmative",
        "form two independent branches of the import graph",
        "Terminal connection of the complete and incomplete regimes",
    ):
        require(
            required in scientific_en,
            f"English scientific document lost statement: {required}",
        )
    identifier = re.compile(
        r"`([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)`"
    )
    require(
        set(identifier.findall(scientific)) ==
        set(identifier.findall(scientific_en)),
        "French and English Lean identifier inventories differ",
    )
    for removed in (
        "NeutralCircularPresentation",
        "godelNeutralExactRealization",
    ):
        require(removed not in scientific, f"scientific document retains removed claim {removed}")


def main() -> None:
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    require(not sys.argv[1:], "usage: check-completeness-totalization.py [--self-test]")
    subprocess.run(
        [sys.executable, str(ROOT / "scripts/check-global-constitutive-order.py")],
        cwd=ROOT,
        check=True,
    )
    check_sources()
    check_removed_derivation()
    check_document()
    print(
        "COMPLETENESS_TOTALIZATION_OK "
        "publicScope=restricted order=constitutive "
        "autonomousCore=constructive scope=additive"
    )


if __name__ == "__main__":
    try:
        main()
    except (AuditFailure, OSError, UnicodeError, ValueError, subprocess.SubprocessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
