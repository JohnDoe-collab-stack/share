#!/usr/bin/env python3
"""Check forbidden Lean mechanisms in code, excluding comments and strings."""

import argparse
from pathlib import Path
import re
import subprocess
import sys
import unittest

sys.dont_write_bytecode = True

from lean_imports import ImportSyntaxError, lean_code


ROOT = Path(__file__).resolve().parent.parent
CORE_PATHS = (
    "ConstitutiveCircularity.lean",
    "ConstitutiveCircularity/",
    "CompletenessTotalization.lean",
    "CompletenessTotalization/",
    "CompletenessTotalizationTests.lean",
    "CompletenessTotalizationTests/",
    "FirstOrderCompleteness.lean",
    "FirstOrderCompleteness/",
    "Historical/",
    "Tests/",
)
CONLECHE_ADAPTER_PREFIX = "case-studies/con-leche/adapter/"
CLASSICAL_COMPLETENESS_ADAPTER_PREFIX = (
    "case-studies/classical-first-order-completeness/adapter/"
)
REFERENCE_PREFIX = "ConstitutiveCircularity/Reference/FinitaryDependent/"
REFERENCE_NAMESPACE = "ConstitutiveCircularity.Reference.FinitaryDependent."
AUDIT_BEGIN = "/- AXIOM_AUDIT_BEGIN -/"
AUDIT_END = "/- AXIOM_AUDIT_END -/"
CORE_FORBIDDEN = (
    "axiom",
    "sorry",
    "noncomputable",
    "Classical",
    "propext",
    "Quot.sound",
    "native_decide",
    "unsafe",
)
ADAPTER_FORBIDDEN = (
    "axiom",
    "sorry",
    "noncomputable",
    "native_decide",
    "unsafe",
)
CLASSICAL_COMPLETENESS_FORBIDDEN = (
    "axiom",
    "sorry",
    "native_decide",
    "unsafe",
)


def token_pattern(tokens):
    alternatives = "|".join(re.escape(token) for token in tokens)
    return re.compile(rf"(?<![A-Za-z0-9_'])({alternatives})(?![A-Za-z0-9_'])")


def forbidden_hits(source, tokens):
    code = lean_code(source)
    return [(match.group(1), code.count("\n", 0, match.start()) + 1)
            for match in token_pattern(tokens).finditer(code)]


def tracked_lean_files():
    listed = subprocess.run(
        [
            "git", "ls-files", "--cached", "--others", "--exclude-standard",
            "--", "*.lean", "*.lean.fail",
        ],
        cwd=ROOT,
        capture_output=True,
        encoding="utf-8",
        check=True,
    )
    candidates = {
        line.replace("\\", "/")
        for line in listed.stdout.splitlines()
        if line
    }
    return sorted(
        relative for relative in candidates
        if (ROOT / relative).is_file()
    )


def is_core(relative):
    return any(relative == path or relative.startswith(path)
               for path in CORE_PATHS)


def check_sources(files):
    failures = []
    checked_core = 0
    checked_conleche_adapter = 0
    checked_classical_completeness_adapter = 0
    for relative in files:
        tokens = None
        if is_core(relative):
            tokens = CORE_FORBIDDEN
            checked_core += 1
        elif relative.startswith(CONLECHE_ADAPTER_PREFIX):
            tokens = ADAPTER_FORBIDDEN
            checked_conleche_adapter += 1
        elif relative.startswith(CLASSICAL_COMPLETENESS_ADAPTER_PREFIX):
            tokens = CLASSICAL_COMPLETENESS_FORBIDDEN
            checked_classical_completeness_adapter += 1
        elif relative.endswith(".lean.fail"):
            tokens = CORE_FORBIDDEN
            checked_core += 1
        if tokens is None:
            continue
        source = (ROOT / relative).read_text(encoding="utf-8-sig")
        for token, line in forbidden_hits(source, tokens):
            failures.append(f"{relative}:{line}: forbidden Lean mechanism '{token}'")
    if failures:
        raise ValueError("\n".join(failures))
    print(
        "CONSTRUCTIVE_SOURCE_OK "
        f"core={checked_core} "
        f"conLecheAdapter={checked_conleche_adapter} "
        "classicalCompletenessAdapter="
        f"{checked_classical_completeness_adapter}"
    )


def audit_failures(relative, source):
    if not (is_core(relative) or
            relative.startswith(CONLECHE_ADAPTER_PREFIX) or
            relative.startswith(CLASSICAL_COMPLETENESS_ADAPTER_PREFIX) or
            relative.endswith(".lean.fail")):
        return []
    failures = []
    if source.count(AUDIT_BEGIN) != 1 or source.count(AUDIT_END) != 1:
        return [f"{relative}: expected exactly one AXIOM_AUDIT block"]
    stripped = [line for line in source.splitlines() if line.strip()]
    if not stripped or stripped[-1] != AUDIT_END:
        failures.append(f"{relative}: AXIOM_AUDIT block is not terminal")
    begin = source.index(AUDIT_BEGIN)
    end = source.index(AUDIT_END, begin)
    audit = source[begin:end]
    if re.search(r"(?i)placeholder|todo|fixme", audit):
        failures.append(f"{relative}: placeholder in AXIOM_AUDIT block")
    names = re.findall(
        r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_'.?]+)\s*$", audit)
    if relative.startswith(REFERENCE_PREFIX):
        for name in names:
            if not name.startswith(REFERENCE_NAMESPACE):
                failures.append(
                    f"{relative}: unqualified AXIOM_AUDIT name '{name}'")
    return failures


def check_audits(files):
    failures = []
    checked = 0
    for relative in files:
        if not (is_core(relative) or
                relative.startswith(CONLECHE_ADAPTER_PREFIX) or
                relative.startswith(CLASSICAL_COMPLETENESS_ADAPTER_PREFIX) or
                relative.endswith(".lean.fail")):
            continue
        checked += 1
        source = (ROOT / relative).read_text(encoding="utf-8-sig")
        failures.extend(audit_failures(relative, source))
    if failures:
        raise ValueError("\n".join(failures))
    print(f"AXIOM_AUDIT_SOURCE_OK files={checked}")


class SelfTests(unittest.TestCase):
    def test_comments_and_strings_are_not_code(self):
        source = '''
/- axiom sorry /- Classical -/ unsafe -/
-- noncomputable propext
def message := "Quot.sound native_decide"
def safe := 1
'''
        self.assertEqual(forbidden_hits(source, CORE_FORBIDDEN), [])

    def test_code_is_rejected(self):
        source = "def bad := Classical.choice witness\n"
        self.assertEqual(forbidden_hits(source, CORE_FORBIDDEN), [("Classical", 1)])

    def test_identifiers_are_not_partial_matches(self):
        source = "def unsafeValue := 1\ndef Classicality := 2\n"
        self.assertEqual(forbidden_hits(source, CORE_FORBIDDEN), [])

    def test_terminal_nonempty_audit_is_accepted(self):
        source = """def safe := 1
/- AXIOM_AUDIT_BEGIN -/
#print axioms safe
/- AXIOM_AUDIT_END -/
"""
        self.assertEqual(audit_failures("Tests/Safe.lean", source), [])

    def test_missing_terminal_audit_is_rejected(self):
        source = "def unsafeAudit := 1\n"
        self.assertTrue(audit_failures("Tests/UnsafeAudit.lean", source))

    def test_expected_failure_outside_theory_requires_audit(self):
        source = "def rejectedFixture := 1\n"
        self.assertTrue(audit_failures(
            "Tests/SAT/ExpectedFailure/Rejected.lean.fail", source))

    def test_reference_audit_requires_qualified_names(self):
        source = """def local := 1
/- AXIOM_AUDIT_BEGIN -/
#print axioms local
/- AXIOM_AUDIT_END -/
"""
        failures = audit_failures(
            "ConstitutiveCircularity/Reference/FinitaryDependent/Local.lean",
            source,
        )
        self.assertEqual(len(failures), 1)
        self.assertIn("unqualified", failures[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        result = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(SelfTests))
        if not result.wasSuccessful():
            raise ValueError("CONSTRUCTIVE_SOURCE_SELFTEST_FAILED")
        print("CONSTRUCTIVE_SOURCE_SELFTEST_OK")
        return
    files = tracked_lean_files()
    check_sources(files)
    check_audits(files)


if __name__ == "__main__":
    try:
        main()
    except (ImportSyntaxError, OSError, UnicodeError, ValueError,
            subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
