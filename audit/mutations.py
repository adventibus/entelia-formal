#!/usr/bin/env python3
"""The audit detects what it is for: each mutation below is applied to a copy of the repository, the
library is rebuilt where it changed, and `coverage.py` must fail with the expected message. A
mutation the library no longer builds with is an error of this test, not a detection.

Takes a few minutes. The copy is made beside the repository and removed at the end.
"""
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROOF = "lean/Entelia/SEL/Proofs/Visibility.lean"
NAME = "visible_result_authorized"
DEFINITION = "lean/Entelia/SEL/Registry.lean"
STATED = "lean/Entelia/Execution/Statements.lean"


def without_theorem(s):
    return re.sub(r"/--(?:(?!-/).)*-/\ntheorem " + NAME + r"\b.*?(?=\n\nend )", "", s, flags=re.S)


MUTATIONS = [
    ("a required theorem is removed", PROOF, without_theorem, f"`{NAME}` is no constant"),
    ("a required theorem is renamed", PROOF, lambda s: s.replace(f"theorem {NAME}", f"theorem {NAME}_x"),
     f"`{NAME}` is no constant"),
    ("a required theorem gets a hypothesis", PROOF,
     lambda s: s.replace(f"theorem {NAME} (hl", f"theorem {NAME} (_h : h.length < 9) (hl"), f"the statement of .*{NAME} changed"),
    ("a definition under required theorems is rewritten", DEFINITION,
     lambda s: s.replace("∃ ρ, R.admin cm.view.data ρ ∧ (∃ μ, R.management μ = some .grantAdmin",
                         "∃ ρ, id (R.admin cm.view.data ρ) ∧ (∃ μ, R.management μ = some .grantAdmin"),
     "the statement of .*StandardRegistryWitness.*satisfies_contract changed"),
    ("a property stated without proof is weakened", STATED,
     lambda s: s.replace("k'.M = M' ∧ k'.η = k.η", "k'.M = M'"), "the statement of .*ReverseRefinement changed"),
    ("a lemma that is not required has a gap", PROOF,
     lambda s: s.replace("\nend UserExecutor", "\ntheorem gap : 1 = 2 := by sorry\n\nend UserExecutor"), "gap .*depends on sorryAx"),
    ("a lemma uses another axiom", PROOF,
     lambda s: s.replace("\nend UserExecutor", "\ntheorem choose (p : Prop) : p ∨ ¬ p := Classical.em p\n\nend UserExecutor"),
     "choose .*depends on Classical.choice"),
    ("a new axiom is declared", PROOF,
     lambda s: s.replace("\nend UserExecutor", "\naxiom extra : 1 = 2\n\nend UserExecutor"), "extra .*depends on"),
    ("a required theorem is dropped from the specification's table", "spec/sel.md",
     lambda s: s.replace(f", `{NAME}`", ""), f"{NAME} is required and in no theorem table"),
    ("a named statement loses its row", "spec/sel.md",
     lambda s: re.sub(r"\n\| \[Ingress record correctness\][^\n]*", "", s), "ingress-record-correctness has no row|record_correctness is required"),
    ("a row is dropped from the approved list", "audit/required.tsv",
     lambda s: re.sub(r"[^\n]*" + NAME + r"[^\n]*\n", "", s), f"{NAME} is not in the approved list"),
]


def run(where, *command):
    return subprocess.run(command, cwd=where, capture_output=True, text=True)


def main():
    failed = 0
    with tempfile.TemporaryDirectory(dir=ROOT.parent, prefix=".mutation-") as d:
        copy = pathlib.Path(d)
        for part in ("lean", "spec", "audit"):
            shutil.copytree(ROOT / part, copy / part, symlinks=True)
        for name, file, change, expected in MUTATIONS:
            path = copy / file
            text = path.read_text()
            mutated = change(text)
            if mutated == text:
                print(f"  NOT APPLIED  {name}")
                failed += 1
                continue
            path.write_text(mutated)
            build = run(copy / "lean", "lake", "build", "Entelia")
            check = run(copy, sys.executable, "audit/coverage.py")
            path.write_text(text)
            hit = re.search(expected, check.stdout)
            good = build.returncode == 0 and check.returncode != 0 and hit
            failed += not good
            why = "" if good else f" (build {build.returncode}, check {check.returncode}: {check.stdout[-300:]}{build.stdout[-300:]})"
            print(f"  {'detected' if good else 'MISSED'}  {name}{why}")
        build = run(copy / "lean", "lake", "build", "Entelia")
        check = run(copy, sys.executable, "audit/coverage.py")
        clean = build.returncode == 0 and check.returncode == 0
        print(f"mutations: {len(MUTATIONS) - failed} of {len(MUTATIONS)} detected; the unchanged copy passes: {clean}")
    sys.exit(bool(failed) or not clean)


if __name__ == "__main__":
    main()
