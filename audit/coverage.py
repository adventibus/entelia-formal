#!/usr/bin/env python3
"""Coverage of the specification by the Lean library.

Required are the Lean names in the specification's label tables: every table whose header has a
column "Lean", "Theorem", "Proposition" or "Contract proved". They are resolved to constants of the
library and compared with `required.tsv`, the approved list, which also has a fingerprint of each
statement (`Environment.lean`). The check fails when
  * a name of a table is no constant of the library (a theorem removed or renamed in Lean);
  * a row of the approved list is missing from the tables, or a table has a name not in the list;
  * a statement's fingerprint or kind differs from the approved one;
  * any constant of the library, required or not, depends on an axiom other than `propext` and
    `Quot.sound` (so `sorry` fails too), or is itself an axiom.
`--update` writes the list from the tables: a change of it is a change of what is approved.
"""
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
APPROVED = ROOT / "audit" / "required.tsv"
ALLOWED = {"propext", "Quot.sound"}
SPECS = ["foundations", "execution", "distributed", "specialized", "cem", "core", "sel"]
COLUMNS = re.compile(r"Lean|^Theorem$|^Proposition$|Contract proved")
NAME = re.compile(r"^[^\W\d][\w'₀-₉!?]*(\.[^\W\d][\w'₀-₉!?]*)*$")
# Words in those tables that are no constants: a value, and the specification's own symbols.
SYMBOLS = {"none", "R₁", "R₂", "MigAllow", "Allow", "Dispatched"}
LABEL = re.compile(r"(?<![\w-])(E-[A-Z]+\d*|D-[A-Z]*\d*|S-\d|G\d|[RV]-\d′?|P-\d|SEL-(?:\d+|A)|C-\d)(?!\w)")
# Labels that name no theorem: families (E-S1, E-S2, …), stages of the formalization (E-L…, D-L…, K-L…),
# and statements the specification itself marks as a remark (D-R4) or as a contract on Workers (E-F, D-E).
NO_THEOREM = {"E-S", "E-D", "E-I", "D-V", "D-R4", "E-F", "D-E"}
STAGE = re.compile(r"^[EDK]-L\d$")
MODELS = {"foundations": "Foundation", "execution": "Execution", "distributed": "Distributed",
          "specialized": "Specialized", "cem": "CEM", "core": "Core", "sel": "SEL"}


def cells(line):
    return [c.strip() for c in re.split(r"(?<!\\)\|", line.strip().strip("|"))]


def tables(text):
    """Each label table: its line, heading, header and rows."""
    lines, heading, i = text.split("\n"), "", 0
    while i < len(lines):
        if lines[i].startswith("#"):
            heading = lines[i].lstrip("# ")
        if lines[i].startswith("|") and i + 1 < len(lines) and re.match(r"^\|[-| :]+\|$", lines[i + 1]):
            header, rows, i = cells(lines[i]), [], i + 2
            while i < len(lines) and lines[i].startswith("|"):
                rows.append(cells(lines[i]))
                i += 1
            yield heading, header, rows
        else:
            i += 1


def library(names):
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        f.write("\n".join(names))
        f.flush()
        r = subprocess.run(["lake", "env", "lean", "--run", "../audit/Environment.lean", f.name],
                           cwd=ROOT / "lean", capture_output=True, text=True)
    if r.returncode or not r.stdout:
        sys.exit(f"cannot read the library: {r.stdout[-500:]}{r.stderr[-500:]}")
    rows = [line.split("\t") for line in r.stdout.splitlines()]
    return {n: (kind, module, axioms, fp) for kind, n, module, axioms, fp in rows}


def required(lib):
    """(label, constant) for every name in the tables, and the names that are no constant."""
    ends, places = {}, set()
    for n in lib:
        parts = n.split(".")
        for k in range(len(parts)):
            ends.setdefault(".".join(parts[k:]), []).append(n)
            places.add(parts[k])                     # a namespace
        places.update(lib[n][1].split("."))          # a module
    found, unknown = set(), []
    for spec in SPECS:
        for heading, header, rows in tables((ROOT / "spec" / f"{spec}.md").read_text()):
            if not any(COLUMNS.search(h) for h in header):
                continue
            section = heading.split()[0].rstrip(".")
            for row in rows:
                files = re.findall(r"`(?:lean/Entelia/)?([\w/]+)\.lean`", " ".join(header + row))
                label = re.sub(r"[`*]", "", row[0]).split(";")[0].strip()[:60]
                for token in re.findall(r"`([^`]+)`", " ".join(row)):
                    if not NAME.match(token) or token in SYMBOLS or re.search(r"\.(lean|md)$", token):
                        continue
                    hits = ends.get(token, [])
                    own = [h for h in hits if any(lib[h][1].endswith(f.replace("/", ".")) for f in files)]
                    model = [h for h in hits if h.startswith(f"Entelia.{MODELS[spec]}.")]
                    hits = own or model or hits
                    top = [h for h in hits if lib[h][0] == "theorem"] or hits
                    if not top and token.split(".")[-1] not in places:
                        unknown.append((spec, section, label, token))
                    for h in top:
                        found.add((spec, section, label, h))
    return found, unknown


def unlabelled():
    """The theorem labels the specification uses that no label table has a row for."""
    used, rows = {}, set()
    for spec in SPECS:
        text = (ROOT / "spec" / f"{spec}.md").read_text()
        for m in LABEL.findall(text):
            used.setdefault(m, spec)
        for _, header, body in tables(text):
            if any(COLUMNS.search(h) for h in header):
                for row in body:
                    where = " ".join(row[:2])
                    for p, a, b in re.findall(r"([A-Z]+-)(\d+)[–-](?:[A-Z]+-)?(\d+)", where):
                        rows.update(f"{p}{k}" for k in range(int(a), int(b) + 1))
                    rows.update(LABEL.findall(where))
    return sorted((spec, m) for m, spec in used.items() if m not in rows and m not in NO_THEOREM and not STAGE.match(m))


def main():
    update = sys.argv[1:] == ["--update"]
    approved = [] if update else [line.split("\t") for line in APPROVED.read_text().splitlines()[1:]]
    lib = library([r[3] for r in approved])
    found, unknown = required(lib)
    problems = [f"{s} {h}, {l}: `{t}` is no constant of the library" for s, h, l, t in unknown]
    problems += [f"{s}: {m} has no row in a label table" for s, m in unlabelled()]
    for n, (kind, module, axioms, _) in lib.items():
        bad = set(filter(None, axioms.split(","))) - ALLOWED
        if bad or kind == "axiom":
            problems.append(f"{n} ({module}) depends on {', '.join(sorted(bad)) or 'itself: an axiom'}")
    if update:
        lib = library([n for *_, n in found])
        rows = sorted((s, h, l, n, lib[n][0], lib[n][3]) for s, h, l, n in found)
        APPROVED.write_text("\n".join("\t".join(r) for r in [("spec", "section", "label", "constant", "kind", "fingerprint")] + rows) + "\n")
    else:
        listed = {tuple(r[:4]): r for r in approved}
        for s, h, l, n in sorted(set(listed) - found):
            gone = "" if n in lib else ", and no constant of the library"
            problems.append(f"{s} {h}, {l}: {n} is required and in no label table{gone}")
        for s, h, l, n in sorted(found - set(listed)):
            problems.append(f"{s} {h}, {l}: {n} is not in the approved list")
        for (s, h, l, n), r in sorted(listed.items()):
            if n in lib and (lib[n][0], lib[n][3]) != (r[4], r[5]):
                problems.append(f"{s} {h}, {l}: the statement of {n} changed")
    for p in problems:
        print("  " + p)
    kinds = [lib[n][0] for n in {n for *_, n in found}]
    print(f"coverage: {len(found)} entries, {len(kinds)} constants ({kinds.count('theorem')} theorems); "
          f"library: {len(lib)} constants, {sum(v[0] == 'theorem' for v in lib.values())} theorems; "
          f"problems: {len(problems)}")
    sys.exit(bool(problems))


if __name__ == "__main__":
    main()
