#!/usr/bin/env python3
"""Coverage of the specification by the Lean library.

Required are the Lean names in the specification's theorem tables: every table whose header has a
column "Lean", "Theorem", "Proposition" or "Contract proved". They are resolved to constants of the
library and compared with `required.tsv`, the approved list, which also has a fingerprint of each
statement (`Environment.lean`). The check fails when
  * a name of a table is no constant of the library (a theorem removed or renamed in Lean);
  * a row of the approved list is missing from the tables, or a table has a name not in the list;
  * a statement the specification names (an `<a id=…>` before its name) has no row in a theorem table;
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
SPECS = ["foundations", "execution", "distributed", "typed-program", "cem", "core", "sel"]
COLUMNS = re.compile(r"Lean|^Theorem$|^Proposition$|Contract proved")
NAME = re.compile(r"^[^\W\d][\w'₀-₉!?]*(\.[^\W\d][\w'₀-₉!?]*)*$")
# Words in those tables that are no constants: a value, and the specification's own symbols.
SYMBOLS = {"none", "R₁", "R₂", "MigAllow", "Allow", "Dispatched"}
ANCHOR = re.compile(r'<a id="([^"]+)"></a>')
# `<a id>` marks a named theorem; `<span id>` any other place a link needs. Named statements with no
# Lean theorem: contracts on Workers, about what they eventually do.
NO_THEOREM = {"progress-of-executors", "eventual-later-observation"}
MODELS = {"foundations": "Foundation", "execution": "Execution", "distributed": "Distributed",
          "typed-program": "TypedProgram", "cem": "CEM", "core": "Core", "sel": "SEL"}


def cells(line):
    return [c.strip() for c in re.split(r"(?<!\\)\|", line.strip().strip("|"))]


def plain(text):
    """The words of a heading or cell, without links, anchors and code marks."""
    return re.sub(r"[`*]", "", re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", re.sub(r"</?(?:a|span)\b[^>]*>", "", text))).strip()


def tables(text):
    """Each table: its line, heading, header and rows."""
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
    """(name, constant) for every name in the tables, and the names that are no constant."""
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
            section = plain(heading)
            for row in rows:
                files = re.findall(r"`(?:lean/Entelia/)?([\w/]+)\.lean`", " ".join(header + row))
                label = plain(row[0]).split(";")[0].strip()[:80]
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


def unlisted():
    """The statements the specification names that no theorem table has a row for."""
    named, rows = {}, set()
    for spec in SPECS:
        text = (ROOT / "spec" / f"{spec}.md").read_text()
        named.update((a, spec) for a in ANCHOR.findall(text))
        for _, header, body in tables(text):
            if any(COLUMNS.search(h) for h in header):
                for row in body:
                    where = " ".join(row[:2])
                    rows.update(ANCHOR.findall(where) + re.findall(r"\]\([\w.-]*#([^)]+)\)", where))
    return sorted((spec, a) for a, spec in named.items() if a not in rows | NO_THEOREM)


def main():
    update = sys.argv[1:] == ["--update"]
    approved = [] if update else [line.split("\t") for line in APPROVED.read_text().splitlines()[1:]]
    lib = library([r[3] for r in approved])
    found, unknown = required(lib)
    problems = [f"{s} {h}, {l}: `{t}` is no constant of the library" for s, h, l, t in unknown]
    problems += [f"{s}: {m} has no row in a theorem table" for s, m in unlisted()]
    for n, (kind, module, axioms, _) in lib.items():
        bad = set(filter(None, axioms.split(","))) - ALLOWED
        if bad or kind == "axiom":
            problems.append(f"{n} ({module}) depends on {', '.join(sorted(bad)) or 'itself: an axiom'}")
    if update:
        lib = library([n for *_, n in found])
        rows = sorted((s, h, l, n, lib[n][0], lib[n][3]) for s, h, l, n in found)
        APPROVED.write_text("\n".join("\t".join(r) for r in [("spec", "section", "name", "constant", "kind", "fingerprint")] + rows) + "\n")
    else:
        listed = {tuple(r[:4]): r for r in approved}
        for s, h, l, n in sorted(set(listed) - found):
            gone = "" if n in lib else ", and no constant of the library"
            problems.append(f"{s} {h}, {l}: {n} is required and in no theorem table{gone}")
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
