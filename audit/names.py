#!/usr/bin/env python3
"""Names in the active documents and in the comments of the Lean sources.

The check fails when
  * a link inside the repository names a missing file or a missing place in a file;
  * the check misses one of its own test labels, or reports a text that has none (`SELF_TEST`);
  * a text uses an opaque label (a letter and a number of a section, theorem or clause) or the
    abbreviation of a model where `TERMINOLOGY.md` asks for its name. Formulas and Lean names are
    not texts: they keep their symbols.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER = ROOT / "docs" / "paper" / "entelia-machine-paper.tex"
LABEL = re.compile(
    r"(?<![\w\\{$#.`-])(?:SEL-?\d+(?:\.\d+)*|[EDKCS]\d{1,2}(?:\.\d+)*|[EDSCPRVK]-[A-ZΣ]{0,2}\d+′?"
    r"|[ED]-[A-Z]{1,2}|S5-[A-H]|P[uv]\d|F\d|[TWAIXGRVHP]\d(?:\.\d+)*′?|V[RT]\d|EM|DEM|SEM|CEM)(?![\w′₀-₉(]|\.\w)")
IN_FORMULA = re.compile(r"\\(?:text|mathrm|textrm)\{[^{}]*?\b([EDKCSXWTAI]-?\d{1,2}\.\d+|SEL-?\d+|[EDSCPRV]-[A-Z]?\d)[^{}]*\}")
# Names of the hypotheses of one statement: `(H1)`, allowed only in the section that defines them.
LOCAL = re.compile(r"^[HPD]\d$")
# What the check must find, and must not, in a Markdown text. Run before every check.
SELF_TEST = [
    ("By D-T, it holds.", ["D-T"]), ("See C9.", ["C9"]), ("See SEL-21 and SEL10.", ["SEL-21", "SEL10"]),
    ("By X4.1, it holds.", ["X4.1"]), ("By C6.4 and E12.3.", ["C6.4", "E12.3"]), ("From V-2/R-5′.", ["V-2", "R-5′"]),
    ("The DEM commits.", ["DEM"]), ("Under P5, it holds.", ["P5"]), ("Under (H1), it holds.", ["H1"]),
    ("## A\n- (H1) **run:** a run.\n\nUnder (H1), it holds.", []),
    ("## A\n- (H1) **run:** a run.\n\n## B\nUnder (H1), it holds.", ["H1"]),
    ("A right $x$, a count $n$, a journal $J$, and $\\mathsf{DEM}$.", []), ("The name `SEM` and M5 stay.", []),
    ("$a\\ (\\text{K3.1})$", ["K3.1"]),
]


def slug(text):
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"\$[^$]*\$", lambda m: re.sub(r"[\\{}^_]", "", m[0]), text)
    return re.sub(r"[^\w\- ]", "", text.lower()).strip().replace(" ", "-")


def places(path):
    text = path.read_text()
    return [slug(h) for h in re.findall(r"(?m)^#+ (.*)$", text)] + re.findall(r'<(?:a|span) id="([^"]+)"', text)


def prose(text, suffix):
    """(line number, text) without code and formulas; for Lean, only comments."""
    blank = lambda m: re.sub(r"[^\n]", " ", m[0])
    if suffix == ".lean":
        keep = [m.span() for m in re.finditer(r"/-.*?-/|--[^\n]*", text, re.S)]
        text = "".join(c if c == "\n" or any(a <= i < b for a, b in keep_at(keep, i)) else " " for i, c in enumerate(text))
    elif suffix == ".md":
        text = re.sub(r"```.*?```|\$\$.*?\$\$", blank, text, flags=re.S)
    elif suffix == ".tex":
        text = re.sub(r"\\usepackage[^\n]*|\\\[.*?\\\]|\\begin\{(align\*?|equation)\}.*?\\end\{\1\}|\$[^$]*\$"
                      r"|\\(?:id|ref|label|cite|src|dirsrc|lean|texttt|newcommand|definecolor)\{[^}]*\}(?:\{[^}]*\})*", blank, text, flags=re.S)
    text = re.sub(r"`[^`\n]*`|\$[^$\n]+\$|\]\([^)\n]*\)", blank, text)
    return enumerate(text.split("\n"), 1)


def keep_at(spans, i):
    import bisect
    k = bisect.bisect_right(spans, (i, float("inf"))) - 1
    return [spans[k]] if k >= 0 else []


def opaque(text, suffix):
    """(line number, label, context) of each opaque label."""
    lines, found = text.split("\n"), []
    heads = [0] + [i for i, l in enumerate(lines, 1) if re.match(r"#+ |\\(?:sub)*section\b", l)] + [len(lines) + 1]
    if suffix != ".lean":
        found += [(text[:m.start()].count("\n") + 1, m[1], m[0]) for m in IN_FORMULA.finditer(text)]
    for number, line in prose(text, suffix):
        for m in LABEL.finditer(line):
            if LOCAL.match(m[0]) and suffix != ".lean":
                start = max(h for h in heads if h <= number)
                section = "\n".join(lines[max(start - 1, 0):min(h for h in heads if h > number) - 1])
                if re.search(rf"\({m[0]}\) (?:\*\*|`|\$)", section):
                    continue
            found.append((number, m[0], line[max(0, m.start() - 30):m.end() + 30].strip()))
    return found


def main():
    for text, expected in SELF_TEST:
        got = [label for _, label, _ in opaque(text, ".md")]
        if got != expected:
            sys.exit(f"names: the check itself is wrong: {text!r} gives {got}, not {expected}")
    pages = [*ROOT.glob("*.md"), *ROOT.glob("spec/*.md")]
    sources = [*ROOT.glob("lean/Entelia/**/*.lean"), *ROOT.glob("lean/*.lean")]
    known, problems = {}, []
    for page in pages:
        for m in re.finditer(r"\]\(([^)#\s]*)(?:#([^)\s]*))?\)", re.sub(r"`[^`\n]*`|\$[^$\n]+\$", "", page.read_text())):
            if m[1].startswith("http"):
                continue
            target = (page.parent / m[1]).resolve() if m[1] else page
            if not target.exists():
                problems.append(f"{page.name}: {m[0]} names no file")
            elif m[2] and m[2] not in known.setdefault(target, places(target)):
                problems.append(f"{page.name}: {m[0]} names no place")
    labels = 0
    for path in [p for p in pages if p.name != "TERMINOLOGY.md"] + sources + [PAPER]:
        for number, label, context in opaque(path.read_text(), path.suffix):
            labels += 1
            problems.append(f"{path.relative_to(ROOT)}:{number}: {label}  …{context}…")
    print("\n".join("  " + p for p in problems))
    print(f"names: {len(pages)} documents, {len(sources)} Lean sources, the paper; opaque labels: {labels}; problems: {len(problems)}")
    sys.exit(bool(problems))


if __name__ == "__main__":
    main()
