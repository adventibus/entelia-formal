#!/usr/bin/env python3
"""Names in the active documents and in the comments of the Lean sources.

The check fails when
  * a link inside the repository names a missing file or a missing place in a file;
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
    r"(?<![\w\\{$#.`-])(?<!\w/)(?:SEL-?\d+(?:\.\d+)*|[EDKCS]\d{1,2}(?:\.\d+)*|[EDSCPRVK]-[A-ZΣ]{0,2}\d+′?"
    r"|[ED]-[A-Z]{1,2}|S5-[A-H]|P[uv]\d|F\d|[TWAIXGRVHP]\d′?|V[RT]\d|EM|DEM|SEM|CEM)(?![\w′₀-₉(]|\.\w)")
IN_FORMULA = re.compile(r"\\(?:text|mathrm|textrm)\{[^{}]*?\b([EDKCSXWTAI]-?\d{1,2}\.\d+|SEL-?\d+|[EDSCPRV]-[A-Z]?\d)[^{}]*\}")
# Local names of hypotheses and cases, defined and used inside one statement.
LOCAL = re.compile(r"^[HPD]\d$")


def slug(text):
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"\$[^$]*\$", lambda m: re.sub(r"[\\{}^_]", "", m[0]), text)
    return re.sub(r"[^\w\- ]", "", text.lower()).strip().replace(" ", "-")


def places(path):
    text = path.read_text()
    return [slug(h) for h in re.findall(r"(?m)^#+ (.*)$", text)] + re.findall(r'<(?:a|span) id="([^"]+)"', text)


def prose(path):
    """(line number, text) without code and formulas; for Lean, only comments."""
    text = path.read_text()
    blank = lambda m: re.sub(r"[^\n]", " ", m[0])
    if path.suffix == ".lean":
        keep = [m.span() for m in re.finditer(r"/-.*?-/|--[^\n]*", text, re.S)]
        text = "".join(c if c == "\n" or any(a <= i < b for a, b in keep_at(keep, i)) else " " for i, c in enumerate(text))
    elif path.suffix == ".md":
        text = re.sub(r"```.*?```|\$\$.*?\$\$", blank, text, flags=re.S)
    elif path.suffix == ".tex":
        text = re.sub(r"\\usepackage[^\n]*|\\\[.*?\\\]|\\begin\{(align\*?|equation)\}.*?\\end\{\1\}|\$[^$]*\$"
                      r"|\\(?:id|ref|label|cite|src|dirsrc|lean|texttt|newcommand|definecolor)\{[^}]*\}(?:\{[^}]*\})*", blank, text, flags=re.S)
    text = re.sub(r"`[^`\n]*`|\$[^$\n]+\$|\]\([^)\n]*\)", blank, text)
    return enumerate(text.split("\n"), 1)


def keep_at(spans, i):
    import bisect
    k = bisect.bisect_right(spans, (i, float("inf"))) - 1
    return [spans[k]] if k >= 0 else []


def main():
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
        if path.suffix != ".lean":
            for m in IN_FORMULA.finditer(path.read_text()):
                labels += 1
                problems.append(f"{path.relative_to(ROOT)}: {m[0]} in a formula")
        for number, line in prose(path):
            for m in LABEL.finditer(line):
                if not LOCAL.match(m[0]):
                    labels += 1
                    problems.append(f"{path.relative_to(ROOT)}:{number}: {m[0]}  …{line[max(0, m.start() - 30):m.end() + 30].strip()}…")
    print("\n".join("  " + p for p in problems))
    print(f"names: {len(pages)} documents, {len(sources)} Lean sources, the paper; opaque labels: {labels}; problems: {len(problems)}")
    sys.exit(bool(problems))


if __name__ == "__main__":
    main()
