#!/usr/bin/env python3
"""Whether a change of wording left everything else as it was, compared with a base revision
(`develop`, or the one named by `--base=`):
  * the sequence of formulas and code spans of each specification;
  * each Lean source without its comments.
A report for a renaming: an intended change of a formula or of a source shows up here too.
"""
import difflib
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
COMMENT = re.compile(r'/-.*?-/|(?<!["\w])--[^\n]*', re.S)


def at(base, path):
    r = subprocess.run(["git", "show", f"{base}:{path}"], cwd=ROOT, capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else ""


def spans(text):
    """Formulas and code spans, without the file names that only served as link texts."""
    text = re.sub(r"```.*?```", lambda m: "`" + m[0].strip("`").replace("`", "") + "`", text, flags=re.S)
    found = re.findall(r"\$\$.*?\$\$|\$[^$\n]+\$|`[^`\n]+`", text, flags=re.S)
    return [s for s in found if not re.fullmatch(r"`[\w/.-]*\.md`", s)]


def code(text):
    return re.sub(r"\s+", " ", COMMENT.sub("", text)).strip()


def main():
    base = next((a[7:] for a in sys.argv[1:] if a.startswith("--base=")), "develop")
    changed = 0
    for path in sorted((ROOT / "spec").glob("*.md")):
        old, new = spans(at(base, f"spec/{path.name}")), spans(path.read_text())
        diff = [d for d in difflib.unified_diff(old, new, lineterm="", n=0) if d[0] in "+-" and d[:3] not in ("+++", "---")]
        changed += bool(diff)
        print(f"{path.name}: {len(new)} formulas and code spans, {len(diff)} changed")
        print("".join(f"   {d[:150]}\n" for d in diff), end="")
    sources = [p for p in sorted((ROOT / "lean").glob("**/*.lean")) if ".lake" not in p.parts]
    different = [p for p in sources if code(at(base, str(p.relative_to(ROOT)))) != code(p.read_text())]
    print(f"Lean: {len(sources)} sources, changed outside comments: {', '.join(str(p.relative_to(ROOT)) for p in different) or 'none'}")
    sys.exit(bool(changed or different))


if __name__ == "__main__":
    main()
