#!/usr/bin/env python3
"""The generator of execution vectors (`lean/Vectors.lean`) is deterministic and covers the semantics.

Generates the reference set twice and compares it, checks that every vector is well-formed, and that
the set contains each situation the vectors are for. Usage: vectors.py [directory to keep the set in].
"""
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile

LEAN = pathlib.Path(__file__).resolve().parent.parent / "lean"
SET = ("1", "40", "80")  # first seed, runs, commands per run


def generate(directory):
    r = subprocess.run(["lake", "env", "lean", "--run", "Vectors.lean", str(directory), *SET],
                       cwd=LEAN, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"the generator failed: {r.stdout[-800:]}{r.stderr[-800:]}")
    return {f.name: f.read_text() for f in sorted(pathlib.Path(directory).glob("run-*.json"))}


def situations(run):
    """The situations of one run, read from its data alone."""
    seen, held, observed, length, generation, horizon = set(), {}, {}, 0, 0, 0
    actors, touched, names = set(), set(), {c["cre"] for c in run["m0"]["executors"]}
    for t in run["transitions"]:
        op, expect, cre = t["op"], t.get("expect"), t.get("executor")
        if isinstance(expect, dict) and "refused" in expect:
            why = expect["refused"]
            seen.add(f"refused: {why}")
            if why == "stale_right" and cre in held:
                seen.add("stale commit under a held right: an earlier count" if t["right"] == held[cre] else
                         "stale commit under an ended right while another holds")
            continue
        if op == "acquire":
            if held:
                seen.add("rights of several executors at once")
            held[cre], observed[cre] = t["right"], length
            if generation:
                seen.add("acquire after a restore")
        elif op in ("release", "revoke"):
            seen.add(op)
            held.pop(cre, None)
        elif op == "restore":
            seen.add("restore")
            if t["prefix"] < length:
                seen.add("restore to an earlier prefix")
            if horizon:
                seen.add("restore above a retention horizon")
            held, length, generation = {}, t["prefix"], expect["generation"]
        elif op == "forget":
            seen.add("forget")
            horizon = t["position"] + 1
        elif op == "commit":
            steps = t["steps"]
            seen.add("several commits under one right" if t["n"] else "first commit of a right")
            seen.add("empty commit") if not steps else None
            if length > observed[cre]:
                seen.add("commit of a view older than the journal")
            length += 1
            kinds = [s["op"] for s in steps]
            seen.update(f"step: {k}" for k in kinds)
            for k in {k for k in kinds if kinds.count(k) > 1} & {"dup", "xfer", "write", "read"}:
                seen.add(f"several {k} steps in one commit")
            for a, b in zip(steps, expect["record"]["steps"]):
                if a["op"] == "read" and a["rest"] != b["rest"]:
                    seen.add("message arrived after the view was taken")
                if a["op"] == "spawn":
                    if b["child"] in names:
                        sys.exit(f"identity {b['child']} is not fresh")
                    names.add(b["child"])
                    seen.add("identity allocated after a restore") if generation else None
            if expect["view"] is None:
                seen.add("executor ended")
                held.pop(cre)
            if cre.startswith("at:"):
                seen.add("commit of a created executor")
    return seen


REQUIRED = {
    "first commit of a right", "several commits under one right", "empty commit",
    "step: comp", "step: write", "step: read", "step: spawn", "step: dup", "step: xfer", "step: close", "step: term",
    "executor ended", "commit of a created executor",
    "rights of several executors at once", "commit of a view older than the journal",
    "message arrived after the view was taken",
    "release", "revoke", "refused: stale_right", "stale commit under a held right: an earlier count",
    "stale commit under an ended right while another holds", "refused: right_held",
    "restore to an earlier prefix", "acquire after a restore", "refused: beyond_journal",
    "forget", "restore above a retention horizon", "refused: forgotten",
    "identity allocated after a restore",
}


def main():
    with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
        first = generate(sys.argv[1] if len(sys.argv) > 1 else a)
        same = first == generate(b)
    seen, transitions = set(), 0
    for text in first.values():
        run = json.loads(text)
        if '"actor": null' in text or '"child": null' in text or '"target": null' in text:
            sys.exit("a step names no executor")
        seen |= situations(run)
        transitions += len(run["transitions"])
    missing = sorted(REQUIRED - seen)
    digest = hashlib.sha256("".join(first[k] for k in sorted(first)).encode()).hexdigest()
    for m in missing:
        print(f"  not covered: {m}")
    print(f"vectors: {len(first)} runs, {transitions} commands, same twice: {same}, "
          f"situations {len(REQUIRED) - len(missing)} of {len(REQUIRED)}, sha256 {digest[:16]}")
    sys.exit(bool(missing) or not same)


if __name__ == "__main__":
    main()
