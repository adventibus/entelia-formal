# Semantic audit of the naming refactor

These are the tools that verified the naming refactor (`../proposal.md` §7), kept so the check can be run again. They are the tools that were used, not a general framework.

**What it shows.** Every Lean constant of `Entelia` before the refactor corresponds to exactly one constant after it under the name map, and the two are equal. The comparison covers:
- kind;
- elaborated type;
- definition body (definitions and opaque definitions);
- inductive, constructor and structure-field records;
- axiom dependencies.

Theorem proofs are not compared, as approved: proof terms need not be identical. The theorem statements (their types) and axioms are compared. The five declarations removed by D10 (`removed.json`) are excluded; §8 of the proposal records why the retained declaration implies each one.

| File | Content |
|---|---|
| `Dump.lean` | Writes every constant of `Entelia` as a normalized text record: name, kind, module, type, value, inductive/constructor/field data, axioms. Binder names and metadata are dropped. |
| `compare.py` | Applies the name map to the before dump and compares it with the after dump. It pairs compiler-generated names (auto-named instances, equation lemmas, `.below` constructors, local-notation auxiliaries, hygienic names) by explicit normalizations. Exit status 0 if and only if the dumps are equal. |
| `name-map.json` | The full name map, before → after (4,604 entries). |
| `module-map.json` | The module map, before → after (for private and generated names). |
| `removed.json` | The D10 removals (names before the refactor). |
| `audit.sh` | The whole audit: it builds the before commit (`dc9a291`, the approved proposal) in a temporary worktree, dumps both trees and compares them. `BEFORE_DUMP=…` reuses a before dump. |
| `gates.sh` | The four Lean gates of `CLAUDE.md`. |
| `correspondence.py` | Regenerates `../correspondence.tsv` from the dumps and the name map. |
| `result.txt` | The final result. |

**Running it** (from the repository, with `elan`):

```bash
reports/naming/audit/audit.sh      # about the time of two full builds
reports/naming/audit/gates.sh
```

**For a later refactor that must keep the semantics:**
1. Dump the tree before the change.
2. Write that change's name map.
3. Dump the tree after it and compare.

A new kind of generated name may need a normalization in `compare.py`. Add one only when the differing records are equal up to the renamed identifiers.
