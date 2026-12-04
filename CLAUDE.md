# entelia-formal — rules for agents

The workspace rules in `../CLAUDE.md` also apply:

- **`main`.** Holds release history only.
- **Branches.** Work goes through `docs/*`, `fix/*` or `feature/*` branches into `develop`.
- **Versions, tags and releases.** Never on your own initiative; ask first.

## Core rules

1. **Follow [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md).** Each layer adds only what its own semantics needs. Never move a concept downward to make a current problem easier.
2. **Report before adding.** Before introducing any new definition, restriction, assumption, invariant, role or mode, report four answers to the user and wait:
   - why it is necessary;
   - why it belongs to this layer;
   - why it cannot be derived from existing definitions;
   - what it excludes.
3. **One layer at a time.** Order: Kernel specification, Kernel Lean, Kernel review, then Engine specification, Engine Lean, whole verification, then Core. Do not change Kernel and Engine together to solve each other's problems. Do not start Core protocols while Engine correctness is open.
4. **Foundation is fixed.** M0–M5 stay unchanged unless a genuine mathematical deficiency is demonstrated and the user agrees.
5. **Contracts, not mechanisms.** Specify guarantees (exclusive execution rights, rejection of stale proposals, atomic durable commits, recoverability). Never specify leases, versions, retries, heartbeats, modes or checkers as general semantics. A concrete model may use them as witnesses.
6. **Composition, not kinds.** A Kernel execution is a legal sequence of M5 steps by one actor, committed atomically. Do not add operation kinds for compositions (bind, provision, request, registration, authorization).
7. **Proofs follow the specification.** Never strengthen a definition, add a hypothesis or narrow a model only to make a proof go through. When a proof is hard:
   - check that the statement is true and belongs to this layer;
   - look for counterexamples;
   - change the semantics only for a real semantic problem, and report it first.
8. **Non-vacuous results.** Every abstract theorem states its assumptions. Every layer ends with a concrete model that actually exercises its semantics.

## Lean gates (every Lean change)

- **Build.** `export PATH=$HOME/.elan/bin:$PATH; cd lean; lake build` succeeds.
- **Axioms.** `#print axioms` in `lean/Checks.lean` shows only `propext` and `Quot.sound`.
- **Checker.** `lake env leanchecker Entelia` exits 0.
- **No gaps.** No `sorry`, `admit` or `axiom`.
- **Commit.** One commit per stage, ending with the attribution line, then push to the working branch.

## Current state

- **Redesign.** The design is in [`spec/redesign.md`](spec/redesign.md). `spec/kernel.md` and `spec/engine.md` describe the earlier model until they are rewritten from it.
- **Next step.** Rewrite the Kernel specification (step 2 of `DESIGN_PRINCIPLES.md` §11).
