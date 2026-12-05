# entelia-formal — rules for agents

The workspace rules in `../CLAUDE.md` also apply:

- **`main`.** Holds release history only.
- **Branches.** Work goes through `docs/*`, `fix/*` or `feature/*` branches into `develop`.
- **Versions, tags and releases.** Never on your own initiative; ask first.

## Core rules

0. **Is this an actual problem?** Before anything else, establish that the problem exists: the layer's purpose, the guarantees it needs, and an actual mathematical deficiency against them. Never invent requirements, anticipate hypothetical Core protocols, keep speculative features as open decisions or deferred work, or keep earlier concepts because they exist. A feature with no established requirement is discarded without options. The same holds for theorems outside the layer's purpose.
1. **Follow [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md).** Each layer adds only what its own semantics needs. Never move a concept downward to make a current problem easier.
2. **Report before adding.** For an actual problem (rule 0), before introducing any new definition, restriction, assumption, invariant, role or mode, report four answers to the user and wait:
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

## Scope of the layers

- **Foundation:** the mathematical structure of computation.
- **Kernel:** atomic single-executor commits, history, replay, restore, and the safety properties between commits.
- **Engine:** safe realization of Kernel executions under concurrent and distributed computation: the simulation between an activation's local execution and the changing authoritative Kernel state, execution rights and durability.
- **Core:** actual system functionality, designed when that layer is reached.

## Current state

- **Specifications.** [`spec/kernel.md`](spec/kernel.md) and [`spec/engine.md`](spec/engine.md) hold the design. [`spec/redesign.md`](spec/redesign.md) is the rationale that led to them.
- **Lean.** Kernel and Engine are in `lean/Entelia/Kernel/` and `lean/Entelia/Engine/`. The Kernel is complete: every theorem proved except the optional K-A3, a concrete run, and the review in `spec/kernel.md` K11. The Engine is complete: every theorem of E4, E5 and E8 proved (including the applicable commit), a concrete run, and the review in `spec/engine.md` E11. Foundation and Kernel were not changed for the Engine.
- **Approved Engine corrections.** `Rel` clause 4 states that a channel known at both ends has no arrivals; the view has no channel-identity snapshot (identities come from the current journal); the view's payload function is total and meaningful only on its endpoints; commit has no release flag.
- **Core.** Started 2026-12-05: [`spec/core.md`](spec/core.md) is a draft: the common model (instance, types, conformance as a Worker contract, C-1–C-3) is approved; authority kept and requests with C-4 await decisions (C10). No Core definition is fixed and no Core Lean exists until they are approved.
