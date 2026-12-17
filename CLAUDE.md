# entelia-formal — rules for agents

The workspace rules in `../CLAUDE.md` also apply:

- **`main`.** Holds release history only.
- **Branches.** Work goes through `docs/*`, `fix/*` or `feature/*` branches into `develop`.
- **Versions, tags and releases.** Never on your own initiative; ask first.

## Main rules

0. **Is this an actual problem?** Before anything else, establish that the problem exists: the model's purpose, the guarantees it needs, and an actual mathematical deficiency against them. Never invent requirements, anticipate hypothetical Typed Program Model protocols, keep speculative features as open decisions or deferred work, or keep earlier concepts because they exist. A feature with no established requirement is discarded without options. The same holds for theorems outside the model's purpose.
1. **Follow [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md).** Each model adds only what its own semantics needs. Never move a concept downward to make a current problem easier.
2. **Report before adding.** For an actual problem (rule 0), before introducing any new definition, restriction, assumption, invariant, role or mode, report four answers to the user and wait:
   - why it is necessary;
   - why it belongs to this model;
   - why it cannot be derived from existing definitions;
   - what it excludes.
3. **One model at a time.** Order: Atomic Execution Model specification, Atomic Execution Model Lean, Atomic Execution Model review, then Distributed Execution Model specification, Distributed Execution Model Lean, whole verification, then the Typed Program Model. Do not change the Atomic Execution Model and Distributed Execution Model together to solve each other's problems. Do not start Typed Program Model protocols while Distributed Execution Model correctness is open.
4. **Foundation is fixed.** M0–M5 stay unchanged unless a genuine mathematical deficiency is demonstrated and the user agrees.
5. **Contracts, not mechanisms.** Specify guarantees (exclusive execution rights, rejection of stale proposals, atomic durable commits, recoverability). Never specify leases, versions, retries, heartbeats, modes or checkers as general semantics. A concrete model may use them as witnesses.
6. **Composition, not kinds.** An Atomic Execution Model execution is a legal sequence of M5 steps by one actor, committed atomically. Do not add operation kinds for compositions (bind, provision, request, registration, authorization).
7. **Proofs follow the specification.** Never strengthen a definition, add a hypothesis or narrow a model only to make a proof go through. When a proof is hard:
   - check that the statement is true and belongs to this model;
   - look for counterexamples;
   - change the semantics only for a real semantic problem, and report it first.
8. **Non-vacuous results.** Every abstract theorem states its assumptions. Every model ends with a concrete model that actually exercises its semantics.

## Lean gates (every Lean change)

- **Build.** `export PATH=$HOME/.elan/bin:$PATH; cd lean; lake build` succeeds.
- **Axioms.** `#print axioms` in `lean/Checks.lean` shows only `propext` and `Quot.sound`.
- **Checker.** `lake env leanchecker Entelia` exits 0.
- **No gaps.** No `sorry`, `admit` or `axiom`.
- **Commit.** One commit per stage, ending with the attribution line, then push to the working branch.

## Lean naming

- **Case.** Types, structures, inductives, predicates and relations: `UpperCamelCase`. Functions and structure fields: `lowerCamelCase`. Theorems and lemmas: `snake_case`, with `lowerCamelCase` identifiers kept as they are inside (`ownerOf_reassign`).
- **Meaning, not labels.** A Lean name says what the object is. No document, comment or identifier uses a label (a letter and a number) for a section, theorem or clause: it uses the name, with a link where the format has links. `audit/names.py` checks it. A statement and its proof share the name: the proposition `RegistrationConsistency`, the theorem `registration_consistency`.
- **Namespaces carry context.** No prefix the namespace already gives (`Registry.Contract`, `Provider.Contract`, not `RContract`, `PContract`).
- **One term per concept**, across Foundation, the Atomic Execution Model, the Distributed Execution Model, the Typed Program Model, the Concrete Execution Model and Core; [`TERMINOLOGY.md`](TERMINOLOGY.md) is canonical, for this repository and for the Engine, the SDKs and the applications; a new name is added there first: an executor's *identity* (`ExecutorIdentity`) is not its *name* (`U`); a *channel* (`E`) is not an *endpoint* (`Endpoint E`; a live one is `LiveEndpoint`); a *context* (`Context`, Foundation Def 5.2 and the Atomic Execution Model) is not a Distributed Execution Model *local view* (`LocalView`); a *global step* (`GlobalStep`) is not a *local step* (`LocalStep`); an *execution* (a list of steps) is not a *commit* (an execution applied under a right); a *trace* (transitions) is not a *retained history* (the commits the journal keeps); *restore* (the transition to a journal prefix) is not *recovery* (continuing after Worker failure, revoke or restore); *validity* (`Valid…`) is for states, *well-formedness* (`WellFormed`) for programs, *conformance* (`Conforming…`) for commits and runs; a *step occurrence* is not a *message occurrence*.
- **Kept notation.** Established mathematical names stay: the Foundations' machine indices (`RawState4`, `State4`, `Valid4`, `Step2`, `RawStep5`, …), the specification's symbol fields, `Label`, `Realize`, `observe`, `NextRight`, `retainedHistory`, `TraceStep`, `Record`, `SEM`, `CEM`, `EM…`, `DEM…`. Local variables keep the specification's symbols (`Λ`, `ρ`, `q`, `g`, `h`).
- **Renaming is mechanical**, in its own commit, with no change of statement, hypothesis or proof, and with comments, specification, imports and `Checks.lean` kept in step. Lower models are renamed only after their inconsistencies are reported and approved.

## Scope of the models

- **Mathematical Foundations (M0–M5):** the mathematical structure of computation.
**Purpose.** Let developers define arbitrary programs and run them in a safe distributed execution environment ([`spec/overview.md`](spec/overview.md) §1). The Typed Program Model is the last general model; the Concrete Execution Model is its instantiation as the actual machine, Entelia-Core composes the actual system on it, and Entelia-SEL gives standard functionality on Core.

- **Atomic Execution Model:** the synchronous reference machine, the first model with a Worker: how a physical Worker realizes the computation of a logical executor. Unit executions applied atomically; history, replay, restore; execution opportunities; robustness against the Worker's behaviour and failure.
- **Distributed Execution Model:** safe asynchronous, distributed realization of Atomic Execution Model executions, preserving their semantics: the simulation between an activation's local execution and the changing authoritative Atomic Execution Model state, execution rights and durability.
- **Typed Program Model:** type-indexed specialized executor semantics over the common executor machine, selected by the type carried in executor data: specialization and conformance only. No Root, authority, authentication, requests or Worker behaviour.
- **Concrete Execution Model:** the Typed Program Model instantiated as the common execution environment of the actual system ([`spec/cem.md`](spec/cem.md)): data representation, open types, the uniform execution contract (allocation names from rights, canonical names), the interfaces (Engine API, Executor SDK, channels, External API) and the conditions on an initial configuration. A concrete instantiation of the Typed Program Model, not another general machine: no new operation, state or transition. Independent of the normative definitions of Registry, Provider, User and other system programs; its registry and provider programs and composition theorems are witnesses and lemmas. No system types, no authentication, identity or trusted lineage. Also has an API specification, a runtime and an SDK (implementation, in `entelia`).
- **Entelia-Core:** the general system composition model ([`spec/core.md`](spec/core.md)): the Standard Program Model, standard interaction contracts and the general form of external implementation contracts, the bootstrap (the actual initial configuration: two ordinary executors, a user executor, the only one exposed, and Root, with one channel), and the system programs User, Root (the initial instance of the generic Registry, not a privileged type or mechanism) and Generic Provider; the generic Registry, Provider, Leaf and environment delegation (stage 3). Registration, discovery, provisioning, connection and termination are compositions of ordinary programs. Core does not depend on SEL. Order: after the Concrete Execution Model.
- **Entelia-SEL (Standard Executor Library):** **boundary:** the execution model and contract are complete through Core; SEL is ordinary programs and interoperability contracts over unchanged Engine semantics, never a condition for execution, never a mandatory scheduling, activation or Agent-architecture pattern (optional patterns only, under their own hypotheses). Standard functionality built on Core ([`spec/sel.md`](spec/sel.md)): Session, Agent, Tool, Workspace, Sandbox, Model (MCP, human interaction), with formal contracts, including Agent- and Tool-specific external implementation contracts; no special privilege or private operation. Order: after Core.

These are mathematical models, not software architecture layers. Software architecture is decided separately, at implementation.

## Current state

- **v0.1.0 released 2026-12-08.** Foundations, the Atomic Execution Model, the Distributed Execution Model, the Typed Program Model, the Concrete Execution Model and Entelia-Core, closed: their definitions, contracts and theorem statements are fixed unless a genuine mathematical deficiency is established.
- **v0.1.1 released 2026-12-10.** Entelia-SEL complete ([`spec/sel.md`](spec/sel.md), `lean/Entelia/SEL/`), and the consolidation of the documents.
- **v0.1.2 released 2026-12-16.** Restorable points and the Store's representation, locality, commutation and distributed executions, and the revised SEL contracts ([`docs/releases/0.1.2.md`](docs/releases/0.1.2.md)). No further release without the user's approval.
- **Normative documents carry no development history.** The paper, `spec/` and Lean comments describe the current system only: no revision histories, approval records, dates, review records, plans, superseded proposals or naming-change notes. History goes to `reports/`, release notes and Git.
- **History.** The development record of every model, with its approvals and decisions: [`reports/development-history.md`](reports/development-history.md).
