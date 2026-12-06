# entelia-formal — rules for agents

The workspace rules in `../CLAUDE.md` also apply:

- **`main`.** Holds release history only.
- **Branches.** Work goes through `docs/*`, `fix/*` or `feature/*` branches into `develop`.
- **Versions, tags and releases.** Never on your own initiative; ask first.

## Main rules

0. **Is this an actual problem?** Before anything else, establish that the problem exists: the model's purpose, the guarantees it needs, and an actual mathematical deficiency against them. Never invent requirements, anticipate hypothetical SEM protocols, keep speculative features as open decisions or deferred work, or keep earlier concepts because they exist. A feature with no established requirement is discarded without options. The same holds for theorems outside the model's purpose.
1. **Follow [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md).** Each model adds only what its own semantics needs. Never move a concept downward to make a current problem easier.
2. **Report before adding.** For an actual problem (rule 0), before introducing any new definition, restriction, assumption, invariant, role or mode, report four answers to the user and wait:
   - why it is necessary;
   - why it belongs to this model;
   - why it cannot be derived from existing definitions;
   - what it excludes.
3. **One model at a time.** Order: EM specification, EM Lean, EM review, then DEM specification, DEM Lean, whole verification, then SEM. Do not change EM and DEM together to solve each other's problems. Do not start SEM protocols while DEM correctness is open.
4. **Foundation is fixed.** M0–M5 stay unchanged unless a genuine mathematical deficiency is demonstrated and the user agrees.
5. **Contracts, not mechanisms.** Specify guarantees (exclusive execution rights, rejection of stale proposals, atomic durable commits, recoverability). Never specify leases, versions, retries, heartbeats, modes or checkers as general semantics. A concrete model may use them as witnesses.
6. **Composition, not kinds.** An EM execution is a legal sequence of M5 steps by one actor, committed atomically. Do not add operation kinds for compositions (bind, provision, request, registration, authorization).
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

## Scope of the models

- **Mathematical Foundations (M0–M5):** the mathematical structure of computation.
**Purpose.** Let developers define arbitrary programs and run them in a safe distributed execution environment ([`spec/overview.md`](spec/overview.md) §1). The SEM is the last general model; Entelia-Core is its instantiation as the actual system.

- **Execution Machine (EM):** the synchronous reference machine, the first model with a Worker: how a physical Worker realizes the computation of a logical executor. Unit executions applied atomically; history, replay, restore; execution opportunities; robustness against the Worker's behaviour and failure.
- **Distributed Execution Machine (DEM):** safe asynchronous, distributed realization of EM executions, preserving their semantics: the simulation between an activation's local execution and the changing authoritative EM state, execution rights and durability.
- **Specialized Executor Machine (SEM):** type-indexed specialized executor semantics over the common executor machine, selected by the type carried in executor data: specialization and conformance only. No Root, authority, authentication, requests or Worker behaviour.
- **Entelia-Core:** the SEM instantiated as the common execution environment of the actual system: data representation, open types, the uniform execution contract (allocation names from rights, canonical names), the interfaces (Engine API, Executor SDK, channels, External API) and the initial configuration. The initial configuration is two ordinary executors, a user executor (the only one exposed) and Root, with one channel; Provider is a role. Registration, discovery, provisioning, connection and termination are compositions of ordinary programs, verified on concrete programs. No system types, no authentication, identity or trusted lineage in Core. No new operation, state or transition. Order: after the SEM Lean. Core also has an API specification, a runtime and an SDK (implementation, in `entelia`).
- **Entelia-SEL (Standard Executor Library):** standard executors built with the Core SDK (Agent, Tool, Workspace, Model, MCP, Sandbox, human interaction), with formal contracts; no special Core privilege or private operation. Order: after Core.

These are mathematical models, not software architecture layers. Software architecture is decided separately, at implementation.

## Current state

- **Specifications.** [`spec/execution.md`](spec/execution.md) and [`spec/distributed.md`](spec/distributed.md) hold the design. [`spec/redesign.md`](spec/redesign.md) is the rationale that led to them.
- **Lean.** EM, DEM and SEM are in `lean/Entelia/Execution/`, `lean/Entelia/Distributed/` and `lean/Entelia/Specialized/`. The EM is complete: every theorem proved except the optional E-A3, a concrete run, and the review in `spec/execution.md` E11. The DEM is complete: every theorem of D4, D5 and D8 proved (including the applicable commit), a concrete run, and the review in `spec/distributed.md` D11. Foundation and EM were not changed for the DEM; the Foundation was later changed for option 3 (self-targets), with the EM and DEM proofs adapted.
- **Approved DEM corrections.** `Rel` clause 4 states that a channel known at both ends has no arrivals; the view has no channel-identity snapshot (identities come from the current journal); the view's payload function is total and meaningful only on its endpoints; commit has no release flag.
- **Approved and formalized 2026-12-06.** EM Worker semantics ([`spec/execution.md`](spec/execution.md) E12) and DEM D12 ([`spec/distributed.md`](spec/distributed.md)), decisions 1–9 with option 3:
  - `Executable`: live, and not declared done by an empty execution `(a,(),V̄)` whose recorded context `V̄` (the context the Worker processed; in the DEM the right's stored view) equals its current context. It governs the start of executions (a selection contract in the EM, an acquire premise in the DEM), never commit.
  - Every commit under a valid right, empty or not, is accepted; the basis condition `(η, |J|)`; robustness contracts; conditional progress under a fairness contract.
  - Option 3: the Foundation allows self-transfer and self-duplication (Rules 4.12, 5.5, 5.6). **Done in spec and Lean**; E12 is **done in Lean** (`Execution/Worker.lean`, `Proofs/Worker.lean`, E12.6). The DEM part of option 3 is **done in spec and Lean**: local dup/xfer branch on `q̄ ∈ O^Λ`, `SideOK` removed, commits require `LExecN` (`term` only at `n = 0` from a closed view), D-I (`Proofs/Closed.lean`), and `D_T_commit` holds for every `LExecN` under a held right. D12 is **done in spec and Lean**: acquire requires `Executable`, the empty commit records the right's view (`Rep`) and is applicable under every held right (`d_T_empty`), D-W. The DEM is complete with E12/D12; the SEM is next.
- **SEM.** [`spec/specialized.md`](spec/specialized.md), approved 2026-12-06 and reduced the same day to pure specialization and conformance (S10): instance $(C,\ell,\mathcal T,\operatorname{dec})$, types, dispatch, conformance as a Worker contract, the empty execution in `B_τ` (S2.4), S-1–S-3. Authority, requests (with the S-4 counterexample), Provider and Auth moved to Entelia-Core as input; Agent and Tool to Entelia-SEL. **SEM Lean done 2026-12-06** (`lean/Entelia/Specialized/`, S8): S-1–S-3 proved, a concrete run. Next: the Core specification.
- **Entelia-Core.** [`spec/core.md`](spec/core.md): first specification approved 2026-12-06; **rewritten 2026-12-06 after review** (C11): Core is a common execution environment, not a set of system programs. Free payload monoid (message provenance), open types, allocation names $(x,n,i)$ from rights for every commit (C3.1), `CanonicalNames` as an SDK convention assumed only by guarantees that need name preservation (C3.2), interfaces with external ingress, egress and executability through SEM S6 (C4), $M_0=\{u,r\}$ with one channel, only $u$ exposed, ordinary rights released and reacquired to observe arrivals (C4, C5), composition and lifecycle derived (C6, C7), general guarantees G1–G6 and composition guarantees on concrete registry and provider programs (C8, C9). Removed: principal identity, authentication, `bound`, trusted lineage, system types. **C-L1 done 2026-12-06** (`lean/Entelia/Core/`, C10): Core runs (`CStepL`), the instance with the free payload monoid, G2 (`c_T_commit`), G3 (`c_fresh`), G4 (`c_preserve`), G6 (`c_S1`–`c_S3`). **C-L2 done** (`Proofs/Provenance.lean`): G5 (`c_provenance`). **C-L3 done**: registry and provider programs, registration consistency (`c_registration_prog`), discovery (`c_discovery`), provisioning and access (`c_provision`). **C-L4 done** (`Core/Run.lean`). **C-L5 done 2026-12-06** after review corrections: decoder both ways (`coreInstance_dec_iff`), access with the far end owned by the registry and kept through the provider's end (`c_access`, `c_owner_kept`), G3 over the whole run (`c_alloc_once`, `c_new_names`, `c_alloc_unique`, `c_restore_replay`), the C9 registry with request messages and a minimal name policy (`Registry`), and a typed run whose four witness types are SEM types (`programs`), with S-1 right after a non-conforming executor's violation (`typed_despite_b`). Registry and provider are roles, not types. **Core approved and closed 2026-12-06** after independent review, with final refinements: G3 over allocation occurrences (`AllocOcc`, `c_allocOcc_unique`), G2's infinite executor-name hypothesis stated, the witness registry as an entry relation, the registration-consistency limit corrected. Next: Entelia-SEL.
- **Entelia-SEL.** [`spec/sel.md`](spec/sel.md): draft 2026-12-06, restructured after review, **not approved**. SEL0 scope; SEL1 Core facts; SEL2 the Standard Program Model $\mathsf P=(S,D,\operatorname{Init},T,H)$ translated into $\mathcal B_\tau$ (optional, not a type; carries forward `state_follows_graph`/`Phi_restores` from `entelia` `0.0.2-dev`, not its machinery; P-1–P-7); SEL3 interaction contracts; SEL4 external implementation contracts $\mathcal B_\tau[\mathcal F]$; SEL5 User (superuser, $H_{admin}$, retains $e_0^+$); SEL6 Root (configuration through $e_0^-$, register path, unique names); SEL7 Generic Provider (initial capabilities); SEL8 Session Provider/Session (`Auth`/`Allow` external, authorized provisioning, protected services); SEL9 Agent; SEL10 Tool, Workspace, Sandbox, Model; SEL11–13 composition, guarantees, formalization. Design accepted by review 2026-12-06; Standard Program Model formalized first. **SEL-L1 done** (`lean/Entelia/SEL/`): P-1 (a valid Standard Program is an SEM program) and the commit expansion with P-2/P-6 on it. **SEL-L2 done** (`Proofs/History.lean`): P-2/P-6 over a run's history (`sel_history`, `sel_graph`, `sel_refine`, `sel_inv`). Next: SEL-L3 (concrete run). Open: registries created at run time, how $D_{SP}$ is filled.
