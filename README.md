# Entelia — Formal Specification & Verification

Mechanized formal specification and structural safety verification of Entelia in **Lean 4 (`v4.35.0`)** with zero external dependencies.

Design and formalization rules: [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) (each layer adds only what its own semantics needs; contracts before mechanisms; composition before kinds; proofs follow the specification). Agent rules: [`CLAUDE.md`](CLAUDE.md).

## Specifications (`spec/`)

| Document | Scope | Status |
|---|---|---|
| [`spec/foundations.md`](spec/foundations.md) | **Machine Foundation ($\mathsf M_0$–$\mathsf M_5$):** State, Executor, Concurrent, Private, Channel, and Capability Channel Machines | Mechanized & proved in `lean/` |
| [`spec/overview.md`](spec/overview.md) | Architecture and verification roadmap | Draft |
| [`spec/kernel.md`](spec/kernel.md) | **Kernel** on $\mathsf M_5$: Provider, atomic commit, history and recovery | Specification draft; Lean definitions and the 13 obligation statements in `lean/Entelia/Kernel/`; K-A1, K-A2, K-B1–K-B5, K-C3 and safety proved; K-C1, K-C2 and group D pending |
| [`spec/engine.md`](spec/engine.md) | **Engine**: the Kernel with execution roles (Engine, Worker, Store, User), jobs as Start and Done/Fail executions of the executor with the Worker's computation as an external effect, an abstract atomic durable Store, recoverability, and the boundary | Specification draft, rewritten 2026-12-04. The Lean model is being rebuilt to it (plan E9); the earlier Engine and its proofs are in the Git history at `c5d5521` |
| [`spec/redesign.md`](spec/redesign.md) | **Redesign proposal**: the Kernel adds no operation and no data structure to $\mathsf M_5$: it takes a legal path of one executor's steps as one atomic execution, records it, and derives executor identity from that history. Executor types, Root, requests, registry and authority move to Core; providers are a primitive of no layer; the Engine adds execution ownership (a holder per executor), a journal version and a conditional durable commit | Proposal, revised 2026-12-05; boundary conditions settled in R8; not yet adopted into `kernel.md` and `engine.md` |
| [`spec/core.md`](spec/core.md) | Core: standard Providers (Auth/Session, Agent, Tool) | Draft |

## Lean 4 Verification (`lean/`)

The Lean formalization establishes the complete transitive one-step refinement hierarchy

$$\mathsf M_5 \preceq \mathsf M_4 \preceq \mathsf M_3 \preceq \mathsf M_2 \preceq \mathsf M_1 \preceq \mathsf M_0$$

and organizes all theorems into **Validity Preservation**, **Refinement**, and **Characteristic Structural Guarantees** (reusable directly by upper layers such as $\mathcal K \preceq^* \mathsf M_5$), cleanly separated from derived corollaries and execution witnesses:

| Module | Machine / Layer | Key Verified Results |
|---|---|---|
| [`Preliminaries.lean`](lean/Entelia/Foundation/Preliminaries.lean) | Supporting Algebra | `CommMonoid`, `Infinite`, extensional `FinSet` / `FinMap`, resource algebra `Res` ($r[0_C] \ne 0$, disjoint union) |
| [`M0_StateMachine.lean`](lean/Entelia/Foundation/M0_StateMachine.lean) | $\mathsf M_0$ — State Machine | `Refines` ($\preceq$), composition (`Refines.trans`), `SimulatesStar` ($\preceq^*$), invariant pullback |
| [`M1_ExecutorMachine.lean`](lean/Entelia/Foundation/M1_ExecutorMachine.lean) | $\mathsf M_1$ — Executor Machine | Control/data execution decomposition, $\mathsf M_1 \preceq \mathsf M_0$ (`m1_refines_m0`) |
| [`M2_ConcurrentMachine.lean`](lean/Entelia/Foundation/M2_ConcurrentMachine.lean) | $\mathsf M_2$ — Concurrent Executor | Dispatcher realization $\mathsf M_2 \preceq \mathsf M_1$, execution frame & lifecycle safety (`step2_frame_and_lifecycle`), coordinate equivariance (`step2_equivariant`) |
| [`M3_PrivateMachine.lean`](lean/Entelia/Foundation/M3_PrivateMachine.lean) | $\mathsf M_3$ — Private Executor | $\mathsf M_3 \preceq \mathsf M_2$, private data isolation (`private_data_isolation`), execution & allocation independence |
| [`M4_ChannelMachine.lean`](lean/Entelia/Foundation/M4_ChannelMachine.lean) | $\mathsf M_4$ — Channel Machine | Raw-state validity preservation (`step4_preserves_valid`), $\mathsf M_4 \preceq \mathsf M_3` (`m4_refines_m3`), linear ownership, payload decomposition $C^{R_M} \simeq \prod_{a,b} E_{ab}$ (`payload_decomp_equiv`), directed access safety ($I_a \cap W_a = \{a\}$, uniform write, complementary read) |
| [`M5_CapabilityMachine.lean`](lean/Entelia/Foundation/M5_CapabilityMachine.lean) | $\mathsf M_5$ — Capability Channel | Raw-state validity (`step5_preserves_valid`), $\mathsf M_5 \preceq \mathsf M_4` (`m5_refines_m4`), linear ownership, private isolation, cross-state local-view sufficiency (`local_view_sufficiency`), structural locality (`structural_locality_new_channel`, `structural_locality_transfer`), disjoint-configuration component isolation (`component_isolation`: $A \perp B \land A + B \to_5 N$), plus corollaries (`derived_connection`, `empty_terminal`) |
| [`Hierarchy.lean`](lean/Entelia/Foundation/Hierarchy.lean) | $\S 6$ Refinement Summary & Kernel Bridge | Transitive one-step chain `m5_refines_m0`, invariant transfer `m0_invariant_to_m5`, and Kernel inheritance theorems (`kernel_inherits_m5_invariant`, `kernel_inherits_component_isolation`) |
| [`Kernel/`](lean/Entelia/Kernel/) | Kernel definitions (`spec/kernel.md`) | Concrete witness and replay (`Witness`), data and references (`Basic`), journal semantics and authority (`Journal`), commit / restore / reachability (`Commit`), `Valid_K` (`Invariant`), the 13 obligations as statements (`Obligations`), provision realizability for every model (`Realize`), realizability of the other kinds for every model (`RealizeKinds`), what a commit changes (`Frame`, `Effect`), preservation of `Valid_K` for every model (`Preserve`), a concrete model (`Model`) and a concrete lifecycle run (`Run`). Proved so far: legal witnesses are `RawStep5` paths (`legalStep_rawStep5`, `legalPath_steps`, `legalPath_valid`), K-A2 (`k_A2`), K6.3 (`commit_appends`), K-B1–K-B4 (`k_B1` … `k_B4`), K-C3 and safety (`k_C3`, `safety`), K-A1, K-C3 and safety for the concrete model (`Model.k_A1`, `Model.k_C3_model`, `Model.safety_model`), K-B5 with recovery after termination (`Model.k_B5`, `Model.restore_recovers`) |
| [`Engine/`](lean/Entelia/Engine/) | Engine definitions (`spec/engine.md`) | The earlier Engine model, to be replaced by the plan of `spec/engine.md` E9 (stages L1–L8); its theorems are not claims of the new model |
| [`Checks.lean`](lean/Checks.lean) | Verification & Axiom Audit | End-to-end concrete execution witnesses firing all rules (`initSeed →₅* emptyState5`, derived connection, projection to $\mathsf M_0$) and exhaustive `#print axioms` audit |

## Build & Replay Audit

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake build                     # Compiles Entelia library and Checks suite (0 sorry, 0 warnings)
lake env leanchecker Entelia   # Replays Entelia Foundation proofs in standalone kernel checker
lake env leanchecker Checks    # Replays concrete witnesses & checks in standalone kernel checker
```

All proofs are constructive: `#print axioms` across every theorem depends at most on Lean's built-in `[propext, Quot.sound]` (no `sorryAx`, no user-declared `axiom`s, and not even `Classical.choice`).
