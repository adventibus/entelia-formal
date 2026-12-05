# Entelia — Formal Specification & Verification

Mechanized formal specification and structural safety verification of Entelia in **Lean 4 (`v4.35.0`)** with zero external dependencies.

Design and formalization rules: [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) (each layer adds only what its own semantics needs; contracts before mechanisms; composition before kinds; proofs follow the specification). Agent rules: [`CLAUDE.md`](CLAUDE.md).

## Specifications (`spec/`)

| Document | Scope | Status |
|---|---|---|
| [`spec/foundations.md`](spec/foundations.md) | **Machine Foundation ($\mathsf M_0$–$\mathsf M_5$):** State, Executor, Concurrent, Private, Channel, and Capability Channel Machines | Mechanized & proved in `lean/` |
| [`spec/overview.md`](spec/overview.md) | Architecture and verification roadmap | Draft |
| [`spec/kernel.md`](spec/kernel.md) | **Kernel** = $\mathsf M_5$ + atomic commit + history: single-executor executions committed atomically, journal, replay, restore, identities derived from history | Specification, rewritten 2026-12-05; Lean in `lean/Entelia/Kernel/`: every theorem proved except the optional K-A3, a concrete run, reviewed (K11) |
| [`spec/engine.md`](spec/engine.md) | **Engine**: execution rights, activations with a local view, realization of local executions on the actual Kernel state (simulation), durability | Specification, rewritten 2026-12-05; Lean in `lean/Entelia/Engine/`: every theorem proved, a concrete run, reviewed (E11) |
| [`spec/redesign.md`](spec/redesign.md) | Rationale for the current Kernel and Engine, audited against `DESIGN_PRINCIPLES.md` §0 | Rationale; `kernel.md` and `engine.md` hold |
| [`spec/core.md`](spec/core.md) | **Core**: typed executors, programs and conformance; Provider, Auth, Agent, Tool as types | Specification draft, started 2026-12-05; common model approved, authority and requests awaiting decisions (C10) |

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
| [`Kernel/`](lean/Entelia/Kernel/) | Kernel (`spec/kernel.md`) | Concrete steps and their link to `RawStep5` (`Witness`: `legalStep_rawStep5`, `legalPath_steps`, `legalPath_valid`, proved), actor and execution (`Execution`), state, references, identity by replay, history legality (`History`), commit, restore, reachability, `Valid_K` (`Commit`), the theorems of K8 stated as propositions (`Statements`); proofs (`Proofs/`): every theorem of K8 proved except the optional K-A3; a concrete run (`Run`) |
| [`Engine/`](lean/Entelia/Engine/) | Engine (`spec/engine.md`) | Local views and local executions (`View`), arrivals from the journal, `Rel`, the realization walk, `Realize`, `UpdR`, `SideOK` (`Realize`), Engine state and transitions (`Machine`), E-V1, E-V2, E-T, E-T exactness, the applicable commit and E-1–E-5 stated as propositions (`Statements`); proofs (`Proofs/`): all proved; a concrete run in a non-cancellative payload monoid (`Run`) |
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
