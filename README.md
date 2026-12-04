# Entelia — Formal Specification & Verification

Mechanized formal specification and structural safety verification of Entelia in **Lean 4 (`v4.35.0`)** with zero external dependencies.

## Specifications (`spec/`)

| Document | Scope | Status |
|---|---|---|
| [`spec/foundations.md`](spec/foundations.md) | **Machine Foundation ($\mathsf M_0$–$\mathsf M_5$):** State, Executor, Concurrent, Private, Channel, and Capability Channel Machines | Mechanized & proved in `lean/` |
| [`spec/overview.md`](spec/overview.md) | Architecture and verification roadmap | Draft |
| [`spec/kernel.md`](spec/kernel.md) | **Kernel** on $\mathsf M_5$: Provider, atomic commit, history and recovery | Specification draft; Lean definitions and the 13 obligation statements in `lean/Entelia/Kernel/`; K-A1, K-A2, K-B1–K-B5, K-C3 and safety proved; K-C1, K-C2 and group D pending |
| [`spec/engine.md`](spec/engine.md) | **Engine**: distributed machine (general machines, network, faults, ACID Store); the Entelia Runtime with one Engine, Workers and Users; Engine-only Store writes; bounded atomic commit; protocols; refinement to the Kernel | Specification draft; Lean definitions, Indexer contracts, E-T1–E-T12 and the main implication `WorkerContracts ⇒ SafeRuntime` stated in `lean/Entelia/Engine/`; every obligation proved (E-T1 … E-T12, User isolation, trusted mode, `E_Main`) at the concrete level. Next: the abstract Engine semantics over an ACID Store (§10), with obligations A-T1 … A-T9, witness runs and a staged plan (E10.8); the concrete Indexer (bottom layer in `Engine/Index/`) becomes a later implementation refinement |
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
| [`Engine/`](lean/Entelia/Engine/) | Engine definitions (`spec/engine.md`) | The general distributed machine with its reduction and basic facts (`Machine`: `store_change`, `fault_store`, `store_invariant`), the Engine's Kernel instance with logical and physical data (`Data`: `enc_injective`), Store layout and messages (`Store`), decoding and `S_valid` (`Representation`: `decode_genesis`), the Engine program and the Runtime (`Runtime`), the Worker contract (`Worker`: `simpleWorker_contract`), Indexer and boundary contracts, E-T1–E-T12, User isolation, `SafeRuntime` and `E_Main` (`Obligations`: `e_T1`, `e_T2`, `e_T8`, `e_T9`, `admitted_checked`), a concrete run and satisfiable contracts (`Witness`: `engine_reaches_store`, `trivial_contracts`), User isolation (`Proofs`: `e_UserIso`), bounded commit (`Bounds`: `e_T7`), built transactions only and one version per attempt (`Safety`: `built_change`, `e_T10_attempt`), stored contexts on every Execute (`Protocol`: `e_T3_execute`), versions backed by sent Results and E-T3 (`Origin`: `e_T3_origin`, `e_T3`), fresh version and object identifiers (`Fresh`: `fid_agree`), reads agree with later Stores and come from the run's history (`Agree`: `imm_agree`, `agreeImm_of_run`; `Refine`: `hist_run`, `readFrom_run`), decoding reads only the head chain (`Frame`: `decode_keep`), auxiliary transactions keep `S_valid` and the decoded state (`Valid`: `valid_colVer`, `valid_create`, …), provenance of requests and reads (`Prov`: `VJ.trace`), refinement and atomic commit (`Refine`: `e_T4`, `e_T6`, `e_T4_valid`), input preservation, rows arriving during execution included (`Input`: `e_T11`, `commit_read`), no job commits twice (`NoDup`: `e_T10`), the main implication (`Main`: `e_Main`), the trusted mode (`Trusted`: `e_Trusted`), User output isolation (`UserOut`: `e_UserOut`), bounded realizability and conditional recovery (`Live`: `e_T5`, `e_T5_dispatch`, `e_T12`), a valid genesis (`Genesis`: `e_T1_model`), records carry the sent proposal (`Record`: `e_T3_record`) |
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
