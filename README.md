# Entelia — Formal Specification & Verification

**Version 0.1.0, release candidate.** The first v0.1.0 (2026-12-07) was withdrawn the same day; its replacement follows the terminology and naming refactor (`reports/naming/proposal.md`) and its closing review, and is published only after approval. Contents: the Mathematical Foundations, EM, DEM, SEM, CEM and Entelia-Core, specified, mechanized in Lean and closed: the mathematical execution foundation and the system composition contracts of Entelia, the reference specification for the Rust engine and SDKs. Entelia-SEL is not part of this version. Release notes (to be dated at release): [`docs/releases/0.1.0.md`](docs/releases/0.1.0.md).

Mechanized formal specification and structural safety verification of Entelia in **Lean 4 (`v4.35.0`)** with zero external dependencies.

Design and formalization rules: [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) (each model adds only what its own semantics needs; contracts before mechanisms; composition before kinds; proofs follow the specification). Agent rules: [`CLAUDE.md`](CLAUDE.md).

The specification is a hierarchy of mathematical models: the **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$), the **Execution Machine** (EM), the **Distributed Execution Machine** (DEM) and the **Specialized Executor Machine** (SEM), instantiated as the **Concrete Executor Machine** (CEM), on which **Entelia-Core** composes the actual system and **Entelia-SEL** gives standard functionality. They are mathematical models, not software architecture layers; their purpose (let developers define arbitrary programs and run them in a safe distributed execution environment) and relations are described in [`spec/overview.md`](spec/overview.md).

## Specifications (`spec/`)

| Document | Scope | Status |
|---|---|---|
| [`spec/foundations.md`](spec/foundations.md) | **Mathematical Foundations ($\mathsf M_0$–$\mathsf M_5$):** State, Executor, Concurrent, Private, Channel, and Capability Channel Machines | v0.1.0 · Mechanized & proved in `lean/` |
| [`spec/overview.md`](spec/overview.md) | Architecture and verification roadmap | v0.1.0 |
| [`spec/execution.md`](spec/execution.md) | **Execution Machine (EM)** = $\mathsf M_5$ + atomic execution + history + Worker semantics: how a Worker realizes an executor's computation; the unit execution, applied atomically; journal, replay, restore, identities derived from history | v0.1.0 · Specification, rewritten 2026-12-05; Lean in `lean/Entelia/Execution/`: every theorem proved except the optional E-A3, a concrete run, reviewed (E11). Worker semantics (E12): approved 2026-12-06 and proved (E-SP, E-X1, E-X2, E-B), with an empty commit in the concrete run |
| [`spec/distributed.md`](spec/distributed.md) | **Distributed Execution Machine (DEM)**: execution rights, activations with a local view, realization of local executions on the actual EM state (simulation), durability | v0.1.0 · Specification, rewritten 2026-12-05; Lean in `lean/Entelia/Distributed/`: every theorem proved, a concrete run, reviewed (D11). D12 done: option 3 (every local execution under a held right is committable: D-I, D-T at the DEM), acquire requires `Executable`, the empty commit, D-W |
| [`spec/redesign.md`](spec/redesign.md) | Rationale for the current EM and DEM, audited against `DESIGN_PRINCIPLES.md` §0 | Rationale; `execution.md` and `distributed.md` hold |
| [`spec/specialized.md`](spec/specialized.md) | **Specialized Executor Machine (SEM)**: typed executors, programs, dispatch and conformance | v0.1.0 · Specification approved 2026-12-06, reduced to specialization and conformance (S10); Lean in `lean/Entelia/Specialized/`: S-1–S-3 proved, a concrete run (S8) |
| [`spec/cem.md`](spec/cem.md) | **Concrete Executor Machine (CEM)**, formerly Entelia-Core: the SEM instantiated as the common execution environment of the actual system: data, open types, the uniform execution contract, interfaces, conditions on initial configurations; registration, discovery and provisioning as compositions of ordinary programs, shown by witnesses | v0.1.0 · Specification approved and closed 2026-12-06 (K11); Lean in `lean/Entelia/CEM/`: G2–G6, composition lemmas, concrete runs (K10) |
| [`spec/core.md`](spec/core.md) | **Entelia-Core**: the system composition model: Standard Program Model, common executor contracts (X1, X2), Generic Provider and Generic Registry with contracts P and R, environments (E0–E3), bootstrap ($u$ and Root), User, Root | v0.1.0 · Closed 2026-12-07 after its closing review (C12.3): every C8 guarantee proved or recorded with its derivation; Lean in `lean/Entelia/Core/`: C-L1–C-L7, contracts (`Contract/`), witnesses (`Witness/`), realization runs A–E |
| [`spec/sel.md`](spec/sel.md) | **Entelia-SEL**: Session, Agent, Tool, Workspace, Sandbox, Model contracts with external implementations | Not in v0.1.0: draft, not approved (next version) |

## Lean 4 Verification (`lean/`)

The Lean formalization establishes the complete transitive one-step refinement hierarchy

$$\mathsf M_5 \preceq \mathsf M_4 \preceq \mathsf M_3 \preceq \mathsf M_2 \preceq \mathsf M_1 \preceq \mathsf M_0$$

and organizes all theorems into **Validity Preservation**, **Refinement**, and **Characteristic Structural Guarantees** (reusable directly by upper models such as $\mathrm{EM} \preceq^* \mathsf M_5$), cleanly separated from derived corollaries and execution witnesses:

| Module | Machine / Model | Key Verified Results |
|---|---|---|
| [`Preliminaries.lean`](lean/Entelia/Foundation/Preliminaries.lean) | Supporting Algebra | `CommMonoid`, `Infinite`, extensional `FinSet` / `FinMap`, resource algebra `ResourceConfiguration` ($r[0_C] \ne 0$, disjoint union) |
| [`StateMachine.lean`](lean/Entelia/Foundation/StateMachine.lean) | $\mathsf M_0$ — State Machine | `Refines` ($\preceq$), composition (`Refines.trans`), `SimulatesStar` ($\preceq^*$), invariant pullback |
| [`ExecutorMachine.lean`](lean/Entelia/Foundation/ExecutorMachine.lean) | $\mathsf M_1$ — Executor Machine | Control/data execution decomposition, $\mathsf M_1 \preceq \mathsf M_0$ (`m1_refines_m0`) |
| [`ConcurrentMachine.lean`](lean/Entelia/Foundation/ConcurrentMachine.lean) | $\mathsf M_2$ — Concurrent Executor | Dispatcher realization $\mathsf M_2 \preceq \mathsf M_1$, execution frame & lifecycle safety (`step2_frame_and_lifecycle`), coordinate equivariance (`step2_equivariant`) |
| [`PrivateMachine.lean`](lean/Entelia/Foundation/PrivateMachine.lean) | $\mathsf M_3$ — Private Executor | $\mathsf M_3 \preceq \mathsf M_2$, private data isolation (`private_data_isolation`), execution & allocation independence |
| [`ChannelMachine.lean`](lean/Entelia/Foundation/ChannelMachine.lean) | $\mathsf M_4$ — Channel Machine | Raw-state validity preservation (`step4_preserves_valid`), $\mathsf M_4 \preceq \mathsf M_3` (`m4_refines_m3`), linear ownership, payload decomposition $C^{R_M} \simeq \prod_{a,b} E_{ab}$ (`payloadDecomposition`), directed access safety ($I_a \cap W_a = \{a\}$, uniform write, complementary read) |
| [`CapabilityMachine.lean`](lean/Entelia/Foundation/CapabilityMachine.lean) | $\mathsf M_5$ — Capability Channel | Raw-state validity (`step5_preserves_valid`), $\mathsf M_5 \preceq \mathsf M_4` (`m5_refines_m4`), linear ownership, private isolation, cross-state local-view sufficiency (`context_sufficiency`), structural locality (`structural_locality_new_channel`, `structural_locality_transfer`), disjoint-configuration component isolation (`component_isolation`: $A \perp B \land A + B \to_5 N$), plus corollaries (`derived_connection`, `empty_terminal`) |
| [`Hierarchy.lean`](lean/Entelia/Foundation/Hierarchy.lean) | $\S 6$ Refinement Summary & EM Bridge | Transitive one-step chain `m5_refines_m0`, invariant transfer `m0_invariant_to_m5`, and EM inheritance theorems (`simulation_inherits_m5_invariant`, `simulation_inherits_component_isolation`) |
| [`Execution/`](lean/Entelia/Execution/) | EM (`spec/execution.md`) | Global steps and their link to `RawStep5` (`GlobalStep`: `legalStep_rawStep5`, `legalPath_steps`, `legalPath_valid`, proved), actor and execution (`Execution`), state, identities by replay, history legality (`History`), commit, restore, reachability, `Valid_E` (`Commit`), the theorems of E8 stated as propositions (`Statements`); Worker semantics (`Worker`: the empty commit, `Executable`, `Basis`, E-SP, E-X1, E-X2, E-B stated); proofs (`Proofs/`): every theorem of E8 and E12 proved except the optional E-A3; a concrete run (`Run`) |
| [`Distributed/`](lean/Entelia/Distributed/) | DEM (`spec/distributed.md`) | Local views and local executions (`LocalExecution`), arrivals from the journal, `ViewRelated`, the realization walk, `Realize`, `ViewAfterCommit`, `TerminationCondition` (`Realization`), closed views, `LocalExecutionAtCount` and `AsContext` (`LocalExecution`), DEM state and transitions (`Machine`), D-V1, D-V2, D-T, D-T exactness, D-I, the applicable commit and empty commit, D-W and D-1–D-5 stated as propositions (`Statements`); proofs (`Proofs/`): all proved; a concrete run in a non-cancellative payload monoid (`Run`) |
| [`Specialized/`](lean/Entelia/Specialized/) | SEM (`spec/specialized.md`) | The instance, types, programs and their clauses, dispatch, conformance of commits and of runs for a set $A$, creation data (`Instance`); S-1, S-2, S-3 (`Statements`); proofs, S-1 by an invariant over journal prefixes that survives restore (`Proofs/`); a concrete run of the DEM run under a two-type instance, with a non-conforming executor outside $A$, an empty commit and a restore (`Run`) |
| [`CEM/`](lean/Entelia/CEM/) | CEM (`spec/cem.md`) | Allocation names from rights and canonical names (`ChannelNames`), CEM runs `CEMStep` (`Machine`), the instance with the free payload monoid (`Instance`); G2 `prescribed_name_realizability`, G3 `prescribed_names_fresh`/`allocationOccurrence_unique`, G4 `name_preservation`, G5 `message_provenance`, G6 `type_stability_in`–`others_preserved_in`; witness registry and provider programs with `registry_program_entries_owned`, `lookup_connects_requester`, `provision_connects_child`, `provisioned_child_reaches_registry` (`WitnessPrograms`, `Proofs/`); a concrete typed run (`Run`) |
| [`Core/`](lean/Entelia/Core/) | Entelia-Core (`spec/core.md`) | The Standard Program Model and its translation (`StandardProgram`), P-1 and P-2/P-6 over a run's history (`StandardProgram/Proofs/Translation`, `StandardProgram/Proofs/History`); User and Root as Standard Programs (`Bootstrap`, `Bootstrap/Proofs/User`, `Bootstrap/Proofs/Root`, `Bootstrap/Proofs/RootRun`); the User–Root composition (`Bootstrap/Proofs/UserRoot`); concrete runs (`Runs/ProgramRun`, `Runs/BootstrapRun`); contract definitions and the C8.4 theorems (`Contract/`, `Contract/Proofs/`); the Generic Provider and Generic Registry witnesses with conformance (`Witness/`); realization runs A–E (`Runs/`: `Provisioning`, `RuntimeRegistry`, `Composition`, `CombinedRoles`, `ExternalProvisioning`) |
| [`Checks.lean`](lean/Checks.lean) | Verification & Axiom Audit | End-to-end concrete execution witnesses firing all rules (`initSeed →₅* emptyState5`, derived connection, projection to $\mathsf M_0$) and exhaustive `#print axioms` audit |

## Build & Replay Audit

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake build                     # Compiles Entelia library and Checks suite (0 sorry, 0 warnings)
lake env leanchecker Entelia   # Replays every Entelia proof in the standalone kernel checker
lake env leanchecker Checks    # Replays concrete witnesses & checks in standalone kernel checker
```

All proofs are constructive: `#print axioms` across every theorem depends at most on Lean's built-in `[propext, Quot.sound]` (no `sorryAx`, no user-declared `axiom`s, and not even `Classical.choice`).
