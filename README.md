# Entelia — Formal Specification & Verification

The mathematical specification of Entelia, mechanized in **Lean 4 (`v4.35.0`)** with zero external dependencies. Entelia's purpose is to let developers define arbitrary programs and run them in a safe distributed execution environment. The specification is a hierarchy of mathematical models: the **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$), the **Atomic Execution Model**, the **Distributed Execution Model** and the **Typed Program Model**, instantiated as the **Concrete Execution Model**, on which **Entelia-Core** composes the actual system and **Entelia-SEL** gives standard functionality as ordinary programs. They are mathematical models, not software architecture layers; their purpose and relations are in [`spec/overview.md`](spec/overview.md). It is the reference specification for the Rust engine and SDKs (`entelia`).

Design and formalization rules: [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) (each model adds only what its own semantics needs; contracts before mechanisms; composition before kinds; proofs follow the specification). Agent rules: [`CLAUDE.md`](CLAUDE.md).

## Status

**0.1.2 is complete and frozen as the reference specification of the first production system.** The Foundations, the Atomic Execution Model, the Distributed Execution Model, the Typed Program Model, the Concrete Execution Model and Core change only for a demonstrated mathematical deficiency, explicitly approved. Problems of an implementation are solved in the implementation.

## Versions

| Version | State | Content |
|---|---|---|
| **0.1.0** | released 2026-12-08 ([`docs/releases/0.1.0.md`](docs/releases/0.1.0.md)) | Foundations, the Atomic Execution Model, the Distributed Execution Model, the Typed Program Model, the Concrete Execution Model and Entelia-Core, specified, mechanized and closed |
| **0.1.1** | released 2026-12-10 ([`docs/releases/0.1.1.md`](docs/releases/0.1.1.md)) | adds Entelia-SEL (specification, Lean, witnesses, acceptance runs) and consolidates the documents; the lower models and Core are unchanged |
| **0.1.2** | released 2026-12-16, names and paper revised 2026-12-17 ([`docs/releases/0.1.2.md`](docs/releases/0.1.2.md)) | restorable points and the Store's representation: the Distributed Execution Model's Store keeps no journal; summaries of a journal; commutation, locality and distributed executions; SEL: key release, closed ends and key retirement, which revise the Tool's record retention, the User executor's key retention, Tool record correctness and ingress record correctness; the User Interaction and Workspace contracts over the whole life of a question and a scope, and observed resolutions. The Foundations and every statement of the Typed Program Model, the Concrete Execution Model and Core are unchanged |

## Documents

| Document | Model or purpose | Lean | Status |
|---|---|---|---|
| [`spec/overview.md`](spec/overview.md) | Purpose, the models and their relations, verification state | — | current |
| [`spec/foundations.md`](spec/foundations.md) | **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$): State, Executor, Concurrent, Private, Channel and Capability Channel Machines | `lean/Entelia/Foundation/` | v0.1.0, proved |
| [`spec/execution.md`](spec/execution.md) | **Atomic Execution Model**: atomic unit executions, journal, replay, restore, Worker semantics | `lean/Entelia/Execution/` | v0.1.0, proved except the optional reverse refinement; journal summaries and locality of steps in 0.1.2 |
| [`spec/distributed.md`](spec/distributed.md) | **Distributed Execution Model**: execution rights, local views, realization on the actual state, durability, preservation of executability, restorable points and the Store's representation, commutation of commits, locality and distributed executions | `lean/Entelia/Distributed/` | v0.1.0, proved; the last three in 0.1.2 |
| [`spec/typed-program.md`](spec/typed-program.md) | **Typed Program Model**: typed executors, programs, dispatch and conformance | `lean/Entelia/TypedProgram/` | v0.1.0, proved |
| [`spec/cem.md`](spec/cem.md) | **Concrete Execution Model**: the Typed Program Model as the common execution environment: data, open types, the uniform execution contract, interfaces, initial configurations | `lean/Entelia/CEM/` | v0.1.0, proved; segments of distributed executions in 0.1.2 |
| [`spec/core.md`](spec/core.md) | **Entelia-Core**: Standard Program Model, interaction, provider and registry contracts, environments, bootstrap, User, Root, Generic Provider and Registry witnesses, realization runs | `lean/Entelia/Core/` | v0.1.0, closed; the saved state run in 0.1.2 |
| [`spec/sel.md`](spec/sel.md) | **Entelia-SEL**: authorization, calls, Tool, standard environment, configured provisioning, Session and User executor, discovery, Auth Service, User Interaction, Workspace, Sandbox, Agent, external functionality, confinement; acceptance runs | `lean/Entelia/SEL/` | v0.1.1, complete; release, closed ends and retirement in 0.1.2 |
| [`spec/example-system.md`](spec/example-system.md) | Design goals of the target application; not a formal model | — | design document |
| [`TERMINOLOGY.md`](TERMINOLOGY.md) | The names of the concepts, for the specification, the paper and every implementation | — | current |
| [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) | Design and formalization principles | — | current |
| [`reports/`](reports/) | Development records: proposals, reviews, audits, the rationale for the current Atomic and Distributed Execution Model ([`reports/2026-12-05-redesign-rationale.md`](reports/2026-12-05-redesign-rationale.md)), the development history ([`reports/development-history.md`](reports/development-history.md)), the records of the naming ([`reports/naming/`](reports/naming/)) | — | records |
| [`docs/paper/entelia-machine-paper.tex`](docs/paper/entelia-machine-paper.tex) ([PDF](docs/paper/entelia-machine-paper.pdf)) | The paper: shared vocabulary of the models | — | paper |
| [`docs/releases/`](docs/releases/) | Release notes | — | per release |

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
| [`CapabilityMachine.lean`](lean/Entelia/Foundation/CapabilityMachine.lean) | $\mathsf M_5$ — Capability Channel | Raw-state validity (`step5_preserves_valid`), $\mathsf M_5 \preceq \mathsf M_4` (`m5_refines_m4`), linear ownership, private isolation, cross-state context sufficiency (`context_sufficiency`), structural locality (`structural_locality_new_channel`, `structural_locality_transfer`), disjoint-configuration component isolation (`component_isolation`: $A \perp B \land A + B \to_5 N$), plus corollaries (`derived_connection`, `empty_terminal`) |
| [`Hierarchy.lean`](lean/Entelia/Foundation/Hierarchy.lean) | $\S 6$ Refinement Summary & Atomic Execution Model Bridge | Transitive one-step chain `m5_refines_m0`, invariant transfer `m0_invariant_to_m5`, and Atomic Execution Model inheritance theorems (`simulation_inherits_m5_invariant`, `simulation_inherits_component_isolation`) |
| [`Execution/`](lean/Entelia/Execution/) | Atomic Execution Model (`spec/execution.md`) | Global steps and their link to `RawStep5` (`GlobalStep`: `legalStep_rawStep5`, `legalPath_steps`, `legalPath_valid`, proved), actor and execution (`Execution`), state, identities by replay, history legality (`History`), commit, restore, reachability, `Valid_E` (`Commit`), its theorems stated as propositions (`Statements`); Worker semantics (`Worker`: the empty commit, `Executable`, `Basis`, and their theorems stated); proofs (`Proofs/`): every theorem proved except the optional reverse refinement; a concrete run (`Run`) |
| [`Distributed/`](lean/Entelia/Distributed/) | Distributed Execution Model (`spec/distributed.md`) | Local views and local executions (`LocalExecution`), arrivals from the journal, `ViewRelated`, the realization walk, `Realize`, `ViewAfterCommit`, `TerminationCondition` (`Realization`), closed views, `LocalExecutionAtCount` and `AsContext` (`LocalExecution`), Distributed Execution Model state and transitions (`Machine`), preservation and advancement of views, realizability of local executions and its necessary condition, completeness of closed views, the applicable commit and empty commit, no lost wakeup and the guarantees of distributed execution stated as propositions (`Statements`); proofs (`Proofs/`): all proved; a concrete run in a non-cancellative payload monoid (`Run`) |
| [`TypedProgram/`](lean/Entelia/TypedProgram/) | Typed Program Model (`spec/typed-program.md`) | The instance, types, programs and their clauses, dispatch, conformance of commits and of runs for a set $A$, creation data (`Instance`); type stability, typed creation and preservation of other executors (`Statements`); proofs, type stability by an invariant over journal prefixes that survives restore (`Proofs/`); a concrete run of the Distributed Execution Model run under a two-type instance, with a non-conforming executor outside $A$, an empty commit and a restore (`Run`) |
| [`CEM/`](lean/Entelia/CEM/) | Concrete Execution Model (`spec/cem.md`) | Allocation names from rights and canonical names (`ChannelNames`), Concrete Execution Model runs `CEMStep` (`Machine`), the instance with the free payload monoid (`Instance`); `prescribed_name_realizability`, `prescribed_names_fresh`, `allocationOccurrence_unique`, `name_preservation`, `message_provenance`, `type_stability_in` to `others_preserved_in`; witness registry and provider programs with `registry_program_entries_owned`, `lookup_connects_requester`, `provision_connects_child`, `provisioned_child_reaches_registry` (`WitnessPrograms`, `Proofs/`); a concrete typed run (`Run`) |
| [`Core/`](lean/Entelia/Core/) | Entelia-Core (`spec/core.md`) | The Standard Program Model and its translation (`StandardProgram`), program refinement, and program transition integrity and invariant preservation over a run's history (`StandardProgram/Proofs/Translation`, `StandardProgram/Proofs/History`); User and Root as Standard Programs (`Bootstrap`, `Bootstrap/Proofs/User`, `Bootstrap/Proofs/Root`, `Bootstrap/Proofs/RootRun`); the User–Root composition (`Bootstrap/Proofs/UserRoot`); concrete runs (`Runs/ProgramRun`, `Runs/BootstrapRun`); contract definitions and the theorems (`Contract/`, `Contract/Proofs/`); the Generic Provider and Generic Registry witnesses with conformance (`Witness/`); realization runs (`Runs/`: `Provisioning`, `RuntimeRegistry`, `Composition`, `CombinedRoles`, `ExternalProvisioning`) |
| [`SEL/`](lean/Entelia/SEL/) | Entelia-SEL (`spec/sel.md`) | Definitions and statements (`Authorization`, `Call`, `Tool`, `Registry`, `Session`, `Discovery`, `Provisioning`, `Workspace`, `Auth`, `UserInteraction`, `Operations`, `Agent`, `ServiceStatements`, `SystemStatements`); proofs (`Proofs/`); witnesses with their contracts (`Witness/`); acceptance runs (`Runs/`); correspondence in [`spec/sel.md`](spec/sel.md#correspondence) |
| [`Reference/`](lean/Entelia/Reference/), [`Vectors.lean`](lean/Vectors.lean) | Reference, not semantics | Concrete Execution Model transitions as an executable function, proved sound (`next_sound`, `refuses_sound`, `run_sound`); a deterministic generator of execution vectors for conformance tests: `lake env lean --run Vectors.lean <directory> <first seed> <count> <commands per run>` |
| [`Checks.lean`](lean/Checks.lean) | Verification & Axiom Audit | End-to-end concrete execution witnesses firing all rules (`initSeed →₅* emptyState5`, derived connection, projection to $\mathsf M_0$) and exhaustive `#print axioms` audit |

## Build & Replay Audit

The gates (build, axioms, `leanchecker` and no gaps, as in `CLAUDE.md`; the coverage of the specification; the comparison with the former SEL contracts; the vector generator) run together with

```bash
reports/naming/audit/gates.sh   # exits non-zero if any gate fails
```

or by hand:

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake build                     # Compiles Entelia library and Checks suite (0 sorry, 0 warnings)
lake env leanchecker Entelia   # Replays every Entelia proof in the standalone kernel checker
lake env leanchecker Checks    # Replays concrete witnesses & checks in standalone kernel checker
```

`audit/coverage.py` compares the theorem tables of `spec/` with the library and with the approved list `audit/required.tsv`, which has a fingerprint of every statement; `--update` approves a change. `audit/mutations.py` tests that it detects removed, renamed and changed statements, gaps and axioms. `audit/names.py` checks the documents and comments for broken references and opaque labels.

All proofs are constructive: `#print axioms` across every theorem depends at most on Lean's built-in `[propext, Quot.sound]` (no `sorryAx`, no user-declared `axiom`s, and not even `Classical.choice`).
