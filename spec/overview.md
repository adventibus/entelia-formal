# Entelia — Overview

**Formal specification · Verification roadmap** · Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## 1. Purpose and the mathematical models

**Entelia's purpose.** Let developers define arbitrary programs and run them in a safe distributed execution environment. Entelia is not another programming language for writing programs. It is a general distributed execution system in which any program runs safely under one common execution contract.

**Central guarantee.** Whatever program $\mathcal B_\tau$ a developer defines, if the executions committed for it conform to the common execution contract, the structural safety of the whole machine is kept:

$$\forall\mathcal B_\tau.\quad\operatorname{Conforms}(\mathcal B_\tau)\ \Longrightarrow\ \operatorname{Safe}(\mathsf M_{\mathcal B_\tau}).$$

A wrong program may compute wrong results. It can never change another executor's private state, use an endpoint it does not own, or break the atomicity of an execution. An implementation must enforce the same access limits: an arbitrary native program is not safe by itself.

Entelia is specified as four general mathematical models and one instantiation of them, Entelia-Core. Each general model solves one problem that the model below leaves open, and adds only the structure that problem needs. These are mathematical models, not software architecture layers: how an implementation is divided into components is decided separately and need not follow these boundaries.

| Model | Question | Purpose | Document | Lean |
|---|---|---|---|---|
| **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$) | What is computation? | The structure of computation and resources that programs use: executors, private data, channels, linear ownership, local structural operations | [`foundations.md`](foundations.md) | `Entelia/Foundation/` |
| **Execution Machine** (EM) | How is that computation executed? | How a Worker (physical, replaceable) realizes the computation of a logical executor: unit executions applied atomically, history, execution opportunities, robustness against the Worker's behaviour and failure (E12 proposed). | [`execution.md`](execution.md) | `Entelia/Execution/` |
| **Distributed Execution Machine** (DEM) | How is that execution distributed? | The safe asynchronous, distributed realization of the EM by independent Workers, preserving its semantics and robustness | [`distributed.md`](distributed.md) | `Entelia/Distributed/` |
| **Specialized Executor Machine** (SEM) | What does each executor compute? | The execution semantics of developer-defined programs, selected by the type carried in executor data: specialization and conformance only | [`specialized.md`](specialized.md) | not yet |
| **Entelia-Core** | How is the actual system built? | The SEM instantiated: Core's data, programs (Root, Provider, Auth, Agent, Tool, …), initial state and Worker contract, and the system's safety | [`core.md`](core.md) | not yet |

**Executor and Worker.** An executor is the logical subject of computation: it exists in the machine, from Spawn to termination, with private data, endpoints and ownership. A Worker is the physical realization of that computation, abstracted: it may fail and be replaced, and its temporary state is not part of the machine. $\mathsf M_0$–$\mathsf M_5$ define the executors' computations; the EM is the first model with a Worker. Its question is how the semantics of the logical machine is kept against the behaviour and failure of physical Workers; atomicity, durability and robustness are the guarantees that separation needs.

**EM and DEM.** The EM is the synchronous reference machine: logically one Worker, and an execution is computed from and applied to the same state. The DEM is its asynchronous realization: many Workers compute at once, each from a local view observed earlier, and the result is realized on the later actual state. Execution rights make explicit, for a distributed setting, the exclusivity that is implicit in the EM. The DEM preserves the EM's execution semantics; it does not invent new execution rules.

**The SEM is the last general model.** No further machine follows it. Entelia-Core is not a machine: it is the SEM with fixed parameters, programs, initial state and Worker contract, and it adds no operation, state or transition. If a property below turns out to be missing, the model responsible for it is completed instead:

| Property | Model |
|---|---|
| safe access to resources and data | Foundations |
| the unit of execution and which executors must be executed (Executable) | EM |
| atomicity, history, restore | EM |
| robustness against Worker behaviour and failure | EM, preserved by the DEM |
| concurrent execution and execution rights | DEM |
| preserving Executable, and conditional progress | DEM |
| defining and running arbitrary programs | SEM |
| preserving program semantics | SEM with the DEM |
| the actual system: identity, authentication, Root, management, Provider, Agent, Tool, Worker behaviour | Entelia-Core |

Inside the Mathematical Foundations, $\mathsf M_0$ (State Machine), $\mathsf M_1$ (Executor), $\mathsf M_2$ (Concurrent Executor), $\mathsf M_3$ (Private Executor), $\mathsf M_4$ (Channel) and $\mathsf M_5$ (Capability Channel) are successive specializations. The EM, the DEM and the SEM are not further levels of that chain. Each is a model of its own, built on the one before it. Provider, Auth, Agent and Tool are programs of Entelia-Core, not models.

**Entelia.** The four general models compose; Entelia-Core instantiates them as the actual system, to be defined precisely:

$$\mathsf{Core}=(\mathsf{Foundations}+\mathsf{Execution}+\mathsf{Distribution}+\mathsf{Specialization})[\mathcal I_{\mathrm{Core}}].$$

After that come the interfaces that use the model, and the check that an implementation (the Entelia runtime and SDK) meets Core's semantics.

The reasons for the current EM and DEM are in [`redesign.md`](redesign.md).

## 2. Relations between the models

The relations differ in kind. Only the Foundations are a chain of one-step refinements.

| Relation | Kind | Statement | Proved |
|---|---|---|---|
| $\mathsf M_{i+1}\to\mathsf M_i$, $i<5$ | one-step refinement | An embedding $\iota$ with $s\to_{i+1}t\Rightarrow\iota(s)\to_i\iota(t)$ (Definition 0.3); composed into $\mathsf M_5\preceq\mathsf M_0$. | yes (`Foundation/Hierarchy.lean`) |
| EM $\to\mathsf M_5$, commit | finite execution path | The projection $\pi(M,J,\eta)=M$ maps one commit to a finite legal $\mathsf M_5$ path of one executor: $k\to_E^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$ (E-A2). Intermediate states of the path are not EM states. | yes |
| EM $\to\mathsf M_5$, restore | restoration | A restore is not a forward execution. It yields $\operatorname{Replay}(M_0,J[{:}i])$, the state committed at that journal boundary, with a legal prefix and $\operatorname{Valid}_E$ (E-D1, E-D2). | yes |
| DEM $\to$ EM, transitions | stuttering projection | The projection $e\mapsto k_e$ maps every DEM transition to no change (acquire, release, revoke), an EM commit, an EM empty commit or an EM restore (D-1); every reachable DEM state has a reachable EM state (D-1 corollary). | yes |
| DEM $\to$ EM, realization | realization | A local execution built on an activation's view is realized as an EM commit on the actual, later state, with the arrivals since observation kept exactly (D-T, D-T exactness, D-I, D-T at the DEM); every local execution under a held right is committable. Every held right stays related to the actual state (D-4, from D-V1 and D-V2). | yes |
| Core $\to$ SEM | instantiation | Core fixes $\mathcal I_{\mathrm{Core}}$, $M_0$, its programs and its Worker contract; every SEM result holds for it. | specification not started |
| SEM $\to$ DEM | program conformance | The SEM adds no state and no transition. Its program relation $\mathcal B$ selects, by type, which local executions an executor's program may commit, including the empty one; every program execution is locally legal. Its guarantees hold for DEM runs in which the commits of the named executors conform. | specification approved; Lean next |

## 3. Identifiers

Statements and sections are labelled by model: E-… and E0–E11 for the EM, D-… and D0–D11 for the DEM, S-… and S0–S10 for the SEM, C0–C7 for Entelia-Core. The Lean names follow: for example `e_A2`, `d_4`, `EState`, `DState`, `ReachD`.

## 4. Verification state

| Step | Work | State |
|---|---|---|
| 1 | Design principles | Done |
| 2 | Mathematical Foundations, specification and Lean | Done |
| 3 | EM specification, Lean, concrete run, review | Done ([`execution.md`](execution.md) E11); E-A3 optional, not proved |
| 3a | EM: Worker semantics (Executable, outcomes, robustness, conditional progress) | Done 2026-12-06 ([`execution.md`](execution.md) E12.6) |
| 4 | DEM specification, Lean, concrete run, review | Done ([`distributed.md`](distributed.md) D11) |
| 4a | DEM: preserving Executable; option 3 for `SideOK` | Approved 2026-12-06 ([`distributed.md`](distributed.md) D12). Done 2026-12-06: option 3 (Foundation, DEM: `SideOK` removed, D-I, every `LExecN` under a held right committable), acquire requires `Executable`, the empty commit under every held right, D-W |
| 5 | SEM specification | Approved 2026-12-06; reduced the same day to specialization and conformance ([`specialized.md`](specialized.md) S10) |
| 6 | SEM Lean, concrete run, review | Next |
| 7 | Entelia-Core specification | Scope fixed 2026-12-06 ([`core.md`](core.md)); after the SEM Lean |
| 8 | Entelia-Core Lean, concrete run, review | After the Core specification is approved |

Every Lean change keeps the gates of `CLAUDE.md`: a clean build, no `sorry`, `admit` or `axiom`, `#print axioms` limited to `propext` and `Quot.sound`, and `leanchecker`.

## 5. Scope

Safety means every reachable state is valid, including after restore. Liveness, fairness, availability and physical persistence need further hypotheses; none follows from the safety results.
