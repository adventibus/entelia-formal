# Entelia — Overview

**Formal specification · Verification roadmap** · Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## 1. Purpose and the mathematical models

**Entelia's purpose.** Let developers define arbitrary programs and run them in a safe distributed execution environment. Entelia is not another programming language for writing programs. It is a general distributed execution system in which any program runs safely under one common execution contract.

**Central guarantee.** It has two parts, with different hypotheses.

1. **Structural safety, unconditional.** Whatever programs run, conforming or not, every reachable state is valid (Foundations, EM, DEM). The DEM checks Foundation legality and $\ell$ on every commit, whoever proposes it, so no conformance hypothesis is needed:
$$\forall\mathcal B.\quad\operatorname{Safe}(\mathsf M_{\mathcal B}).$$
2. **Program guarantees, under conformance.** The guarantees the SEM adds about a set $A$ of executors (type stability, typed creation, their preservation: S-1–S-3), and those of Core and SEL built on them, hold in runs whose commits for $A$ conform:
$$\operatorname{Conforms}_A(\rho)\ \Longrightarrow\ \operatorname{Guarantees}_A(\rho).$$

A wrong program may compute wrong results, and voids the program guarantees of its own executors. It can never change another executor's private state, use an endpoint it does not own, or break the atomicity of an execution. An implementation must enforce the same access limits: an arbitrary native program is not safe by itself.

Entelia is specified as four general mathematical models, the formal model of the actual system that instantiates them (Entelia-Core, §1.1), and the formal contracts of its standard executors (Entelia-SEL, §1.2). Each general model solves one problem that the model below leaves open, and adds only the structure that problem needs. These are mathematical models, not software architecture layers: how an implementation is divided into components is decided separately and need not follow these boundaries.

| Model | Question | Purpose | Document | Lean |
|---|---|---|---|---|
| **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$) | What is computation? | The structure of computation and resources that programs use: executors, private data, channels, linear ownership, local structural operations | [`foundations.md`](foundations.md) | `Entelia/Foundation/` |
| **Execution Machine** (EM) | How is that computation executed? | How a Worker (physical, replaceable) realizes the computation of a logical executor: unit executions applied atomically, history, execution opportunities, robustness against the Worker's behaviour and failure (E12). | [`execution.md`](execution.md) | `Entelia/Execution/` |
| **Distributed Execution Machine** (DEM) | How is that execution distributed? | The safe asynchronous, distributed realization of the EM by independent Workers, preserving its semantics and robustness | [`distributed.md`](distributed.md) | `Entelia/Distributed/` |
| **Specialized Executor Machine** (SEM) | What does each executor compute? | The execution semantics of developer-defined programs, selected by the type carried in executor data: specialization and conformance only | [`specialized.md`](specialized.md) | `Entelia/Specialized/` |
| **Entelia-Core** (formal specification) | How is the actual system built? | The SEM instantiated as a common execution environment: data representation, open types, the uniform execution contract, interfaces, initial configuration; registration, discovery and provisioning as compositions of ordinary programs | [`core.md`](core.md) | `Entelia/Core/` |
| **Entelia-SEL** (formal contracts) | Which standard executors does Entelia provide? | The Standard Program Model and the contracts of the standard executors (User, Root, Generic Provider, Session, Agent, Tool) with external implementations | [`sel.md`](sel.md) (draft) | not yet |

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
| the actual system: data, execution contract, interfaces, initial configuration, composition | Entelia-Core |
| Agent, Tool and the Agent's environment | Entelia-SEL |

Inside the Mathematical Foundations, $\mathsf M_0$ (State Machine), $\mathsf M_1$ (Executor), $\mathsf M_2$ (Concurrent Executor), $\mathsf M_3$ (Private Executor), $\mathsf M_4$ (Channel) and $\mathsf M_5$ (Capability Channel) are successive specializations. The EM, the DEM and the SEM are not further levels of that chain. Each is a model of its own, built on the one before it. Core's initial configuration has two ordinary executors, a user executor exposed to the outside world and Root, connected by one channel; Provider is a role of any executor that creates others; neither is a type of Core (`core.md` C0, C5). Authentication and authorization are programs' own concerns, not Core's. Agent and Tool are standard executors of Entelia-SEL. None of them is a model.

### 1.1 Entelia as a whole

| Part | Role | Where |
|---|---|---|
| Mathematical Foundations | the mathematical structure of computation | this repository |
| EM | atomic execution semantics | this repository |
| DEM | distributed execution semantics | this repository |
| SEM | program specialization semantics | this repository |
| **Entelia-Core** | the SEM's concrete system instance and the execution infrastructure | formal specification here; API specification, runtime and SDK in `entelia` |
| **Entelia-SEL** (Standard Executor Library) | standard executors built with Core | formal contracts here; executors in `entelia` |
| Applications | services built with Core and SEL | outside Entelia |

The Foundations to the SEM are general mathematical models. Definitions specific to Entelia first appear in Entelia-Core. The design and verification order is

$$\mathsf{Foundations}\to\mathsf{EM}\to\mathsf{DEM}\to\mathsf{SEM}\to\mathsf{Core}\to\mathsf{SEL}.$$

**Entelia-Core** exists to run and compose arbitrary executors safely, not to run Agents. It has four parts, kept distinct:

| Part | Content | Verified |
|---|---|---|
| Core Formal Specification | $\mathsf{Core}[\mathcal T]=\mathsf{SEM}[\mathcal I_{\mathrm{Core}}]$: data representation, open types, the uniform execution contract, interfaces, initial configuration; general guarantees, and composition guarantees on concrete programs | Lean, in this repository |
| Core API Specification | Engine API (the DEM transitions), Executor SDK, channel interface, External API (`core.md` C4) | checked against the formal specification |
| Core Runtime | realizes the EM, the DEM and the Core contracts; the store gives atomic, durable state | implementation, checked against the specifications |
| Core SDK | programming interfaces to define arbitrary executor types and programs, implement Workers, use channels, build local executions with canonical names, and write reference programs such as a registry and providers; not specific to Agents | implementation |

An API exposes Core's semantics; it creates no execution semantics of its own. External ingress, egress and executability use SEM S6 (`core.md` C4); that an external party is who it claims is a hypothesis on the boundary executor's Worker, not a consequence of the formal model.

### 1.2 Entelia-SEL

SEL is the set of standard executors defined with the Core SDK: Agent (harness, reasoning, planning, context management, subagent orchestration) and Tool (environment interaction: Workspace, Model, MCP, Sandbox, human interaction). **SEL uses no special Core privilege and no private operation:** every SEL executor is one a developer could implement with the Core SDK. Core stays independent of changes in Agent technology; new harnesses, MCP implementations, model providers or workspace backends extend SEL only.

Each standard executor can have a formal contract:

| Executor | Contract |
|---|---|
| Agent | preservation of execution state; consistency of interaction |
| Tool | relation between external effects and logical execution |
| Workspace | access control, data isolation, concurrent access |
| Model | correspondence of model requests and responses |
| MCP | external service calls and handling of their results |
| Sandbox | isolation of the external execution environment |
| Human interaction | exact pairing of user requests and responses |

Core's formal safety does not extend to external services or physical sandboxes: those need implementation contracts of their own.

**What is an executor.** Not every computation or external interaction is an executor. An executor is for a logical subject that needs, on its own, some of: durable state, an independent lifecycle, distributed execution, recovery from Worker failure, interaction over channels, atomic history. Everything else is ordinary code the Worker runs within one local execution (Compute, unrestricted in Core): parsing, token validation, an OIDC login, a protocol client, library calls. An external call made inside a local execution is an external effect: whether it may be repeated after a Worker failure is the contract of the executor's type. SEL introduces no executor kind that this test does not require.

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
| Core $\to$ SEM | instantiation | Core fixes $\mathcal I_{\mathrm{Core}}$ (types open), $M_0$ and its execution contract; every SEM result holds for it. | specification rewritten; Lean next |
| SEM $\to$ DEM | program conformance | The SEM adds no state and no transition. Its program relation $\mathcal B$ selects, by type, which local executions an executor's program may commit, including the empty one; every program execution is locally legal. Its guarantees hold for DEM runs in which the commits of the named executors conform. | yes (`Specialized/`): S-1–S-3 |

## 3. Identifiers

Statements and sections are labelled by model: E-… and E0–E12 for the EM, D-… and D0–D12 for the DEM, S-… and S0–S10 for the SEM, C0–C11 for Entelia-Core. The Lean names follow: for example `e_A2`, `d_4`, `EState`, `DState`, `ReachD`.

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
| 6 | SEM Lean, concrete run, review | Done 2026-12-06 ([`specialized.md`](specialized.md) S8) |
| 7 | Entelia-Core specification | Approved 2026-12-06, rewritten after review ([`core.md`](core.md) C11) |
| 8 | Entelia-Core Lean, concrete run, review | Next ([`core.md`](core.md) C10) |
| 9 | Core API specification | After the Core formal specification |
| 10 | Entelia-SEL formal contracts | After Core |

Every Lean change keeps the gates of `CLAUDE.md`: a clean build, no `sorry`, `admit` or `axiom`, `#print axioms` limited to `propext` and `Quot.sound`, and `leanchecker`.

## 5. Scope

Safety means every reachable state is valid, including after restore. Liveness, fairness, availability and physical persistence need further hypotheses; none follows from the safety results.
