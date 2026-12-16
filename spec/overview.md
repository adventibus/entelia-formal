# Entelia — Overview

**Formal specification v0.1.2: Foundations, EM, DEM, SEM, CEM, Entelia-Core and Entelia-SEL.** · Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## 1. Purpose and the mathematical models

**Entelia's purpose.** Let developers define arbitrary programs and run them in a safe distributed execution environment. Entelia is not another programming language for writing programs. It is a general distributed execution system in which any program runs safely under one common execution contract.

**Central guarantee.** It has two parts, with different hypotheses.

1. **Structural safety, unconditional.** Whatever programs run, conforming or not, every reachable state is valid (Foundations, EM, DEM). The DEM checks Foundation legality and $\ell$ on every commit, whoever proposes it, so no conformance hypothesis is needed:
$$\forall\mathcal B.\quad\operatorname{Safe}(\mathsf M_{\mathcal B}).$$
2. **Program guarantees, under conformance.** The guarantees the SEM adds about a set $A$ of executors (type stability, typed creation, their preservation: S-1–S-3), and those of Core and SEL built on them, hold in runs whose commits for $A$ conform:
$$\operatorname{Conforms}_A(\rho)\ \Longrightarrow\ \operatorname{Guarantees}_A(\rho).$$

A wrong program may compute wrong results, and voids the program guarantees of its own executors. It can never change another executor's private state, use an endpoint it does not own, or break the atomicity of an execution. An implementation must enforce the same access limits: an arbitrary native program is not safe by itself.

Entelia is specified as four general mathematical models, the concrete machine that instantiates them (CEM), the composition model of the actual system on it (Entelia-Core, §1.1), and the formal contracts of its standard functionality (Entelia-SEL, §1.2). Each general model solves one problem that the model below leaves open, and adds only the structure that problem needs. These are mathematical models, not software architecture layers: how an implementation is divided into components is decided separately and need not follow these boundaries.

| Model | Question | Purpose | Document | Lean |
|---|---|---|---|---|
| **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$) | What is computation? | The structure of computation and resources that programs use: executors, private data, channels, linear ownership, local structural operations | [`foundations.md`](foundations.md) | `Entelia/Foundation/` |
| **Execution Machine** (EM) | How is that computation executed? | How a Worker (physical, replaceable) realizes the computation of a logical executor: unit executions applied atomically, history, execution opportunities, robustness against the Worker's behaviour and failure (E12). | [`execution.md`](execution.md) | `Entelia/Execution/` |
| **Distributed Execution Machine** (DEM) | How is that execution distributed? | The safe asynchronous, distributed realization of the EM by independent Workers, preserving its semantics and robustness | [`distributed.md`](distributed.md) | `Entelia/Distributed/` |
| **Specialized Executor Machine** (SEM) | What does each executor compute? | The execution semantics of developer-defined programs, selected by the type carried in executor data: specialization and conformance only | [`specialized.md`](specialized.md) | `Entelia/Specialized/` |
| **Concrete Executor Machine** (CEM) | On which machine does the actual system run? | The SEM instantiated as a common execution environment: data representation, open types, the uniform execution contract, interfaces, conditions on an initial configuration; registration, discovery and provisioning shown expressible by witness programs | [`cem.md`](cem.md) | `Entelia/CEM/` |
| **Entelia-Core** (formal specification) | How is the actual system composed? | The Standard Program Model, interaction and external implementation contracts, the bootstrap ($u$ and Root), and the system programs User, Root and Generic Provider | [`core.md`](core.md) | `Entelia/Core/` |
| **Entelia-SEL** (formal contracts) | Which standard functionality does Entelia provide? | Ordinary programs and interoperability contracts on Core: external authorization, the call protocol, Tool, the standard environment (registries, resolution, membership), configured provisioning, Session and the User executor, discovery, Auth Service, User Interaction, Workspace, Sandbox, Agent, external functionality, confinement | [`sel.md`](sel.md) | `Entelia/SEL/` |

**Executor and Worker.** An executor is the logical subject of computation: it exists in the machine, from Spawn to termination, with private data, endpoints and ownership. A Worker is the physical realization of that computation, abstracted: it may fail and be replaced, and its temporary state is not part of the machine. $\mathsf M_0$–$\mathsf M_5$ define the executors' computations; the EM is the first model with a Worker. Its question is how the semantics of the logical machine is kept against the behaviour and failure of physical Workers; atomicity, durability and robustness are the guarantees that separation needs.

**EM and DEM.** The EM is the synchronous reference machine: logically one Worker, and an execution is computed from and applied to the same state. The DEM is its asynchronous realization: many Workers compute at once, each from a local view observed earlier, and the result is realized on the later actual state. Execution rights make explicit, for a distributed setting, the exclusivity that is implicit in the EM. The DEM preserves the EM's execution semantics; it does not invent new execution rules.

**The SEM is the last general model.** No further machine follows it. The CEM is not another general machine: it is the SEM with fixed parameters and Worker contract, and it adds no operation, state or transition. Entelia-Core composes programs on it and adds none either. If a property below turns out to be missing, the model responsible for it is completed instead:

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
| the actual machine: data, execution contract, interfaces | CEM |
| the actual system: initial configuration, system programs, composition | Entelia-Core |
| Session, Agent, Tool and the Agent's environment | Entelia-SEL |

Inside the Mathematical Foundations, $\mathsf M_0$ (State Machine), $\mathsf M_1$ (Executor), $\mathsf M_2$ (Concurrent Executor), $\mathsf M_3$ (Private Executor), $\mathsf M_4$ (Channel) and $\mathsf M_5$ (Capability Channel) are successive specializations. The EM, the DEM and the SEM are not further levels of that chain. Each is a model of its own, built on the one before it. Core's initial configuration has two ordinary executors, a user executor exposed to the outside world and Root, connected by one channel (`core.md` C7); Provider is a role of any executor that creates others; the CEM knows neither (`cem.md` K0). Authentication and authorization are programs' own concerns, not the CEM's or Core's. Agent and Tool are standard executors of Entelia-SEL. None of them is a model.

### 1.1 Entelia as a whole

| Part | Role | Where |
|---|---|---|
| Mathematical Foundations | the mathematical structure of computation | this repository |
| EM | atomic execution semantics | this repository |
| DEM | distributed execution semantics | this repository |
| SEM | program specialization semantics | this repository |
| **CEM** | the SEM's concrete system instance and the execution infrastructure | formal specification here; API specification, runtime and SDK in `entelia` |
| **Entelia-Core** | the system composition: Standard Program Model, bootstrap, User, Root, Generic Provider | formal specification here; programs in `entelia` |
| **Entelia-SEL** (Standard Executor Library) | standard functionality built on Core | formal contracts here; executors in `entelia` |
| Applications | services built with Core and SEL | outside Entelia |

The Foundations to the SEM are general mathematical models. Definitions specific to Entelia first appear in the CEM. The design and verification order is

$$\mathsf{Foundations}\to\mathsf{EM}\to\mathsf{DEM}\to\mathsf{SEM}\to\mathsf{CEM}\to\mathsf{Core}\to\mathsf{SEL}.$$

**The CEM** exists to run and compose arbitrary executors safely, not to run Agents. With Core's system programs it has four parts, kept distinct:

| Part | Content | Verified |
|---|---|---|
| Formal Specification | $\mathsf{CEM}[\mathcal T]=\mathsf{SEM}[\mathcal I_{\mathrm{CEM}}]$: data representation, open types, the uniform execution contract, interfaces, initial configurations; general guarantees, and composition guarantees on witness programs ([`cem.md`](cem.md)); the system composition ([`core.md`](core.md)) | Lean, in this repository |
| Core API Specification | Engine API (the DEM transitions), Executor SDK, channel interface, External API (`cem.md` K4) | checked against the formal specification |
| Core Runtime | realizes the EM, the DEM and the CEM contracts; the store gives atomic, durable state | implementation, checked against the specifications |
| Core SDK | programming interfaces to define arbitrary executor types and programs, implement Workers, use channels, build local executions with canonical names, and write reference programs such as a registry and providers; not specific to Agents | implementation |

An API exposes the CEM's semantics; it creates no execution semantics of its own. External ingress, egress and executability use SEM S6 (`cem.md` K4); that an external party is who it claims is a hypothesis on the boundary executor's Worker, not a consequence of the formal model.

### 1.2 Entelia-SEL

**Boundary.** The execution model and its contract are complete through Entelia-Core. SEL is a library of ordinary programs and interoperability contracts over unchanged Engine semantics (`sel.md` SEL0): it is never a condition for execution, adds no operation, state, transition or privilege, and imposes no scheduling, activation or Agent-architecture pattern; the execution patterns it describes are optional, each under its own hypotheses (`sel.md` SEL17). Every SEL program is one a developer could write with the Core SDK. Core stays independent of changes in Agent technology; new harnesses, MCP implementations, model providers or workspace backends extend SEL only.

**Content** (`sel.md`):

| Part | Sections |
|---|---|
| Interfaces, external authorization, the call protocol and keyed grounding, Tool | SEL1–SEL4 |
| The standard environment: standard registry, hierarchical resolution, member record, member migration | SEL5 |
| Configured provisioning; Session $(R,U,\mathcal P)$: a standard registry $R$, a User executor $U$ and the Session Provider's policy | SEL6, SEL7 |
| Discovery (descriptions, listing), Auth Service and credential mediation, User Interaction | SEL8–SEL10 |
| Workspace (scopes), attachment and Sandbox, Agent and the pure standard Agent, external functionality | SEL11–SEL15 |
| Optional patterns, standard configuration, confinement | SEL16–SEL19 |
| Theorems SEL-1–SEL-21, formalization, acceptance runs S5-A–S5-H | SEL20–SEL22 |

Core's formal safety does not extend to external services or physical sandboxes: SEL states what it needs of them as hypotheses on the Workers of the programs that use them ($H_{\mathrm{NR}}$, $H_{\mathrm{scope}}$ and the external implementation contracts of `core.md` C3.7).

**What is an executor.** Not every computation or external interaction is an executor. An executor is for a logical subject that needs, on its own, some of: durable state, an independent lifecycle, distributed execution, recovery from Worker failure, interaction over channels, atomic history. Everything else is ordinary code the Worker runs within one local execution (Compute, unrestricted in Core): parsing, token validation, an OIDC login, a protocol client, library calls. An external call made inside a local execution is an external effect: whether it may be repeated after a Worker failure is the contract of the executor's type. SEL introduces no executor kind that this test does not require.

The design rationale of the EM and the DEM is in [`../reports/2026-12-05-redesign-rationale.md`](../reports/2026-12-05-redesign-rationale.md).

## 2. Relations between the models

The relations differ in kind. Only the Foundations are a chain of one-step refinements.

| Relation | Kind | Statement | Proved |
|---|---|---|---|
| $\mathsf M_{i+1}\to\mathsf M_i$, $i<5$ | one-step refinement | An embedding $\iota$ with $s\to_{i+1}t\Rightarrow\iota(s)\to_i\iota(t)$ (Definition 0.3); composed into $\mathsf M_5\preceq\mathsf M_0$. | yes (`Foundation/Hierarchy.lean`) |
| EM $\to\mathsf M_5$, commit | finite execution path | The projection $\pi(M,J,\eta)=M$ maps one commit to a finite legal $\mathsf M_5$ path of one executor: $k\to_E^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$ (E-A2). Intermediate states of the path are not EM states. | yes |
| EM $\to\mathsf M_5$, restore | restoration | A restore is not a forward execution. It yields $\operatorname{Replay}(M_0,J[{:}i])$, the state committed at that journal boundary, with a legal prefix and $\operatorname{Valid}_E$ (E-D1, E-D2). | yes |
| DEM $\to$ EM, transitions | stuttering projection | The projection $e\mapsto k_e$ maps every DEM transition to no change (acquire, release, revoke, forget), an EM commit, an EM empty commit or an EM restore (D-1); every reachable DEM state has a reachable EM state (D-1 corollary). | yes |
| DEM $\to$ EM, realization | realization | A local execution built on an activation's view is realized as an EM commit on the actual, later state, with the arrivals since observation kept exactly (D-T, D-T exactness, D-I, D-T at the DEM); every local execution under a held right is committable. Every held right stays related to the actual state (D-4, from D-V1 and D-V2). | yes |
| DEM, Store | representation | The Store's representation (summaries at restorable points, rights, issued identities, accumulated arrivals; no journal) has exactly the DEM's transitions, with the same appended records, at every reachable state (D-R2). Under a horizon, a base summary, the records after it and a counter of issued identities suffice (D-R5–D-R7). | yes |
| CEM $\to$ SEM | instantiation | The CEM fixes $\mathcal I_{\mathrm{CEM}}$ (types open) and its execution contract; every SEM result holds for it. | yes (`CEM/`): G2–G6 |
| Core $\to$ CEM | composition | Core's programs are SEM programs on the CEM (P-1); its bootstrap is a CEM initial configuration; its theorems use the CEM's as lemmas. | yes (`Core/`) |
| SEL $\to$ Core | ordinary programs | SEL's programs are Standard Programs or SEM programs on the CEM, composed under Core's contracts; SEL changes no Core definition or theorem. | yes (`SEL/`): SEL-3, SEL-4, SEL-6, SEL-10 item 1, SEL-11–SEL-16, SEL-18, SEL-21 in Lean (some in part), the others derived (`sel.md` SEL20, SEL21.2) |
| SEM $\to$ DEM | program conformance | The SEM adds no state and no transition. Its program relation $\mathcal B$ selects, by type, which local executions an executor's program may commit, including the empty one; every program execution is locally legal. Its guarantees hold for DEM runs in which the commits of the named executors conform. | yes (`Specialized/`): S-1–S-3 |

## 3. Identifiers

Statements and sections are labelled by model: E-… and E0–E12 for the EM, D-… and D0–D12 for the DEM, S-… and S0–S10 for the SEM, K0–K11 for the CEM, C0–C12 for Entelia-Core, SEL0–SEL24 and SEL-1–SEL-21 for Entelia-SEL. Labels stay in doc comments and in each specification's label → Lean table; a Lean name says what its object is, for example `commit_refines_m5` (E-A2), `held_views_related` (D-4), `type_stability` (S-1), `message_provenance` (G5), `system_composition` (C6.4). The vocabulary is the glossary of `reports/naming/proposal.md` §2.

## 4. Verification state

| Work | State |
|---|---|
| Design principles | Done ([`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md)) |
| Mathematical Foundations, specification and Lean | Done |
| EM specification, Lean, concrete run | Done ([`execution.md`](execution.md) E11); E-A3 optional, not proved |
| EM: Worker semantics (Executable, outcomes, robustness, conditional progress) | Done ([`execution.md`](execution.md) E12.6) |
| DEM specification, Lean, concrete run | Done ([`distributed.md`](distributed.md) D11) |
| DEM: preserving Executable | Done ([`distributed.md`](distributed.md) D12): self-targets in the Foundation (Rules 4.12, 5.5, 5.6), D-I, every `LocalExecutionAtCount` under a held right committable, acquire requires `Executable`, the empty commit under every held right, D-W |
| SEM specification, Lean, concrete run | Done: specialization and conformance ([`specialized.md`](specialized.md) S8, S10) |
| CEM specification, Lean, concrete run | Done ([`cem.md`](cem.md) K10, K11) |
| Entelia-Core specification and Lean | Done ([`core.md`](core.md)): System Model (C0–C8), Programming Model (C9), Interfaces (C10), witnesses and formalization (C11, C12); contracts, witnesses and realization runs A–F formalized (C12.3) |
| Core API specification | In `entelia` (§1.1), not part of this formal specification |
| Entelia-SEL specification, Lean, witnesses, acceptance runs | Done ([`sel.md`](sel.md) SEL20–SEL22) |

Every Lean change keeps the gates of `CLAUDE.md`: a clean build, no `sorry`, `admit` or `axiom`, `#print axioms` limited to `propext` and `Quot.sound`, and `leanchecker`. `audit/coverage.py` checks that every Lean name in the label tables of the specifications is a constant of the library with the approved statement.

`lean/Vectors.lean` generates execution vectors for the conformance tests of implementations: CEM runs as data, each transition computed by a function proved sound (`lean/Entelia/Reference/`). It is a reference, not a definition: the semantics is the specification's relations.

## 5. Scope

Safety means every reachable state is valid, including after restore. Liveness, fairness, availability and physical persistence need further hypotheses; none follows from the safety results.
