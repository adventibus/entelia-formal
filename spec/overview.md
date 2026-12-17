# Entelia — Overview

**Formal specification v0.1.2: Foundations, the Atomic Execution Model, the Distributed Execution Model, the Typed Program Model, the Concrete Execution Model, Entelia-Core and Entelia-SEL.** · Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## 1. Purpose and the mathematical models

**Entelia's purpose.** Let developers define arbitrary programs and run them in a safe distributed execution environment. Entelia is not another programming language for writing programs. It is a general distributed execution system in which any program runs safely under one common execution contract.

**Central guarantee.** It has two parts, with different hypotheses.

1. **Structural safety, unconditional.** Whatever programs run, conforming or not, every reachable state is valid (Foundations, the Atomic Execution Model, the Distributed Execution Model). The Distributed Execution Model checks Foundation legality and $\ell$ on every commit, whoever proposes it, so no conformance hypothesis is needed:
$$\forall\mathcal B.\quad\operatorname{Safe}(\mathsf M_{\mathcal B}).$$
2. **Program guarantees, under conformance.** The guarantees the Typed Program Model adds about a set $A$ of executors (type stability, typed creation, their preservation: [the guarantees of typed programs](specialized.md#guarantees-of-the-common-model)), and those of Core and SEL built on them, hold in runs whose commits for $A$ conform:
$$\operatorname{Conforms}_A(\rho)\ \Longrightarrow\ \operatorname{Guarantees}_A(\rho).$$

A wrong program may compute wrong results, and voids the program guarantees of its own executors. It can never change another executor's private state, use an endpoint it does not own, or break the atomicity of an execution. An implementation must enforce the same access limits: an arbitrary native program is not safe by itself.

Entelia is specified as four general mathematical models, the concrete machine that instantiates them (CEM), the composition model of the actual system on it (Entelia-Core, §1.1), and the formal contracts of its standard functionality (Entelia-SEL, §1.2). Each general model solves one problem that the model below leaves open, and adds only the structure that problem needs. These are mathematical models, not software architecture layers: how an implementation is divided into components is decided separately and need not follow these boundaries.

| Model | Question | Purpose | Document | Lean |
|---|---|---|---|---|
| **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$) | What is computation? | The structure of computation and resources that programs use: executors, private data, channels, linear ownership, local structural operations | [`foundations.md`](foundations.md) | `Entelia/Foundation/` |
| **Execution Machine** (EM) | How is that computation executed? | How a Worker (physical, replaceable) realizes the computation of a logical executor: unit executions applied atomically, history, execution opportunities, robustness against the Worker's behaviour and failure ([Worker semantics](execution.md#worker-semantics)). | [`execution.md`](execution.md) | `Entelia/Execution/` |
| **Distributed Execution Machine** (DEM) | How is that execution distributed? | The safe asynchronous, distributed realization of the Atomic Execution Model by independent Workers, preserving its semantics and robustness | [`distributed.md`](distributed.md) | `Entelia/Distributed/` |
| **Specialized Executor Machine** (SEM) | What does each executor compute? | The execution semantics of developer-defined programs, selected by the type carried in executor data: specialization and conformance only | [`specialized.md`](specialized.md) | `Entelia/Specialized/` |
| **Concrete Executor Machine** (CEM) | On which machine does the actual system run? | The Typed Program Model instantiated as a common execution environment: data representation, open types, the uniform execution contract, interfaces, conditions on an initial configuration; registration, discovery and provisioning shown expressible by witness programs | [`cem.md`](cem.md) | `Entelia/CEM/` |
| **Entelia-Core** (formal specification) | How is the actual system composed? | The Standard Program Model, interaction and external implementation contracts, the bootstrap ($u$ and Root), and the system programs User, Root and Generic Provider | [`core.md`](core.md) | `Entelia/Core/` |
| **Entelia-SEL** (formal contracts) | Which standard functionality does Entelia provide? | Ordinary programs and interoperability contracts on Core: external authorization, the call protocol, Tool, the standard environment (registries, resolution, membership), configured provisioning, Session and the User executor, discovery, Auth Service, User Interaction, Workspace, Sandbox, Agent, external functionality, confinement | [`sel.md`](sel.md) | `Entelia/SEL/` |

**Executor and Worker.** An executor is the logical subject of computation: it exists in the machine, from Spawn to termination, with private data, endpoints and ownership. A Worker is the physical realization of that computation, abstracted: it may fail and be replaced, and its temporary state is not part of the machine. $\mathsf M_0$–$\mathsf M_5$ define the executors' computations; the Atomic Execution Model is the first model with a Worker. Its question is how the semantics of the logical machine is kept against the behaviour and failure of physical Workers; atomicity, durability and robustness are the guarantees that separation needs.

**The Atomic Execution Model and the Distributed Execution Model.** The Atomic Execution Model is the synchronous reference machine: logically one Worker, and an execution is computed from and applied to the same state. The Distributed Execution Model is its asynchronous realization: many Workers compute at once, each from a local view observed earlier, and the result is realized on the later actual state. Execution rights make explicit, for a distributed setting, the exclusivity that is implicit in the Atomic Execution Model. The Distributed Execution Model preserves the Atomic Execution Model's execution semantics; it does not invent new execution rules.

**The Typed Program Model is the last general model.** No further machine follows it. The Concrete Execution Model is not another general machine: it is the Typed Program Model with fixed parameters and Worker contract, and it adds no operation, state or transition. Entelia-Core composes programs on it and adds none either. If a property below turns out to be missing, the model responsible for it is completed instead:

| Property | Model |
|---|---|
| safe access to resources and data | Foundations |
| the unit of execution and which executors must be executed (Executable) | Atomic Execution Model |
| atomicity, history, restore | Atomic Execution Model |
| robustness against Worker behaviour and failure | the Atomic Execution Model, preserved by the Distributed Execution Model |
| concurrent execution and execution rights | Distributed Execution Model |
| preserving Executable, and conditional progress | Distributed Execution Model |
| defining and running arbitrary programs | Typed Program Model |
| preserving program semantics | the Typed Program Model with the Distributed Execution Model |
| the actual machine: data, execution contract, interfaces | Concrete Execution Model |
| the actual system: initial configuration, system programs, composition | Entelia-Core |
| Session, Agent, Tool and the Agent's environment | Entelia-SEL |

Inside the Mathematical Foundations, $\mathsf M_0$ (State Machine), $\mathsf M_1$ (Executor), $\mathsf M_2$ (Concurrent Executor), $\mathsf M_3$ (Private Executor), $\mathsf M_4$ (Channel) and $\mathsf M_5$ (Capability Channel) are successive specializations. The Atomic Execution Model, the Distributed Execution Model and the Typed Program Model are not further levels of that chain. Each is a model of its own, built on the one before it. Core's initial configuration has two ordinary executors, a user executor exposed to the outside world and Root, connected by one channel ([bootstrap](core.md#bootstrap-the-actual-systems-initial-configuration)); Provider is a role of any executor that creates others; the Concrete Execution Model knows neither ([the purpose of the concrete model](cem.md#purpose)). Authentication and authorization are programs' own concerns, not the Concrete Execution Model's or Core's. Agent and Tool are standard executors of Entelia-SEL. None of them is a model.

### 1.1 Entelia as a whole

| Part | Role | Where |
|---|---|---|
| Mathematical Foundations | the mathematical structure of computation | this repository |
| Atomic Execution Model | atomic execution semantics | this repository |
| Distributed Execution Model | distributed execution semantics | this repository |
| Typed Program Model | program specialization semantics | this repository |
| **Concrete Execution Model** | the Typed Program Model's concrete system instance and the execution infrastructure | formal specification here; API specification, runtime and SDK in `entelia` |
| **Entelia-Core** | the system composition: Standard Program Model, bootstrap, User, Root, Generic Provider | formal specification here; programs in `entelia` |
| **Entelia-SEL** (Standard Executor Library) | standard functionality built on Core | formal contracts here; executors in `entelia` |
| Applications | services built with Core and SEL | outside Entelia |

The Foundations to the Typed Program Model are general mathematical models. Definitions specific to Entelia first appear in the Concrete Execution Model. The design and verification order is

$$\mathsf{Foundations}\to\mathsf{EM}\to\mathsf{DEM}\to\mathsf{SEM}\to\mathsf{CEM}\to\mathsf{Core}\to\mathsf{SEL}.$$

**The Concrete Execution Model** exists to run and compose arbitrary executors safely, not to run Agents. With Core's system programs it has four parts, kept distinct:

| Part | Content | Verified |
|---|---|---|
| Formal Specification | $\mathsf{CEM}[\mathcal T]=\mathsf{SEM}[\mathcal I_{\mathrm{CEM}}]$: data representation, open types, the uniform execution contract, interfaces, initial configurations; general guarantees, and composition guarantees on witness programs ([`cem.md`](cem.md)); the system composition ([`core.md`](core.md)) | Lean, in this repository |
| Core API Specification | Engine API (the Distributed Execution Model transitions), Executor SDK, channel interface, External API ([the execution and external interfaces](cem.md#interfaces)) | checked against the formal specification |
| Core Runtime | realizes the Atomic Execution Model, the Distributed Execution Model and the Concrete Execution Model contracts; the store gives atomic, durable state | implementation, checked against the specifications |
| Core SDK | programming interfaces to define arbitrary executor types and programs, implement Workers, use channels, build local executions with canonical names, and write reference programs such as a registry and providers; not specific to Agents | implementation |

An API exposes the Concrete Execution Model's semantics; it creates no execution semantics of its own. External ingress, egress and executability use [external input and boundaries](specialized.md#external-input-and-boundaries) ([the execution and external interfaces](cem.md#interfaces)); that an external party is who it claims is a hypothesis on the boundary executor's Worker, not a consequence of the formal model.

### 1.2 Entelia-SEL

**Boundary.** The execution model and its contract are complete through Entelia-Core. SEL is a library of ordinary programs and interoperability contracts over unchanged Engine semantics ([the purpose and boundary of the library](sel.md#purpose-scope-and-boundary)): it is never a condition for execution, adds no operation, state, transition or privilege, and imposes no scheduling, activation or Agent-architecture pattern; the execution patterns it describes are optional, each under its own hypotheses ([execution patterns](sel.md#execution-patterns-interaction-boundaries)). Every SEL program is one a developer could write with the Core SDK. Core stays independent of changes in Agent technology; new harnesses, MCP implementations, model providers or workspace backends extend SEL only.

**Content** (`sel.md`):

| Part | Sections |
|---|---|
| Interfaces, external authorization, the call protocol and keyed grounding, Tool | [the service interfaces](sel.md#interfaces) to [the Tool contract](sel.md#tool) |
| The standard environment: standard registry, hierarchical resolution, member record, member migration | [the standard environment](sel.md#the-standard-environment) |
| Configured provisioning; Session $(R,U,\mathcal P)$: a standard registry $R$, a User executor $U$ and the Session Provider's policy | [configured provisioning](sel.md#configured-provisioning), [Session and User executor](sel.md#session-and-the-user-executor) |
| Discovery (descriptions, listing), Auth Service and credential mediation, User Interaction | [discovery by descriptions and listing](sel.md#discovery-descriptions-and-listing) to [the User Interaction contract](sel.md#user-interaction-service) |
| Workspace (scopes), attachment and Sandbox, Agent and the pure standard Agent, external functionality | [the Workspace contract](sel.md#workspace-resource-service-and-scopes) to [external functionality](sel.md#external-functionality-and-the-workspace-file-interface) |
| Optional patterns, standard configuration, confinement | [model and Tool patterns](sel.md#model-and-tool-patterns) to [confinement](sel.md#confinement) |
| Theorems [the theorems of the library](sel.md#theorems), formalization, acceptance runs [the acceptance runs](sel.md#acceptance-runs) | [the theorems of the library](sel.md#theorems) to [the acceptance runs](sel.md#acceptance-runs) |

Core's formal safety does not extend to external services or physical sandboxes: SEL states what it needs of them as hypotheses on the Workers of the programs that use them ($H_{\mathrm{NR}}$, $H_{\mathrm{scope}}$ and the external implementation contracts of [external implementation contracts](core.md#external-implementation-contracts)).

**What is an executor.** Not every computation or external interaction is an executor. An executor is for a logical subject that needs, on its own, some of: durable state, an independent lifecycle, distributed execution, recovery from Worker failure, interaction over channels, atomic history. Everything else is ordinary code the Worker runs within one local execution (Compute, unrestricted in Core): parsing, token validation, an OIDC login, a protocol client, library calls. An external call made inside a local execution is an external effect: whether it may be repeated after a Worker failure is the contract of the executor's type. SEL introduces no executor kind that this test does not require.

The design rationale of the Atomic Execution Model and the Distributed Execution Model is in [`../reports/2026-12-05-redesign-rationale.md`](../reports/2026-12-05-redesign-rationale.md).

## 2. Relations between the models

The relations differ in kind. Only the Foundations are a chain of one-step refinements.

| Relation | Kind | Statement | Proved |
|---|---|---|---|
| $\mathsf M_{i+1}\to\mathsf M_i$, $i<5$ | one-step refinement | An embedding $\iota$ with $s\to_{i+1}t\Rightarrow\iota(s)\to_i\iota(t)$ (Definition 0.3); composed into $\mathsf M_5\preceq\mathsf M_0$. | yes (`Foundation/Hierarchy.lean`) |
| Atomic Execution Model $\to\mathsf M_5$, commit | finite execution path | The projection $\pi(M,J,\eta)=M$ maps one commit to a finite legal $\mathsf M_5$ path of one executor: $k\to_E^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$ ([refinement of commits](execution.md#refinement-of-commits)). Intermediate states of the path are not the Atomic Execution Model states. | yes |
| Atomic Execution Model $\to\mathsf M_5$, restore | restoration | A restore is not a forward execution. It yields $\operatorname{Replay}(M_0,J[{:}i])$, the state committed at that journal boundary, with a legal prefix and $\operatorname{Valid}_E$ ([replay correctness](execution.md#replay-correctness), [restore correctness](execution.md#restore-correctness)). | yes |
| Distributed Execution Model $\to$ the Atomic Execution Model, transitions | stuttering projection | The projection $e\mapsto k_e$ maps every Distributed Execution Model transition to no change (acquire, release, revoke, forget), an Atomic Execution Model commit, an Atomic Execution Model empty commit or an Atomic Execution Model restore ([soundness of transitions](distributed.md#soundness-of-transitions)); every reachable Distributed Execution Model state has a reachable Atomic Execution Model state ([soundness of transitions](distributed.md#soundness-of-transitions) corollary). | yes |
| Distributed Execution Model $\to$ the Atomic Execution Model, realization | realization | A local execution built on an activation's view is realized as an Atomic Execution Model commit on the actual, later state, with the arrivals since observation kept exactly ([realizability of local executions](distributed.md#realizability-of-local-executions), [necessity of the termination condition](distributed.md#necessity-of-the-termination-condition), [completeness of closed views](distributed.md#completeness-of-closed-views), [realizability under a held right](distributed.md#realizability-under-a-held-right)); every local execution under a held right is committable. Every held right stays related to the actual state ([validity of held views](distributed.md#validity-of-held-views), from [view preservation by other commits](distributed.md#view-preservation-by-other-commits) and [view advancement by own commits](distributed.md#view-advancement-by-own-commits)). | yes |
| the Distributed Execution Model, Store | representation | The Store's representation (summaries at restorable points, rights, issued identities, accumulated arrivals; no journal) has exactly the Distributed Execution Model's transitions, with the same appended records, at every reachable state ([exactness of the representation](distributed.md#exactness-of-the-representation)). Under a horizon, a base summary, the records after it and a counter of issued identities suffice ([the results on the horizon](distributed.md#restorable-points-and-the-stores-representation)). | yes |
| Concrete Execution Model $\to$ Typed Program Model | instantiation | The Concrete Execution Model fixes $\mathcal I_{\mathrm{CEM}}$ (types open) and its execution contract; every Typed Program Model result holds for it. | yes (`CEM/`): [realizability of prescribed names](cem.md#realizability-of-prescribed-names) to [stability and preservation of types](cem.md#stability-and-preservation-of-types) |
| Core $\to$ Concrete Execution Model | composition | Core's programs are Typed Program Model programs on the Concrete Execution Model ([program refinement](core.md#program-refinement)); its bootstrap is a Concrete Execution Model initial configuration; its theorems use the Concrete Execution Model's as lemmas. | yes (`Core/`) |
| SEL $\to$ Core | ordinary programs | SEL's programs are Standard Programs or Typed Program Model programs on the Concrete Execution Model, composed under Core's contracts; SEL changes no Core definition or theorem. | yes (`SEL/`): [Tool record correctness](sel.md#tool-record-correctness), [call correspondence](sel.md#call-correspondence), [scope attenuation](sel.md#scope-attenuation), [resumption from committed state](sel.md#resumption-from-committed-state) item 1, [resolution correctness](sel.md#resolution-correctness) to [ingress record correctness](sel.md#ingress-record-correctness), [response correctness](sel.md#response-correctness), [conditional capability flow](sel.md#conditional-capability-flow) in Lean (some in part), the others derived ([the theorems of the library](sel.md#theorems), [correspondence with Lean](sel.md#correspondence)) |
| Typed Program Model $\to$ Distributed Execution Model | program conformance | The Typed Program Model adds no state and no transition. Its program relation $\mathcal B$ selects, by type, which local executions an executor's program may commit, including the empty one; every program execution is locally legal. Its guarantees hold for the Distributed Execution Model runs in which the commits of the named executors conform. | yes (`Specialized/`): [the guarantees of typed programs](specialized.md#guarantees-of-the-common-model) |

## 3. Identifiers

Statements and sections are labelled by model: E-… and [the purpose of the model](execution.md#purpose) to [Worker semantics](execution.md#worker-semantics) for the Atomic Execution Model, D-… and [the purpose of distribution](distributed.md#purpose) to [preservation of executability](distributed.md#preserving-executable) for the Distributed Execution Model, S-… and [the purpose of typed programs](specialized.md#purpose-and-scope) to [scope summary](specialized.md#scope-summary) for the Typed Program Model, [the purpose of the concrete model](cem.md#purpose) to [design choices](cem.md#design-choices) for the Concrete Execution Model, [the purpose of system composition](core.md#purpose-and-scope) to [formalization and verification](core.md#formalization-and-verification) for Entelia-Core, [the purpose and boundary of the library](sel.md#purpose-scope-and-boundary) to [exclusions](sel.md#exclusions) and [the theorems of the library](sel.md#theorems) for Entelia-SEL. Labels stay in doc comments and in each specification's label → Lean table; a Lean name says what its object is, for example `commit_refines_m5` ([refinement of commits](execution.md#refinement-of-commits)), `held_views_related` ([validity of held views](distributed.md#validity-of-held-views)), `type_stability` ([type stability](specialized.md#type-stability)), `message_provenance` ([message provenance](cem.md#message-provenance)), `system_composition` ([the composition unit](core.md#the-composition-unit)). The vocabulary is the glossary of `reports/naming/proposal.md` §2.

## 4. Verification state

| Work | State |
|---|---|
| Design principles | Done ([`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md)) |
| Mathematical Foundations, specification and Lean | Done |
| Atomic Execution Model specification, Lean, concrete run | Done ([`execution.md`](execution.md) [verification against the purpose](execution.md#verification-against-the-purpose)); [reverse refinement](execution.md#reverse-refinement) optional, not proved |
| the Atomic Execution Model: Worker semantics (Executable, outcomes, robustness, conditional progress) | Done ([`execution.md`](execution.md) [Worker semantics in Lean](execution.md#lean)) |
| Distributed Execution Model specification, Lean, concrete run | Done ([`distributed.md`](distributed.md) [verification of distributed execution](distributed.md#verification-against-the-purpose)) |
| the Distributed Execution Model: preserving Executable | Done ([`distributed.md`](distributed.md) D12): self-targets in the Foundation (Rules 4.12, 5.5, 5.6), D-I, every `LocalExecutionAtCount` under a held right committable, acquire requires `Executable`, the empty commit under every held right, [no lost wakeup](distributed.md#no-lost-wakeup) |
| Typed Program Model specification, Lean, concrete run | Done: specialization and conformance ([`specialized.md`](specialized.md) [the Lean formalization of typed programs](specialized.md#lean-formalization), [scope summary](specialized.md#scope-summary)) |
| Concrete Execution Model specification, Lean, concrete run | Done ([`cem.md`](cem.md) [the Lean formalization of the concrete model](cem.md#lean-formalization), [design choices](cem.md#design-choices)) |
| Entelia-Core specification and Lean | Done ([`core.md`](core.md)): System Model ([the purpose of system composition](core.md#purpose-and-scope) to [the guarantees of system composition](core.md#guarantees)), Programming Model ([the Standard Program Model](core.md#standard-program-model)), Interfaces ([interfaces of system composition](core.md#interfaces)), witnesses and formalization ([witness programs](core.md#witness-programs), [formalization and verification](core.md#formalization-and-verification)); contracts, witnesses and realization runs formalized ([formalization of the contracts](core.md#formalization-of-the-contracts)) |
| Core API specification | In `entelia` (§1.1), not part of this formal specification |
| Entelia-SEL specification, Lean, witnesses, acceptance runs | Done ([`sel.md`](sel.md) [the theorems of the library](sel.md#theorems) to [the acceptance runs](sel.md#acceptance-runs)) |

Every Lean change keeps the gates of `CLAUDE.md`: a clean build, no `sorry`, `admit` or `axiom`, `#print axioms` limited to `propext` and `Quot.sound`, and `leanchecker`. `audit/coverage.py` checks that every Lean name in the label tables of the specifications is a constant of the library with the approved statement.

`lean/Vectors.lean` generates execution vectors for the conformance tests of implementations: The Concrete Execution Model runs as data, each transition computed by a function proved sound (`lean/Entelia/Reference/`). It is a reference, not a definition: the semantics is the specification's relations.

## 5. Scope

Safety means every reachable state is valid, including after restore. Liveness, fairness, availability and physical persistence need further hypotheses; none follows from the safety results.
