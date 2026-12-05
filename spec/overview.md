# Entelia — Overview

**Formal specification · Verification roadmap** · Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## 1. Purpose and the mathematical models

**Entelia's purpose.** Let developers define arbitrary programs and run them in a safe distributed execution environment. Entelia is not another programming language for writing programs. It is a general distributed execution system in which any program runs safely under one common execution contract.

**Central guarantee.** Whatever program $\mathcal B_\tau$ a developer defines, if the executions committed for it conform to the common execution contract, the structural safety of the whole machine is kept:

$$\forall\mathcal B_\tau.\quad\operatorname{Conforms}(\mathcal B_\tau)\ \Longrightarrow\ \operatorname{Safe}(\mathsf M_{\mathcal B_\tau}).$$

A wrong program may compute wrong results. It can never change another executor's private state, use an endpoint it does not own, or break the atomicity of an execution. An implementation must enforce the same access limits: an arbitrary native program is not safe by itself.

Entelia is specified as four mathematical models. Each solves one problem that the model below leaves open, and adds only the structure that problem needs. These are mathematical models, not software architecture layers: how an implementation is divided into components is decided separately and need not follow these boundaries.

| Model | Question | Purpose | Document | Lean |
|---|---|---|---|---|
| **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$) | What is computation? | The structure of computation and resources that programs use: executors, private data, channels, linear ownership, local structural operations | [`foundations.md`](foundations.md) | `Entelia/Foundation/` |
| **Atomic Execution Machine** (AEM) | How does the machine execute? | The unit execution of an executor, applied atomically, and the rule by which executions occur. The journal, replay, restore and identities support it. | [`atomic.md`](atomic.md) | `Entelia/Atomic/` |
| **Distributed Execution Machine** (DEM) | How is that execution distributed? | The safe asynchronous, distributed realization of unit executions by independent Workers | [`distributed.md`](distributed.md) | `Entelia/Distributed/` |
| **Specialized Executor Machine** (SEM) | What does each executor compute? | The execution semantics of developer-defined programs, selected by the type carried in executor data | [`specialized.md`](specialized.md) (draft) | not yet |

**AEM and DEM.** The AEM is the synchronous reference machine: logically one executor runs at a time, and an execution is computed from and applied to the same state. The DEM is its asynchronous realization: many Workers compute at once, each from a local view observed earlier, and the result is realized on the later actual state. Execution rights make explicit, for a distributed setting, the exclusivity that is implicit in the AEM. The DEM preserves the AEM's execution semantics; it does not invent new execution rules.

**The SEM is the end point of the modelling.** No further machine is needed after it. If a property below turns out to be missing, the model responsible for it is completed instead:

| Property | Model |
|---|---|
| safe access to resources and data | Foundations |
| the unit of execution and when executions occur | AEM |
| atomicity, history, restore | AEM |
| concurrent execution and execution rights | DEM |
| preserving execution opportunities, and conditional progress | DEM |
| defining and running arbitrary programs | SEM |
| preserving program semantics | SEM with the DEM |

Inside the Mathematical Foundations, $\mathsf M_0$ (State Machine), $\mathsf M_1$ (Executor), $\mathsf M_2$ (Concurrent Executor), $\mathsf M_3$ (Private Executor), $\mathsf M_4$ (Channel) and $\mathsf M_5$ (Capability Channel) are successive specializations. The AEM, the DEM and the SEM are not further levels of that chain. Each is a model of its own, built on the one before it. Provider, Auth, Agent and Tool are programs defined with the SEM, not models.

**Entelia.** When the four models are complete, Entelia is their composition, to be defined precisely:

$$\mathsf{Entelia}=\mathsf{Foundations}+\mathsf{AtomicExecution}+\mathsf{Distribution}+\mathsf{Specialization}.$$

After that come the interfaces that use the model, and the check that an implementation meets its semantics.

The reasons for the current AEM and DEM are in [`redesign.md`](redesign.md).

## 2. Relations between the models

The relations differ in kind. Only the Foundations are a chain of one-step refinements.

| Relation | Kind | Statement | Proved |
|---|---|---|---|
| $\mathsf M_{i+1}\to\mathsf M_i$, $i<5$ | one-step refinement | An embedding $\iota$ with $s\to_{i+1}t\Rightarrow\iota(s)\to_i\iota(t)$ (Definition 0.3); composed into $\mathsf M_5\preceq\mathsf M_0$. | yes (`Foundation/Hierarchy.lean`) |
| AEM $\to\mathsf M_5$, commit | finite execution path | The projection $\pi(M,J,\eta)=M$ maps one commit to a finite legal $\mathsf M_5$ path of one executor: $k\to_A^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$ (A-A2). Intermediate states of the path are not AEM states. | yes |
| AEM $\to\mathsf M_5$, restore | restoration | A restore is not a forward execution. It yields $\operatorname{Replay}(M_0,J[{:}i])$, the state committed at that journal boundary, with a legal prefix and $\operatorname{Valid}_A$ (A-D1, A-D2). | yes |
| DEM $\to$ AEM, transitions | stuttering projection | The projection $e\mapsto k_e$ maps every DEM transition to no change (acquire, release, revoke), an AEM commit or an AEM restore (D-1); every reachable DEM state has a reachable AEM state (D-1 corollary). | yes |
| DEM $\to$ AEM, realization | realization | A local execution built on an activation's view is realized as an AEM commit on the actual, later state, with the arrivals since observation kept exactly (D-T, D-T exactness, D-T at the DEM). Every held right stays related to the actual state (D-4, from D-V1 and D-V2). | yes |
| SEM $\to$ DEM | program conformance | The SEM adds no state and no transition. Its program relation $\mathcal B$ selects, by type, which local executions an executor's program may commit; every program execution is locally legal. Its guarantees hold for DEM runs in which the commits of the named executors conform. | specification draft |

## 3. Identifiers

Statements and sections are labelled by model: A-… and A0–A11 for the AEM, D-… and D0–D11 for the DEM, S-… and S0–S10 for the SEM. The Lean names follow: for example `a_A2`, `d_4`, `AState`, `DState`, `ReachD`.

## 4. Verification state

| Step | Work | State |
|---|---|---|
| 1 | Design principles | Done |
| 2 | Mathematical Foundations, specification and Lean | Done |
| 3 | AEM specification, Lean, concrete run, review | Done ([`atomic.md`](atomic.md) A11); A-A3 optional, not proved |
| 3a | AEM: when executions occur | Proposed ([`atomic.md`](atomic.md) A12), awaiting decisions |
| 4 | DEM specification, Lean, concrete run, review | Done ([`distributed.md`](distributed.md) D11) |
| 4a | DEM: preserving execution opportunities | Proposed ([`distributed.md`](distributed.md) D12), after 3a |
| 5 | SEM specification | Draft; common model approved, authority and requests awaiting decisions (S10) |
| 6 | SEM Lean, concrete run, review | After the specification is approved |

Every Lean change keeps the gates of `CLAUDE.md`: a clean build, no `sorry`, `admit` or `axiom`, `#print axioms` limited to `propext` and `Quot.sound`, and `leanchecker`.

## 5. Scope

Safety means every reachable state is valid, including after restore. Liveness, fairness, availability and physical persistence need further hypotheses; none follows from the safety results.
