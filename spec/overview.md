# Entelia — Overview

**Formal specification · Verification roadmap** · Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## 1. The mathematical models

Entelia is specified as a hierarchy of mathematical models. Each model solves one problem that the model below leaves open, and adds only the structure that problem needs. These are mathematical models, not software architecture layers: how an implementation is divided into components is decided separately and need not follow these boundaries.

| Model | Problem | Adds | Document | Lean |
|---|---|---|---|---|
| **Mathematical Foundations** ($\mathsf M_0$–$\mathsf M_5$) | How is computation structured? | State machines, executors, private data, channels, linear ownership, local structural operations | [`foundations.md`](foundations.md) | `Entelia/Foundation/` |
| **Journaled Executor Machine** (JEM) | How is computation executed atomically, traced and restored? | Single-executor executions committed atomically; journal, replay, prefix restore; identities derived from history | [`journaled.md`](journaled.md) | `Entelia/Journaled/` |
| **Distributed Executor Machine** (DEM) | How are executions realized safely when computation is concurrent and distributed? | Execution rights; activations with a local view; realization of local executions on the actual state; durability | [`distributed.md`](distributed.md) | `Entelia/Distributed/` |
| **Specialized Executor Machine** (SEM) | How do executors run specific programs? | A family of specialized executor semantics over the common executor machine, selected by the type carried in executor data; conformance of Workers to those programs | [`specialized.md`](specialized.md) (draft) | not yet |

Inside the Mathematical Foundations, $\mathsf M_0$ (State Machine), $\mathsf M_1$ (Executor), $\mathsf M_2$ (Concurrent Executor), $\mathsf M_3$ (Private Executor), $\mathsf M_4$ (Channel) and $\mathsf M_5$ (Capability Channel) are successive specializations. The JEM, the DEM and the SEM are not further levels of that chain. Each is a model of its own, built on the one before it.

Provider, Auth, Agent and Tool are instances of the SEM, not models.

The reasons for the current JEM and DEM are in [`redesign.md`](redesign.md).

## 2. Relations between the models

The relations differ in kind. Only the Foundations are a chain of one-step refinements.

| Relation | Kind | Statement | Proved |
|---|---|---|---|
| $\mathsf M_{i+1}\to\mathsf M_i$, $i<5$ | one-step refinement | An embedding $\iota$ with $s\to_{i+1}t\Rightarrow\iota(s)\to_i\iota(t)$ (Definition 0.3); composed into $\mathsf M_5\preceq\mathsf M_0$. | yes (`Foundation/Hierarchy.lean`) |
| JEM $\to\mathsf M_5$, commit | finite execution path | The projection $\pi(M,J,\eta)=M$ maps one commit to a finite legal $\mathsf M_5$ path of one executor: $k\to_J^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$ (J-A2). Intermediate states of the path are not JEM states. | yes |
| JEM $\to\mathsf M_5$, restore | restoration | A restore is not a forward execution. It yields $\operatorname{Replay}(M_0,J[{:}i])$, the state committed at that journal boundary, with a legal prefix and $\operatorname{Valid}_J$ (J-D1, J-D2). | yes |
| DEM $\to$ JEM, transitions | stuttering projection | The projection $e\mapsto k_e$ maps every DEM transition to no change (acquire, release, revoke), a JEM commit or a JEM restore (D-1); every reachable DEM state has a reachable JEM state (D-1 corollary). | yes |
| DEM $\to$ JEM, realization | realization | A local execution built on an activation's view is realized as a JEM commit on the actual, later state, with the arrivals since observation kept exactly (D-T, D-T exactness, D-T at the DEM). Every held right stays related to the actual state (D-4, from D-V1 and D-V2). | yes |
| SEM $\to$ DEM | program conformance | The SEM adds no state and no transition. Its program relation $\mathcal B$ selects, by type, which local executions an executor's program may commit; every program execution is locally legal. Its guarantees hold for DEM runs in which the commits of the named executors conform. | specification draft |

## 3. Identifiers

Statements and sections are labelled by model: J-… and J0–J11 for the JEM, D-… and D0–D11 for the DEM, S-… and S0–S10 for the SEM. The Lean names follow: for example `j_A2`, `d_4`, `JState`, `DState`, `ReachD`.

## 4. Verification state

| Step | Work | State |
|---|---|---|
| 1 | Design principles | Done |
| 2 | Mathematical Foundations, specification and Lean | Done |
| 3 | JEM specification, Lean, concrete run, review | Done ([`journaled.md`](journaled.md) J11); J-A3 optional, not proved |
| 4 | DEM specification, Lean, concrete run, review | Done ([`distributed.md`](distributed.md) D11) |
| 5 | SEM specification | Draft; common model approved, authority and requests awaiting decisions (S10) |
| 6 | SEM Lean, concrete run, review | After the specification is approved |

Every Lean change keeps the gates of `CLAUDE.md`: a clean build, no `sorry`, `admit` or `axiom`, `#print axioms` limited to `propext` and `Quot.sound`, and `leanchecker`.

## 5. Scope

Safety means every reachable state is valid, including after restore. Liveness, fairness, availability and physical persistence need further hypotheses; none follows from the safety results.
