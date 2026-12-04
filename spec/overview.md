# Entelia — Overview

**Formal specification draft · Verification roadmap**

## 1. Architecture

Entelia is an extensible execution system in which state machines are dynamically provided, connected, authorized and executed through a common algebraic foundation.

| Layer | Definition | Verification boundary |
|---|---|---|
| Foundation | Six machine levels $\mathsf M_0,\ldots,\mathsf M_5$ | Structural safety and one-step refinement |
| Kernel | Logical execution and lifecycle contracts on $\mathsf M_5$ | End-to-end semantic safety |
| Engine | A specialization of the Kernel: who performs its operations; a Worker job is a Start and a Done execution of the executor, with an external effect between | Commit consistency, dispatch, recovery and runtime refinement |
| Core | Engine, standard Providers and implementation interfaces | Conformance of Auth/Session, Agent, Tool and extensions |

The Foundation is mechanized in `lean/Entelia/Foundation/` (Lean 4, no `sorry`, axioms limited to `propext` and `Quot.sound`). Its declarations, in particular `RawStep5`, are dependencies of the Kernel, not new proof obligations.

The Kernel rests on three pillars: **Provider** (every post-bootstrap executor is created by an authorized provision), **Atomic commit** (a computed result changes nothing; a commit installs the new state with its history record) and **History** (committed records hold concrete witnesses, so states are replayed and restored by prefix). Workers compute data, the Engine commits state, and the Kernel defines what a commit means.

## 2. Foundation interface

Write a capability-channel state as

$$M=(L,o,h;\Gamma),\quad A=\operatorname{dom}(\Gamma),\quad P_L=L\times\{+,-\}.$$

Here $o:P_L\to A$ assigns endpoints, $h:P_L\to C$ stores directional payloads, and $\Gamma:A\to C$ stores private data. $C$ is a commutative monoid. For $p=e^\sigma$, write $\bar p=e^{-\sigma}$ and $O_a=o^{-1}(a)$.

$$\operatorname{View}_M(a)=(\Gamma(a),O_a,(h(\bar p))_{p\in O_a}).$$

An owner writes to $p$ and reads from $\bar p$. The signs are symmetric. Each channel is bidirectional, not two separate channels. A bare name is not ownership. Channel resources are not FIFO queues. The Foundation permits local computation, write/read, spawn, duplication, endpoint transfer, empty co-located channel reduction and endpoint-free executor reduction. Reduction is not implicit. Names are fresh in the source state; lifetime freshness is not a Foundation requirement.

## 3. Semantic relations

The proven Foundation chain remains

$$\mathsf M_5\preceq\mathsf M_4\preceq\cdots\preceq\mathsf M_0.$$

Let $\mathcal K$ be the Kernel machine with state $k=(M,J,\eta)$ (Foundation state, journal, recovery generation) and projection $\pi_K(k)=M$. Let $\mathcal E$ be the Engine machine, with projection $\pi_E$ to $\mathcal K$. For forward commits, the new proof targets are

$$k\to_K k'\Rightarrow \pi_K(k)\to_5^*\pi_K(k'),$$
$$s\to_E s'\Rightarrow \pi_E(s)\to_K^*\pi_E(s').$$

These are simulations, not necessarily injective one-step refinements. Runtime-only steps may stutter. Kernel operations may contain several Foundation steps. Each witness must use the same compatible Foundation instance. Recovery has a separate restoration relation, since restoration need not be a forward execution. No arbitrary transition of $\mathsf M_5$ is automatically a legal Kernel transition.

## 4. End-to-end execution

1. A trusted operator initializes the Root and its boundary channel.
2. Registration makes a Worker implementation available to the Engine and causes Root to provide a logical Provider executor.
3. An authorized request asks Root to bind a requester to an existing named executor, e.g. Auth, an Agent Provider, or a Session. Root realizes the connection using duplication and transfer.
4. A bound Provider receives a request, obtains authorization and constructs the complete initial data of the child. The new executor is connected to its requester and Root. A denied request returns data without creating a child.
5. Engine starts a job of a ready executor by a Start execution of that executor, which records its observation, and dispatches it to a compatible Worker. The Worker computes outside the Kernel, an external effect, while other executions continue. Engine instantiates commit-time names and references, validates the result at the current state and applies it by a Done execution, or ends the job by Fail. Incoming data are consumed only by Done.
6. Executors communicate directly over channels, and may request further bindings/provisioning. Root is not a message router for ordinary traffic.
7. Completion or failure is reported through channels; resources are closed by legal transfers, draining and reductions. Recovery restores a journal prefix by replay and advances the generation; it restores logical state, not the outside world.

## 5. Extensibility

A Provider is an executor whose specification permits providing other executors; Root is a distinguished Provider. A Worker implements execution for one or more specifications, including Provider specifications. Worker registration and logical Provider registration are related but different operations. There is no separate primitive Provider, Agent, Session or Tool resource.

Core supplies default specifications, the Engine, a Worker/Provider SDK and external-facing APIs. Extensions supply specifications and implementations against the same contracts, not new Kernel rules. The public Session API is distinct from the Engine's OpenAPI Worker protocol. External execution is represented by boundary adapters with the same logical channel contract; physical side effects are not assumed reversible.

## 6. Verification order

| Stage | Deliverable | Gate |
|---|---|---|
| Foundation (mechanized) | [`foundations.md`](foundations.md), `lean/Entelia/Foundation/` | Done: refinement chain and structural guarantees |
| Kernel | [`kernel.md`](kernel.md) | K8.2: A. model construction, B. functional realizability, C. semantic soundness, D. history and recovery |
| Distributed machine | [`engine.md`](engine.md) §1 | General-purpose machines as transition relations, network, APIs as message reductions, faults, ACID Store; no Entelia notion, no DSL |
| Entelia Runtime | [`engine.md`](engine.md) §2–§9 | One Engine, Workers and Users on that model; Engine-only Store writes; durable representation, attempts, protocols, bounded atomic commit; refinement to the Kernel; fault isolation, machine replacement, recovery safety |
| Reference Engine | Implementation | A real distributed Engine conforming to the formal model |
| Core | [`core.md`](core.md) | Agent execution model (execution, handler, event, job), SDK, external-effect contracts |
| Standard Providers | [`core.md`](core.md) | Auth, Session, Agent, Tool specifications and Workers |
| System conformance | Implementation | End-to-end conformance and fault testing of the real system |

Use the existing Lean 4 toolchain and dependency policy; no `sorry`, `admit` or user axioms. Abstract specifications, trust and external implementation conformance are explicit parameters/hypotheses, not unproved global axioms. Report theorem signatures, assumptions, clean build and `#print axioms` dependencies. A checked conditional theorem is not evidence that a deployed Worker, authenticator or external system satisfies its hypotheses.

## 7. Scope

Apart from the Foundation, these documents are a proposed verification specification, not verified Lean code or a claim of runtime implementation. Safety means every reachable logical state is valid, including failure and termination paths. Liveness, scheduling fairness, availability, cryptographic security, physical persistence and external rollback require additional hypotheses. No such guarantees follow merely from the Foundation refinement chain.
