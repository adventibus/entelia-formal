# Entelia — Overview

**Formal specification draft · Verification roadmap** · Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## 1. Layers

Each layer extends the one below to solve one problem, and adds only what that problem needs.

| Layer | Problem | Adds | Document |
|---|---|---|---|
| Foundation | How is computation structured? | $\mathsf M_0$–$\mathsf M_5$: executors, private data, channels, ownership, operations | [`foundations.md`](foundations.md), mechanized |
| Kernel | How is computation executed atomically, traced and restored? | Single-executor executions committed atomically; journal, replay, restore; identities derived from history | [`kernel.md`](kernel.md) |
| Engine | How are Kernel executions realized safely under concurrent and distributed computation? | Execution rights; activations with a local view; realization of local executions on the actual state; durability | [`engine.md`](engine.md) |
| Core | How does the model become a useful system? | Type-indexed specialization of the common executor machine: programs dispatched by type; conformance; Provider, Auth, Agent and Tool as types (draft) | [`core.md`](core.md) |

The reasons for the current Kernel and Engine are in [`redesign.md`](redesign.md).

**Engine and Core.** The Engine solves the safe realization of local executions under concurrent and distributed computation: whatever locally legal execution a Worker proposes, it is applied soundly to the changing authoritative state. It does not say which execution is proposed. Core defines which programs executors run, $\mathcal B_\tau$ for an executor of type $\tau$, and the contract by which Workers conform to those programs. Core's guarantees hold for the executors whose Workers conform, and never rely on the others.

## 2. Relations between the layers

$$\mathsf M_5\preceq\mathsf M_4\preceq\cdots\preceq\mathsf M_0\quad\text{(proved)},$$
$$k\to_K^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')\quad\text{(K-A2)},$$
$$e\to_E e'\Rightarrow k_e=k_{e'}\ \lor\ k_e\to_K k_{e'}\quad\text{(E-1)}.$$

Restore is a separate relation of the Kernel, not a forward execution.

## 3. Verification order

| Step | Work | State |
|---|---|---|
| 1 | Design principles | Done |
| 2 | Kernel specification | Done ([`kernel.md`](kernel.md)) |
| 3 | Kernel in Lean | Definitions and statements done; proofs next |
| 4 | Kernel review | — |
| 5 | Engine specification | Done ([`engine.md`](engine.md)) |
| 6 | Engine in Lean | Definitions and statements done; proofs after the Kernel |
| 7 | Whole verification | — |
| 8 | Core | When reached |

Every Lean change keeps the gates of `CLAUDE.md`: a clean build, no `sorry`, `admit` or `axiom`, `#print axioms` limited to `propext` and `Quot.sound`, and `leanchecker`.

## 4. Scope

Apart from the Foundation, these documents are a specification, not yet verified Lean code. Safety means every reachable state is valid, including restore. Liveness, fairness, availability and physical persistence need further hypotheses; none follows from the safety results.
