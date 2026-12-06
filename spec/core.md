# Entelia-Core

**Scope fixed 2026-12-06 · specification not started** · An instantiation of the SEM ([`specialized.md`](specialized.md)), over the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), all used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

This document fixes what Entelia-Core is and what it must define and prove. Its definitions, the hypotheses of its theorems and the trust scope (C5) are decided in the Core specification. Every new definition there carries the four answers of the design rules.

## C0. Purpose

The Foundations, the EM, the DEM and the SEM are general mathematical models: none of them assumes how a particular Entelia system is built. The SEM can run arbitrary programs safely. Entelia-Core is the first model that decides how the actual Entelia system is built and how it behaves: its data, its programs, its initial configuration, and how its Workers behave. It is a formal model and an object of verification of its own, not a standard library and not an implementation.

| Model | Purpose |
|---|---|
| Mathematical Foundations | the structure of computation and resources |
| EM | atomic execution and the persistence of execution state |
| DEM | safe asynchronous, distributed execution |
| SEM | general specialization of programs |
| **Entelia-Core** | a concrete system built with the SEM, and its safety |

$$\underbrace{\mathsf{Foundations},\ \mathsf{EM},\ \mathsf{DEM},\ \mathsf{SEM}}_{\text{general mathematical models}}\ \xrightarrow{\ \text{instantiation}\ }\ \underbrace{\mathsf{Entelia\text{-}Core}}_{\text{formal system model}}\ \xrightarrow{\ \text{implementation}\ }\ \text{Entelia runtime and SDK}$$

## C1. Definition

$$\mathsf{Core}=\mathsf{SEM}[\mathcal I_{\mathrm{Core}}],\qquad \mathcal I_{\mathrm{Core}}=(C_{\mathrm{Core}},\ \ell_{\mathrm{Core}},\ \mathcal T_{\mathrm{Core}},\ \operatorname{dec}_{\mathrm{Core}}).$$

Core fixes the SEM's parameters, an initial state $M_0^{\mathrm{Core}}$, the programs $\mathcal B_\tau$ of its types, and the Core Worker contract (C3). It adds no primitive operation, no state and no transition: the system is built from the operations of the machines below and the program relation.

Core exists to run and compose arbitrary executors safely, not to run Agents. Agent, Tool and the Agent's environment are standard executors of Entelia-SEL, built with the Core SDK without any special Core privilege or private operation ([`overview.md`](overview.md) §1.2).

**To decide in the Core specification: open types.** An SEM instance fixes $\mathcal T$, but SEL and applications define new types on Core. So $\mathcal T_{\mathrm{Core}}$ must contain the Core types and leave room for any developer types, and Core's theorems must hold for every such extension, whether or not the added types' Workers conform. Whether this is a family of instances $\mathcal I_{\mathrm{Core}}\oplus\mathcal T'$ or one instance with a parameter is decided there.

## C2. What Core defines

Each item is to be defined formally, separately from how it is implemented.

| Item | Defines and guarantees |
|---|---|
| Data | the concrete payload monoid $C_{\mathrm{Core}}$ and the message structure |
| Identity | exact identification of an executor |
| Authentication | verification of a request's sender |
| Authorization | the policy for handling requests by sender |
| Root | the system's initial configuration and connection management |
| Management | contracts for creating, connecting and terminating executors |
| Discovery and binding | how a needed service is found, reached and bound |
| Provider | creating and providing executors on request |
| Worker | the basic behaviour contract of a Worker that runs programs (C3) |

## C3. The Core Worker

The EM and the DEM assume nothing about Workers' behaviour, and their structural safety does not depend on it. Core defines how a Worker of a correctly built system behaves:

1. acquire the execution right of an executable executor (DEM acquire);
2. observe the local view;
3. decode the executor's type (SEM dispatch);
4. run that type's program;
5. produce a local execution that conforms, $\mathcal B_{\operatorname{type}(d^\Lambda)}(\Lambda,\hat w)$ (SEM S3);
6. propose it to the DEM as a commit;
7. continue or stop according to the commit's result;
8. release the right when the activation ends.

A Core Worker also follows Core's authentication data, message structure and management contracts.

**Failure semantics.** A Worker may fail at any time:

- during local computation;
- before proposing a commit;
- before receiving a commit's result;
- after its right is revoked, when its result can no longer be applied;
- another Worker may resume from the last committed state.

Core defines the normal behaviour of Workers but never assumes that a Worker completes it.

## C4. Validity and target theorems

Core defines a validity condition $\operatorname{Valid}_{\mathrm{Core}}(e)$ on DEM states, and Core runs: DEM runs in which the commits of the Core executors follow the Core programs and the Core Worker contract. The goal:

$$\operatorname{Valid}_{\mathrm{Core}}(e_0)\ \land\ e_0\xrightarrow{*}_{\mathrm{Core}}e\ \Longrightarrow\ \operatorname{Valid}_{\mathrm{Core}}(e).$$

| Theorem | Guarantee |
|---|---|
| Core validity preservation | the system invariants hold in every Core run |
| Root connectivity | every managed executor can reach the Root |
| Identity correctness | executors are identified correctly |
| Authentication soundness | authenticated sender information is correct |
| Management safety | the allowed creation and connection policies are kept |
| Provisioning correctness | the executor created matches the request, and is delivered |
| Specialization preservation | program types and execution semantics are kept (SEM S-1–S-3 for $\mathcal I_{\mathrm{Core}}$) |
| Worker fault safety | Worker failures do not break the Core invariants |
| Restore safety | Core validity holds after restore |

Their precise statements and hypotheses are fixed in the Core specification.

## C5. Trust scope

That the authentication and management policies stay safe even when Workers run arbitrary wrong programs is a separate guarantee from the ones above. Before its theorems are stated, the Core specification fixes which Workers Core trusts and which kinds of failure it tolerates. The SEM's conformance hypothesis (S3.3) is the starting point: a non-conforming Worker that holds a right of an executor voids every guarantee depending on that executor.

## C6. Input from the SEM (not decisions)

Taken out of the SEM on 2026-12-06 (S10). None is decided for Core; the Core specification decides each against Core's actual requirements.

- **Authority.** A proposed authority component $x$ in $\operatorname{dec}(d)=(\tau,x,s)$, fixed at creation by the creator or by $M_0$, with a type-independent clause "the authority at the end of $\hat w$ is the one at its start". Rationale: a common authority means one thing only if it is fixed. It does not establish authenticated identity: data are copyable (Rule 5.4). Git: `feb99f7`, `spec/specialized.md` S2.4.
- **Requests and who wrote them.** A read takes any decomposition $h(p)=u+v$ (Rule 4.10), so a value read need not be one anyone wrote, and a theorem "a request read carries its writer's authority" is false for a general payload monoid:
  - in $(\mathbb N,\max,0)$, a single write of $5$ lets the reader read $3$, which was never written;
  - in $(\mathbb N,+,0)$, writes $2$ and $3$ let the reader read $1$.

  It holds when payloads are finite multisets of messages, $C=\mathbb N^{(\mathcal M)}$, and a request is read as one message: every message read was written by someone or was in $h$ at $M_0$, which then needs a hypothesis on $M_0$. The SEM could not fix $C$, so it dropped the theorem. Core fixes $C_{\mathrm{Core}}$ (C2, Data), so this choice is open to Core, and it bears on authentication soundness. Git: `feb99f7`, `spec/specialized.md` S9.
- **Provider.** A provision relation $\operatorname{Prov}\subseteq S_{\mathrm{Prov}}\times X\times Q\times\sum_{\tau'}X\times\operatorname{Init}_{\tau'}$, realized in one conforming commit: read the request from $p$, compute the child's data, spawn it, transfer the Provider's endpoint of the new channel over $p$. The endpoint reaches the **current** owner of $\bar p$ at the commit (Rules 5.5, 5.6), not necessarily the requester. Whether it must reach only the original requester was left open for Provider's and Auth's actual requirements.
- **Auth.** An abstract relation $\mathcal A\subseteq S_{\mathrm{Auth}}\times X\times Q\times R$ that Auth's answers satisfy. Notes kept with it: initial trust comes from $M_0$; external truth is a hypothesis on the boundary executor's Worker; a policy in its holder's private data changes only by the holder's commits; nobody can take an endpoint from its holder, so access is withdrawn by refusal; Auth was not a mandatory intermediary.
Agent and Tool are SEL executors (C1); the next two items are input to SEL, after Core.

- **Agent.** Its inputs, state and outputs as nondeterminism of $\mathcal B_{\mathrm{Agent}}$, using the existing operations. No task success, termination or quality is proved.
- **Tool.** The external effect is performed by the Worker outside the model. Its result enters only through the Tool's commits. Restore does not undo it, and retries and compensation belong to the Tool's program and state.
- **Users.** A user takes part through an executor already in the system, whose Worker is the external adapter.

## C7. Order

By the one-model-at-a-time rule: the SEM Lean (`specialized.md` S8, done 2026-12-06), then the Core specification, the Core Lean, and a concrete Core run.
