# Entelia — Core

**Specification draft, started 2026-12-05 · awaiting approval (C9)** · Depends on the Engine ([`engine.md`](engine.md)) and the Kernel ([`kernel.md`](kernel.md)), used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Nothing in this draft is a fixed definition yet. Each proposed definition carries the four answers of the design rules (why necessary, why this layer, why not derived, what it excludes) and waits for approval. The earlier Core draft (standard Providers on a Root and Kernel-level authorization) is in the Git history at `4ff51d2`. It depends on concepts that no longer exist and is not restored.

## C0. Purpose

**Problem.** How does the model become a useful system, in which actual programs, services, users and agents interact?

The Engine answers how a given local execution is applied safely while other executors commit. It leaves open what an executor is for:

| Question | Engine | Core |
|---|---|---|
| What does an executor's data mean? | any $d\in C$ | a type and a state of that type |
| Which program runs an executor? | not defined; any holder of a right may propose any locally legal execution | the type's program |
| What does Compute mean? | an arbitrary common relation $\ell$ | fixed by the Core instance |
| How is an executor of a given kind created and connected? | Spawn, Duplicate, Transfer | compositions of these by typed executors |
| How do users and external systems take part? | not defined | executors whose programs take external input or cause external effects |

Core's question: **for which executor does which program run, and which local executions does it produce?**

**Inherited unchanged.** Foundation M0–M5, the Kernel and the Engine with all their theorems. Core adds no transition, no operation and no Engine state.

## C1. What the lower layers already decide

These facts settle several candidate requirements before any definition is proposed.

| Fact | Source | Consequence for Core |
|---|---|---|
| Authority is possession of a live endpoint, and endpoints are linear: never copied, moved only by their owner to a neighbour | M5, Theorems 5.9, 5.11 | Access to a service is holding an endpoint to it. Core needs no second access-control model. |
| Data are copyable: Spawn gives the child a copy of a summand of the parent's data and keeps the parent's data, and $\ell$ may copy | M5, Rule 5.4 | No authority or trust can rest on tokens carried in data: any holder can copy them. Only endpoints are unforgeable. |
| An executor's private data change only by its own steps | M5, Theorem 5.10 | Properties of an executor's state depend only on its own commits. |
| Connected components never merge | M5, Theorem 5.12 | Executors that must ever interact are in one component, from $M_0$ or by creation inside it. A user arrives as input at an executor already in the system, not as a new component. |
| The Engine checks Foundation legality and $\ell$ on every commit, whoever proposes it, and nothing else about the choice of execution | Engine E6 | A property of which execution is chosen (respond correctly, approve only valid credentials) is not enforced by the Engine. It holds only if the executions committed for that executor are the program's (C3). |
| The Worker observes exactly $(d,O^\Lambda,h^\Lambda\vert_{O^\Lambda})$, and local execution depends on nothing else | Engine E2, E-O | A program is a function of that input. |
| A commit is applied soundly when it meets $\operatorname{SideOK}$; its spawned data and final private data are the local ones | Engine E-T, E-V2 | Properties of a conforming local execution transfer to the actual Kernel state. |
| Restore replays the journal | Kernel | If Core keeps its state in executor data and channels, restore needs nothing new. External effects are not undone (Engine E7, principles §9). |

## C2. Proposed: typed data (awaiting approval)

**C2.1 Core instance.** Core fixes the parameters the lower layers leave open:

$$\mathcal I=(C,\ \ell,\ \mathcal T,\ \operatorname{dec}),\qquad \operatorname{dec}:C\rightharpoonup\textstyle\sum_{\tau\in\mathcal T}S_\tau.$$

$\mathcal T$ is a set of executor types, and $\operatorname{dec}(d)=(\tau,s)$ reads private data $d$ as a state $s$ of type $\tau$. Messages are ordinary elements of $C$ in channel payloads. The Kernel and the Engine are instantiated with this $C$ and $\ell$, without change.

- **Why necessary.** No statement about what an executor does can be made while its data have no meaning.
- **Why Core.** The Kernel and the Engine are deliberately parametric in $C$ and $\ell$ (principles §2: "if a system needs types, Core defines them as a structure of data").
- **Why not derived.** No existing definition gives data a meaning.
- **What it excludes.** Nothing in the lower layers. Data that do not decode are simply untyped; they are allowed and no Core guarantee speaks about them.

**C2.2 Executor type.**

$$\tau=(S_\tau,\ \operatorname{Init}_\tau,\ \mathcal B_\tau),\qquad \mathcal B_\tau\subseteq\mathit{View}\times\mathit{LocalExecution}.$$

$\operatorname{Init}_\tau\subseteq S_\tau$ are the allowed initial states. $\mathcal B_\tau$ is the type's program: from the observed view, which local executions it may commit. It is a relation, so nondeterminism, including external input (C6), is part of it. The program must satisfy:

1. **Observable input only.** If $\Lambda_1\sim\Lambda_2$ (Engine E2), then $(\Lambda_1,\hat w)\in\mathcal B_\tau\iff(\Lambda_2,\hat w)\in\mathcal B_\tau$.
2. **Locally legal.** $(\Lambda,\hat w)\in\mathcal B_\tau\Rightarrow\exists\Lambda'.\ \operatorname{LExec}(\Lambda,\hat w,\Lambda')$.
3. **Type kept.** The final private data of $\hat w$ decode with type $\tau$, unless $\hat w$ ends with $\mathsf{term}$.
4. **Children typed.** Every $\mathsf{spawn}(v,\cdot,\cdot)$ in $\hat w$ has $\operatorname{dec}(v)=(\tau',s_0)$ with $s_0\in\operatorname{Init}_{\tau'}$.

- **Why necessary.** It is the minimum needed to state what an executor of a kind does and how it is created.
- **Why Core.** Programs and initial-state predicates are excluded from the Kernel and the Engine by their purpose.
- **Why not derived.** $\ell$ constrains single Compute steps only. It cannot express which reads, writes, spawns or transfers a program chooses, nor what a child must start with: Spawn is not checked by $\ell$.
- **What it excludes.** Clause 3 excludes changing type by a conforming execution. That loses no expressiveness: a program with phases is one type whose state records the phase. Clause 4 excludes conforming programs that create untyped or wrongly initialized children.

**Not proposed: $\operatorname{Supports}(w,\tau)$.** Which Worker runs which type is how an implementation meets the conformance contract (C3), not part of it (principles §6: contracts, not mechanisms; Engine: "which program runs an executor is an implementation choice"). Several Workers may run one type, and one Worker several types. A Worker registry and a scheduling policy have no established requirement.

## C3. Proposed: conformance (awaiting approval)

**C3.1 Conforming commit.** An Engine commit $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ in a state where $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ and $\operatorname{dec}(d^\Lambda)=(\tau,\cdot)$ **conforms** when $(\Lambda,\hat w)\in\mathcal B_\tau$.

**C3.2 Conforming run for $A$.** A run of the Engine conforms for a set $A$ of executors (by identity $\mathrm{cre}$) when every commit of every executor of $A$ conforms, and every executor of $A$ starts typed: it is in $M_0$ with a typed initial state, or it was spawned by a conforming commit.

Core guarantees are stated for conforming runs: *for every run that conforms for $A$, property $P_A$ holds*. Nothing is assumed of executors outside $A$: they may commit any execution the Engine accepts. A guarantee about Auth then holds whatever untrusted Agents do, as long as Auth's own commits conform.

- **Why necessary.** By C1, the Engine accepts every locally legal execution from any holder of a right. Without a conformance hypothesis, no property of a type holds: a holder of Auth's right could approve anything.
- **Why Core.** It is about programs, which only Core has.
- **Why not derived.** The Engine's guarantees concern the realization of whatever is proposed, not which proposal is made.
- **What it excludes.** Nothing from the model. It limits each Core theorem to runs where the named executors run their programs, and says so in the statement.

**C3.3 Decision D1: who ensures conformance.** Two readings, with different layers:

| Reading | Meaning | Layer impact |
|---|---|---|
| **Contract (recommended)** | Conformance is a stated hypothesis on the Workers that run the executors of $A$. An implementation meets it by running the type's program. | None: Engine unchanged. |
| **Verification** | The commit rule checks $(\Lambda,\hat w)\in\mathcal B_\tau$. | An Engine change, with decidable programs: admissible only if untrusted Workers for trusted executors are an established requirement, then reported with the four answers. |

The contract reading keeps "assumed correct" and "checked" separate, as required: every Core theorem names the executors whose conformance it assumes.

## C4. Proposed guarantees of the common model (awaiting approval)

| ID | Statement | From |
|---|---|---|
| C-1 Type stability | In a run that conforms for $\{a\}$, $a$ has the same type in every state in which it exists, and its data always decode. | C2.2 clause 3, Engine E-V2 (the actual private data are the local final data), M5 Theorem 5.10 (only $a$'s commits change its data) |
| C-2 Typed creation | A child spawned by a conforming commit starts in $\operatorname{Init}_{\tau'}$ of its decoded type, in the actual Kernel state. | C2.2 clause 4, Engine realization (the spawned data are the local ones) |
| C-3 Locality | Whether a run conforms for $\{a\}$ depends only on $a$'s commits and its creation. C-1 and C-2 for $a$ hold whatever other executors commit. | C3.2, Theorem 5.10 |

These are the common results every type uses. Properties of a particular type (C5) are proved for that type, with C-1–C-3.

**Not a theorem.** "Core runs are Engine runs" holds by construction (Core adds no transition), so it is not stated as a result.

## C5. Particular types

Each is an ordinary type of C2, not a primitive. Each is introduced only for the requirement given, and its guarantees are proved for runs conforming for it.

**C5.1 Provider.** Requirement: create an executor of a type with a valid initial state, and connect it to the requester. One conforming commit: read the request, compute the initial data $\operatorname{enc}(\tau,s_0)$, spawn it, and transfer the Provider's endpoint of the new channel to the requester over the request channel. Afterwards the requester and the child are directly connected, and the Provider takes no part in their traffic.

- Guarantee to prove: after the commit, the requester holds an endpoint whose peer is a new executor of type $\tau$ with $s_0\in\operatorname{Init}_\tau$ (C-2), and at that point the requester's endpoint is the only endpoint connected to the child.
- The semantic content is the Provider's policy: which requests may create which initial states. It is part of $\mathcal B_{\mathrm{Provider}}$.

**C5.2 Authentication and authorization.**

| Concept | Question | Where |
|---|---|---|
| Endpoint ownership | what can an executor access? | Foundation |
| Execution right | who may propose an executor's executions? | Engine |
| Authentication | who is the external party? | Core: an Auth type |
| Authorization | may this party use this service? | Core: the deciding type's program |

- **Initial trust.** It comes from $M_0$: the executors installed there, their types and their endpoints, together with the conformance of the executors named in a theorem. An executor cannot make itself trusted by issuing data (data are copyable, C1). Trust in a peer comes only from how an endpoint to it was obtained: from a conforming Provider or Auth, or from $M_0$.
- **Authentication.** It is relative to a boundary. Auth's guarantee is "Auth approves only when its authentication relation holds on the input it read". That the input really came from the claimed party is a hypothesis on the boundary (C6), not a theorem.
- **Authorization** is a decision of the executor whose private state holds the policy, made in one of its commits. By the Engine (Rel clause 1) that private state is current at every commit, so such a decision never uses a stale policy of its own. A revocation is a commit of the policy holder. If the policy holder and the service are different executors, a revocation reaches the service as a message, after requests it has already accepted. This is the meaning of authorization in a message-passing system, not an Engine defect.
- **Revoking access.** An endpoint cannot be taken from its holder by anyone else (linearity). Access is withdrawn by the service side refusing requests, or by the holder's own conforming program giving the endpoint up.
- Auth takes no part in traffic after a connection is made.

**C5.3 Agent.** An Agent is a type whose program performs a task. Its actions are the eight existing operations: input is Read, reasoning is Compute, results are Write, other executors are obtained from Providers, and services are used over channels. LLM calls, planning, memory and prompts belong to a particular Agent type's state and program, and are nondeterminism or external input in $\mathcal B_{\mathrm{Agent}}$. An Agent has no authority beyond its endpoints. Core proves no task success, termination or output quality. It proves only what conformance gives.

**C5.4 External effects (Tool).** A Tool is a type whose program causes effects outside the model (files, processes, external APIs). The boundary:

- the external effect is performed by the Worker outside the model; it is not a Kernel transition;
- its result enters the model only through the Tool's commits, as data its program produces;
- restore does not undo it, and the Engine infers nothing about it from a failure (Engine E7, principles §9);
- whether an effect happened, retries and compensation belong to the Tool type's program and state.

No mechanism for the atomicity or recovery of external effects is proposed.

**C5.5 Users.** A user is outside the model. A user takes part through an executor already in the system (C1, components): its Worker is the external adapter, and its program takes the user's input as external input. Whether this executor needs a type of its own (a Session) is decided only when the user–Agent interaction model is fixed. Until then, no Session type is introduced.

## C6. External input and boundaries

External input is nondeterminism of a program: $\mathcal B_\tau$ allows several local executions for one view, and the Worker's choice among them is the input. Its data enter by Compute, so the Core instance's $\ell$ must allow those Compute steps for the boundary types. No further concept is needed.

Every guarantee that depends on the external world (a credential came from its owner; a tool call happened once) is a stated hypothesis on the boundary executor's Worker, never a consequence of the model.

## C7. Not in Core

With no established requirement: a Root executor, a central registry, a mandatory control channel, a global scheduler, a request queue, Kernel-level or Engine-level authorization, a Worker registry, and a Session type before the interaction model is fixed. They are not reintroduced because an earlier design had them.

## C8. Lean plan (after approval)

| Stage | Work |
|---|---|
| C-L1 | Core instance, types, conformance (C2, C3), statements C-1–C-3 |
| C-L2 | Proofs of C-1–C-3 from the Engine theorems |
| C-L3 | Provider and Auth as types; their guarantees |
| C-L4 | A concrete run: a Provider creating and connecting a typed executor; an approval and a denial by Auth; a non-conforming executor outside $A$ that cannot break $A$'s guarantees |
| C-L5 | Axiom audit, `leanchecker`, review |

## C9. Decisions needed

1. **D1, conformance:** a contract on Workers (recommended) or a check in the commit rule (C3.3).
2. **Typed data and types (C2.1, C2.2):** approve the Core instance $(C,\ell,\mathcal T,\operatorname{dec})$, and the four program clauses, including type stability by clause 3.
3. **Conformance and the common guarantees (C3, C4):** approve C-1–C-3 as the results of the common model.
4. **Particular types:** confirm Provider and Auth as the first types, with Agent and Tool after them (C5).
5. **Users:** confirm that the Session question waits for the interaction model (C5.5).
