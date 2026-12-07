# Entelia-SEL (Standard Executor Library)

**Not part of v0.1.0: draft, not approved; developed for a later version on `docs/sel-spec`.** **Draft 2026-12-06, rewritten the same day after review; design accepted by review 2026-12-06. Restructured 2026-12-07 (approved): the Standard Program Model, the interaction contracts, the general form of external implementation contracts, User, Root and the Generic Provider moved to Entelia-Core ([`core.md`](core.md)) with their approvals; what remains is unchanged apart from labels and references (map in `core.md`). SEL0–SEL8 · not approved** · Standard functionality over Entelia-Core ([`core.md`](core.md)) and CEM ([`cem.md`](cem.md)), used unchanged, and through them over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(derived)** add no definition: they say how Core and CEM semantics are used. Items marked **(proposed)** add a definition, a program contract or an assumption. Each carries the four answers of the design rules (why necessary, why SEL, why not derived, what it excludes) and waits for approval. SEL8 lists open points and the features removed under design rule 0.

## SEL0. Purpose and scope

Entelia does not implement intelligence, tool functionality or authentication. It makes such functionality, supplied from outside, execute, compose, interact and recover safely. **SEL standardizes how external functionality becomes part of an Entelia system, not how it is implemented.**

SEL defines standard executor programs and their contracts with external implementations. It adds no machine state, operation, transition, right, or general external-effect framework. Every SEL executor is an ordinary executor, and a developer could write the same program with the SDK ([`overview.md`](overview.md) §1.2).

$$\mathcal T=\mathcal T_{\mathrm{Core}}\ \sqcup\ \mathcal T_{\mathrm{SEL}}\ \sqcup\ \mathcal T_{\mathrm{dev}},\qquad \mathsf{System}=\mathsf{CEM}[\mathcal T].$$

The split records where a type comes from, not a privilege. CEM's guarantees G1–G6 hold for every $\mathcal T$ (`cem.md` K2.3).

**Structure.** SEL uses Core's Standard Program Model (`core.md` C9), interaction contracts and general external implementation contracts (`core.md` C3), and adds:
- the **program specification headings** for external implementation contracts (SEL2);
- the **standard executors**: Session Provider and Session (SEL3), Agent (SEL4), Tool, Workspace, Sandbox, Model (SEL5).

| Level | Programs | Model |
|---|---|---|
| System | User, Root, Generic Provider | Core (`core.md` C11.1–C11.3) |
| User | Session Provider, Session | SEL: per-user environments from external authorization |
| Task | Agent, Tool; Workspace, Sandbox, Model where needed | SEL: work and external effects |

The first goal is a dynamically composable executor system with per-user environments (Phase I, SEL8). It needs no Agent.

## SEL1. What Core already decides

SEL can use these facts; it cannot change them. The CEM facts Core relies on are listed in `core.md` C1.

| Fact | Source | Consequence for SEL |
|---|---|---|
| Programs may be written as Standard Programs, translated into SEM programs | `core.md` C9 | Session, Agent and Tool may use it, but need not. |
| Request and response are messages, with no order; endpoints change holder only by $\mathsf{xfer}$ | `core.md` C3.1–C3.3 | SEL protocols encode their own pairing. |
| Programs with external functionality take the form $\mathcal B_\tau[\mathcal F]$, guarantees $H_{\mathcal F}\wedge\operatorname{Conforms}_A\Rightarrow G$ | `core.md` C3.7 | SEL's contracts are instances (SEL2). |
| The actual initial configuration, User, Root and the Generic Provider | `core.md` C7, C11.1–C11.3 | Session Providers and services are created through Root and providers. |
| Generic Registry, Generic Provider, environments (proposed) | `core.md` C4–C6 | A Session Provider and a Session are registry instances; executors a Session provisions receive it as their environment (E3). |
| An executor ends only by itself; external ingress and egress; arrivals observed by release and acquire | `cem.md` K4, K7 | No SEL executor can end another; Session and Agent stay executable while they wait. |

## SEL2. External implementation contracts: program specification (proposed)

The general form $\mathcal B_\tau[\mathcal F]$ is Core's (`core.md` C3.7). SEL specifies each of its types under these headings.

**SEL2.1 Program specification.** Each SEL type $\tau$ is an SEM type $(S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau[\mathcal F_\tau])$, specified under these headings:

| Heading | Content |
|---|---|
| Purpose | the requirement the program serves (design rule 0) |
| Internal semantics | $S_\tau$ (logical state in private data), $\operatorname{Init}_\tau$, the channel protocol, and $\mathcal B_\tau[\mathcal F_\tau]$: the conforming local executions, each a composition of M5 steps (design rule 6) |
| External semantics | $\mathcal F_\tau$: the functionality an external implementation supplies, as an abstract relation |
| Interface contract | $H_{\mathcal F_\tau}$: the assumptions on the implementation and its Worker (S6), and how its inputs, outputs, state and effects enter the program |
| Guarantees | $H\wedge\operatorname{Conforms}_A\Rightarrow G$ (SEL7) |
| Limits | what Entelia does not guarantee |

The Worker's physical state (caches, connections, harness memory, process state) is not part of $S_\tau$. What must survive a Worker failure must be committed, or recoverable by the external implementation under its contract (`cem.md` K3).

## SEL3. Session Provider and Session

**Purpose.** Per-user environments, constructed from the decisions of an external identity provider and policy system.

**SEL3.1 External semantics (proposed).** Two external relations, whose structure SEL does not fix:

$$\operatorname{Auth}:\mathcal K\rightharpoonup\mathcal U\times\mathcal C,\qquad \operatorname{Allow}\subseteq\mathcal U\times\mathcal C\times\mathcal Q.$$

- $\mathcal K$: credentials; $\mathcal U$: users; $\mathcal C$: verified claims. With OIDC, a user is an `(iss, sub)` pair and claims carry roles or groups.
- $\mathcal Q$: the requests programs decide on, including $\mathsf{createSession}$ and $\mathsf{access}(n)$. RBAC, ABAC or a policy engine all fit.
- **VerifiedAuth** is a hypothesis on a Worker (S6): when it accepts a credential $k$ in a local execution, the $(u,c)$ it uses is $\operatorname{Auth}(k)$, and its $\operatorname{Allow}$ answers are the external policy's. Token checks are Compute and external interaction. There is no Auth executor.

**Session Provider.** A Generic Registry (`core.md` C5.1) whose provider part has the Session policy below (revised 2026-12-07 with `core.md` C4–C6; proposed):
- **State.** Its registry table is the service table $D_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ of endpoints it owns. It is filled through its register path, accepted ($\operatorname{Allow}_{SP}$) only through a configuration endpoint the administrator holds, for example one the User obtains through Root. Ownership consistency is `core.md` R-1 for a registry created at run time.
- **Entry.** External users own no endpoint (`cem.md` K4). A Session request enters the Session Provider as external input ($\rho=\mathsf{ext}$), on its External API, which the deployment exposes; it carries a credential $k$. The new Session is then exposed to its user through the External API, and holds no requester channel. A Session Provider may also take channel requests, for example from the User, under the same policy.
- **Policy.** $\operatorname{Prov}_{\mathrm{Session}}(\Lambda,\rho,(k,\ldots),s',\langle\mathrm{Session},s_0\rangle,G)$ holds iff:
  1. $\operatorname{Auth}(k)=(u,c)$;
  2. $\operatorname{Allow}(u,c,\mathsf{createSession})$;
  3. $s_0=\operatorname{init}(u,c)$;
  4. $G=\{D_{SP}(n):\operatorname{Allow}(u,c,\mathsf{access}(n)),\ n\in\operatorname{dom}D_{SP},\ D_{SP}(n)\in O^\Lambda\}$;
  5. the environment clause (`core.md` C6.1) is E0: the Session is an independent registry.
- **Later requests.** Any later request, including one from a Session over its spawn channel, is decided the same way, from a credential it carries. A request without a valid credential is refused.

**Session.** An independent Generic Registry (RegistryRef $=\mathsf{Self}$) with user-specific state: the per-user environment.
- **Creation.** By the Session Provider's external provisioning (`core.md` C5.1, the three request kinds), with environment E0. Its initial table satisfies `core.md` $\operatorname{RInit}$ as a non-empty table.
- **State.** $(u,c)$, usage state, and its registry table, initially $\{(n,f_{D_{SP}(n)}):D_{SP}(n)\in G\}$: its own ends of the access channels, named under CanonicalNames. Its $\operatorname{Allow}$ accepts lookups from executors in its environment and configuration only from its user (by credential, SEL3.3).
- **Protocol:**
  - provision: ask a provider registered in its table, and deliver itself as the child's environment (`core.md` C6.1 E3, inheritance from a Self registry);
  - interact with executors it holds endpoints to;
  - discover: lookups in its own table, and bind for executors in its environment;
  - stop: ask an executor to end;
  - external input from its user;
  - end itself. This is a **lifecycle extension** of the Generic Registry contract: to end, a Session must first give away or close its endpoints, which `core.md` R-2 does not allow. R-1, R-3–R-6 hold for every Session commit. R-2 holds only for commits outside the ending path, which SEL defines with its formalization. Core is not changed for it.
- **External input.** The Session's Worker accepts input only with a credential that verifies to $u$ (VerifiedAuth). It follows E12 and observes arrivals by release and acquire (`cem.md` K4). Exposing a Session is a configuration of the External API.

**SEL3.2 Authorized provisioning (proposed).** Assume VerifiedAuth for the Session Provider's Worker and a conforming Session Provider. Then every Session $b$ it creates on a request with credential $k$, $\operatorname{Auth}(k)=(u,c)$, satisfies:
- $\operatorname{Allow}(u,c,\mathsf{createSession})$ and $\Gamma'(b)=\{\langle\mathrm{Session},\operatorname{init}(u,c)\rangle\}$;
- $O'_b$ is as in `core.md` V-2 (no handover end for an external request), with access exactly through
  $$\{D_{SP}(n):\operatorname{Allow}(u,c,\mathsf{access}(n)),\ n\in\operatorname{dom}D_{SP},\ D_{SP}(n)\in O^\Lambda\}:$$
  what the external policy allows **and** the provider can actually give.

- its registry table is exactly its ends of those access channels, so its environment offers exactly the allowed and available services.

That each $D_{SP}(n)$ is owned by the Session Provider is `core.md` R-1. That it leads to service $n$ is binding retention (`core.md` R-6), conditional on the service keeping its end. Every executor a Session provisions and delivers itself to uses the Session as its environment (`core.md` EnvironmentAccess, inherited).

**SEL3.3 Protected services (proposed).** A service program that must authorize requests per user decides each one from a credential it carries, under VerifiedAuth for its own Worker:

$$\operatorname{Accepted}(k,q)\ \wedge\ \operatorname{Auth}(k)=(u,c)\ \Longrightarrow\ \operatorname{Allow}(u,c,q).$$

This is per program; no general authority model is defined. Holding a channel to a service is not authorization at that service unless its program says so.

**Revocation and restore.**

| Property | Needs |
|---|---|
| authorization at Session creation | SEL3.2 |
| authorization at each request | SEL3.3: the service re-checks with a current credential |
| revocation | the service refuses under the external policy's current answer |
| removal of an endpoint | ordinary transfer and close by its owner |

Changing the IdP removes no endpoint. A restore brings back an earlier Session state but not an earlier IdP state. None of this changes Core.

- **Why necessary.** Per-user environments of different authority are SEL's first goal, and the authority is decided outside Entelia. A program contract must connect that decision to the endpoints a Session receives and the requests a service accepts.
- **Why SEL.** These are contracts of the Session Provider, the Session and protected services. Core knows no users (`cem.md` K0).
- **Why not derived.** $\operatorname{Auth}$ and $\operatorname{Allow}$ are external inputs; the policies are new program contracts.
- **What it excludes.**
  - an Entelia authentication system, role model, policy language or Auth executor;
  - authority attached to messages rather than verified credentials or endpoints;
  - a general system-level authority-isolation theorem. Isolation in a given composition is proved on its programs; the concrete run proves it for two users (SEL8).

## SEL4. Agent (Phase II, proposed form)

**Purpose.** An independent executor carrying out tasks with an arbitrary external Agent implementation (any harness).

- **External semantics.** $\mathcal F_A\subseteq H_A\times I_A\times H_A\times O_A$:
  - $H_A$: the durable work state the implementation uses;
  - $I_A$: inputs (tasks, results, messages);
  - $O_A$: outputs and interaction requests (tool calls, provisioning requests, replies).
  
  SEL does not define the algorithm: reasoning, planning, memory and context management are the implementation's.
- **Internal semantics.** Naturally written as a Standard Program $\mathsf P[\mathcal F_A]$ (`core.md` C9), though any SEM program meeting the contract will do.
  - State $S_{\mathrm{Agent}}\supseteq H_A$: the part of the work state that must survive a Worker failure, committed.
  - $\mathcal B_{\mathrm{Agent}}[\mathcal F_A]$: read inputs from channels, take one $\mathcal F_A$ step in Compute, commit the new state, and write outputs to channels, in one commit.
  
  Continuous interaction is a sequence of commits. A subagent is an Agent created through a provider; there is no Subagent type.
- **Interface contract.** The implementation's step is a Worker computation in $\mathcal F_A$. Harness state not committed is either reconstructible from committed state or lost, as the implementation's contract says.
- **Guarantees** (Core's, applied):
  - atomic state changes;
  - recovery from committed state;
  - after Worker replacement, the Agent can resume from its last committed state. That it does needs a Worker to execute it (E12's progress conditions) and, for harness state, the implementation's recovery contract;
  - interaction only through channels it holds;
  - independence from other executors' failures.
- **Limits.** Not guaranteed:
  - correct reasoning, goal achievement, plan quality or reliable model output;
  - termination of the external implementation;
  - recovery of uncommitted harness state.

## SEL5. Tool (Phase II, proposed form)

**Purpose.** An executor that offers a function supplied by an arbitrary implementation: a library, an HTTP API, a shell command, an MCP server through an adapter. MCP and the other protocols are adapters, not part of SEL.

- **External semantics.** $\mathcal F_T\subseteq S_T\times Q_T\times S_T\times R_T$, a functional contract, not an algorithm.
- **Internal semantics** (as a Standard Program $\mathsf P[\mathcal F_T]$, `core.md` C9, or directly). Request, Invocation, Result, Response and Recovery, each a step of $\mathcal B_{\mathrm{Tool}}[\mathcal F_T]$:
  1. read the request;
  2. invoke the implementation in Compute, as an external effect;
  3. commit the result and a record of the request;
  4. write the response;
  5. after a failure, decide re-execution from committed state.
- **Interface contract: effect classes, as assumptions $H_{\mathcal F_T}$.**

| Class | Assumption | Under Worker failure, revoke and restore (`cem.md` K4) |
|---|---|---|
| read-only | no effect | repetition harmless |
| idempotent | repeating gives the same effect | repetition harmless |
| deduplicated | the implementation drops a repeated key | harmless if the key is fixed in committed data before the call and survives restore |
| non-repeatable | none | no at-most-once guarantee from Core |

  For non-repeatable effects, a committed intent with no committed result identifies uncertain work; it does not give at most once. A Worker can fail just after the effect, and a revoked Worker can still be calling out. A restore past the intent removes it. Not retrying uncertain work is a program contract. At most once needs further hypotheses: effects performed only under a held right, no restore past the intent, or deduplication.
- **Limits.** No exactly-once effects, and no correctness of the function.

**SEL5.2 Workspace, Sandbox, Model (Phase II).**

Each is an SEL executor only where the executor test holds (overview §1.2): durable state, independent lifecycle, recovery or channel interaction is needed. Otherwise it is code the Worker runs. Each is given as $\mathcal B_\tau[\mathcal F_\tau]$, with $\mathcal F_\tau$ abstract:
- **Workspace:** logical resource management and an access contract; storage (a filesystem, S3, a database) is external.
- **Sandbox:** use and lifecycle of an execution environment; Docker, a VM or an execution service is external.
- **Model:** the invocation and result contract; the LLM or inference provider is external.

Each is specialized further only when a concrete requirement justifies it. The external world is not an executor, and no generic Environment type is defined.

## SEL6. System composition (derived)

$$A_0=\{u,r\},\quad L_0=\{e_0\},\quad \tau_u=\mathrm{User},\quad \tau_r=\mathrm{Root}.$$

| Step | What happens | Basis |
|---|---|---|
| 1. init | $\operatorname{dinit}(M_0)$; no transition | `core.md` C7 |
| 2. administration | the superuser, through $u$, has Root create a Session Provider and service providers | `core.md` C11.1, `core.md` C11.2 |
| 3. configuration | $u$ connects the Session Provider to the services it may give access to; they are registered in $D_{SP}$ through its register path | `core.md` C11.2.2, C5.1, SEL3.1 |
| 4. session creation | an external user authenticates with the IdP; the Session Provider verifies the credential and checks $\mathsf{createSession}$ | SEL3.1 |
| 5. capability provisioning | the Session receives the access its user is allowed and the provider can give | `core.md` C11.3.1 (C4.1 V-2 when approved), SEL3.2 |
| 6. use | the Session has executors provisioned through providers in its table, delivers itself as their environment, and interacts with them | `core.md` C4.1, C6.1, SEL3 |
| 7. task execution (Phase II) | Agents and Tools run with external implementations | SEL4, SEL5 |
| 8. lifecycle | Stop requests; executors end by their own programs | `cem.md` K7 |
| 9. recovery | Worker failure, revoke, restore | `cem.md` K4, DEM D7, G3 |

Every step is a Core run; no transition is added.

## SEL7. Guarantees

Formerly SEL12 rows SEL-6–SEL-9 (relabeled SEL-1–SEL-4). Bootstrap, admin-only configuration, Root, provisioning, initial capabilities, lifecycle and recovery are Core's C-1–C-7 (`core.md` C8).

| | Guarantee | Assumptions | Basis |
|---|---|---|---|
| SEL-1 | Authorized provisioning | VerifiedAuth; Session Provider conforms | SEL3.2 |
| SEL-2 | Protected service accepts only allowed requests | VerifiedAuth; the service conforms | SEL3.3 |
| SEL-3 | Agent: Core's execution guarantees for its work state | Agent conforms; $\mathcal F_A$ | SEL4 |
| SEL-4 | Tool effects per class | Tool conforms; $H_{\mathcal F_T}$ | SEL5 |

## SEL8. Formalization

Formerly SEL13 steps 7–9; steps 1–6 (Standard Program Model, User, Root, Generic Provider, run-time registries) are `core.md` C12.1.

| Phase | Order | Work |
|---|---|---|
| I | 7 | Session Provider and Session with $\operatorname{Auth}$, $\operatorname{Allow}$ as parameters; authorized provisioning (SEL3.2) |
| | 8 | A concrete run, User → Root → Session Provider → Session, with two users whose external authorization differs. One Session gets access to a service; the other is refused it and never holds an endpoint to it in the run. A Session then has an executor provisioned through its access. No Agent. |
| II | 9 | Agent, Tool, Workspace, Sandbox, Model contracts (SEL4–SEL5.2), each with a concrete external relation in a run; the Agent example of `core.md` C9.5 |

Lean work starts only after this specification is approved (design rule 3).

**Open points and removed features.**

**Open:**
1. **Registries created at run time:** proposed in `core.md` C5.1 (R-1); $D_{SP}$ and the Session's table rely on it.
2. **How $D_{SP}$ is filled.** Through the Session Provider's register path from an administrator-held configuration endpoint (SEL3); its protocol is fixed with the concrete run.
3. **Order.** SEL formalization starts only after Core is approved and closed (`core.md` C12.2).

**Removed under design rule 0** (no established requirement; those concerning Root, registries and endpoints are listed in `core.md` C12.1):
- *Entelia's own authentication, roles, policy language and Auth executor.*
- *A generic Environment type; a Subagent type.*
- *SEL definitions of agent algorithms, tool protocols (MCP), storage or models* (SEL0).
