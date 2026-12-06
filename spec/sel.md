# Entelia-SEL (Standard Executor Library)

**Draft 2026-12-06, revised the same day after review (SEL4.1, SEL5.1, SEL6.2, SEL8.1, SEL12) · not approved** · Standard programs over Entelia-Core ([`core.md`](core.md)), used unchanged, and through it over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(derived)** add no definition: they say how Core semantics are used. Items marked **(proposed)** add a definition, a program contract or an assumption. Each carries the four answers of the design rules (why necessary, why SEL, why not derived, what it excludes) and waits for approval. Items marked **(open)** are not yet stated precisely enough to propose. SEL13 lists them, with the features removed under design rule 0.

## SEL0. Purpose and scope

SEL defines **standard programs and the contracts of their interactions**. It does not classify executor kinds. It adds no machine state, operation, transition or right. Every SEL executor is an ordinary Core executor, and a developer could write the same program with the Core SDK ([`overview.md`](overview.md) §1.2).

$$\mathcal T=\mathcal T_{\mathrm{SEL}}\ \sqcup\ \mathcal T_{\mathrm{dev}},\qquad \mathsf{System}=\mathsf{Core}[\mathcal T].$$

The split records where a type comes from, not a privilege. Core's guarantees G1–G6 hold for every $\mathcal T$ (`core.md` C2.3), so they hold for this one. SEL's own guarantees assume conformance only of the SEL programs they name.

**Three responsibilities.**

| Level | Programs | Concern |
|---|---|---|
| System | User, Root, Generic Provider | bootstrap, registration, discovery, creation |
| User | Session, Session Provider | per-user environments and their authority |
| Task | Agent, Tool | work and external effects |

The first goal is a dynamically composable executor system with per-user environments. An Agent framework is not the first goal: the Agent and the Tool come in Phase II (SEL12).

## SEL1. What Core already decides

SEL can use these facts; it cannot change them.

| Fact | Source | Consequence for SEL |
|---|---|---|
| Payloads are finite multisets; every message occurrence read was written to that endpoint by its owner at the time | `core.md` C2.1, G5 | Request and response are messages. There is no FIFO order (SEL2). |
| Allocation names $(x,n,i)$; $\operatorname{CanonicalNames}$ keeps them | C3.1, C3.2, G4 | A program can record a channel it allocates in the same commit (SEL2.3, SEL4). |
| Create, connect, register, discover and give access are compositions | C6 | The Root and Provider protocols are compositions. They are not operation kinds. |
| Registration consistency, discovery, provisioning and access | C8, `c_registration_prog`, `c_discovery`, `c_provision`, `c_access`, `c_owner_kept` | SEL4 and SEL5 instantiate these with the production programs. They are not proved again. |
| An executor ends only by itself, in a fresh activation, owning no endpoint | C7 | A Session, an Agent or a Tool ends only by its own program, on a Stop request it honours. |
| External ingress, egress and acknowledgement; effects may repeat; restore does not undo them | C4, DEM D7 | Tool effect classes (SEL8) are assumptions on external services. |
| To observe new arrivals, a Worker releases its right and acquires a new one | C4, DEM D-V2 | Continuous interaction is a sequence of activations (SEL3, SEL6, SEL7). |
| An executor waiting for external input does not declare $()$ | C4, E12.3 | User and Session stay executable while they wait. |
| Registry and provider are roles, and the composition theorems mention no type | C9 | Root and the Generic Provider are SEL types that play those roles. Core does not know them. |

## SEL1.1 Program specification (proposed form)

Each SEL type $\tau$ is given as an SEM type $(S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau)$ (SEM S2), with these headings:

| Heading | Content |
|---|---|
| Purpose | the requirement the program serves (design rule 0) |
| State | $S_\tau$, the logical state in private data |
| Initial state | $\operatorname{Init}_\tau\subseteq S_\tau$ |
| Protocol | the requests it reads and the responses and effects it produces |
| Program | $\mathcal B_\tau$: the conforming local executions, each a composition of M5 steps (design rule 6) |
| External contract | its SEM S6 hypotheses, if it interacts with the outside world |
| Guarantees | statements of the form $\operatorname{Conforms}_A\wedge H\Rightarrow G$ (SEL11) |

The Worker's physical state (caches, connections, model sessions, process memory) is not part of $S_\tau$. What a Worker has not committed is lost on failure (C3).

- **Why necessary.** SEL11 states guarantees about named programs. These need a fixed shape for state, initial states and the program relation.
- **Why SEL.** SEL is the first model that gives particular programs.
- **Why not derived.** The SEM gives the triple. The headings only organize the specification.
- **What it excludes.** Program behaviour that depends on uncommitted Worker state, in any guarantee.

## SEL2. Channel interaction (derived)

**SEL2.1 Request and response.** A request is a message $\mathsf{Request}(q)$ written by the owner of $p$ to $h(p)$. A response is a message $\mathsf{Response}(v)$ written back over the same channel. Both are ordinary writes. The response goes to whoever owns $\bar p$ when the reply is committed. That need not be the executor that wrote the request: it may have moved its end since (Rule 5.6).

**SEL2.2 No order.** $h(p)$ is a multiset, and a read takes any sub-multiset (Rule 4.10, C2.1). So there is no FIFO order and no implicit request–response pairing. A program that needs either encodes it in its own messages: its own keys, or one channel per outstanding request, obtained by $\mathsf{dup}$. SEL fixes no correlation scheme (SEL13).

**SEL2.3 Endpoint handover.** Writing a channel's name into a message transfers nothing. The holder of an endpoint is changed only by $\mathsf{xfer}$ (Rule 5.6), committed by its owner. A program that hands over an endpoint and also names it in a message does both in one commit. If the endpoint is allocated in that commit (spawn, dup), the name is its actual name under $\operatorname{CanonicalNames}$ (C3.2, G4).

## SEL3. User

**Purpose.** The system's initial external entry point (`core.md` C4, C5).

- **State.** Accepted but unanswered external requests, and a channel to Root.
- **Initial state.** $\Gamma_0(u)=\{\langle\tau_{\mathrm{User}},s_u^0\rangle\}$, with $s_u^0\in\operatorname{Init}_{\mathrm{User}}$, and $o_0(e_0^+)=u$.
- **Protocol** (each step is one commit):
  1. *external request:* compute over the external input, write a request to a channel;
  2. *system response:* read a response, compute;
  3. *external effect:* an acknowledgement or output, only after the commit that contains its input has been applied (C4);
  4. *bootstrap:* the first requests to Root over $e_0$ (SEL10).
- **External contract.** The S6 hypotheses on $u$'s Worker (C4).

The initial User is the **bootstrap interface**. Individual users act through their Sessions (SEL6). The User's Worker has no special privilege: its right is an ordinary right (C4).

## SEL4. Root

**Purpose.** Registration and discovery at the start of the system. It plays the registry role of `core.md` C9.

- **State.** $S_r=\mathrm{Registry}\times(\mathrm{Endpoint}\rightharpoonup\mathrm{Pol})$: a registry $D_r:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ and a policy $P_r$ for each endpoint it owns (SEL4.1). Core's witness registry is an entry relation with no unique names (`core.md` C9); Root's policy for name conflicts is open (SEL13).
- **Initial state.** $D_r^0=\varnothing$, $P_r^0=\{e_0^-\mapsto\top\}$.
- **Protocol:** Create, Register, Discover, Unregister, Assign (SEL4.1). Each is the corresponding step of C9 (create and register; register; lookup and connect; unregister), plus the reply step.
- **Program.** An instance of Core's `Registry` role (`Core/Programs.lean`). The registry is Root's data, not the Engine's list of executors.

**SEL4.1 Authority by channel (proposed).** Root decides each request by **the owned endpoint it read the request through** and by the request's content. Each endpoint of Root carries a policy:

$$S_r=\mathrm{Registry}\times(\mathrm{Endpoint}\rightharpoonup\mathrm{Pol}),\qquad \operatorname{Allow}_r(\pi,\mathsf{req}),\quad \pi=P_r(p),\ p\in O_r\text{ the endpoint read}.$$

$(\mathrm{Pol},\le)$ is a partial order of policies, a parameter of the Root program, and $\operatorname{Allow}_r$ is monotone in $\pi$. A policy decides each request kind per name: which names may be looked up, $\mathsf{lookup}(n)$; which may be registered or created, $\mathsf{register}(n)$, $\mathsf{create}(n)$; and which policies may be assigned. Initially $P_r^0(e_0^-)=\top$, and every other endpoint is **denied by default**: an endpoint with no entry allows nothing.

- **Assignment.** Root acquires endpoints it did not allocate. When another executor dups across its channel to Root (C6, "Give access"), Root gets the new end. Nothing in Root's view says on whose behalf that end was made: its name $(x,n,i)$ is the dupper's allocation name. So the executor that makes the channel also sends, in the same commit and over its own channel $q$ to Root, a request $\mathsf{assign}(f,\pi')$ naming Root's new end. The name is actual under $\operatorname{CanonicalNames}$ (SEL2.3). Root records $P_r(\langle f,\cdot\rangle)=\pi'$ only if:
  - it owns that end;
  - the end has no policy yet;
  - $\pi'\le P_r(\bar q)$, where $\bar q$ is the endpoint it read the request through.
  
  Root may observe the new end before it reads the request. The two are independent arrivals with no order (SEL2.2), so default deny keeps that interval safe.
- **Not identity.** A policy is attached to Root's endpoint, not to an executor. Whoever owns the far end is served under it, and the far end can move (Rule 5.6). This is authorization of requests per channel, not authentication of users.

- **Why necessary.** Without per-name lookup policies, a Session connected to Root discovers every registered service. Two Sessions given different services cannot be told apart (the reviewer's Workspace example). Without assignment, Root cannot know the policy of an end it acquired by another's dup. Without the bound $\pi'\le P_r(\bar q)$, any executor holding a channel to Root could hand out more authority than it has.
- **Why SEL.** It is a policy of one program, in that program's state. Core leaves policies to programs (C9, "Policies and authentication").
- **Why not derived.** Core's `Registry` policies take only the name. The policy table, default deny and assignment are new program state and steps. The C8 registration invariant does not depend on the policy, so it carries over.
- **What it excludes.**
  - authority claimed in a message's content without the channel it arrived on;
  - an executor raising a channel's authority above that of the channel it assigned from;
  - changing or revoking an assigned policy (no requirement established, rule 0).

**Attenuation (to prove).** For a conforming Root, every recorded policy is at most $\top$ through a chain of assignments. More precisely, $P_r(p)\le P_r(\bar q)$ for the channel $q$ it was assigned from, at the time of assignment. Every allowed request is allowed by the policy of the endpoint it was read through.

**Guarantees** (instances of Core theorems):
- $\operatorname{ran}(D_r)\subseteq O_r$, from `c_registration_prog`, since Root is in $M_0$;
- discovery connects the requester to the **current** owner of $\bar q$ (`c_discovery`). The first registrant is not assumed to keep its end (C8, Limits).

## SEL5. Generic Provider

**Purpose.** Create executors of any type the provider's policy allows, and hand them to the requester. It plays the provider role of `core.md` C9, parameterized by its policy rather than split into Agent, Session or Tool providers.

- **Policy.** $\operatorname{Prov}(\Lambda,p,q,s',\langle\tau,s_0\rangle,G)$, decided on the provider's local view $\Lambda$: on request $q$ read through $p\in O^\Lambda$, move to state $s'$, create $\langle\tau,s_0\rangle$ with $s_0\in\operatorname{Init}_\tau$, and give the child access through the endpoints $G\subseteq O^\Lambda$ (SEL5.1).
- **Provisioning.** One commit with canonical names: read, compute, spawn, then give access for each $g\in G$ (dup across $g$, xfer of the provider's new end to the child), then hand the child to the requester (dup across the kept spawn end, xfer over $p$). In the same commit, the provider may write to each $g\in G$ messages that name the new channel, such as Root's $\mathsf{assign}$ (SEL4.1).

**Guarantee** (from `c_provision` and SEM S-2, for a conforming provider). Let $a$ be the owner of the dual of the endpoint the request was read through. Then:

$$b\in A',\qquad \Gamma'(b)=\{\langle\tau,s_0\rangle\},\qquad s_0\in\operatorname{Init}_\tau,\qquad o'(p)=a,\qquad o'(\bar p)=b.$$

$a$ is the requester's end at commit time, not necessarily the executor that wrote the request (SEL2.1).

- **Independent lifecycle.** The child's lifecycle is independent of the provider (C7). The provider need not track the child or relay its traffic. Access channels go directly to their targets (C6, `c_owner_kept`).

**SEL5.1 Initial capabilities (proposed).** The provider's policy chooses which of its endpoints the child gets access through. The guarantee states exactly which endpoints the child holds after the commit that creates it.

**Creation endpoints (structural, to prove; no conformance).** Let $b$ be created by a commit. After that commit, $b$ owns exactly these endpoints, each received at a step of the commit:
1. its end of the spawn channel;
2. the new end of each $\mathsf{dup}$ across an endpoint whose dual $b$ owns at that step;
3. each endpoint transferred to it by $\mathsf{xfer}$ over a channel whose dual it owns at that step;

minus those it no longer owns at the end of the commit. Before the commit, $b$ did not exist. This follows from Rules 5.4–5.6 and Theorem 5.10, with no conformance.

**For the provisioning program (conforming provider).** With $e$ the spawn channel, $g_0$ the requester channel and $f_k$ the access channel for $k\in G$:

$$O'_b=\underbrace{\{\langle e,\bar\sigma\rangle\}}_{O_{\mathrm{spawn}}}\ \cup\ \underbrace{\{\langle g_0,\bar\sigma_0\rangle\}}_{O_{\mathrm{requester}}}\ \cup\ \underbrace{\{\langle f_k,\bar\sigma_k\rangle : k\in G\}}_{O_{\mathrm{access}}},$$

and the far ends are owned as follows:
- $o'(\langle e,\sigma\rangle)$ is the provider;
- $o'(\langle g_0,\sigma_0\rangle)=a$, the owner of $\bar p$;
- $o'(\langle f_k,\sigma_k\rangle)=o(\bar k)$, the owner of the dual of $k$ at the commit.

This generalizes `c_provision` from one access endpoint to a set $G$.

- **Why necessary.** A Session's authority starts with what it holds at creation (SEL6.2). Two Sessions with different access must be created by the same Session Provider program with different $G$.
- **Why SEL.** It is the Generic Provider's contract.
- **Why not derived.** Core's provider (C9) gives access through one fixed registry endpoint. Which endpoints the child gets is the policy's choice, and the exact statement of $O'_b$ is a new theorem. The creation-endpoints half is derived from the Foundation.
- **What it excludes.**
  - giving the child, at creation, the provider's own endpoint itself (an xfer of $k$, which the provider would lose); access is by a new channel;
  - access through an endpoint not in the provider's view.

## SEL6. Session

**Purpose.** A persistent, per-user environment. It holds the user's endpoints and applies the user's authority.

- **State.** $S_s=\Pi_s\times D_s\times H_s$: policy, endpoint references, usage state.
- **Creation.** By a Session Provider, the Generic Provider with $\operatorname{Prov}_{\mathrm{Session}}$.
- **Protocol:**
  - *Provision:* ask a provider for an executor; receive its endpoint;
  - *Discover:* look up a name at Root;
  - *Interact:* exchange requests and responses with executors it holds endpoints to;
  - *Stop:* ask an executor to end;
  - *External input:* receive input from its user;
  - *End:* end itself (C7).
- **External input.** The Session receives its user's input directly, through its own Worker. It follows E12 (it does not declare $()$ while waiting) and observes arrivals by release and acquire (C4). Exposing a Session is a configuration of the External API (C4). The binding of an external user to a Session is a hypothesis on the Session's Worker (S6).

**SEL6.1 Authorization structure (derived).** A Session can use an endpoint only if it owns it: $p\in O_s$ is a structural fact (Rules 4.9, 4.10, 5.6). Which requests it sends through $p$ is a program condition, $\operatorname{Allow}_s(\pi,p,\mathsf{req})$, on $\mathcal B_{\mathrm{Session}}$.

**SEL6.2 Authority (proposed).** Three notions, with no new state:

| Notion | Meaning | Where |
|---|---|---|
| Initial authority | $\operatorname{Cap}_0(s)$: the endpoints the Session holds after the commit that creates it, and the Root policies assigned to their far ends | SEL5.1, SEL4.1 |
| Current capability | $O_s$ | Core state |
| Permitted interaction | $\operatorname{Allow}_s(\pi_s,p,\mathsf{req})$ for the requests the Session writes, and the grant policies of the programs it is connected to | program contracts |

A **grant to $s$** is a step of another executor $c$ that gives $s$ an endpoint: an $\mathsf{xfer}$ to $s$, or a $\mathsf{dup}$ across an endpoint whose dual $s$ owns. Each SEL program states when it grants, as part of its program, $\operatorname{Grant}_c(\pi_c,q,\mathsf{req})$, with $q$ the endpoint of $c$ through which it grants:
- Root grants only by Connect, for a $\mathsf{lookup}(n)$ allowed by the policy of the endpoint it read the request through (SEL4.1);
- a provider grants only at creation, through $G$ (SEL5.1).

**Confinement (structural, to prove; no conformance).** An executor $s$ comes to own a new endpoint only in one of these ways:
1. by its own $\mathsf{spawn}$ (the far end is its new child) or its own $\mathsf{dup}$ across an endpoint $q$ it owns (the far end goes to the owner of $\bar q$, already its peer);
2. by a grant: an $\mathsf{xfer}$ over a channel whose dual $s$ owns, or a $\mathsf{dup}$ across an endpoint whose dual $s$ owns, committed by the owner of that endpoint;
3. at its creation (SEL5.1).

So only an executor already connected to $s$ can extend $s$'s endpoints. This follows from Rules 5.4–5.6 and Theorem 5.10.

**Capability provenance (structural).** In every state of a run after $s$ is created, and with no restore to a prefix before its creation, every $p\in O_s$ is in one of three cases:
- it was in $\operatorname{Cap}_0(s)$ and kept since;
- it was allocated by $s$ itself (case 1);
- it was granted to $s$ by some $c$, through some $q$, at some commit (case 2).

This is the endpoint analogue of G5. By induction on the run, from confinement.

**Authority guarantee.** Let $A$ contain $s$ and every executor that commits a grant to $s$ in the run. Assume $\operatorname{Conforms}_A$, and that the Session Provider that created $s$ is in $A$. Then:
1. every $p\in O_s$ is in $\operatorname{Cap}_0(s)$ with the provider's chosen $G$, or allocated by $s$, or granted by some $c\in A$ in a commit satisfying $\operatorname{Grant}_c$;
2. every request $s$ writes satisfies $\operatorname{Allow}_s$;
3. with SEL4.1, every service $s$ discovers through Root was allowed by the policy of Root's end of the channel it asked through, and that policy is bounded by the policy of the channel it was assigned from.

The External API binding, that the input $s$ acts on came from its user, is a hypothesis on $s$'s Worker (S6). It is not part of $A$.

**What it does not give.** Endpoints are transferable (Rule 5.6). So:
- no non-transferability guarantee is claimed;
- a grant by an executor outside $A$ is unconstrained;
- the far end of an endpoint $s$ holds may have moved since it was granted.

Authority is the closure of $\operatorname{Cap}_0(s)$ under the grant policies of the conforming executors connected to $s$. It is not a set fixed at creation.

- **Why necessary.** Per-user environments with different access are SEL's first goal (SEL0). A Session's current endpoints alone do not bound what it can come to hold.
- **Why SEL.** The policies are those of SEL programs. Confinement and provenance are Foundation facts used here first.
- **Why not derived.** Confinement and provenance are derived (to prove). Grant policies and the guarantee's form are new.
- **What it excludes.**
  - an authority guarantee without the conformance of the executors that grant;
  - authority attached to users rather than channels;
  - guarantees across a restore to a prefix before the Session's creation.

## SEL7. Agent (Phase II)

**Purpose.** An independent executor that carries out tasks.

- **State.** $S_{\mathrm{Agent}}=G\times H_A$: goal and history.
- **Protocol:** Task, Input, Output, Invoke (a Tool or another executor, over channels), Stop. Continuous interaction is a sequence of commits.

The LLM, planning and memory are implementation, inside Compute or behind Tool calls. A subagent is an Agent that another Agent created through a provider: there is no separate Subagent type. No goal-achievement guarantee is claimed.

## SEL8. Tool (Phase II)

**Purpose.** An executor whose requests have external effects.

- **Contract.** $\operatorname{Tool}\subseteq S_T\times Q_T\times S_T\times R_T$: in state $s$, request $q$ leads to state $s'$ and result $r$, possibly over several commits.

**SEL8.1 Effect classes (proposed, to be revised in Phase II).** The classes are assumptions on the external service, not Core transitions:

| Class | Assumption on the service | Under Worker failure, revoke and restore (C4) |
|---|---|---|
| read-only | no effect | repetition harmless |
| idempotent | repeating gives the same effect | repetition harmless |
| deduplicated | the service drops a repeated key (an external assumption) | harmless if the key is fixed in committed data before the call, and survives restore |
| non-repeatable | none | no at-most-once guarantee from Core (see below) |

**Non-repeatable effects.** Committing an intent before the effect identifies **uncertain work**: an intent with no committed result. It does not give at most once.
- A Worker can fail just after the effect, and a new Worker cannot tell from the intent whether the effect happened.
- A Worker whose right was revoked can still be running and calling out: revoke stops its commits, not its effects.
- A restore to a prefix before the intent removes it, and the work can be started again.

Not retrying uncertain work is a contract of the program and its Worker. At most once then needs further hypotheses:
- a Worker performs the effect only while it holds its right;
- no restore goes back past the intent;
- or the service deduplicates.

- **Why necessary.** An effect may repeat when the Worker fails before the commit, and restore does not undo it (C4, D7). Whether that is acceptable is the type's contract (overview §1.2). A Tool guarantee must say which case holds.
- **Why SEL.** The contract belongs to the Tool type.
- **Why not derived.** Core leaves the external world unmodeled.
- **What it excludes.** Exactly-once claims, and at-most-once claims from Core alone, for non-repeatable effects.

## SEL9. Environment (derived)

The external world is not an executor. Logical resources that pass the "what is an executor" test (overview §1.2) may be SEL executors: Workspace, Sandbox, Model Service, Human Interaction. Each is a Tool-like type with its own effect class. No generic Environment type is defined: no requirement for one is established (design rule 0).

## SEL10. System composition (derived)

$$A_0=\{u,r\},\quad L_0=\{e_0\},\quad \tau_u=\mathrm{User},\quad \tau_r=\mathrm{Root}.$$

| Step | What happens | Core and SEL basis |
|---|---|---|
| 1. init | $\operatorname{dinit}(M_0)$; no transition | C5 |
| 2. bootstrap | User asks Root to create a Session Provider and a Generic Provider | SEL3, SEL4, C6 Create |
| 3. session creation | a Session Provider provisions a Session for a user | SEL5, SEL6 |
| 4. capability provisioning | the Session receives its initial endpoints; Root records the policy of its end | SEL5.1, SEL4.1 |
| 5. external interaction | the user's input reaches the Session; output leaves after commit | C4, SEL6 |
| 6. agent creation | the Session asks a provider for an Agent | SEL5, SEL7 |
| 7. task execution | Agent and Tool exchange requests | SEL2, SEL7, SEL8 |
| 8. dynamic composition | new providers register; executors discover and connect | SEL4, C6 |
| 9. lifecycle | Stop requests; executors end by their own programs | C7 |
| 10. recovery | Worker failure, revoke, restore | C4, DEM D7, G3 |

Every step is a Core run. No transition is added.

## SEL11. Guarantees

Each has the form $\operatorname{Conforms}_A\wedge H\Rightarrow G$, naming $A$ and $H$.

| | Guarantee | Conforming set $A$ | Basis |
|---|---|---|---|
| SEL-1 | Bootstrap: $M_0$ valid, $u$ and $r$ executable | — | C8 |
| SEL-2 | Root registration consistency | Root | `c_registration_prog` |
| SEL-3 | Discovery reaches the current owner | Root | `c_discovery` |
| SEL-4 | Provisioning: typed child, handed to the requester | Provider | `c_provision`, S-2 |
| SEL-5 | Initial capabilities: $O'_b=O_{\mathrm{spawn}}\cup O_{\mathrm{requester}}\cup O_{\mathrm{access}}$; creation endpoints with no conformance | Provider | SEL5.1 |
| SEL-6 | Confinement and capability provenance (no conformance); Session authority; Root attenuation | Session, Root, its provider, every executor granting to it | SEL6.2, SEL4.1 |
| SEL-7 | External interaction: acknowledgement after commit | Session or User | C4, S6 hypotheses |
| SEL-8 | Agent task protocol | Agent | Phase II |
| SEL-9 | Tool effects per class | Tool | SEL8.1, service assumptions |
| SEL-10 | Lifecycle: independent, ended only by itself | — | C7 |
| SEL-11 | Recovery: invariants kept by restore | as above | C8 restore safety, S-1 |

## SEL12. Formalization plan

| Phase | Order | Work |
|---|---|---|
| I | 1 | User's bootstrap contract (SEL3) |
| | 2 | Root: registry, per-endpoint policies, assignment (SEL4, SEL4.1); attenuation |
| | 3 | Generic Provider's creation policy (SEL5) |
| | 4 | Initial capabilities: creation endpoints, and $O'_b$ for the provisioning program (SEL5.1) |
| | 5 | Session Provider and Session (SEL6) |
| | 6 | Confinement and capability provenance (SEL6.2) |
| | 7 | Session authority (SEL6.2) |
| | 8 | A concrete run with two Sessions of different authority: one is allowed to discover a service, the other is not and never comes to hold an endpoint to it |
| II | 9 | Agent, Tool, Agent–Tool interaction, environment executors, external effects (SEL7, SEL8; SEL8.1 revised) |

Phase I alone must give a dynamic executor system with per-user environments of different authority. Lean work starts only after this specification is approved (design rule 3).

## SEL13. Open points and removed features

**Open, to be made precise before approval:**
1. **Root name conflicts.** Whether $D_r$ is a partial function (a register of a taken name is refused or replaces the entry), and what that guarantees.
2. **Registries created at run time.** Core proves registration consistency for a registry of $M_0$ (`c_registration_prog`). A Session that records endpoints is created at run time. The theorem extends with the existing creation identities and ownership facts: the invariant at creation, kept by its own commits and by others', and its scope after a restore to before the creation. To prove when Phase I needs it.
3. **$(\mathrm{Pol},\le)$.** It is a parameter of Root. The concrete run fixes one: sets of names per request kind, with assignment bounded by inclusion.

**Resolved in this revision:**
- SEL4.1 configuration channels are not a separate class. Every endpoint has a policy, assigned within the bound of the channel it was assigned from.
- SEL5.1 and SEL6.2 are proposed.
- The confinement lemma no longer lists closing a channel; closing removes endpoints.
- SEL8.1 no longer claims at most once from an intent.

**Removed under design rule 0** (no established requirement):
- *Request–response correlation keys* $(k,q)$, $(k,v)$ as an SEL scheme. A program that needs them encodes them itself (SEL2.2).
- *List* in Root's protocol.
- *A generic Environment type* (SEL9).
- *A Subagent type* (SEL7).
- *A non-transferability guarantee for Session endpoints* (SEL6.2).
