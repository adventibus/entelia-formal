# Entelia-SEL (Standard Executor Library)

**Draft 2026-12-06 · not approved** · Standard programs over Entelia-Core ([`core.md`](core.md)), used unchanged, and through it over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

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

- **State.** $S_r=\mathrm{Registry}\times\Pi_r$: a registry $D_r:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ and a policy $\Pi_r$. Core's witness registry is an entry relation with no unique names (`core.md` C9); Root's policy for name conflicts is open (SEL13).
- **Initial state.** $D_r^0=\varnothing$.
- **Protocol:** Create, Register, Discover, Unregister. Each is the corresponding step of C9 (create and register; register; lookup and connect; unregister), plus the reply step.
- **Program.** An instance of Core's `Registry` role (`Core/Programs.lean`). The registry is Root's data, not the Engine's list of executors.

**SEL4.1 Authority by channel (proposed).** Root tells configuration requests from discovery requests by **which owned endpoint it read the request through**, and by the request's content. No new primitive is involved:

$$\operatorname{Allow}_r(\pi,\ p,\ \mathsf{req})\quad\text{with } p\in O_r \text{ the endpoint read.}$$

For example, Create and Register are allowed only through endpoints that $\pi$ marks as configuration channels (initially $e_0^-$), and Lookup through any channel.

- **Why necessary.** Without it, any executor that can reach Root can register a name or create a provider. Dynamic composition by untrusted programs then has no protected configuration.
- **Why SEL.** It is a policy of one program. Core leaves policies to programs (C9, "Policies and authentication").
- **Why not derived.** Core's `Registry` policies (`allowCreate`, `allowRegister`, `allowLookup`) take only the name. A policy that depends on the endpoint read generalizes them. The C8 registration invariant does not depend on the policy, so it carries over unchanged.
- **What it excludes.** Authority claimed in a message's content alone, without the channel it arrived on.

**Guarantees** (instances of Core theorems):
- $\operatorname{ran}(D_r)\subseteq O_r$, from `c_registration_prog`, since Root is in $M_0$;
- discovery connects the requester to the **current** owner of $\bar q$ (`c_discovery`). The first registrant is not assumed to keep its end (C8, Limits).

## SEL5. Generic Provider

**Purpose.** Create executors of any type the provider's policy allows, and hand them to the requester. It plays the provider role of `core.md` C9, parameterized by its policy rather than split into Agent, Session or Tool providers.

- **Policy.** $\operatorname{Prov}\subseteq S_P\times Q_P\times S_P\times\sum_\tau\operatorname{Init}_\tau$: in state $s$, on request $q$, move to state $s'$ and create $\langle\tau,s_0\rangle$.
- **Provisioning.** One commit: read, compute, spawn, then give access (dup and xfer), then hand the child to the requester (dup and xfer over the request channel).

**Guarantee** (from `c_provision` and SEM S-2, for a conforming provider). Let $a$ be the owner of the dual of the endpoint the request was read through. Then:

$$b\in A',\qquad \Gamma'(b)=\{\langle\tau,s_0\rangle\},\qquad s_0\in\operatorname{Init}_\tau,\qquad o'(p)=a,\qquad o'(\bar p)=b.$$

$a$ is the requester's end at commit time, not necessarily the executor that wrote the request (SEL2.1).

- **Independent lifecycle.** The child's lifecycle is independent of the provider (C7). The provider need not track the child or relay its traffic. Access channels go directly to their targets (C6, `c_owner_kept`).

**SEL5.1 Initial capabilities (open).** The policy above fixes the child's type and state, but not which endpoints the child gets at creation. Those endpoints are its initial capabilities, and Session authority (SEL6.2) depends on them. One possible precise form follows; it is not proposed yet.

- The policy also chooses a set $G\subseteq O_P$ of the provider's endpoints:
  $$\operatorname{Prov}\subseteq S_P\times Q_P\times S_P\times\textstyle\sum_\tau\operatorname{Init}_\tau\times\mathcal P(O_P).$$
- The commit gives access through exactly those endpoints.
- The candidate guarantee:
  $$O'_b=\{\text{the spawn end}\}\ \cup\ \{\text{one end of a new channel to }o(\bar g)\ :\ g\in G\}.$$

The **structural half** follows from the Foundation alone, with no conformance. A new executor's endpoints after its creating commit are exactly those that commit gives it: the spawn end, the ends it receives by $\mathsf{xfer}$, and the ends it gets by $\mathsf{dup}$ across an endpoint whose dual it owns. This is a lemma to prove (SEL12). The **policy half**, that these are exactly $G$, needs the provider's conformance.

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

**SEL6.2 Authority guarantee (open).** The required statement is that a Session acts only within its user's authority. Its precise form depends on SEL5.1, and on a structural lemma not yet stated in Core:

- **Confinement (structural, to prove).** An executor gains an endpoint only by:
  1. its own step: spawn, dup across an endpoint it owns, or closing a channel;
  2. an $\mathsf{xfer}$ committed by the owner of an endpoint whose dual it owns;
  3. a $\mathsf{dup}$ across such an endpoint.
  
  So, for an executor other than itself, only an executor it is already connected to can extend its endpoints. This follows from Rules 5.5 and 5.6.

- **Authority, layered by conformance.** The guarantee holds at the level whose conformance is assumed:
  1. *Session conformance:* every request the Session sends satisfies $\operatorname{Allow}_s$;
  2. *Provider conformance:* the Session's initial capabilities are those its policy chose (SEL5.1);
  3. *conformance of the executors connected to the Session:* every endpoint it later receives comes from a conforming executor, under that executor's policy (by confinement);
  4. *External API binding:* the input the Session acts on came from its user (S6, a Worker hypothesis).

Endpoints are transferable (Rule 5.6). A Session can pass an endpoint on, and a non-conforming holder can too. So **no non-transferability guarantee** is claimed. Authority is bounded by the conforming executors through which endpoints reach the Session.

## SEL7. Agent (Phase II)

**Purpose.** An independent executor that carries out tasks.

- **State.** $S_{\mathrm{Agent}}=G\times H_A$: goal and history.
- **Protocol:** Task, Input, Output, Invoke (a Tool or another executor, over channels), Stop. Continuous interaction is a sequence of commits.

The LLM, planning and memory are implementation, inside Compute or behind Tool calls. A subagent is an Agent that another Agent created through a provider: there is no separate Subagent type. No goal-achievement guarantee is claimed.

## SEL8. Tool (Phase II)

**Purpose.** An executor whose requests have external effects.

- **Contract.** $\operatorname{Tool}\subseteq S_T\times Q_T\times S_T\times R_T$: in state $s$, request $q$ leads to state $s'$ and result $r$, possibly over several commits.

**SEL8.1 Effect classes (proposed).** The classes are assumptions on the external service, not Core transitions:

| Class | Assumption on the service | Under Worker failure (C4) |
|---|---|---|
| read-only | no effect | repetition harmless |
| idempotent | repeating gives the same effect | repetition harmless |
| deduplicated | the service drops a repeated key | harmless if the key is fixed in committed data before the call |
| non-repeatable | none | at most once only by committing an intent first, then performing the effect, then committing the result; after a failure between the two commits, whether the effect happened is unknown |

- **Why necessary.** An effect may repeat when the Worker fails before the commit, and restore does not undo it (C4, D7). Whether that is acceptable is the type's contract (overview §1.2). A Tool guarantee must say which case holds.
- **Why SEL.** The contract belongs to the Tool type.
- **Why not derived.** Core leaves the external world unmodeled.
- **What it excludes.** Exactly-once claims for non-repeatable effects. The model cannot give them.

## SEL9. Environment (derived)

The external world is not an executor. Logical resources that pass the "what is an executor" test (overview §1.2) may be SEL executors: Workspace, Sandbox, Model Service, Human Interaction. Each is a Tool-like type with its own effect class. No generic Environment type is defined: no requirement for one is established (design rule 0).

## SEL10. System composition (derived)

$$A_0=\{u,r\},\quad L_0=\{e_0\},\quad \tau_u=\mathrm{User},\quad \tau_r=\mathrm{Root}.$$

| Step | What happens | Core and SEL basis |
|---|---|---|
| 1. init | $\operatorname{dinit}(M_0)$; no transition | C5 |
| 2. bootstrap | User asks Root to create a Session Provider and a Generic Provider | SEL3, SEL4, C6 Create |
| 3. session creation | a Session Provider provisions a Session for a user | SEL5, SEL6 |
| 4. capability provisioning | the Session receives its initial endpoints | SEL5.1 (open) |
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
| SEL-5 | Initial capabilities as chosen | Provider | SEL5.1 (open) |
| SEL-6 | Session authority, by level | per SEL6.2 | SEL6.2 (open) |
| SEL-7 | External interaction: acknowledgement after commit | Session or User | C4, S6 hypotheses |
| SEL-8 | Agent task protocol | Agent | Phase II |
| SEL-9 | Tool effects per class | Tool | SEL8.1, service assumptions |
| SEL-10 | Lifecycle: independent, ended only by itself | — | C7 |
| SEL-11 | Recovery: invariants kept by restore | as above | C8 restore safety, S-1 |

## SEL12. Formalization plan

| Phase | Work |
|---|---|
| I | Channel protocol (SEL2); User, Root (with SEL4.1), Generic Provider, Session Provider, Session. The confinement lemma and the structural half of SEL5.1. SEL-1 to SEL-7 for these programs, with SEL5.1 and SEL6.2 first made precise and approved. A concrete run: bootstrap, a Session created and provisioned, external input. |
| II | Agent, Tool, Agent–Tool interaction, environment executors, effect classes. A full concrete run with two Sessions of different authority, showing that each acts only within its own. |

Lean work starts only after this specification is approved (design rule 3).

## SEL13. Open points and removed features

**Open, to be made precise before approval:**
1. **SEL5.1 initial capabilities.** The form of the provider's choice, and the exact statement of the child's endpoints after creation.
2. **SEL6.2 Session authority.** What "the user's authority" is, as a set or a predicate over endpoints and requests. The statement at each conformance level.
3. **Root name conflicts.** Whether $D_r$ is a partial function (a register of a taken name is refused or replaces the entry), and what that guarantees.
4. **Registries created at run time.** Core proves registration consistency for a registry of $M_0$ (`c_registration_prog`). A Session that records endpoints is created at run time. The theorem extends with the existing creation identities and ownership facts: the invariant at creation, kept by its own commits and by others', and its scope after a restore to before the creation. To prove when Phase I needs it.
5. **SEL4.1.** Whether the configuration channels are fixed at $M_0$ ($e_0^-$) or can be extended by policy.

**Removed under design rule 0** (no established requirement):
- *Request–response correlation keys* $(k,q)$, $(k,v)$ as an SEL scheme. A program that needs them encodes them itself (SEL2.2).
- *List* in Root's protocol.
- *A generic Environment type* (SEL9).
- *A Subagent type* (SEL7).
- *A non-transferability guarantee for Session endpoints* (SEL6.2).
