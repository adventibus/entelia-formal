# Entelia-SEL (Standard Executor Library)

**Draft 2026-12-06, revised twice the same day after review: authorization from an external IdP (SEL4.1, SEL6.2), initial capabilities (SEL5.1), effects (SEL8.1) · not approved** · Standard programs over Entelia-Core ([`core.md`](core.md)), used unchanged, and through it over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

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

**Authentication and authorization are external.** Entelia defines no user authentication, role model or policy language. An external identity provider authenticates users and an external policy decides what they may do (SEL6.2). SEL programs turn those decisions into endpoints: capability provisioning. Core knows none of it.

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

- **State.** A registry $D_r:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ of endpoints it owns. Core's witness registry is an entry relation with no unique names (`core.md` C9); Root's policy for name conflicts is open (SEL13).
- **Initial state.** $D_r^0=\varnothing$.
- **Protocol:** Create, Register, Discover, Unregister. Each is the corresponding step of C9 (create and register; register; lookup and connect; unregister), plus the reply step.
- **Program.** An instance of Core's `Registry` role (`Core/Programs.lean`). The registry is Root's data, not the Engine's list of executors.

**SEL4.1 Configuration by channel (proposed).** Root accepts configuration requests only through the endpoint of the User channel. It accepts lookups through any endpoint it owns:

$$\operatorname{Allow}_r(p,\mathsf{lookup}(n))\ \text{for every } p\in O_r,\qquad \operatorname{Allow}_r(p,\mathsf{req})\iff p=e_0^-\ \text{ for } \mathsf{req}\in\{\mathsf{create}(n),\mathsf{register}(n),\mathsf{unregister}(n)\}.$$

Root keeps no per-user state, no roles and no policy table. Whoever holds a channel to Root can discover every registered name. So a channel to Root is itself a capability: discovery of the whole registry. A Session Provider gives a Session one only if the external policy allows it (SEL6.2).

- **Why necessary.** Without it, any executor that can reach Root can create providers or register names, and the services a Session reaches are not controlled.
- **Why SEL.** It is a condition of one program. Core leaves policies to programs (C9).
- **Why not derived.** Core's `Registry` policies take only the name; this one also depends on the endpoint read. The C8 registration invariant does not depend on the policy, so it carries over.
- **What it excludes.**
  - configuration by any executor other than the holder of $e_0^+$;
  - authority claimed in a message's content alone (writing `role=admin` grants nothing);
  - discovery restricted per name or per user at Root. If a deployment needs it, it runs a separate ordinary registry for each scope, connected only to the Sessions allowed it: a composition, with no new semantics.

**Guarantees** (instances of Core theorems):
- $\operatorname{ran}(D_r)\subseteq O_r$, from `c_registration_prog`, since Root is in $M_0$;
- discovery connects the requester to the **current** owner of $\bar q$ (`c_discovery`). The first registrant is not assumed to keep its end (C8, Limits).

## SEL5. Generic Provider

**Purpose.** Create executors of any type the provider's policy allows, and hand them to the requester. It plays the provider role of `core.md` C9, parameterized by its policy rather than split into Agent, Session or Tool providers.

- **Policy.** $\operatorname{Prov}(\Lambda,p,q,s',\langle\tau,s_0\rangle,G)$, decided on the provider's local view $\Lambda$: on request $q$ read through $p\in O^\Lambda$, move to state $s'$, create $\langle\tau,s_0\rangle$ with $s_0\in\operatorname{Init}_\tau$, and give the child access through the endpoints $G\subseteq O^\Lambda$ (SEL5.1).
- **Provisioning.** One commit with canonical names: read, compute, spawn, then give access for each $g\in G$ (dup across $g$, xfer of the provider's new end to the child), then hand the child to the requester (dup across the kept spawn end, xfer over $p$). In the same commit, the provider may write to each $g\in G$ messages that name the new channel (SEL2.3).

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

- **State.** $S_s=\Pi_s\times D_s\times H_s$: the user $u$ and verified claims $c$ it was created for, with its own request policy; endpoint references; usage state.
- **Creation.** By a Session Provider, the Generic Provider with $\operatorname{Prov}_{\mathrm{Session}}$.
- **Protocol:**
  - *Provision:* ask a provider for an executor; receive its endpoint;
  - *Discover:* look up a name, if it was given a channel to Root or another registry;
  - *Interact:* exchange requests and responses with executors it holds endpoints to;
  - *Stop:* ask an executor to end;
  - *External input:* receive input from its user;
  - *End:* end itself (C7).
- **External input.** The Session receives its user's input directly, through its own Worker. It follows E12 (it does not declare $()$ while waiting) and observes arrivals by release and acquire (C4). Exposing a Session is a configuration of the External API (C4). The binding of an external user to a Session is a hypothesis on the Session's Worker (S6): it accepts input only with a credential that verifies to $u$. Whether it re-checks authorization on later requests is its program's choice (SEL6.2, revocation).

**SEL6.1 Authorization structure (derived).** A Session can use an endpoint only if it owns it: $p\in O_s$ is a structural fact (Rules 4.9, 4.10, 5.6). Which requests it sends through $p$ is a program condition, $\operatorname{Allow}_s(\pi,p,\mathsf{req})$, on $\mathcal B_{\mathrm{Session}}$.

**SEL6.2 Authority from an external IdP (proposed).** SEL takes authentication and authorization as two external relations. Their structure is not SEL's:

$$\operatorname{Auth}:\mathcal K\rightharpoonup\mathcal U\times\mathcal C,\qquad \operatorname{Allow}\subseteq\mathcal U\times\mathcal C\times\mathcal Q.$$

- $\mathcal K$ is the set of credentials, $\mathcal U$ of users and $\mathcal C$ of verified claims. With OIDC, a user is an `(iss, sub)` pair and claims carry roles or groups.
- $\mathcal Q$ is the set of requests a program decides on. RBAC, ABAC or an external policy engine all fit.
- **VerifiedAuth** is a hypothesis on a Worker (S6): when the Worker accepts a credential $k$ in a local execution, the $(u,c)$ it uses is $\operatorname{Auth}(k)$. Token checks and key fetches are the Worker's Compute and external interaction. No Auth executor is defined.

**Session Provider.** The Generic Provider with this policy:

$$\operatorname{Prov}_{\mathrm{Session}}(\Lambda,p,(k,\ldots),s',\langle\mathrm{Session},s_0\rangle,G)$$

holds when:
1. $(u,c)=\operatorname{Auth}(k)$;
2. $s_0=\operatorname{init}(u,c)$;
3. $G=\{D_{SP}(n) : \operatorname{Allow}(u,c,\mathsf{access}(n))\}\cap O^\Lambda$, where $D_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ is the Session Provider's table of the services it can give access to: providers, registries, Root.

**Three notions** (no new state):

| Notion | Meaning |
|---|---|
| Initial capability | $\operatorname{Cap}_0(s)$: the endpoints the Session holds after the commit that creates it (SEL5.1) |
| Current capability | $O_s$ (Core state) |
| Permitted interaction | the Session's requests allowed by its own program; the grant policies of the programs connected to it |

A **grant to $s$** is a step of another executor $c$ that gives $s$ an endpoint: an $\mathsf{xfer}$ to $s$, or a $\mathsf{dup}$ across an endpoint whose dual $s$ owns. Each program's grant policy is part of its program.

**Confinement (structural, to prove; no conformance).** An executor $s$ comes to own a new endpoint only in one of these ways:
1. by its own $\mathsf{spawn}$ or its own $\mathsf{dup}$ across an endpoint $q$ it owns (the far end goes to its new child, or to the owner of $\bar q$, already its peer);
2. by a grant, committed by the owner of an endpoint whose dual $s$ owns;
3. at its creation (SEL5.1).

This follows from Rules 5.4–5.6 and Theorem 5.10.

**Capability provenance (structural).** Over the history the current journal replays, as for G5, every $p\in O_s$ in one of three cases:
- it was in $\operatorname{Cap}_0(s)$ and kept since;
- it was allocated by $s$ itself;
- it was granted to $s$ by some $c$ at a commit of that history.

A restore to a prefix before $s$'s creation removes $s$, and with it the statement.

**Two guarantees.** They are kept apart:

1. **Authorized provisioning (policy compliance; program-level).** Assume VerifiedAuth for the Session Provider's Worker and a conforming Session Provider. Then every Session $b$ it creates for credential $k$, with $\operatorname{Auth}(k)=(u,c)$, has:
   - $\Gamma'(b)=\{\langle\mathrm{Session},\operatorname{init}(u,c)\rangle\}$;
   - $O'_b=O_{\mathrm{spawn}}\cup O_{\mathrm{requester}}\cup\{\text{access through }D_{SP}(n):\operatorname{Allow}(u,c,\mathsf{access}(n))\}$.
   
   This is SEL5.1 with the Session Provider's policy.

2. **Authority preservation (system-level).** Label each endpoint of $s$ by its provenance: the service $n$ whose access created it, or the granting commit. Call a set $A$ of programs **authority-preserving** for $(u,c)$ when no grant by an executor of $A$ gives a Session of $(u,c)$ an endpoint with label $n$ unless $\operatorname{Allow}(u,c,\mathsf{access}(n))$. Assume:
   - $\operatorname{Conforms}_A$;
   - every grant to $s$ is committed by an executor of $A$;
   - $A$ is authority-preserving for $(u,c)$;
   - authorized provisioning.
   
   Then every endpoint of $s$ with label $n$ has $\operatorname{Allow}(u,c,\mathsf{access}(n))$.

   Conformance alone does not give this. Two Sessions connected to one provider that hands any of its endpoints to anyone can both get them, every program conforming. Preservation is a property of how the policies are composed. It is checked on the programs of the concrete run.

**Revocation.** External authorization changes do not remove endpoints: IdP state and endpoint ownership are different things. The guarantees above hold at creation. Re-checking on later requests, or expiry, is a program contract with external hypotheses, and Core is not changed for it.

**Not guaranteed.**
- a correct external policy: $\operatorname{Allow}$ is an input;
- non-transferability (Rule 5.6);
- the identity of a far end after it has moved;
- guarantees across a restore to before the Session's creation.

- **Why necessary.** Per-user environments of different authority are SEL's first goal (SEL0), and the user's authority is decided outside Entelia. Without a contract linking that decision to the endpoints a Session receives, nothing bounds what a Session can reach.
- **Why SEL.** It is the contract of the Session Provider and the Session. Core knows no users (C0).
- **Why not derived.** $\operatorname{Auth}$ and $\operatorname{Allow}$ are external inputs. Confinement and provenance are derived (to prove). Authority preservation is a new statement about composed programs.
- **What it excludes.**
  - an Entelia authentication system, role model, policy language or Auth executor;
  - authority attached to messages rather than to endpoints;
  - authority guarantees without VerifiedAuth, conformance and preservation.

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
| 3. session creation | an external user authenticates with the IdP; the Session Provider verifies the credential and creates a Session | SEL6.2, External API (C4) |
| 4. capability provisioning | the Session receives the endpoints its user's external authorization allows | SEL5.1, SEL6.2 |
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
| SEL-6 | Confinement and capability provenance (no conformance); authorized provisioning; authority preservation | Session Provider (with VerifiedAuth); every executor granting to the Session, authority-preserving | SEL6.2 |
| SEL-7 | External interaction: acknowledgement after commit | Session or User | C4, S6 hypotheses |
| SEL-8 | Agent task protocol | Agent | Phase II |
| SEL-9 | Tool effects per class | Tool | SEL8.1, service assumptions |
| SEL-10 | Lifecycle: independent, ended only by itself | — | C7 |
| SEL-11 | Recovery: invariants kept by restore | as above | C8 restore safety, S-1 |

## SEL12. Formalization plan

| Phase | Order | Work |
|---|---|---|
| I | 1 | User's bootstrap contract (SEL3) |
| | 2 | Root: registry, configuration through $e_0^-$ only (SEL4, SEL4.1) |
| | 3 | Generic Provider's creation policy (SEL5) |
| | 4 | Initial capabilities: creation endpoints, and $O'_b$ for the provisioning program (SEL5.1) |
| | 5 | Session Provider with $\operatorname{Auth}$ and $\operatorname{Allow}$ as parameters, and Session (SEL6, SEL6.2) |
| | 6 | Confinement and capability provenance (SEL6.2) |
| | 7 | Authorized provisioning; authority preservation (SEL6.2) |
| | 8 | A concrete run, User → Root → Session Provider → Session, with two users whose external authorization differs: one Session gets access to a service, the other never comes to hold an endpoint to it; then a Session has an executor provisioned through its access. No Agent |
| II | 9 | Agent, Tool, Agent–Tool interaction, environment executors, external effects (SEL7, SEL8; SEL8.1 revised) |

Phase I alone must give a dynamic executor system with per-user environments of different authority. Lean work starts only after this specification is approved (design rule 3).

## SEL13. Open points and removed features

**Open, to be made precise before approval:**
1. **Root name conflicts.** Whether $D_r$ is a partial function (a register of a taken name is refused or replaces the entry), and what that guarantees.
2. **Registries created at run time.** Core proves registration consistency for a registry of $M_0$ (`c_registration_prog`). The Session Provider's table $D_{SP}$ and a Session's references are registries created at run time, so Phase I needs the extension. It uses the existing creation identities and ownership facts: the invariant at creation, kept by its own commits and by others', and its scope after a restore to before the creation.
3. **How $D_{SP}$ is filled.** For example, the User connects the Session Provider to services through Root, and the Session Provider records the endpoints it receives.

**Removed under design rule 0** (no established requirement):
- *Root policy table, policy order, `assign` protocol and attenuation chain* (the first revision of SEL4.1). Authorization is external (SEL6.2).
- *Entelia's own authentication, roles and Auth executor.*
- *Per-name discovery restriction at Root.* Separate registries give it by composition if needed (SEL4.1).
- *Request–response correlation keys* $(k,q)$, $(k,v)$ as an SEL scheme. A program that needs them encodes them itself (SEL2.2).
- *List* in Root's protocol.
- *A generic Environment type* (SEL9).
- *A Subagent type* (SEL7).
- *A non-transferability guarantee for Session endpoints* (SEL6.2).
