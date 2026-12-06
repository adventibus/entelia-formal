# Entelia-SEL (Standard Executor Library)

**Draft 2026-12-06, rewritten the same day after review; design accepted by review 2026-12-06. SEL2 (Standard Program Model) approved and closed 2026-12-06 after its closing review (formalized: SEL-L1–L3). SEL5 and SEL6 approved 2026-12-07 with the register correction. SEL3, SEL4, SEL7–SEL13 · not approved** · Standard programs over Entelia-Core ([`core.md`](core.md)), used unchanged, and through it over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(derived)** add no definition: they say how Core semantics are used. Items marked **(proposed)** add a definition, a program contract or an assumption. Each carries the four answers of the design rules (why necessary, why SEL, why not derived, what it excludes) and waits for approval. SEL13 lists open points and the features removed under design rule 0.

## SEL0. Purpose and scope

Entelia does not implement intelligence, tool functionality or authentication. It makes such functionality, supplied from outside, execute, compose, interact and recover safely. **SEL standardizes how external functionality becomes part of an Entelia system, not how it is implemented.**

SEL defines standard executor programs and their contracts with external implementations. It adds no machine state, operation, transition, right, or general external-effect framework. Every SEL executor is an ordinary Core executor, and a developer could write the same program with the Core SDK ([`overview.md`](overview.md) §1.2).

$$\mathcal T=\mathcal T_{\mathrm{SEL}}\ \sqcup\ \mathcal T_{\mathrm{dev}},\qquad \mathsf{System}=\mathsf{Core}[\mathcal T].$$

The split records where a type comes from, not a privilege. Core's guarantees G1–G6 hold for every $\mathcal T$ (`core.md` C2.3).

**Structure.** SEL is a library for defining and composing standard executor programs:
- the **Standard Program Model** (SEL2): a general, optional way of writing an executor program, translated into an SEM program; not an executor type;
- **standard interaction contracts** (SEL3) and **external implementation contracts** (SEL4), used by every program below;
- the **standard executors** (SEL5–SEL10): User, Root, Generic Provider, Session Provider and Session, Agent, Tool.

Any SEL executor, and any developer program, may be written with the Standard Program Model or directly as an SEM program. The SEM says what a program is, Core where it runs, and the Standard Program Model how to write one systematically.

**Three responsibilities** of the executor contracts.

| Level | Programs | Concern |
|---|---|---|
| System | User, Root, Generic Provider | administration, registration, discovery, creation |
| User | Session Provider, Session | per-user environments from external authorization |
| Task | Agent, Tool; Workspace, Sandbox, Model where needed | work and external effects |

The first goal is a dynamically composable executor system with per-user environments (Phase I, SEL13). It needs no Agent.

## SEL1. What Core already decides

SEL can use these facts; it cannot change them.

| Fact | Source | Consequence for SEL |
|---|---|---|
| Payloads are finite multisets; every message occurrence read was written to that endpoint by its owner at the time | `core.md` C2.1, G5 | Request and response are messages. There is no FIFO order (SEL3.2). Who can have written a message is structural. |
| Allocation names $(x,n,i)$; $\operatorname{CanonicalNames}$ keeps them | C3.1, C3.2, G4 | A program can name a channel it allocates in the same commit (SEL3.3). |
| Create, connect, register, discover and give access are compositions | C6 | Root and provider protocols are compositions, not operation kinds. |
| Registration consistency, discovery, provisioning and access | C8, `c_registration_prog`, `c_discovery`, `c_provision`, `c_access`, `c_owner_kept` | SEL6 and SEL7 instantiate them. |
| An executor ends only by itself, in a fresh activation, owning no endpoint | C7 | No SEL executor, the superuser's included, can end another. |
| External ingress, egress and acknowledgement; effects may repeat; restore does not undo them | C4, DEM D7 | Effect assumptions are $H_{\mathcal F}$ (SEL10). |
| To observe new arrivals, a Worker releases its right and acquires a new one | C4, DEM D-V2 | Continuous interaction is a sequence of activations. |
| An executor waiting for external input does not declare $()$ | C4, E12.3 | User, Session and Agent stay executable while they wait. |
| Registry and provider are roles; the composition theorems mention no type | C9 | Root and the Generic Provider are SEL types playing those roles. |

## SEL2. Standard Program Model (approved and closed 2026-12-06)

A general way of writing an executor program as the developer's intended state machine, extended with asynchronous event handlers, so that the intended semantics survive asynchronous input. Writing $\mathcal B_\tau$ directly, as a relation on local executions, is low-level. The model gives a structured program $\mathsf P$ and a translation into an SEM program:

$$\mathsf P=(S,D,\operatorname{Init},T,H)\ \xrightarrow{\ \text{translation}\ }\ (S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau).$$

It is not an executor type, not a new execution model and not mandatory. It carries forward the method of the earlier Entelia agent model (`entelia` branch `0.0.2-dev`, `formal/lean/Entelia/Model/Agent.lean`: `Program`, `Commit`, `Handle`, `state_follows_graph`, `Phi_restores`), but not that model's execution machinery (SEL2.6).

*SEL2.1 Requirement.* A developer specifies a business state machine. Messages arrive asynchronously, from other executors or from outside through the Worker: requests, results, interrupts, additional input. The developer needs these guarantees, and Core alone does not state them for a program:
- graph conformance: every committed change of the business state follows the intended graph or an explicitly permitted handler edge;
- refinement, where wanted: through a projection, every run, expanded into its handler and transition steps, is a run of the intended base machine up to stuttering;
- invariants: a state invariant preserved by every transition and handler holds in every committed state;
- atomic intake: an event's consumption and its handler's state change are committed together or not at all; each channel-message occurrence is taken in at most once in the history the journal replays;
- deferral: a channel event not admitted now, or admitted with its work postponed, is not lost.

*SEL2.2 Specification.* A program $\mathsf P=(S,D,\operatorname{Init},T,H)$, optionally $\mathsf P[\mathcal F]$ when its transitions or handlers use external functionality (SEL4), consists of:
- $X=S\times D$: control state $S$, durable data $D$, initial states $\operatorname{Init}\subseteq X$. The executor's private data between commits is exactly $\{\langle\tau,\operatorname{enc}(x)\rangle\}$, and $x$ is decoded from it.
- **Events**, from two sources:
  - a *channel event* $(p,m)$: a message $m$ read from an observed endpoint $p$, by $\mathsf{read}$;
  - an *external event* $\iota$: input that enters by Compute, as the program's nondeterminism (SEM S6, `core.md` C4).
- $\operatorname{Admit}(\Lambda,x,e)$: whether the program takes event $e$ in now.
- **Handlers** $H\subseteq\mathrm{View}\times X\times\mathrm{Event}\times X$, with $R_h\subseteq S\times S$:
  - each handler step has $s'=s$ (state-preserving) or $R_h(s,s')$ (state-changing);
  - handlers perform no channel operation other than the read of a channel event. Effects belong to $T$, as in the earlier model.
- **Normal transitions** $T\subseteq\mathrm{View}\times X\times\mathrm{LStep}^*\times X$, with the intended graph $R_t\subseteq S\times S$:
  - $(\Lambda,x,\hat o,x')\in T$ gives the next state $x'$ and the fragment $\hat o$ of the commit's channel operations: Compute, write, spawn, dup, xfer, close, possibly ending with $\mathsf{term}$;
  - each step has $s'=s$ or $R_t(s,s')$;
  - $\hat o$ contains no $\mathsf{read}$: input is taken in by handlers.
  
  The fragment prepares in private data what its writes consume and its spawns copy (Rules 5.4, 4.9: a write takes its payload out of private data; a spawn's data is part of it). It must be legal from the view reached.
- **Rest policy** $\operatorname{Rest}\subseteq\mathrm{View}\times X$: when the program may declare the empty execution.
- Optional: an invariant $\operatorname{Inv}\subseteq X$, and a projection $\pi:X\to X_{\mathrm{base}}$ to a base machine $(X_{\mathrm{base}},R_{\mathrm{base}})$.

*SEL2.3 Translation into an SEM program (no new primitive).* $\mathcal B_\tau[\mathsf P](\Lambda_0,\hat w)$, with $x_0$ decoded from $\Lambda_0$'s private data, holds iff one of these holds:

**(rest)** $\hat w=[]$ and $\operatorname{Rest}(\Lambda_0,x_0)$.

**(step)** $\hat w=\hat w_1\cdots\hat w_k\cdot\hat o\cdot\hat f$ is a legal local execution ($\operatorname{LExec}$), with at least one handler step ($k\ge1$) or a transition chosen (a transition may keep the state). A commit that does neither is not a step: the only way to commit nothing is a rest. Where:
1. **intake**, for $i=1..k$ ($k\ge0$), from the view $\Lambda_{i-1}$ reached so far:
   - for a channel event, $\hat w_i=[\mathsf{read}\ p_i\ u_i\ m_i,\ \mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x_i)\rangle\}]$;
   - for an external event, $\hat w_i=[\mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x_i)\rangle\}]$;
   
   in both cases with $\operatorname{Admit}(\Lambda_{i-1},x_{i-1},e_i)$ and $(\Lambda_{i-1},x_{i-1},e_i,x_i)\in H$. Each handler sees the view after the previous reads: the events already consumed are gone from it. No message that arrived after the right was acquired is in it (DEM D-V2).
2. **transition:** $(\Lambda_k,x_k,\hat o,x')\in T$; or none, with $\hat o=[]$ and $x'=x_k$;
3. **final state:** $\hat f=[\mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x')\rangle\}]$, unless $\hat o$ ends with $\mathsf{term}$; then $\hat f=[]$.

So the private data of a live executor after every commit is exactly the typed state, whatever $\hat o$ did in between. Reads, handler state changes and the transition form one commit. The order of intake, and whether a commit takes events in or advances $T$, is the program's scheduling, a parameter.

**Clauses** (P-1). $\mathcal B_\tau[\mathsf P]$ is an SEM program when:
- $H$, $T$, $\operatorname{Admit}$ and $\operatorname{Rest}$ are invariant under view agreement: $\Lambda_1\sim\Lambda_2$ (DEM D-O, `LView.Agree`) gives the same answers for the same arguments (clause 1). $\operatorname{LExec}$ and the step function are already invariant (DEM D-O), and $x_0$ is decoded from the private data, which agreeing views share;
- legality is required in (step) (clause 2);
- clause 3 holds by the final Compute, given that $\operatorname{enc}$ encodes a state of type $\tau$;
- every spawn in $\hat o$ copies a typed initial state, of any type (clause 4).

*SEL2.4 Guarantees (to prove; for an executor $a$ conforming to $\mathcal B_\tau[\mathsf P]$ in a Core run, over the history the current journal replays).* The **expansion** of a commit (step) is its path $x_0\xrightarrow{H,e_1}x_1\cdots\xrightarrow{H,e_k}x_k\xrightarrow{T}x'$ (no $T$-edge when there is no transition). The expansion of $a$'s history is the concatenation of the expansions of its commits, in journal order, from its initial state.

| | Guarantee | Statement | Source (closing review) |
|---|---|---|---|
| P-1 | Semantic refinement | $\mathcal B_\tau[\mathsf P]$ is an SEM program (clauses above), so every execution of $\mathsf P$ is a Core execution, with Core's and the SEM's guarantees | Lean: `programs_of`, `keptFor_of` (`sprog_obs`, `sprog_legal`, `sprog_kept`, `sprog_children`). Hypothesis: the clauses (`Valid`) |
| P-2 | State transition integrity | the expansion of $a$'s history is a path in which each edge has $s'=s$, $R_h(s,s')$ (handler) or $R_t(s,s')$ (transition): `state_follows_graph`, per edge. With a projection $\pi$ such that every $H$- and $T$-edge has $\pi(x')=\pi(x)$ or $R_{\mathrm{base}}(\pi(x),\pi(x'))$, the $\pi$-image of the expansion is a run of $(X_{\mathrm{base}},R_{\mathrm{base}})$ up to stuttering. Committed states alone are related only by the reflexive–transitive closure, since a commit may contain several edges | Lean: per commit `sprog_expansion` with `chain_graph`, `chain_refine`; over a run `sel_graph`, `sel_refine` (from `sel_history`, `sel_history_core`), restores included. Hypotheses: `Valid`, `Graph` or the projection's edge conditions, `InitAgree`, typed initial states, a run conforming for $a$'s set |
| P-3 | Event handling | input is taken in only by handlers, only when admitted. Two kinds of deferral, with no new event state: *deferred admission*, where the channel event is not read and stays in $h(p)$; and *deferred work*, where the event is admitted and read, and a handler keeps it in $D$ for a later transition. An external event not taken in is outside the model (C4). Deferral keeps an event; it does not ensure it is ever handled | Structural, Lean: `sprog_read` (every read of a commit is an admitted, handled channel event). Deferred admission, derived: an occurrence not read stays in $h(p)$ by G5's accounting identity (`c_provenance`). Deferred work: the program's contract (kept in $D$), no theorem. Eventual handling: not claimed |
| P-4 | State preservation | a state-preserving handler leaves $S$ unchanged (`Phi_restores`); what it may change in $D$ is the developer's contract, through P-6 | By definition: `Graph.h_graph` classifies each handler step as $s'=s$ or $R_h(s,s')$; over a run, `sel_graph`. No separate theorem |
| P-5 | Atomic event consumption | each **channel** event taken in is a message occurrence written to $p$ by its owner, read once, in the same commit as its handler's state change. For external events, duplicates are excluded only by an external contract (SEL4) | Derived, no separate theorem: the read and its handler's Compute are in one local execution (the translation), committed as one journal record (DEM commit atomicity, D5); the read takes the occurrence out of the view (`lapply`); across the history, occurrences of $m$ read from $p$ are at most those written there, by the owner at the time (G5: `c_read_written`, `c_provenance`) |
| P-6 | Invariant preservation | if $\operatorname{Inv}$ holds initially and every $H$- and $T$-edge preserves it, it holds at every state of the expansion, committed states included | Lean: per commit `chain_inv`; over a run `sel_inv`, restores included. Hypotheses as P-2 |
| P-7 | Recovery | after a Worker failure, revoke or restore, $a$ can resume from a committed state of $\mathsf P$. Uncommitted intake and transition work is lost; external effects follow SEL4. That a Worker actually resumes it is E12's progress, not claimed | Lean: `sel_history`: in every state of a conforming run, revokes and restores included, $a$'s data decodes to a state of $\mathsf P$ reached from $\operatorname{Init}$ by the expansion, from which $\mathcal B_\tau[\mathsf P]$ applies in a new right (acquire requires $\operatorname{Executable}$, E12/D12). Lost work, derived: an uncommitted local execution has no journal record (DEM D7). Progress: not claimed |

*Closing review (2026-12-06).* P-1, P-2 and P-6 are Lean theorems, for every program and over every conforming run, restores included. P-3 is a Lean theorem for its structural part; deferral and P-5 are derived from the translation, DEM commit atomicity and G5, with no new execution semantics. P-4 holds by definition (`Graph`). P-7 is `sel_history` read as recovery; progress after recovery is E12's, not claimed. The concrete run (`lean/Entelia/SEL/Run.lean`) exercises P-1, P-2, P-3 and P-6 on two acquires and two commits; it contains no restore, rest, Worker change or deferred event, which rest on the general theorems.

*Rest and waiting.* A rest is E12's empty execution: it declares the program done on its current context, which becomes executable again when the context changes, for example when a message arrives (E12.3). $\operatorname{Rest}$ is the program's policy. A natural choice is that no admitted channel event is observable and no transition is enabled. A program waiting for **external** input must not rest (C4); for User, Session and Agent, $\operatorname{Rest}$ excludes states that wait for external input.

*SEL2.5 Uses.* Any program may use it: User, Root, Providers, Session, Agent, Tool, and developer programs. The examples are illustrations, not definitions:
- an Agent: $\mathsf{Idle}\to\mathsf{Reason}\to\mathsf{Invoke}\to\mathsf{Wait}\to\mathsf{Reason}$, with handlers for user messages (state-preserving, appended to pending input), tool results, and interrupt (state-changing, to a drain state); the reasoning itself is $\mathcal F_A$ (SEL9);
- a Tool: $\mathsf{Idle}\to\mathsf{Execute}\to\mathsf{Respond}\to\mathsf{Idle}$, with handlers for cancel and progress. A simple Tool needs no state machine: one local execution reads the request and writes the result.

An interrupt does not stop a running computation in place. A handler records it, and a later normal transition acts on it, as in the earlier model.

*SEL2.6 Not carried over from the earlier model.* The new Core supplies execution, isolation, atomicity and recovery. So these are dropped:
- engine handling ($\Phi_e$, $t_H$, the measure $\mu$) and engine defaults (drop, forward to parent, resolve Failed);
- request validation by the engine (`applyReq`): replaced by LExec and the DEM commit;
- revisions against stale proposals: replaced by DEM rights;
- agent lifecycle states (Active, Stopped, Ending) as machine state: replaced by C7, with a program's own control states if it wants them;
- kernel commands and privileged operations.

- **Why necessary.** P-1–P-7 are what a developer needs to keep a business state machine's meaning under asynchronous input. Core gives atomicity and provenance but no statement about a program's intended graph.
- **Why SEL.** It is a reusable way of constructing program relations, above Core and below no particular executor.
- **Why not derived.** The SEM's $\mathcal B_\tau$ is arbitrary. The model, its translation and P-2, P-4, P-6 are new; P-3, P-5 and P-7 are derived from Core.
- **What it excludes.**
  - a mandatory executor type or an Agent-specific machine;
  - handlers with effects;
  - engine-level event handling, defaults or scheduling;
  - preemption of a running computation.

## SEL3. Standard interaction contracts (derived)

**SEL3.1 Request and response.** A request is a message written by the owner of $p$ to $h(p)$; a response is written back over the same channel. The response goes to whoever owns $\bar p$ when it is committed, which need not be the executor that wrote the request (Rule 5.6).

**SEL3.2 No order.** $h(p)$ is a multiset and a read takes any sub-multiset (Rule 4.10, C2.1): no FIFO order, no implicit pairing. A program that needs either encodes it itself: its own keys, or one channel per outstanding request, obtained by $\mathsf{dup}$.

**SEL3.3 Endpoint handover.** Writing a channel's name into a message transfers nothing. An endpoint changes holder only by $\mathsf{xfer}$ (Rule 5.6), committed by its owner. A program that hands over an endpoint and names it in a message does both in one commit. If the endpoint is allocated in that commit, the name is actual under $\operatorname{CanonicalNames}$ (C3.2, G4).

## SEL4. External implementation contracts (proposed)

An SEL type's program is an SEM program relation with a parameter $\mathcal F$: the contract of the external functionality it uses.

$$\mathcal B_\tau[\mathcal F],\qquad \text{guarantees of the form}\quad \underbrace{H_{\mathcal F}}_{\text{external assumptions}}\ \wedge\ \underbrace{\operatorname{Conforms}_A}_{\text{programs}}\ \Longrightarrow\ G.$$

- **How $\mathcal F$ enters.** External functionality enters a local execution only as Compute and as the program's nondeterminism (SEM S6, `core.md` C4). Ingress chooses among the local executions $\mathcal B_\tau[\mathcal F]$ allows; egress is an external effect or committed data.
- **Where its correctness lives.** That a Worker's results lie in $\mathcal F$ is part of conformance to $\mathcal B_\tau[\mathcal F]$, so it is a hypothesis on that Worker, never a consequence of the model. Assumptions about effects outside the state (an effect happened, happened once, is idempotent) are $H_{\mathcal F}$.
- **What "external" means.** Not defined by Entelia. It need not be a separate process or server: a library the Worker runs is external in this sense.

Each SEL program is specified under five headings (SEL4.1): internal semantics, external semantics, interface contract, guarantees, limits.

- **Why necessary.** Agents, tools, identity providers, storage and models change independently of Entelia. Guarantees must hold for any implementation meeting a contract, and must say which assumptions are the implementation's.
- **Why SEL.** SEL is the first model that gives particular programs.
- **Why not derived.** The SEM gives program relations but no convention for separating external functionality from them.
- **What it excludes.**
  - SEL definitions of reasoning, planning, tool algorithms, authentication protocols, role models or storage;
  - any SEL guarantee about external functionality itself (correct answers, goal achievement, exactly-once effects).

Every standard executor (SEL5–SEL10), and a Standard Program $\mathsf P[\mathcal F]$, uses this form. Effect assumptions specific to tools are in SEL10.

**SEL4.1 Program specification.** Each SEL type $\tau$ is an SEM type $(S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau[\mathcal F_\tau])$, specified under these headings:

| Heading | Content |
|---|---|
| Purpose | the requirement the program serves (design rule 0) |
| Internal semantics | $S_\tau$ (logical state in private data), $\operatorname{Init}_\tau$, the channel protocol, and $\mathcal B_\tau[\mathcal F_\tau]$: the conforming local executions, each a composition of M5 steps (design rule 6) |
| External semantics | $\mathcal F_\tau$: the functionality an external implementation supplies, as an abstract relation |
| Interface contract | $H_{\mathcal F_\tau}$: the assumptions on the implementation and its Worker (S6), and how its inputs, outputs, state and effects enter the program |
| Guarantees | $H\wedge\operatorname{Conforms}_A\Rightarrow G$ (SEL12) |
| Limits | what Entelia does not guarantee |

The Worker's physical state (caches, connections, harness memory, process state) is not part of $S_\tau$. What must survive a Worker failure must be committed, or recoverable by the external implementation under its contract (C3).

## SEL5. User: the superuser's administrative interface

**Purpose.** The system's initial external entry point (`core.md` C4, C5), used by the system's administrator. Individual users act through Sessions (SEL8).

- **Internal semantics** (a Standard Program, SEL2; approved 2026-12-07).
  - State: the administrative items accepted and not yet sent, a list. An item is a configuration request $\mathsf{send}(r)$ for Root, or $\mathsf{regVia}(n,p)$: register under name $n$ the service reached through $u$'s endpoint $p$.
  - Initial state: $\Gamma_0(u)=\{\langle\mathrm{User},[\,]\rangle\}$, $o_0(e_0^+)=u$.
  - External events: a list of items, appended to the state (the only way an item enters it). Channel events: read and kept in the state unchanged (a response is reported externally after its commit, C4).
  - Transitions: write the requests of a non-empty prefix of $\mathsf{send}$ items on $e_0^+$, one write each, and drop them; or, for a first item $\mathsf{regVia}(n,p)$, the register path of SEL6.2: dup across $p$ (a new channel $g$, the service gets one end), transfer the other end $\langle g,\sigma\rangle$ to Root over $e_0^+$, write $\mathsf{register}(n,\langle g,\sigma\rangle)$ on $e_0^+$, and drop the item.
  - Rest: never. The User waits for external input (C4, SEL2.4).
- **External semantics.** Administrator authentication is external.
- **Interface contract.**
  - $H_{\mathrm{admin}}$: only the authorized administrator reaches $u$'s External API. This is a hypothesis on the deployment and on $u$'s Worker (S6), not a Core mechanism, and it stays explicit in every guarantee that uses it.
  - **Retention:** $\mathcal B_{\mathrm{User}}$ never transfers $e_0^+$. The administrative endpoint is never handed to a Session or any other executor.
- **Guarantees.**
  - *Retention:* $u$ owns $e_0^+$ in every state of a run in which $u$ conforms, restores included.
  - *Request provenance*, in two parts, neither of them an audit trail from each input to each request:
    - *structural:* every message occurrence read from $e_0^-$ was written at $e_0^+$ by $u$, in a commit of $u$ that is a step of $\mathcal B_{\mathrm{User}}$. From retention and G5 (every occurrence read was written by the owner of the endpoint at the time);
    - *program-level:* in a step of $\mathcal B_{\mathrm{User}}$, every write on $e_0^+$ is the request of an item of the state the commit reached by its intake; items enter that state only by external events, and channel events leave it unchanged.
    
    With $H_{\mathrm{admin}}$, the external events of $u$ are the administrator's inputs. No event log, identifier or other state is added to the User for this.
- **Limits.** The superuser is a logical administrator, not a privileged executor. $u$ has an ordinary right, and no access to other executors' private data. It has no operation that takes endpoints and cannot end other executors. It is distinct from the Engine's physical control plane (`core.md` C4).

- **Why necessary.** $u$ is exposed. Without $H_{\mathrm{admin}}$ and retention, anyone reaching the External API, or any executor $u$ handed $e_0^+$ to, could configure Root.
- **Why SEL.** It is the User program's contract.
- **Why not derived.** Core fixes $u$'s position, not its program or its users.
- **What it excludes.** Configuration by ordinary users through $u$; delegation of the administrative channel; configuration requests caused by channel input to $u$.

## SEL6. Root

**Purpose.** The system's service registry: creation, registration, connection and discovery. It plays the registry role of `core.md` C9.

- **Internal semantics** (a Standard Program, SEL2; approved 2026-12-07).
  - State: $D_r:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, endpoints Root owns, kept as a list of entries with distinct names, and the accepted work not yet done (SEL2 P-3, deferred work).
  - Initial state: $D_r^0=\varnothing$, no work.
  - Protocol: Create, Register, Unregister, Lookup. Handlers change only the state; the effects of Create and Lookup are a transition (SEL2.2).
- **External semantics.** The deployment's configuration decisions, made by the administrator through $u$. Root has no external interaction.
- **Program.** It plays Core's registry role (`core.md` C9) with its own steps; Core's `Registry` program is not reused, since it registers the endpoint a request is read through and allows duplicate names. The registry is Root's data, not the Engine's list of executors.

**SEL6.1 Configuration through the User channel (approved).**

$$\operatorname{Allow}_r(p,\mathsf{lookup}(n))\ \text{for every } p\in O_r;\qquad \operatorname{Allow}_r(p,\mathsf{req})\iff p=e_0^-\ \text{ for } \mathsf{req}\in\{\mathsf{create},\mathsf{register},\mathsf{unregister}\}.$$

Root keeps no per-user state, roles or policies. A channel to Root is itself a capability: discovery of the whole registry. It is not access to any particular service. A request Root does not accept is read and dropped, leaving the state unchanged; Root may also drop a request it would accept (no progress is claimed).

**SEL6.2 Execution paths (approved 2026-12-07, with the register correction).**
- **Create** $\mathsf{create}(n,k)$, read through $e_0^-$: a handler records the work. A transition spawns the child with the initial data $\operatorname{init}(k)$ (a typed initial state, C9 create), keeps the spawn end $q$, and records $D_r(n)=q$, if $n\notin\operatorname{dom}D_r$; otherwise the work is dropped.
- **Register** $\mathsf{register}(n,f)$, read through $e_0^-$, naming an endpoint $f$. The User first holds an endpoint to the service; its register path (SEL5) gives the service a new end and Root the other, $f$, with the request. Root records $D_r(n)=f$ exactly when
  $$\operatorname{RegisterAllowed}(\Lambda,n,f)\iff f\in O^\Lambda\ \wedge\ f\neq e_0^-\ \wedge\ n\notin\operatorname{dom}D_r.$$
  *Correction (2026-12-07).* The earlier text said the registered endpoint is never $e_0^-$ because the request names an endpoint. That is false: $e_0^-\in O^\Lambda$, so $\mathsf{register}(n,e_0^-)$ passed the check, and $\mathsf{lookup}(n)$ would then connect any requester to the owner of $e_0^+$, the User. The condition $f\neq e_0^-$ is a restriction of Root's program only.
- **Unregister** $\mathsf{unregister}(n)$, read through $e_0^-$: remove the entry. The endpoint stays owned (C7).
- **Lookup** $\mathsf{lookup}(n)$, read through any $p$: a handler records the work with $p$. A transition, if $D_r(n)=q$, connects the owner of $\bar p$ to the current owner of $\bar q$ (C6): dup across $q$, transfer the new end over $p$.
- **Names.** A create or register of a name already in $\operatorname{dom}D_r$ is not recorded, so $D_r$ stays a partial function.

**Guarantees** (for a run in which $u$ and Root conform with canonical names; restores included).
- *Ownership consistency:* $\operatorname{ran}(D_r)\subseteq O_r$ (Core's `c_registration`, with Root's own steps).
- *Configuration endpoint:* Root keeps $e_0^-$, and $e_0^-\notin\operatorname{ran}(D_r)$. **Scope:** this says only that the administrative configuration endpoint itself is never registered. It does not exclude other channels to the User (for instance one the User registers itself); no requirement asks for that.
- *Name uniqueness:* the names of $D_r$ are distinct.
- *Admin-only configuration:* every change of $D_r$ by create, register or unregister comes from a request read through $e_0^-$; with SEL5's provenance, from a request $u$ wrote by its program, on items that entered it only by external events, which are the administrator's under $H_{\mathrm{admin}}$.
- *Discovery:* a lookup transition connects the requester to the current owner of $\bar q$ (as `c_discovery`).
- *Service binding:* $D_r(n)$ connects to the service the administrator registered. It holds at registration under $H_{\mathrm{admin}}$, and afterwards as long as that service keeps its end. A conforming service program keeps its end of every channel a registry holds to it, as part of its contract.

- **Why necessary.** Configuration must be the administrator's alone (SEL5). Register needs an execution path that names a real endpoint, which is not the configuration endpoint. Lookup by name needs one entry per name.
- **Why SEL.** These are conditions and steps of one program.
- **Why not derived.** Core's `Registry` registers the endpoint a request is read through, and allows duplicate names. Its policies take only the name.
- **What it excludes.**
  - configuration by any executor other than $u$;
  - authority claimed in message content (`role=admin` grants nothing);
  - registering $e_0^-$;
  - discovery restricted per name or per user at Root. If needed, a deployment runs separate ordinary registries, which is a composition.

## SEL7. Generic Provider

**Purpose.** Create executors of any type, with an initial environment, as a policy decides.

- **Internal semantics.** State $S_P$. A request comes from one of two sources: read through a channel $p\in O^\Lambda$, or taken in as external input by Compute (SEM S6) when the provider is exposed through the External API (`core.md` C4). One commit with canonical names:
  1. take the request in, compute, spawn the child;
  2. give access for each $k\in G$: dup across $k$, then xfer of the provider's new end to the child;
  3. for a channel request only, hand the child to the requester: dup across the kept spawn end, then xfer over $p$.
  
  An external requester owns no endpoint (C4), so nothing is handed over. The child is reached from outside through the External API, if the deployment exposes it: a configuration of the interface, not a step of the model. The provider may write messages naming the new channels (SEL3.3).
- **External semantics.** The creation policy, a parameter:

  $$\operatorname{Prov}(\Lambda,\rho,q,s',\langle\tau,s_0\rangle,G),\qquad \rho\in O^\Lambda\sqcup\{\mathsf{ext}\},\ s_0\in\operatorname{Init}_\tau,\ G\subseteq O^\Lambda,$$

  decided on the provider's local view. It may consult external systems (an IdP, a quota service) through Compute.
- **Interface contract.** The provider handles every request it reads under its program, provisioning or not. Later requests that arrive through channels it gave a child, such as the spawn channel, are decided by the same policy. A channel to the provider carries no authority beyond what the policy grants on it.

**Guarantee (provisioning;** from `c_provision` and SEM S-2, for a conforming provider). For a channel request through $p$, let $a$ be the owner of $\bar p$ at the commit. Then:

$$b\in A',\qquad \Gamma'(b)=\{\langle\tau,s_0\rangle\},\qquad s_0\in\operatorname{Init}_\tau.$$

For a channel request, the requester $a$ holds an endpoint whose dual $b$ owns; $a$ is the holder of the request channel at commit time, not necessarily the executor that wrote the request. For an external request, the first two hold and nothing is handed over.

- **Independent lifecycle.** The child's lifecycle is independent of the provider (C7). Access channels go directly to their targets (C6, `c_owner_kept`).

**SEL7.1 Initial capabilities (proposed).**

*Creation endpoints (structural, to prove; no conformance).* After the commit that creates $b$, $b$ owns exactly the endpoints the commit gave it, minus those it no longer owns at the end of the commit:
1. its end of the spawn channel;
2. the new end of each $\mathsf{dup}$ across an endpoint whose dual $b$ owns at that step;
3. each endpoint transferred to it over a channel whose dual it owns at that step.

This follows from Rules 5.4–5.6 and Theorem 5.10.

*For the provisioning program (conforming provider).* With $e$ the spawn channel, $g_0$ the requester channel and $f_k$ the access channel for $k\in G$:

$$O'_b=\underbrace{\{\langle e,\bar\sigma\rangle\}}_{O_{\mathrm{spawn}}}\cup\underbrace{\{\langle g_0,\bar\sigma_0\rangle\}}_{O_{\mathrm{requester}}}\cup\underbrace{\{\langle f_k,\bar\sigma_k\rangle:k\in G\}}_{O_{\mathrm{access}}},$$

and the far ends are owned as follows:
- of $e$: the provider;
- of $g_0$: $a$;
- of $f_k$: $o(\bar k)$, the owner of the dual of $k$ at the commit.

For an external request, $O_{\mathrm{requester}}=\varnothing$. This generalizes `c_provision` from one access endpoint to a finite set $G$.

- **Why necessary.** A Session's environment is what it holds at creation (SEL8). Sessions with different access come from one program with different $G$.
- **Why SEL.** It is the Generic Provider's contract.
- **Why not derived.** Core's provider gives access through one fixed endpoint. The exact $O'_b$ is a new theorem; its creation-endpoints half is derived.
- **What it excludes.**
  - handing the child the provider's own endpoint at creation; access is by a new channel;
  - access through an endpoint not in the provider's view.

## SEL8. Session Provider and Session

**Purpose.** Per-user environments, constructed from the decisions of an external identity provider and policy system.

**SEL8.1 External semantics (proposed).** Two external relations, whose structure SEL does not fix:

$$\operatorname{Auth}:\mathcal K\rightharpoonup\mathcal U\times\mathcal C,\qquad \operatorname{Allow}\subseteq\mathcal U\times\mathcal C\times\mathcal Q.$$

- $\mathcal K$: credentials; $\mathcal U$: users; $\mathcal C$: verified claims. With OIDC, a user is an `(iss, sub)` pair and claims carry roles or groups.
- $\mathcal Q$: the requests programs decide on, including $\mathsf{createSession}$ and $\mathsf{access}(n)$. RBAC, ABAC or a policy engine all fit.
- **VerifiedAuth** is a hypothesis on a Worker (S6): when it accepts a credential $k$ in a local execution, the $(u,c)$ it uses is $\operatorname{Auth}(k)$, and its $\operatorname{Allow}$ answers are the external policy's. Token checks are Compute and external interaction. There is no Auth executor.

**Session Provider.** The Generic Provider with:
- **State.** A service table $D_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ of endpoints it owns. It is filled by the administrator, for example by the User connecting it to services through Root, and the Session Provider recording what it receives.
- **Entry.** External users own no endpoint (C4). A Session request enters the Session Provider as external input ($\rho=\mathsf{ext}$), on its External API, which the deployment exposes; it carries a credential $k$. The new Session is then exposed to its user through the External API, and holds no requester channel. A Session Provider may also take channel requests, for example from the User, under the same policy.
- **Policy.** $\operatorname{Prov}_{\mathrm{Session}}(\Lambda,\rho,(k,\ldots),s',\langle\mathrm{Session},s_0\rangle,G)$ holds iff:
  1. $\operatorname{Auth}(k)=(u,c)$;
  2. $\operatorname{Allow}(u,c,\mathsf{createSession})$;
  3. $s_0=\operatorname{init}(u,c)$;
  4. $G=\{D_{SP}(n):\operatorname{Allow}(u,c,\mathsf{access}(n)),\ n\in\operatorname{dom}D_{SP},\ D_{SP}(n)\in O^\Lambda\}$.
- **Later requests.** Any later request, including one from a Session over its spawn channel, is decided the same way, from a credential it carries. A request without a valid credential is refused.

**Session.**
- **State.** $(u,c)$, endpoint references, usage state.
- **Protocol:**
  - provision: ask a provider it holds a channel to;
  - interact with executors it holds endpoints to;
  - discover, if it was given a registry;
  - stop: ask an executor to end;
  - external input from its user;
  - end itself.
- **External input.** The Session's Worker accepts input only with a credential that verifies to $u$ (VerifiedAuth). It follows E12 and observes arrivals by release and acquire (C4). Exposing a Session is a configuration of the External API.

**SEL8.2 Authorized provisioning (proposed).** Assume VerifiedAuth for the Session Provider's Worker and a conforming Session Provider. Then every Session $b$ it creates on a request with credential $k$, $\operatorname{Auth}(k)=(u,c)$, satisfies:
- $\operatorname{Allow}(u,c,\mathsf{createSession})$ and $\Gamma'(b)=\{\langle\mathrm{Session},\operatorname{init}(u,c)\rangle\}$;
- $O'_b=O_{\mathrm{spawn}}\cup O_{\mathrm{requester}}\cup O_{\mathrm{access}}$ ($O_{\mathrm{requester}}=\varnothing$ for an external request), with access exactly through
  $$\{D_{SP}(n):\operatorname{Allow}(u,c,\mathsf{access}(n)),\ n\in\operatorname{dom}D_{SP},\ D_{SP}(n)\in O^\Lambda\}:$$
  what the external policy allows **and** the provider can actually give.

That each $D_{SP}(n)$ is owned by the Session Provider is ownership consistency for a registry created at run time (SEL13). That it leads to service $n$ is service binding (SEL6), a contract of the configuration and of the services.

**SEL8.3 Protected services (proposed).** A service program that must authorize requests per user decides each one from a credential it carries, under VerifiedAuth for its own Worker:

$$\operatorname{Accepted}(k,q)\ \wedge\ \operatorname{Auth}(k)=(u,c)\ \Longrightarrow\ \operatorname{Allow}(u,c,q).$$

This is per program; no general authority model is defined. Holding a channel to a service is not authorization at that service unless its program says so.

**Revocation and restore.**

| Property | Needs |
|---|---|
| authorization at Session creation | SEL8.2 |
| authorization at each request | SEL8.3: the service re-checks with a current credential |
| revocation | the service refuses under the external policy's current answer |
| removal of an endpoint | ordinary transfer and close by its owner |

Changing the IdP removes no endpoint. A restore brings back an earlier Session state but not an earlier IdP state. None of this changes Core.

- **Why necessary.** Per-user environments of different authority are SEL's first goal, and the authority is decided outside Entelia. A program contract must connect that decision to the endpoints a Session receives and the requests a service accepts.
- **Why SEL.** These are contracts of the Session Provider, the Session and protected services. Core knows no users (C0).
- **Why not derived.** $\operatorname{Auth}$ and $\operatorname{Allow}$ are external inputs; the policies are new program contracts.
- **What it excludes.**
  - an Entelia authentication system, role model, policy language or Auth executor;
  - authority attached to messages rather than verified credentials or endpoints;
  - a general system-level authority-isolation theorem. Isolation in a given composition is proved on its programs; the concrete run proves it for two users (SEL13).

## SEL9. Agent (Phase II, proposed form)

**Purpose.** An independent executor carrying out tasks with an arbitrary external Agent implementation (any harness).

- **External semantics.** $\mathcal F_A\subseteq H_A\times I_A\times H_A\times O_A$:
  - $H_A$: the durable work state the implementation uses;
  - $I_A$: inputs (tasks, results, messages);
  - $O_A$: outputs and interaction requests (tool calls, provisioning requests, replies).
  
  SEL does not define the algorithm: reasoning, planning, memory and context management are the implementation's.
- **Internal semantics.** Naturally written as a Standard Program $\mathsf P[\mathcal F_A]$ (SEL2), though any SEM program meeting the contract will do.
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

## SEL10. Tool (Phase II, proposed form)

**Purpose.** An executor that offers a function supplied by an arbitrary implementation: a library, an HTTP API, a shell command, an MCP server through an adapter. MCP and the other protocols are adapters, not part of SEL.

- **External semantics.** $\mathcal F_T\subseteq S_T\times Q_T\times S_T\times R_T$, a functional contract, not an algorithm.
- **Internal semantics** (as a Standard Program $\mathsf P[\mathcal F_T]$, SEL2, or directly). Request, Invocation, Result, Response and Recovery, each a step of $\mathcal B_{\mathrm{Tool}}[\mathcal F_T]$:
  1. read the request;
  2. invoke the implementation in Compute, as an external effect;
  3. commit the result and a record of the request;
  4. write the response;
  5. after a failure, decide re-execution from committed state.
- **Interface contract: effect classes, as assumptions $H_{\mathcal F_T}$.**

| Class | Assumption | Under Worker failure, revoke and restore (C4) |
|---|---|---|
| read-only | no effect | repetition harmless |
| idempotent | repeating gives the same effect | repetition harmless |
| deduplicated | the implementation drops a repeated key | harmless if the key is fixed in committed data before the call and survives restore |
| non-repeatable | none | no at-most-once guarantee from Core |

  For non-repeatable effects, a committed intent with no committed result identifies uncertain work; it does not give at most once. A Worker can fail just after the effect, and a revoked Worker can still be calling out. A restore past the intent removes it. Not retrying uncertain work is a program contract. At most once needs further hypotheses: effects performed only under a held right, no restore past the intent, or deduplication.
- **Limits.** No exactly-once effects, and no correctness of the function.

**SEL10.2 Workspace, Sandbox, Model (Phase II).**

Each is an SEL executor only where the executor test holds (overview §1.2): durable state, independent lifecycle, recovery or channel interaction is needed. Otherwise it is code the Worker runs. Each is given as $\mathcal B_\tau[\mathcal F_\tau]$, with $\mathcal F_\tau$ abstract:
- **Workspace:** logical resource management and an access contract; storage (a filesystem, S3, a database) is external.
- **Sandbox:** use and lifecycle of an execution environment; Docker, a VM or an execution service is external.
- **Model:** the invocation and result contract; the LLM or inference provider is external.

Each is specialized further only when a concrete requirement justifies it. The external world is not an executor, and no generic Environment type is defined.

## SEL11. System composition (derived)

$$A_0=\{u,r\},\quad L_0=\{e_0\},\quad \tau_u=\mathrm{User},\quad \tau_r=\mathrm{Root}.$$

| Step | What happens | Basis |
|---|---|---|
| 1. init | $\operatorname{dinit}(M_0)$; no transition | C5 |
| 2. administration | the superuser, through $u$, has Root create a Session Provider and service providers | SEL5, SEL6 |
| 3. configuration | $u$ connects the Session Provider to the services it may give access to; it records them in $D_{SP}$ | SEL6.2, SEL8.1 |
| 4. session creation | an external user authenticates with the IdP; the Session Provider verifies the credential and checks $\mathsf{createSession}$ | SEL8.1 |
| 5. capability provisioning | the Session receives the access its user is allowed and the provider can give | SEL7.1, SEL8.2 |
| 6. use | the Session has executors provisioned through its access and interacts with them | SEL7, SEL8 |
| 7. task execution (Phase II) | Agents and Tools run with external implementations | SEL9, SEL10 |
| 8. lifecycle | Stop requests; executors end by their own programs | C7 |
| 9. recovery | Worker failure, revoke, restore | C4, DEM D7, G3 |

Every step is a Core run; no transition is added.

## SEL12. Guarantees

| | Guarantee | Assumptions | Basis |
|---|---|---|---|
| SEL-1 | Bootstrap: $M_0$ valid; $u$, $r$ executable | — | C8 |
| SEL-2 | Admin-only configuration | $H_{\mathrm{admin}}$; $u$, $r$ conform | SEL5, G5 |
| SEL-3 | Root ownership consistency, partial function; discovery; service binding | Root conforms; services keep their ends | SEL6 |
| SEL-4 | Provisioning: typed child, handed to the requester | provider conforms | SEL7, `c_provision`, S-2 |
| SEL-5 | Initial capabilities $O'_b$; creation endpoints with no conformance | provider conforms | SEL7.1 |
| SEL-6 | Authorized provisioning | VerifiedAuth; Session Provider conforms | SEL8.2 |
| SEL-7 | Protected service accepts only allowed requests | VerifiedAuth; the service conforms | SEL8.3 |
| SEL-8 | Agent: Core's execution guarantees for its work state | Agent conforms; $\mathcal F_A$ | SEL9 |
| SEL-9 | Tool effects per class | Tool conforms; $H_{\mathcal F_T}$ | SEL10 |
| SEL-10 | Lifecycle: independent, ended only by itself | — | C7 |
| SEL-11 | Recovery: invariants kept by restore | as above | C8, S-1 |

## SEL13. Formalization

| Phase | Order | Work |
|---|---|---|
| I | 1 | Standard Program Model (SEL2): $\mathsf P$, the translation $\mathcal B_\tau[\mathsf P]$ and its clauses, P-1–P-7, a concrete program with a state-preserving and a state-changing handler in a Core run. The executors below may use it, but need not.  **SEL-L1 done** (`lean/Entelia/SEL/`): `SProg`, `Intake`, the translation `SProg.B`, `Valid`, `Graph`; P-1 (`sprog_obs`, `sprog_legal`, `sprog_kept`, `sprog_children`, `programs_of`, `keptFor_of`); the expansion of a commit (`sprog_expansion`); P-2 and P-6 on expansions (`chain_graph`, `chain_refine`, `chain_inv`). **SEL-L2 done** (`Proofs/History.lean`): P-2 and P-6 over a run's history: every live executor of type $\tau$ in a conforming run (DEM `GStepL` or Core `CSStepL`) holds a state reached from an initial state by a chain of handler and transition edges, and keeps type $\tau$ (`sel_history`, `sel_history_core`), hence graph conformance (`sel_graph`), refinement (`sel_refine`) and invariant preservation (`sel_inv`); hypothesis: initial states of type $\tau$ decode to $\operatorname{Init}$ states (`InitAgree`). **SEL-L3 done** (`Run.lean`): a Core run of two Standard Programs from $M_0=\{u,r\}$: `user` handles an external input and writes it on $e_0^+$ by a transition; `sm`, a two-state machine, reads `tick` and `ping` in one commit, each handled on the view after the earlier read (`tick` changes the control state, `ping` keeps it and counts to a bound). Both types are SEM types by P-1 (`programs`); S-1 (`typed_run`); `r`'s history (`r_history`), graph conformance (`r_graph`) and invariant (`r_inv`) on the run. The instance's programs are the translations, through `reindex_B` (a translation depends on the instance only through $\ell$). Closing review: `sprog_read` (P-3, structural), applied on the run (`r_reads`); the sources of P-1–P-7 in SEL2.4. Phase I step 1 complete; SEL2 closed. |
| | 2 | User as a Standard Program: retention, program-level provenance (SEL5). **SEL-L4 done** (`SEL/Admin.lean`, `Proofs/User.lean`): `userP`, `userValid` (P-1), `user_chan`, `user_ext`, `user_intake`, `user_write`, `user_provenance` (program-level provenance), `user_keep`, `sel_retention` (from `c_registration` with the constant entry $e_0^+$, restores included) |
| | 3 | Root as a Standard Program: configuration through $e_0^-$, the register path with $\operatorname{RegisterAllowed}$, the name rule; ownership consistency, the configuration endpoint, discovery (SEL6). Then the User–Root composition (admin-only configuration, request provenance, recovery) and a concrete run with Create, Register and Lookup, including a configuration request through a non-administrative endpoint and $\mathsf{register}(n,e_0^-)$, both refused. **SEL-L5 done** (`Proofs/Root.lean`, `Proofs/RootRun.lean`): `rootP` with `RegisterAllowed`, `rootValid` (P-1), `root_config` and `root_T_entries` (admin-only configuration, program level), `root_keep`, `sel_registry` (ownership consistency and Root keeps $e_0^-$, from `c_registration` with the entry relation `RReg`), `root_nodup_H`, `root_nodup_T`, `root_discovery` (Core's `c_discovery` with an intake in front). **SEL-L6 done** (`Proofs/Compose.lean`): the composition, for a Core run in which User and Root conform with canonical names (`AdminStep`), restores included: the User never ends and owns $e_0^+$ (`user_noterm`, `sel_user_owner`); Root's entries are endpoints it owns, Root keeps $e_0^-$, and $e_0^-$ is never an entry (`sel_config_endpoint`: the administrative configuration endpoint itself is never registered; on the create path by freshness, on the register path by $f\neq e_0^-$); every write at $e_0^+$ in the history is by a User commit that is a step of $\mathcal B_{User}$, realized by that record from a view whose data is the User's data just before it in the history (`sel_writes`; review fix 2026-12-07: the view is tied to the right the commit used, through the DEM simulation invariant); request provenance (`sel_provenance`): in the free payload monoid, every message occurrence read from $e_0^+$'s payload in a prefix of the history was written at $e_0^+$ in that prefix by such a commit, as the request of an item in the User's state or of an external event of the commit (structural: retention and G5; program level: `user_provenance`; $H_{admin}$ external); name uniqueness over a run (`sel_names`, P-6). **SEL-L7 done** (`SEL/AdminRun.lean`): a concrete Core run of User, Root and a service Root creates (three Standard Programs, SEM types by P-1), 13 steps: the User takes in `create(7,1)`, `lookup(7)` and `register(9, e₀⁻)` and writes them on $e_0^+$; Root creates the service and records $(7,e_1^+)$ (Create, `created`), refusing `register(9, e₀⁻)`; Root connects the User to the service (Lookup, `connected`, `discovery_run`); the service writes `create(8,1)` on $e_1^-$; the User reacquires and takes the register path for $f^+$; Root reacquires, records $(10,g^+)$ (Register) and refuses `create(8,1)` read through $e_1^+$. On the run: S-1 (`typed_run`), retention (`user_owner_run`), the configuration endpoint (`config_run`), name uniqueness (`names_run`), request provenance for `register(10, g⁺)` (`provenance_run`); the negative cases as handler facts (`refuse_e0`: every edge for `register(n, e₀⁻)` keeps Root's state; `refuse_nonadmin`: every edge for `create(n,k)` through $p\neq e_0^-$ keeps it) and on the run (`refusals_run`, `final_root`) |
| | 4 | Generic Provider with $\operatorname{Prov}$ as a parameter (SEL7) |
| | 5 | Creation endpoints; $O'_b$ for a finite $G$ (SEL7.1) |
| | 6 | Registration consistency for registries created at run time ($D_{SP}$) |
| | 7 | Session Provider and Session with $\operatorname{Auth}$, $\operatorname{Allow}$ as parameters; authorized provisioning (SEL8.2) |
| | 8 | A concrete run, User → Root → Session Provider → Session, with two users whose external authorization differs. One Session gets access to a service; the other is refused it and never holds an endpoint to it in the run. A Session then has an executor provisioned through its access. No Agent. |
| II | 9 | Agent, Tool, Workspace, Sandbox, Model contracts (SEL9–SEL10.2), each with a concrete external relation in a run; the Agent example of SEL2.5 |

Lean work starts only after this specification is approved (design rule 3).

**Open points and removed features.**

**Open:**
1. **Registries created at run time.** Core proves registration consistency for a registry of $M_0$. $D_{SP}$ belongs to an executor created at run time, so the theorem must extend: the invariant at creation, kept by its own commits and others', with its scope limited after a restore to before the creation. It uses the existing creation identities and ownership facts.
2. **How $D_{SP}$ is filled.** By the User through Root (SEL11 step 3) is the proposal; its protocol is fixed with the concrete run.

**Removed under design rule 0** (no established requirement):
- *Root policy table, policy order, `assign` protocol and attenuation chain.* Authorization is external.
- *Entelia's own authentication, roles, policy language and Auth executor.*
- *Per-name discovery restriction at Root.* Separate registries give it by composition.
- *Endpoint labels, capability provenance and a general authority-preservation theorem.* Isolation is proved for the programs of a composition, not as a general model.
- *Request–response correlation keys as an SEL scheme* (SEL3.2).
- *List* in Root's protocol.
- *A generic Environment type; a Subagent type.*
- *A non-transferability guarantee for endpoints.*
- *SEL definitions of agent algorithms, tool protocols (MCP), storage or models* (SEL0).
