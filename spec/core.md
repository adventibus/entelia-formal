# Entelia-Core

**Scope fixed 2026-12-06 · first specification approved 2026-12-06 · rewritten 2026-12-06 after review (C11): Core is a common execution environment, not a set of system programs** · An instantiation of the SEM ([`specialized.md`](specialized.md)), over the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), all used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(approved)** carry the four answers of the design rules (why necessary, why this model, why not derived, what it excludes). Items marked **(derived)** add no definition: they say how existing semantics are used.

## C0. Purpose

The Foundations, the EM, the DEM and the SEM are general mathematical models. Entelia-Core is the first model that decides how the actual Entelia system is built: its data representation, its uniform execution contract, its interfaces and its initial configuration. From these alone, the system builds itself while it runs: executors are created, registered, discovered, connected and ended by ordinary executor programs.

| Model | Purpose |
|---|---|
| Mathematical Foundations | the structure of computation and resources |
| EM | atomic execution and the persistence of execution state |
| DEM | safe asynchronous, distributed execution |
| SEM | general specialization of programs |
| **Entelia-Core** | the common execution environment of the actual system, and what it guarantees |

$$\underbrace{\mathsf{Foundations},\ \mathsf{EM},\ \mathsf{DEM},\ \mathsf{SEM}}_{\text{general mathematical models}}\ \xrightarrow{\ \text{instantiation}\ }\ \underbrace{\mathsf{Entelia\text{-}Core}}_{\text{formal system model}}\ \xrightarrow{\ \text{implementation}\ }\ \text{Entelia runtime and SDK}$$

**No special executors.** Core fixes no executor type and no system program. The initial configuration has two ordinary executors: the user executor $u$, the only one exposed to the outside world, and Root, the executor $u$ can reach at the start (C5). "Provider" is a role, not a type: any executor whose program creates and hands out other executors. Registry, discovery and provisioning are compositions of ordinary programs (C6), shown by concrete programs (C9). No executor has a special execution mechanism, privilege, lifecycle or type classification.

Core exists to run and compose arbitrary executors safely, not to run Agents. Agent, Tool and the Agent's environment are standard executors of Entelia-SEL, built with the Core SDK without any special Core privilege or private operation ([`overview.md`](overview.md) §1.2).

## C1. What the lower models already decide

Core can use these facts; it cannot change them (the Foundation is fixed).

| Fact | Source | Consequence for Core |
|---|---|---|
| $h(p)$ is written only by the owner of $p$ and read only by the owner of $\bar p$ | Rules 4.9, 4.10 | Who can have written what an executor reads is a structural fact, not a claim in the data. A program can build sender authentication on it, if it needs it (C9). |
| An endpoint is moved only by its owner (transfer, Rule 5.6), never copied, never taken | Theorems 5.9, 5.11 | The holders of an endpoint over time form a chain, each chosen by the previous holder. |
| A channel is closed only by an executor owning both ends (Rule 4.14) | Rule 4.14 | While an executor holds one end, the channel and its name stay; nobody else can cut it. |
| An executor is ended only by itself, and only when it owns no endpoint (Rule 4.15) | Rule 4.15 | No executor can end another. Termination is the executor's own program's decision (C7). |
| A local execution containing $\mathsf{term}$ is committable only as the first commit of an activation ($n=0$) from a closed view, $\operatorname{Closed}(\Lambda)$: every observed endpoint's dual is observed too | DEM D3, D-I | An executor ends in a fresh activation, after its endpoints were handed back or closed in earlier commits; D-I guarantees that no endpoint is hidden from that view (C7). |
| Private data change only by the executor's own steps | Theorem 5.10 | An executor's tables (a registry, a policy) change only by its own commits. |
| A read takes any decomposition $h(p)=u+v$ | Rule 4.10 | What is read is constrained by what was written only through the payload monoid (C2.1). |
| The Worker observes $(d,O,h\vert_O)$; EM identities and generations are not observable | DEM D2, D-O | Programs name channels, never executors. |
| Structural safety needs no conformance; SEM guarantees hold for the conforming set $A$ | DEM D6; SEM S3, S4 | Each Core guarantee names the executors whose commits it assumes conform; nothing is assumed of the others. |
| Restore replays a journal prefix; external effects are not undone | EM, DEM D7 | External input recorded in the journal is replayed; external output is not taken back (C4). |
| A name allocated by a local execution (spawn, dup) is realized under an actual name chosen at the commit; data are not renamed (`write p d v` is realized as `write (rn ρ p) d v`) | DEM D5 (`RPath`, `UpdR`) | Without C3.1, a local execution cannot write into data the actual name of a channel it allocates. |
| Commits under a held right keep the right's observation position and recorded arrivals; messages that arrive later are observed only from a new right | DEM D-V1, D-V2 | A Worker that must see new messages releases its right and acquires a new one (C4). |
| An executor that declared $()$ on its context is not executable until that context changes; declaring it is the program's decision | EM E12.3, DEM D12 | An executor waiting for external input does not declare $()$ (C4). |

## C2. The instance

$$\mathsf{Core}[\mathcal T]=\mathsf{SEM}[(C_{\mathrm{Core}},\ \ell_{\mathrm{Core}},\ \mathcal T,\ \operatorname{dec}_{\mathrm{Core}})],\qquad E=E_{\mathrm{Core}}\ (\text{C3.1}).$$

Core fixes the data, the computation, the decoding and the channel names. The types $\mathcal T$ are a parameter. Core adds no primitive operation, no state and no transition.

**C2.1 Data: payloads are finite multisets of messages (approved).**

$$C_{\mathrm{Core}}=\mathbb N^{(\mathcal M)},\qquad d+d'=d\uplus d',\qquad 0=\varnothing,$$

for a set $\mathcal M$ of messages, which contains the states $\langle\tau,s\rangle$ of every type and every message programs exchange. Private data are multisets too: a state is the singleton $\{\langle\tau,s\rangle\}$, and an execution may hold other messages in its data during a local execution.

- **Why necessary.** Programs act on messages they read: a request, a reply, a registration. A read takes any decomposition (Rule 4.10). In $(\mathbb N,\max,0)$, one write of $5$ lets the reader read $3$, which nobody wrote (SEM S9). In a free commutative monoid every decomposition of a sum of written messages is a sub-multiset, so each message occurrence read was written to that endpoint and not read before, in the history the current journal replays (C8, G5).
- **Why Core.** The SEM leaves $C$ open on purpose (S2.1); fixing it is instantiation.
- **Why not derived.** No lower model fixes $C$.
- **What it excludes.** Payload monoids that are not free, such as $\max$ or numeric sums. Developer programs lose nothing: any data can be encoded as messages.
- **What it does not give.** That a message was written is not that its content is true or its request legitimate: that is the reading program's concern.

**C2.2 Computation is unrestricted (approved).** $\ell_{\mathrm{Core}}=C\times C$.

- **Why necessary.** External input enters by Compute (SEM S6, C4), and programs are restricted by $\mathcal B_\tau$, not by $\ell$.
- **Why Core.** $\ell$ is an SEM parameter.
- **Why not derived.** $\ell$ must be fixed for the instance.
- **What it excludes.** Nothing. No Core guarantee depends on what an executor computes in its own data.

**C2.3 Types are open (approved).** $\mathcal T$, with its states, initial states and programs, is a parameter: the types of SEL, of applications, and of the concrete programs of C9. $\operatorname{dec}(d)=(\tau,s)$ exactly when $d=\{\langle\tau,s\rangle\}$. Core fixes no type. Every Core guarantee holds for every $\mathcal T$ and assumes nothing of the programs of types outside the conforming set it names: not even SEM clauses 1–4.

- **Why necessary.** SEL and applications add types without changing Core, and Core's guarantees must survive any of them (`overview.md` §1.2).
- **Why Core.** Which types an instance has is the instance.
- **Why not derived.** An SEM instance fixes $\mathcal T$ (S2.1); Core fixes it only as a parameter.
- **What it excludes.** System types, and Core guarantees that depend on what a type outside the conforming set does.
- **Consequence for the Lean.** The SEM's S-1 assumes clauses 1–4 for every type (`Instance.Programs`). Core needs S-1 with clause 3 assumed only for the types of the conforming set and clause 4 only for the spawns that create its executors (G6). That is a stronger SEM statement with a weaker hypothesis, proved the same way; the SEM is not changed.

## C3. The execution contract

Every executor is executed the same way: the DEM transitions, the SEM dispatch, and the conformance contract for the executors a guarantee is about.

1. a Worker acquires the execution right of an executable executor (DEM acquire);
2. observes the local view;
3. decodes the executor's type (SEM dispatch);
4. runs that type's program;
5. produces a local execution $\hat w$, conforming when $(\Lambda,\hat w)\in\mathcal B_{\operatorname{type}(d^\Lambda)}$ (SEM S3);
6. proposes it to the DEM as a commit;
7. continues or stops according to the commit's result;
8. releases the right when the activation ends.

A Worker may fail at any time; another Worker may resume from the last committed state. Core defines the normal behaviour of Workers but never assumes that a Worker completes it. **Formal reading.** Steps 1–3 and 6–8 are DEM transitions and SEM dispatch; step 5 is the hypothesis of a guarantee, for the executors it names. Failure is the absence of a transition. Progress needs E12's fairness contracts and is not claimed.

**C3.1 Allocation names from rights (approved).** The actual name of a channel allocated by a commit is determined by the commit:

$$E_{\mathrm{Core}}=E_0\ \sqcup\ (X\times\mathbb N\times\mathbb N),\qquad \text{the allocation at step } i \text{ of } \mathsf{commit}(\mathrm{cre},w,x,n,\hat w)\ \text{is realized as the channel } (x,n,i).$$

$E_0$ holds the channel names of $M_0$. A **Core run** is a DEM run from a Core initial configuration (C5) whose every commit is realized with these names. This is a contract on the Core Runtime (the Store), which realizes commits: it applies to every commit, conforming or not.

- **Freshness.** $(x,n,i)$ is fresh in every state of a Core run. A right identity is never issued twice: acquire requires $\neg\mathrm{Issued}(x)$, and restore keeps $\mathrm{Issued}$ (DEM D6). The commit $(x,n)$ is applied at most once along any run, restores included (D-3), and step indices are distinct. Names are never reused, not even after a restore.
- **Prescribed-name realizability.** Every legal local execution under a held right, $\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')$, canonical or not, is committable with these names. Its local names are renamed as before (D5), so the DEM's applicability (D-T) is not weakened. To prove in the Lean.
- **Why necessary.** A program that records a channel it allocates must write its actual name in the same commit, or split an atomic step in two (C11, rejected). Registration in the commit that creates (C9) needs it.
- **Why Core.** $E$ is a parameter of every lower model, and fixing it is instantiation. The DEM leaves the realization open (any fresh names); Core chooses one and states it as a contract on its runtime.
- **Why not derived.** The DEM requires only that realized names are fresh (D5).
- **What it excludes.** Realizations of Core commits under other fresh names. No Foundation, EM, DEM or SEM state, operation or transition changes; Core runs are DEM runs, so every DEM theorem holds for them.

**C3.2 Canonical names (approved).** A local execution under the right $(x,n)$ has **canonical names** when every allocation step at position $i$ of $\hat w$ ($\mathsf{spawn}\ v\ e\ \sigma$ or $\mathsf{dup}\ q\ f\ \sigma$) uses the local name $(x,n,i)$:

$$\operatorname{CanonicalNames}(x,n,\hat w).$$

- **Name preservation.** Under $\operatorname{CanonicalNames}$, the realization keeps the program's allocation names ($\rho$ is the identity on them). So a name the program writes into data in the allocating commit is the actual name of the channel.
- **Why necessary.** Conformance cannot fix local names: $\mathcal B_\tau(\Lambda,\hat w)$ depends on the view only (SEM clause 1), and $x$, $n$ are not in the view (in the Lean, `ConfCommit` reads only `r.view`).
- **Why Core.** $E_{\mathrm{Core}}$ and the naming of C3.1 exist only in Core.
- **Why not derived.** $\mathcal B_\tau$ cannot see $(x,n)$, and the DEM accepts any fresh local names.
- **What it excludes.** Nothing for programs in general. It is a convention the SDK offers every program (the Worker knows $x$ and $n$ from its right), not part of conformance and not imposed on every Worker: an arbitrary program relation need not admit canonical allocation names. A guarantee assumes it only for the executors whose correctness depends on name preservation, as a hypothesis next to conformance.
- **What it does not give.** Matching names do not make a registration or a connection correct; that follows from the programs and their invariants (C9).

## C4. Interfaces (derived)

Two kinds of interaction are kept apart. The **control plane** is physical: which Worker executes which executor, rights, commits, restores. The **logical interactions** are between executors, over channels, and between executors and the outside world. Logical management (creating, registering, discovering, connecting, ending executors) is logical interaction, done by ordinary programs over channels, never by an Engine operation.

| Interface | Plane | Meaning | Semantics |
|---|---|---|---|
| Engine API | control | acquire, observe, commit, release, revoke, restore | exactly the DEM transitions; knows no executor type |
| Executor SDK | — | defining types and programs, and building local executions; offers canonical names (C3.2) | produces the local executions of C3 step 5 |
| Channel interface | logical | executor-to-executor interaction | the channel operations of M4–M5, inside local executions |
| External API | logical | the outside world to and from an executor | SEM S6, read as below |

Worker placement is physical and changes; executors and channels persist. The External API therefore addresses an executor, not a Worker: whichever Worker holds the executor's right serves it, and a replaced Worker changes nothing the outside world addresses. An implementation may host it in a gateway rather than in the Worker process.

**Root is not the Engine (derived; a clarification, not a definition).** Root is not an abstraction, representation, proxy or logical interface of the Engine. It is an ordinary executor, executed by an ordinary Worker under exactly the same Engine–Worker contract as every other executor: acquire, observe, commit, release, revoke, restore.

- **Everything Root does is program execution.** Creation, registration, discovery, connection and the interactions that lead to termination are local executions built from existing steps (spawn, dup, xfer, read, write, compute) and channels (C6). The Engine does not distinguish Root's commits from any other executor's.
- **The Engine does not depend on Root.** It is independent of Root's existence, identity, type, program and lifecycle. Root's Worker can fail while the Engine runs on, be replaced by another Worker, and have its right revoked. Root can end under the ordinary conditions (C7), and its ending ends neither the Engine nor any other executor.
- **Placement has no semantic significance.** An implementation may run Root's Worker in the Engine's process or elsewhere. Colocation may make physical failures coincide. It grants no privilege, and the semantics are the same either way.
- **Planes.** Root belongs to the logical interaction plane, not to the Engine's execution control plane.
- **Nothing is added for Root.** No special execution right, direct state access, management operation or privileged Engine interface.

Root's only distinction is that, in the initial configuration, it is connected to $u$ (C5).

**The outside world owns no endpoint.** Every endpoint is owned by an executor (M4), so an external user is never the far end of a Foundation channel. It interacts with an executor through the External API:

- **Ingress.** External input is the program's nondeterminism (SEM S6): the program allows several local executions for one view, and the input selects one. Its data enter private data by Compute ($\ell$ is unrestricted, C2.2). Before the commit, the input is outside the model: if the Worker fails or loses its right, it is not in the system. After the commit, it is part of the journal. A restore reproduces it only if its commit belongs to the retained journal prefix; a restore to an earlier prefix removes it.
- **Egress.** Output leaves either as an external effect the Worker performs during a local execution, or by the outside observing committed data (for example an outbox in the executor's data). An external effect is not part of the state: it may be repeated if the Worker fails before the commit, and restore does not undo it (DEM D7); whether repeating it is acceptable is the type's contract. Committed data observed outside can be rolled back by a later restore.
- **Acknowledgement.** An acknowledgement to the outside is an external effect. It should be given only after the commit containing the input is applied. It confirms that the commit was applied, not that it is irreversible: a later restore to an earlier prefix removes the commit, and the acknowledgement is not taken back (DEM D7).
- **Observing arrivals.** A view is fixed when the right is acquired: commits under a held right keep its observation position and its recorded arrivals (DEM D-V2; others' writes become arrivals, D-V1). D-T guarantees that an execution computed from that view stays committable; it does not make messages that arrived later visible. To observe new messages, the Worker releases its right and acquires a new one. A boundary Worker may run continuously as a process, but it does not hold one right continuously. No refresh operation and no special right are added.
- **Executability.** An executor that waits for external input does not declare $()$ (E12.3), so it stays executable on its unchanged context. Alternatively, a boundary executor receives the input and passes it on as a channel message, which changes the waiting executor's context and makes it executable again.
- **Hypotheses.** That an input came from the party it claims, or that an effect happened once, is a hypothesis on the boundary executor's Worker (S6), never a consequence of the model.

**$u$ is the entry point, not the only boundary.** Two things are kept apart:
- *the system's initial external entry point:* the user executor $u$, the only executor the External API exposes at the start (C5);
- *external interaction of any executor:* any executor's program may take external input or perform external effects, such as a Model executor calling an LLM API or a Tool executor calling an external service. Each does so under its own SEM S6 contract, with the hypotheses on its own Worker, under the same ingress, egress, acknowledgement and restore rules as above.

$u$ does not monopolize external interaction. A guarantee about a program that interacts with the outside world states that program's S6 hypotheses; a guarantee about a program that does not (such as the registry of C9) needs none.

**Exposure.** Which executors the External API exposes, at the start and later, is a configuration of the interface, not a model notion. In the actual system's configuration (C5) it exposes only the user executor $u$.

**Logical duplicates.** D-3 prevents a commit $(x,n)$ from being applied twice. It does not prevent the same external request from being processed again under a new right after a Worker failure, creating a second executor. A program that must process a request once has to say so in its own request contract (for example, by recording handled requests in its data in the same commit).

**The user executor.** The actual system represents the outside world inside the model by an ordinary executor $u$ (C5). Its Worker serves the External API: it turns external input into $u$'s local executions, commits them, and writes requests to channels. Every interaction after that commit is SEM: other executors see only channel messages from $u$. So the user-facing boundary hypotheses (S6) concern only $u$'s Worker, and Root's guarantees do not depend on the outside world. $u$'s right is an ordinary right: acquired, released, revoked and lost on restore like any other, and acquired again by the ordinary DEM acquire. While held, no other Worker can execute $u$ (exclusive execution), and no other executor can change $u$'s private data (Theorem 5.10).

## C5. Initial configuration (approved)

A **Core initial configuration** is a state $M_0$ with:

1. every executor typed with an initial state of its type (SEM `InitTyped`, for the conforming set of each guarantee);
2. channel names in $E_0$ (C3.1).

Initial payloads are not restricted; G5 assumes $h=0$ in $M_0$ as its own hypothesis. Which executors the External API exposes at the start is a configuration of that interface (C4), not part of the state.

**The actual system's initial configuration (approved).** Two ordinary executors, the user executor $u$ and Root $r$, connected by one initially empty channel $e_0$:

$$A_0=\{u,r\},\qquad L_0=\{e_0\},\qquad o_0(e_0^+)=u,\ o_0(e_0^-)=r,\qquad h_0(e_0^\pm)=0,$$
$$\Gamma_0(u)=\{\langle\tau_u,s_u\rangle\},\ s_u\in\operatorname{Init}_{\tau_u};\qquad \Gamma_0(r)=\{\langle\tau_r,s_r\rangle\},\ s_r\in\operatorname{Init}_{\tau_r}.$$

The types and programs of $u$ and $r$ are parameters. The External API initially exposes only $u$ (C4). The DEM state is $\operatorname{dinit}(M_0)$: no right is issued, and the first acquire of $u$ by the User Worker is an ordinary acquire. System initialization is therefore not a transition: it is the choice of the SEM's initial state. Root is special only in being there at the start and reachable from $u$; C9 gives concrete programs for both.

- **Why necessary.** The outside world owns no endpoint (C4), so something must be exposed. Exposing $u$ rather than Root keeps the user-facing boundary hypotheses (S6) off Root and every program that does not itself interact with the outside world.
- **Why Core.** The initial state of the actual system is Core's decision.
- **Why not derived.** The SEM takes $M_0$ as given.
- **What it excludes.** A Root that handles external input itself, in the actual system's configuration. The general conditions above still allow other configurations, and G1–G6 hold for all of them.

## C6. Composition (derived)

Every management action is a composition of M5 steps by one executor, committed atomically (design rule 6). No action is an operation kind.

| Action | Composition | Needs |
|---|---|---|
| **Create** | $\mathsf{spawn}(v,e,\sigma)$: the child starts with data $v$ and holds one end of the new channel $e$; the creator keeps the other end | $v$ a typed initial state (SEM clause 4) |
| **Connect** $a$ to $b$ | an executor $c$ holding channels to both: $\mathsf{dup}$ across its end to $b$ (Rule 5.5), giving $b$ one end of a new channel $f$ and $c$ the other, then $\mathsf{xfer}$ of that end to $a$ over $c$'s channel to $a$ | $c$ holds both channels |
| **Register** | $c$ records in its data a name for an endpoint $q=\langle e,\sigma\rangle$ it holds (an endpoint, not a channel: $c$ may hold both ends of $e$) | the actual channel name $e$: one in the view, or one allocated in the same commit under $\operatorname{CanonicalNames}$ (C3.2) |
| **Discover** | a request read on a channel to $c$; $c$ answers by Connect, across the registered endpoint $q$, to the executor that currently owns $\bar q$ (Rule 5.5) | the request was written to that channel (G5) |
| **Give access to $c$** | a creator holding an endpoint $q$ whose dual $c$ owns: $\mathsf{dup}$ across $q$ gives $c$ one end of a new channel and the creator the other, which it transfers to the new child over the spawn channel, in the commit that creates it. The child's channel then runs directly to $c$, not through the creator | — |
| **Unregister** | $c$ removes the entry from its data | — |
| **End** | in earlier commits, the executor hands each endpoint to the owner of its dual (transfer over the channel itself, $p=q$ in Rule 5.6) or closes channels it owns at both ends; then, in a new activation with an empty, hence closed, view, it commits $\mathsf{term}$ ($n=0$, DEM D3) | the executor's own decision |

Create, connect, register and hand over in one commit are one atomic step: the DEM commit is atomic, and C3.2 lets the record name the channel being allocated.

## C7. Lifecycle (derived)

- **Independent lifecycles.** Creation is not a lifecycle dependency. A creator may end while its children run on, and a child may end while its creator runs on. Only the executor itself can end itself (Rule 4.15); a request to stop is a message, which a program may honour.
- **Unregistering is not ending.** Removing a registry entry stops new discoveries. It closes no connection already made, and ends nothing.
- **Ending needs no endpoint, and a fresh activation.** An executor ends only when it owns no endpoint (Rule 4.15). So it first transfers each of its ends or closes channels it owns at both ends; a channel is never half-closed (Rule 4.14), so every channel it shared survives with both ends owned by other executors. Then it commits $\mathsf{term}$ as the first commit of a new activation, from a closed view ($n=0$, DEM D3). Usually the Worker releases its right after handing its endpoints back and acquires a new one. D-I guarantees that a closed view hides no endpoint, so concurrency cannot end an executor that still owns one (`D_I`, `term_refused`).
- **After ending.** The right is removed with the executor (`term_ends`), and a commit proposed by its earlier Worker is refused. Its children are unaffected: their channels to others, including access channels given at creation (C6), do not run through it.
- **Safety, not liveness.** Wrong termination is excluded. Termination itself is not guaranteed: an executor asked to stop may not, and one that keeps receiving endpoints from others may never reach a closed, empty view. Unused channels are not collected. No forced termination or garbage collection is added: no requirement for them is established.
- **What remains for a non-conforming executor.** It cannot be forced to end. Whoever holds a channel to it can stop serving it and keep its own end; nothing it holds is taken.

## C8. Guarantees

**General guarantees.** These hold for every Core run, for every $\mathcal T$, with no conformance:

| | Guarantee | Hypotheses |
|---|---|---|
| G1 | Structural safety of the Foundations, EM and DEM | Core run |
| G2 | Prescribed-name realizability: every $\operatorname{LExec}_n$ under a held right is committable with the names of C3.1 | Core run; an infinite space of executor names (the DEM's hypothesis for realizing spawns, `[Infinite U]`) |
| G3 | Freshness: allocated names are never reused, restores included. Over the whole physical run, abandoned branches included: a commit under right $x$ with number $n$ happens at most once (D-3); a name becomes live only as a new allocation $(x,n,i)$ of a non-empty commit under $(x,n)$, or as the replay by a restore of an allocation recorded in the journal; so no name is newly allocated twice. Over allocation occurrences, live at the end of their commit or not: two allocations of the same name are the same step of the same commit | Core run |
| G4 | Name preservation under $\operatorname{CanonicalNames}$ (C3.2) | Core run; the commit has canonical names |
| G5 | Message provenance, over the history the current journal replays: in every state, $h(p)$ is the multiset of message occurrences written to $p$ minus those read from $p$; so every occurrence read was written to $p$ by the owner of $p$ at that time and had not been read before. Occurrences, not values: the same value may be written several times. After a restore, an occurrence read in an abandoned branch of the physical execution may be read again; the statement is about the replayed history, not the physical one | Core run; $C_{\mathrm{Core}}$ free; $h=0$ in $M_0$ |
| G6 | SEM S-1–S-3 for a conforming set $A$, with the program clauses assumed only where the proof uses them (in the SEM Lean, S-1 uses only `kept` and `children`): clause 3 for the types of $A$, and for every commit that creates an executor of $A$ (whoever its creator is), that the spawn allocating it is a typed initial state (clause 4 for that spawn only) | Core run conforming for $A$ |

**Composition guarantees.** These are proved for the concrete programs of C9. Each names its conforming set $A$, and whether it assumes $\operatorname{CanonicalNames}$ for $A$:

| Guarantee | Statement |
|---|---|
| Initial validity and executability | $M_0^{\mathrm{Core}}$ is a valid SEM initial state, and $u$ and $r$ are executable in $\operatorname{dinit}(M_0^{\mathrm{Core}})$ |
| Interaction | a request committed by $u$ on $e_0$ is readable by $r$ from a right acquired after that commit; a response committed by $r$ is readable by $u$ from a right acquired after that commit. No guarantee that a program answers: that needs its conformance and E12's progress conditions |
| Registration consistency | every registry entry $D(n)=q$ is an endpoint the registry owns (proved for a registry that is an executor of $M_0$, the role of Root) |
| Discovery | a lookup that the registry answers gives the requester an endpoint of a new channel whose other end is owned by the executor that owns $\bar q$ at that commit, not necessarily the one first registered |
| Provisioning | a child created by a conforming provisioning commit exists with exactly the typed initial state the program chose (S-2), and the requester holds an endpoint to it |
| Access | a provisioning commit whose registry connection has its far end owned by the registry gives the child, in the commit that creates it, an endpoint of a channel whose other end the registry owns. This channel does not depend on the provider: it stays when the provider is unregistered or ends, as long as the child and the registry keep their ends and no restore rolls it back |
| Worker-fault safety | acquire, release, revoke and Worker failure keep each invariant; a failed Worker makes no transition |
| Restore safety | each invariant holds after a restore: it is kept for the replay of every journal prefix, as SEM S-1 is |

**Limits.**
- *Registration consistency* says that the registry owns the endpoint. The owner of its dual is always a live executor (every endpoint of a valid state is owned by a live executor), but not necessarily the executor first registered: the peer can move its end away (Rule 5.6), and it must give up its endpoints before it can end (Rule 4.15). That the peer is the registered provider holds only while the provider conforms.
- *Atomicity* of create, register and hand over is not a separate guarantee. It is DEM commit atomicity together with G4.

## C9. Concrete programs

These are ordinary types of $\mathcal T$, given as examples: they show that registration, discovery, provisioning and access are compositions of ordinary programs, and they make the composition guarantees non-vacuous (design rule 8). An implementation may supply them as reference programs; nothing in Core depends on them.

**User.** State: external requests accepted but not yet answered. Program: on external input, write a request to Root over $e_0$ (or over a channel Root connected it to), and commit; acknowledge externally only after the commit is applied (C4). To observe a response, release the right and acquire a new one, then read it. Do not declare $()$ while external requests may still arrive (E12.3).

**Registry (the role of Root).** State: a registry of endpoints it owns, initially empty, and a policy. The registry is an entry relation $D\subseteq\mathrm{Name}\times\mathrm{Endpoint}$, represented in the Lean as a list; names need not be unique. Registration consistency does not need unique names. A production registry's policy for name conflicts is SEL's (`sel.md` SEL4). Program, each step one commit with canonical names:
1. *create and register:* on a request $\mathsf{create}(n)$ read on a channel, if the policy allows, spawn a provider with a typed initial state, keep its end $q$ of the new channel, give the provider access to itself through that channel, and record $D(n)=q$;
2. *register:* on a request $\mathsf{register}(n)$ read through an endpoint $q$ it owns, if the policy allows, record $D(n)=q$;
3. *lookup and connect:* on $\mathsf{lookup}(n)$ read on a channel to a requester, if the policy allows and $D(n)=q$, connect the requester to the current owner of $\bar q$ (C6);
4. *unregister:* remove an entry; the endpoint stays owned, and a provider ending later hands its end back to the registry over that channel, which the registry may then close.
5. *reply:* on a request read on a channel, answer with a message on the same channel. Entries are unchanged.

**Provider.** State: a provision policy $\operatorname{Prov}\subseteq S\times R\times\sum_{\tau'}\operatorname{Init}_{\tau'}$ (requests $R$) and a channel to the registry. On a request $r$ read on a channel $p$, in one commit: choose $(\tau',s_0')$ with $\operatorname{Prov}(s,r,(\tau',s_0'))$; spawn the child with $\{\langle\tau',s_0'\rangle\}$; keep one end of its channel; give the child access to the registry (a dup across the provider's registry endpoint, transferred to the child; C6); give the requester an endpoint to the child, by a dup across the kept end and a transfer over $p$. To end, the provider hands every endpoint back over its own channel and commits $\mathsf{term}$ in a new activation (C6, C7).

**Roles, not types.** Registry and provider are roles of ordinary programs. The registry spawns whatever initial states its program allows, and a provider whatever typed initial states its policy allows, of any type; the composition guarantees of C8 mention no type. The types of the concrete run of C-L4 are a witness.

**Policies and authentication.** A policy is part of the state of the executor that applies it. A program that must tell its peers apart can do it by channel, from C1 and G5, with no Core support: it records which channel it handed to whom, and the holder of the far end is that party or someone it passed the endpoint on to. Nothing like this is part of Core.

## C10. Lean plan

| Stage | Work |
|---|---|
| C-L1 | $C_{\mathrm{Core}}$, $\ell_{\mathrm{Core}}$, $E_{\mathrm{Core}}$, open types, $\operatorname{dec}_{\mathrm{Core}}$; Core initial configurations and Core runs; G2 (prescribed-name realizability for every $\operatorname{LExec}_n$), G3, G4; G6 (S-1 with clause 3 for the types of $A$ and typed spawns for the creation of $A$'s executors). **Done:** `Core/Names.lean`, `Core/Machine.lean`, `Core/Instance.lean`, `Core/Proofs/` |
| C-L2 | G5: message provenance in the free payload monoid, over the replayed history (kept through restore). **Done:** `Core/Proofs/Provenance.lean` |
| C-L3 | The registry and provider programs of C9; the composition guarantees, including Worker faults and restore. **Done:** `Core/Programs.lean`, `Core/Proofs/Registry.lean`, `Core/Proofs/Compose.lean`; initial validity, executability and interaction are about $M_0^{\mathrm{Core}}$ and are shown in C-L4 |
| C-L4 | A concrete typed Core run of the actual Core instance from $M_0^{\mathrm{Core}}=\{u,r\}$ with $e_0$: typed initialization, initial validity and executability; $u$ asks Root to create a provider; Root creates and registers $P$ in one commit and answers; release and reacquisition by the User Worker to observe the answer; discovery connects $u$ to $P$; $u$ asks $P$ for executors; $P$ creates $a$ and $b$ typed, with endpoints for $u$ and access channels to Root; $a$ requests registration; Root unregisters $P$; $P$ hands its endpoints back and ends in a new activation, $a$'s access kept; a commit from $P$'s earlier Worker is refused; $a$ continues; $b$ violates its program; a new provider is created; a Worker failure; a restore, after which executors, channels and registry agree. S-1, S-2, registration consistency, G5 and G3 applied to the run; the guarantees for the conforming executors hold despite $b$. **Done:** `Core/Run.lean` |
| C-L5 | Axiom audit, `leanchecker`, review. **Done:** after the review's corrections (decoder in both directions, access to the actual registry kept through the provider's end, G3 over the whole run, the registry program of C9 with request messages, a typed run of SEM types with S-1 where a non-conforming executor is broken), a repeated independent review, `#print axioms` (only `propext`, `Quot.sound`) and `leanchecker` |

**Reading the Lean (C-L1).**
- *Core runs.* `CStepL` is a DEM transition that is not a non-empty commit, or a DEM commit whose realization $t$ satisfies `PNames x n 1 t`: its step $i$, if it allocates, allocates $(x,n,i)$ (C3.1). `CStepL.toD` makes every Core step a DEM step, so every DEM theorem holds for Core runs (G1); `CReach` is reachability by Core steps.
- *Names.* `CName E0 X` is $E_0\sqcup(X\times\mathbb N\times\mathbb N)$; `InitNames` states that $M_0$ has only initial names (C5).
- *Payloads.* `Msgs M` is the free commutative monoid on $M$, finite multisets as lists up to permutation, with `count`. `coreInstance` is the instance $(C_{\mathrm{Core}},\ell_{\mathrm{Core}}=\top,\mathcal T,\operatorname{dec}_{\mathrm{Core}})$: an executor's data decodes when it is a single message that the open decoder accepts (`coreInstance_dec`).
- *G2* (`c_T_commit`): in a Core-reachable state, every $\operatorname{LExec}_n$ under a held right $(x,n)$ is committable by a Core commit. The realization is the DEM one with the names $(x,n,i)$ prescribed (`buildP`); they are fresh by G3.
- *G3* (`c_fresh`): under a held right $(x,n)$ no name $(x,n,i)$ is live. This is the form G2 uses; the invariant behind it (`NInv`) says every allocated name $(y,m,i)$ has $m$ smaller than the number of any held right $y$, and it is kept by restore. Over the whole run: `c_alloc_once` (D-3 for Core runs), `c_new_names` (a step makes a name live only as a new allocation $(x,n,i)$ under its right, or by restore), `c_alloc_unique` (a name newly allocated by a commit is never newly allocated by a later commit, restores and abandoned branches included) and `c_restore_replay` (a restore allocates nothing: every live name is initial or replays a recorded allocation of an issued right). Allocation occurrences (`AllocOcc`: a position of a Core commit's realized execution that allocates a name, whether or not the channel stays live): `allocOcc_name` (the occurrence at index $j$ of a commit under $(x,n)$ allocates $(x,n,j+1)$), `c_allocOcc_same_step` (in one commit, same name means same position), `c_allocOcc_unique` (never in two commits of a run, restores and abandoned branches included), and `c_allocOcc_of_step` (every allocating position of a non-empty Core commit is an occurrence). Derived from `PNames` and D-3; no relation between journal records and commits is added.
- *Decoder* (`coreInstance_dec_iff`): when the open decoder is the partial inverse of the encoding, $\operatorname{dec}(d)=(\tau,s)$ if and only if $d=\{\langle\tau,s\rangle\}$, both directions of C2.3.
- *G4* (`c_preserve`): for a non-empty Core commit with canonical names, the $m$-th local step and the $m$-th realized step allocate the same name, position by position.
- *G6* (`c_S1`, `c_S2`, `c_S3`): S-1 with clause 3 only for a set $T$ of types (`KeptFor`), initial executors of $A$ typed in $T$ (`InitTypedIn`), and every commit, by any creator, that creates an executor of $A$ giving it a typed initial state of a type in $T$ (`TypedCreation`). `g_S1` is the same statement for any DEM run. S-2 assumes clause 4 only for $T$ (`ChildrenFor`), for a commit that conforms with a type of $T$. S-3 needs no conformance. The SEM is not changed: these are its statements, with weaker hypotheses.

**Reading the Lean (C-L2).**
- *The identity.* `pl M p` is the payload at $p$, or $0$ when $p$ is not live; `wrJ p J` and `rdJ p J` sum the values the records of $J$ write at $p$ and read from $p$. For every legal journal, in any commutative monoid, $\mathrm{pl}(\operatorname{Replay}(M,J),p)+\mathrm{reads}(p)=\mathrm{pl}(M,p)+\mathrm{writes}(p)$ (`pl_journal`). A channel is removed only with empty payloads (Rule 4.14) and created with empty payloads, so no hypothesis on names is needed. `d_accounting` states it for every DEM-reachable state at every prefix of its journal, so restores included.
- *G5* (`c_provenance`, `c_read_written`, `c_payload`): in `Msgs` with empty payloads in $M_0$, for every message $m$, $\#_m h(p)+\#_m\mathrm{reads}(p)=\#_m\mathrm{writes}(p)$, at every journal prefix. So the occurrences of $m$ read from $p$ up to any record are at most those written at $p$ up to it. The writer of each occurrence is the owner of $p$ at that step: that is the legality of the write step (`LegalStep`), not a further statement.

**Reading the Lean (C-L3).**
- *Programs* (`Programs.lean`). The policy is a parameter of the program (a predicate on names), fixed for the program rather than stored in its state; the optional closing of a returned channel (C9, step 4) is not among the witness program's steps. A program reads its state through a decoding of its own and ends each non-empty commit by writing its new state. `RegStep` is the registry's, with its parameters in `Registry`: create and register on $\mathsf{create}(n)$, register on $\mathsf{register}(n)$ through the endpoint read, lookup and connect on $\mathsf{lookup}(n)$, each if a policy on names allows, unregister, and reply; it spawns only initial data its parameter `child` allows; its entries are `RegOf`. `ProvStep` is the provider's provisioning commit, with its policy `Prov` and its registry connection `regEnd`. The commit shapes are `connectSteps` and `provisionSteps`.
- *No renaming* (`rpath_id`). A commit with canonical names is realized with the identity renaming: every local step acts on the same endpoints in the actual state.
- *Registration consistency* (`c_registration`, `c_registration_prog`). In every state of a Core run in which the registry's commits keep its entries among its endpoints on its view (`RegKeep`, which `RegStep` satisfies: `regStep_keep`) and have canonical names, every entry of the registry's data is an endpoint the registry owns. The invariant holds at every journal prefix and on the view of a held right of the registry. So it is kept by acquire, release, revoke, commits of any other executor, conforming or not (no executor can take another's endpoint or change its data), and restore. These are the Worker-fault and restore safety of this invariant.
- *Discovery* (`c_discovery`). A Core commit `connectSteps` with canonical names gives the owner of $\bar p$ one end of a new channel and the owner of $\bar q$ at that commit the other.
- *Provisioning and access* (`c_provision`, `c_access`). A Core commit `provisionSteps` with canonical names creates a child with the data the program chose. The requester holds an end of a new channel whose other end the child owns. The child holds an end of a new channel whose other end is owned by the owner of $\bar q_R$ at that commit, and the provider keeps its end of the child's channel. That $\bar q_R$ is not the provider's is not enough for access to the registry: `c_access` assumes it is owned by the registry, and then the child's channel is to the registry itself. S-2 (`c_S2`) adds that the data is a typed initial state when the program conforms.
- *Access later* (`c_owner_step`, `c_owner_kept`). An endpoint stays with its owner across every step of other executors (from `path_owner_keep`), right transitions and empty commits, as long as its owner's own commits keep it and no restore happens. So the provider's hand-back and `term` do not remove the child's channel to the registry; that it stays usable afterwards is conditional on the child and the registry keeping their ends.

**Reading the Lean (C-L4).** `Core/Run.lean` is a witness: the general results are parametric in the types, and the run fixes four only to exercise them. It is a Core run (`run`) of the actual Core instance with types `user`, `root` (the registry program), `prov` (the provider program) and `dev` (a developer program): states, initial states (Root starts with an empty registry), programs including the empty execution, and the decoding with both directions of C2.3 (`dec_iff`). Each program step is locally legal on the view, and the witness types are SEM types: clauses 1–4 of S2.2 hold (`programs`; clause 3 is `kept`, clause 4 `children`); $u$ and $r$ start typed (`initTyped`). Its steps:
- *Request and creation.* $u$ writes $\mathsf{create}(7)$ and a status request on $e_0$; a right of $r$ acquired afterwards sees them (`interaction_req`). Root reads $\mathsf{create}(7)$, spawns $P$ with $\{\mathsf{prov}\ e_1^-\}$ and records $(7,e_1^+)$ in one commit (`created_P`), and answers the status request (`RegStep.reply`); $u$'s held right does not show the answer (`reply_hidden`), a new right does (`interaction_resp`).
- *Discovery.* $u$ asks for $\mathsf{lookup}(7)$; Root, in a new right, connects $u$ to $P$ (`discovered`, from `c_discovery`; `discovered_u_P`).
- *Provisioning for the requester.* $u$ writes $\mathsf{make}(1),\mathsf{make}(2)$ on its end; $P$ provisions $a$ with $\{\mathsf{dev}\ 1\}$ and, in a new right, $b$ with $\{\mathsf{dev}\ 2\}$; $u$, the actual requester, gets an end of a channel to each (`provision_run`, `requester_u`, `provisioned_a`, `provisioned_b`), and each child a channel to Root (`access_run`, from `c_access`).
- *Registration.* $a$ sends $\mathsf{register}(9)$ over its access channel; Root records it and then unregisters $P$ (`registered`).
- *End of the provider.* $P$ hands its endpoints back over $e_1$ (`handed_back`) and ends from a closed view in a new activation (`P_ended`); a commit from its earlier Worker is refused (`stale_P_refused`). $a$'s access channel is kept through this, derived from `c_owner_kept` (`access_kept`), and $a$ goes on to write to $u$ (`a_continues`).
- *Non-conformance.* $b$ was created typed (`b_typed`, S-2 on $P$'s conforming commit; likewise `a_typed`); with type $\mathsf{dev}$ it then commits outside $\mathcal B_{\mathsf{dev}}$ (`b_violates`).
- *Failure and restore.* Root creates a provider for $\mathsf{create}(8)$ (`created_P2`), its Worker fails, and a restore to the prefix after both provisions makes executors, channels and registry agree (`restored`).
- *On the whole run.* S-1 for the conforming set, every executor but $b$, from `c_S1` with conformance of every commit of the set and typed creation of every commit: right after $b$'s violation, where $b$'s data decodes as no type (`typed_despite_b`), and after the restore (`typed_run`); registration consistency in every state (`registration_run`, applied in `registration_used` with $a$'s registration, after $b$'s violation, and after the restore); G5 at every prefix of the final journal (`provenance_run`); G3 at the restore (`restore_replays`).

## C11. Decisions (2026-12-06)

1. **Data (C2.1): adopted**, first for authentication. Kept after the rewrite for message provenance (G5).
2. **Computation unrestricted, open types (C2.2, C2.3): adopted.** System types were removed by the rewrite.
3. **Allocation names from rights (C3.1): adopted**, as a contract on the Core Runtime, applying to every commit.
4. **Canonical names (C3.2): adopted** after a review found that conformance cannot fix local names (`ConfCommit` reads only the view). It is an SDK convention, assumed only by the guarantees that depend on name preservation. Prescribed-name realizability holds for every legal local execution.
5. **Termination (C7): limit accepted.** A non-conforming executor cannot be forced to end (Rule 4.15). The Foundation is unchanged.
6. **Rewrite (2026-12-06), from reviews.** Core is a common execution environment: data, open programs, a uniform execution contract, interfaces and an initial configuration. Registration, discovery, provisioning, connection and termination are compositions of ordinary programs (C6, C9).

7. **Review of the rewrite (2026-12-06): corrections, no new concept.** G5 is stated over the replayed history and for occurrences (a restore can make a read occurrence readable again). G6 assumes typed creation only for spawns that create executors of $A$, whoever creates them. Termination follows DEM D3 ($n=0$, closed view) and D-I. The registry records endpoints, not channels, and discovery connects to the current owner of the dual. Initial empty payloads are a hypothesis of G5 only; exposure of entry executors is an External API configuration. Lifecycle limits (C7) are safety, not liveness. The C-L4 run covers the whole lifecycle.

8. **Initial configuration $\{u,r\}$ (2026-12-06): adopted.** Two ordinary executors and one empty channel; only $u$ is exposed; types and programs are parameters. The User Worker's right is ordinary. Since commits under a held right do not observe new arrivals (DEM D-V2), a Worker that must see a response releases and reacquires its right; no refresh operation or special right. Committed external input survives a restore only within the retained journal prefix; an acknowledgement confirms that a commit was applied, not that it is irreversible.

**Removed by the rewrite (design rule 0: no requirement established at the Core level):**
- **Principal identity.** An observable identity assigned by a trusted creator, with C3.1 names as identities. A program that needs to identify peers keeps its own table (C9).
- **Authentication by channel and `bound` messages.** Root wrote $\mathsf{bound}(e,\iota)$ to tell an executor whom a channel belonged to, and a theorem Core-A authenticated principals. Programs can build it from C1 and G5.
- **The trusted lineage $A_{\mathrm{sys}}$.** The executors of $M_0$ and every system-typed executor they created. Each guarantee now names its conforming set, as in the SEM.
- **System types Root and Provider.** They are now concrete programs (C9) and roles.
- **Core-level authorization.** A policy is part of a program.
- **External authentication note (old C4.2).** Its content is now C4 and C9: external credentials are a program's concern and a hypothesis on its Worker (S6).

**Rejected alternative (recorded): creation in two commits.** Allocate in one commit, then record and hand over from the updated view in the next. It splits an atomic step, and an activation that ends in between leaves an abandoned allocation that cannot be recognised later. Superseded by C3.1 and C3.2.
