# CEM — Concrete Executor Machine

**A common execution environment, not a set of system programs (K11); the system composition model is Entelia-Core ([`core.md`](core.md)).** · An instantiation of the SEM ([`specialized.md`](specialized.md)), over the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), all used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

**CEM is an instantiation of the SEM, not another general machine:** it adds no state, operation or transition. It knows no system program. The normative User, Registry (Root) and Provider, the Standard Program Model and the actual system's initial configuration are Entelia-Core's ([`core.md`](core.md)). The concrete programs of K9 are witnesses of what the machine can express, and the composition theorems of K8 are lemmas Core uses. In the Lean, the CEM is `lean/Entelia/CEM/`; its names follow the glossary (`CEMStep`, `CEMReachable`, `cemInstance`; table in K10).

A definition the CEM adds carries the four answers of the design rules (why necessary, why this model, why not derived, what it excludes). Items marked **(derived)** add no definition: they say how existing semantics are used.

## K0. Purpose

The Foundations, the EM, the DEM and the SEM are general mathematical models. CEM is the concrete SEM instance on which the actual Entelia system runs: its data representation, its uniform execution contract, its interfaces and the conditions on an initial configuration. On it, any program can run, and executors can be created, registered, discovered, connected and ended by ordinary executor programs (K6). How the actual system is composed from such programs is Entelia-Core ([`core.md`](core.md)).

| Model | Purpose |
|---|---|
| Mathematical Foundations | the structure of computation and resources |
| EM | atomic execution and the persistence of execution state |
| DEM | safe asynchronous, distributed execution |
| SEM | general specialization of programs |
| **CEM** | the concrete execution environment, and what it guarantees for every program |
| Entelia-Core | the composition of a system from programs: Standard Program Model, bootstrap, registry, provider |
| Entelia-SEL | standard functionality on Core: Session, Agent, Tool, … |

$$\underbrace{\mathsf{Foundations},\ \mathsf{EM},\ \mathsf{DEM},\ \mathsf{SEM}}_{\text{general mathematical models}}\ \xrightarrow{\ \text{instantiation}\ }\ \underbrace{\mathsf{CEM}}_{\text{concrete machine}}\ \xrightarrow{\ \text{composition}\ }\ \mathsf{Entelia\text{-}Core}\ \to\ \mathsf{Entelia\text{-}SEL}$$

**No special executors.** CEM fixes no executor type and no system program. "Registry" and "Provider" are roles, not types: registry, discovery and provisioning are compositions of ordinary programs (K6), shown by concrete witness programs (K9). No executor has a special execution mechanism, privilege, lifecycle or type classification. The actual system's initial configuration, with the user executor $u$ and Root, is Core's bootstrap (`core.md` C7).

CEM exists to run arbitrary executors safely, not to run Agents. Core's programs and SEL's standard executors are built with the SDK without any special privilege or private operation ([`overview.md`](overview.md) §1.2).

## K1. What the lower models already decide

CEM can use these facts; it cannot change them (the Foundation is fixed).

| Fact | Source | Consequence for CEM |
|---|---|---|
| $h(p)$ is written only by the owner of $p$ and read only by the owner of $\bar p$ | Rules 4.9, 4.10 | Who can have written what an executor reads is a structural fact, not a claim in the data. A program can build sender authentication on it, if it needs it (K9). |
| An endpoint is moved only by its owner (transfer, Rule 5.6), never copied, never taken | Theorems 5.9, 5.11 | The holders of an endpoint over time form a chain, each chosen by the previous holder. |
| A channel is closed only by an executor owning both ends (Rule 4.14) | Rule 4.14 | While an executor holds one end, the channel and its name stay; nobody else can cut it. |
| An executor is ended only by itself, and only when it owns no endpoint (Rule 4.15) | Rule 4.15 | No executor can end another. Termination is the executor's own program's decision (K7). |
| A local execution containing $\mathsf{term}$ is committable only as the first commit of an activation ($n=0$) from a closed view, $\operatorname{Closed}(\Lambda)$: every observed endpoint's dual is observed too | DEM D3, D-I | An executor ends in a fresh activation, after its endpoints were handed back or closed in earlier commits; D-I guarantees that no endpoint is hidden from that view (K7). |
| Private data change only by the executor's own steps | Theorem 5.10 | An executor's tables (a registry, a policy) change only by its own commits. |
| A read takes any decomposition $h(p)=u+v$ | Rule 4.10 | What is read is constrained by what was written only through the payload monoid (K2.1). |
| The Worker observes $(d,O,h\vert_O)$; EM identities and generations are not observable | DEM D2, D-O | Programs name channels, never executors. |
| Structural safety needs no conformance; SEM guarantees hold for the conforming set $A$ | DEM D6; SEM S3, S4 | Each CEM guarantee names the executors whose commits it assumes conform; nothing is assumed of the others. |
| Restore replays a journal prefix; external effects are not undone | EM, DEM D7 | External input recorded in the journal is replayed; external output is not taken back (K4). |
| A name allocated by a local execution (spawn, dup) is realized under an actual name chosen at the commit; data are not renamed (`write p d v` is realized as `write (renameEndpoint ρ p) d v`) | DEM D5 (`RealizationWalk`, `ViewAfterCommit`) | Without K3.1, a local execution cannot write into data the actual name of a channel it allocates. |
| Commits under a held right keep the right's observation position and recorded arrivals; messages that arrive later are observed only from a new right | DEM D-V1, D-V2 | A Worker that must see new messages releases its right and acquires a new one (K4). |
| An executor that declared $()$ on its context is not executable until that context changes; declaring it is the program's decision | EM E12.3, DEM D12 | An executor waiting for external input does not declare $()$ (K4). |

## K2. The instance

$$\mathsf{CEM}[\mathcal T]=\mathsf{SEM}[(C_{\mathrm{CEM}},\ \ell_{\mathrm{CEM}},\ \mathcal T,\ \operatorname{dec}_{\mathrm{CEM}})],\qquad E=E_{\mathrm{CEM}}\ (\text{K3.1}).$$

CEM fixes the data, the computation, the decoding and the channel names. The types $\mathcal T$ are a parameter. CEM adds no primitive operation, no state and no transition.

**K2.1 Data: payloads are finite multisets of messages.**

$$C_{\mathrm{CEM}}=\mathbb N^{(\mathcal M)},\qquad d+d'=d\uplus d',\qquad 0=\varnothing,$$

for a set $\mathcal M$ of messages, which contains the states $\langle\tau,s\rangle$ of every type and every message programs exchange. Executor data are multisets too: a state is the singleton $\{\langle\tau,s\rangle\}$, and an execution may hold other messages in its data during a local execution.

- **Why necessary.** Programs act on messages they read: a request, a reply, a registration. A read takes any decomposition (Rule 4.10). In $(\mathbb N,\max,0)$, one write of $5$ lets the reader read $3$, which nobody wrote (SEM S9). In a free commutative monoid every decomposition of a sum of written messages is a sub-multiset, so each message occurrence read was written to that endpoint and not read before, in the history the current journal replays (K8, G5).
- **Why CEM.** The SEM leaves $C$ open on purpose (S2.1); fixing it is instantiation.
- **Why not derived.** No lower model fixes $C$.
- **What it excludes.** Payload monoids that are not free, such as $\max$ or numeric sums. Developer programs lose nothing: any data can be encoded as messages.
- **What it does not give.** That a message was written is not that its content is true or its request legitimate: that is the reading program's concern.

**K2.2 Computation is unrestricted.** $\ell_{\mathrm{CEM}}=C\times C$.

- **Why necessary.** External input enters by Compute (SEM S6, K4), and programs are restricted by $\mathcal B_\tau$, not by $\ell$.
- **Why CEM.** $\ell$ is an SEM parameter.
- **Why not derived.** $\ell$ must be fixed for the instance.
- **What it excludes.** Nothing. No CEM guarantee depends on what an executor computes in its own data.

**K2.3 Types are open.** $\mathcal T$, with its states, initial states and programs, is a parameter: the types of SEL, of applications, and of the concrete programs of K9. $\operatorname{dec}(d)=(\tau,s)$ exactly when $d=\{\langle\tau,s\rangle\}$. CEM fixes no type. Every CEM guarantee holds for every $\mathcal T$ and assumes nothing of the programs of types outside the conforming set it names: not even SEM clauses 1–4.

- **Why necessary.** SEL and applications add types without changing CEM, and CEM's guarantees must survive any of them (`overview.md` §1.2).
- **Why CEM.** Which types an instance has is the instance.
- **Why not derived.** An SEM instance fixes $\mathcal T$ (S2.1); CEM fixes it only as a parameter.
- **What it excludes.** System types, and CEM guarantees that depend on what a type outside the conforming set does.
- **Consequence for the Lean.** The SEM's S-1 assumes clauses 1–4 for every type (`Instance.WellFormed`). CEM needs S-1 with clause 3 assumed only for the types of the conforming set and clause 4 only for the spawns that create its executors (G6). That is a stronger SEM statement with a weaker hypothesis, proved the same way; the SEM is not changed.

## K3. The execution contract

Every executor is executed the same way: the DEM transitions, the SEM dispatch, and the conformance contract for the executors a guarantee is about.

1. a Worker acquires the execution right of an executable executor (DEM acquire);
2. observes the local view;
3. decodes the executor's type (SEM dispatch);
4. runs that type's program;
5. produces a local execution $\hat w$, conforming when $(\Lambda,\hat w)\in\mathcal B_{\operatorname{type}(d^\Lambda)}$ (SEM S3);
6. proposes it to the DEM as a commit;
7. continues or stops according to the commit's result;
8. releases the right when the activation ends.

A Worker may fail at any time; another Worker may resume from the last committed state. CEM defines the normal behaviour of Workers but never assumes that a Worker completes it. **Formal reading.** Steps 1–3 and 6–8 are DEM transitions and SEM dispatch; step 5 is the hypothesis of a guarantee, for the executors it names. Failure is the absence of a transition. Progress needs E12's fairness contracts and is not claimed.

**K3.1 Allocation names from rights.** The actual name of a channel allocated by a commit is determined by the commit:

$$E_{\mathrm{CEM}}=E_0\ \sqcup\ (X\times\mathbb N\times\mathbb N),\qquad \text{the allocation at step } i \text{ of } \mathsf{commit}(\mathrm{cre},w,x,n,\hat w)\ \text{is realized as the channel } (x,n,i).$$

$E_0$ holds the channel names of $M_0$. A **CEM run** is a DEM run from a CEM initial configuration (K5) whose every commit is realized with these names. This is a contract on the CEM Runtime (the Store), which realizes commits: it applies to every commit, conforming or not.

- **Freshness.** $(x,n,i)$ is fresh in every state of a CEM run. A right identity is never issued twice: acquire requires $\neg\mathrm{Issued}(x)$, and restore keeps $\mathrm{Issued}$ (DEM D6). The commit $(x,n)$ is applied at most once along any run, restores included (D-3), and step indices are distinct. Names are never reused, not even after a restore.
- **Prescribed-name realizability.** Every legal local execution under a held right, $\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')$, canonical or not, is committable with these names. Its local names are renamed as in the DEM (D5), so the DEM's applicability (D-T) is not weakened. K3.1 itself is a contract on the CEM Runtime; prescribed-name realizability is established by G2 (`prescribed_name_realizability`), under its stated hypotheses.
- **Why necessary.** A program that records a channel it allocates must write its actual name in the same commit, or split an atomic step in two (K11, rejected). Registration in the commit that creates (K9) needs it.
- **Why CEM.** $E$ is a parameter of every lower model, and fixing it is instantiation. The DEM leaves the realization open (any fresh names); CEM chooses one and states it as a contract on its runtime.
- **Why not derived.** The DEM requires only that realized names are fresh (D5).
- **What it excludes.** Realizations of CEM commits under other fresh names. No Foundation, EM, DEM or SEM state, operation or transition changes; CEM runs are DEM runs, so every DEM theorem holds for them.

**K3.2 Canonical names.** A local execution under the right $(x,n)$ has **canonical names** when every allocation step at position $i$ of $\hat w$ ($\mathsf{spawn}\ v\ e\ \sigma$ or $\mathsf{dup}\ q\ f\ \sigma$) uses the local name $(x,n,i)$:

$$\operatorname{CanonicalNames}(x,n,\hat w).$$

- **Name preservation.** Under $\operatorname{CanonicalNames}$, the realization keeps the program's allocation names ($\rho$ is the identity on them). So a name the program writes into data in the allocating commit is the actual name of the channel.
- **Why necessary.** Conformance cannot fix local names: $\mathcal B_\tau(\Lambda,\hat w)$ depends on the view only (SEM clause 1), and $x$, $n$ are not in the view (in the Lean, `ConformingCommit` reads only `r.view`).
- **Why CEM.** $E_{\mathrm{CEM}}$ and the naming of K3.1 exist only in CEM.
- **Why not derived.** $\mathcal B_\tau$ cannot see $(x,n)$, and the DEM accepts any fresh local names.
- **What it excludes.** Nothing for programs in general. It is a convention the SDK offers every program (the Worker knows $x$ and $n$ from its right), not part of conformance and not imposed on every Worker: an arbitrary program relation need not admit canonical allocation names. A guarantee assumes it only for the executors whose correctness depends on name preservation, as a hypothesis next to conformance.
- **What it does not give.** Matching names do not make a registration or a connection correct; that follows from the programs and their invariants (K9).

## K4. Interfaces (derived)

Two kinds of interaction are kept apart. The **control plane** is physical: which Worker executes which executor, rights, commits, restores. The **logical interactions** are between executors, over channels, and between executors and the outside world. Logical management (creating, registering, discovering, connecting, ending executors) is logical interaction, done by ordinary programs over channels, never by an Engine operation.

| Interface | Plane | Meaning | Semantics |
|---|---|---|---|
| Engine API | control | acquire, observe, commit, release, revoke, restore, forget | exactly the DEM transitions; knows no executor type. A restore to a forgotten point is refused and changes nothing; which points to forget, and who may, is not a model concern, as for restore (DEM D13) |
| Executor SDK | — | defining types and programs, and building local executions; offers canonical names (K3.2) | produces the local executions of K3 step 5 |
| Channel interface | logical | executor-to-executor interaction | the channel operations of M4–M5, inside local executions |
| External API | logical | the outside world to and from an executor | SEM S6, read as below |

Worker placement is physical and changes; executors and channels persist. The External API therefore addresses an executor, not a Worker: whichever Worker holds the executor's right serves it, and a replaced Worker changes nothing the outside world addresses. An implementation may host it in a gateway rather than in the Worker process.

**The journal on the control plane.** Besides its transitions, the Engine API may serve reads of the DEM state for operators and tools, none of them an executor observation. K4 states only what a served read means. Which reads are served is the implementation's choice. Three scopes are independent and need not coincide: the points that can be restored, the past states that can be observed, and the records that can be read.
- **Records.** A record served for position $i$ is $J[i]$, the logical journal's.
- **State at a point.** A state served for point $i$ is the resource state $M_i=\operatorname{Replay}(M_0,J_{\le i})$ (E-I). It is not to be confused with a summary $\Sigma_i$ (E13), which is one way to store it: a representation keeps summaries and records, and serves $M_i$ from them.
- **Restore and forget.** A restore is to a restorable point only (D13); a restore to a forgotten point is refused and changes nothing. Forget is the DEM's transition. Which points are forgotten, and who decides, is not a model concern.
- **What a horizon can serve** (a realization, not a requirement). Under a horizon $H$ (DEM D-R5), the records after $H$ are kept and served exactly (D-R6, `horizon_records`), and the state at every restorable point is the fold of the kept records into the base summary (D-R6). Records below $H$ are not determined by summaries, so an implementation that keeps only the horizon representation cannot serve them; one that keeps more may.
- **Isolation.** These reads change no state and give no executor anything: an executor observes only its view (D3), and its program cannot reach the control plane. Observing committed data from outside as egress is the External API's, below.

No state, transition or API operation is added: records, the state at a point, restore and forget are what the DEM already has.

**Every executor is executed the same way.** No executor, including the initial ones of a configuration, is an abstraction, proxy or interface of the Engine, or has a special right, direct state access or management operation. Core's bootstrap states this for Root (`core.md` C7).

**The outside world owns no endpoint.** Every endpoint is owned by an executor (M4), so an external user is never the far end of a Foundation channel. It interacts with an executor through the External API:

- **Ingress.** External input is the program's nondeterminism (SEM S6): the program allows several local executions for one view, and the input selects one. Its data enter the executor's data by Compute ($\ell$ is unrestricted, K2.2). Before the commit, the input is outside the model: if the Worker fails or loses its right, it is not in the system. After the commit, it is part of the journal. A restore reproduces it only if its commit belongs to the restored journal prefix; a restore to an earlier prefix removes it.
- **Egress.** Output leaves either as an external effect the Worker performs during a local execution, or by the outside observing committed data (for example an outbox in the executor's data). An external effect is not part of the state: it may be repeated if the Worker fails before the commit, and restore does not undo it (DEM D7); whether repeating it is acceptable is the type's contract. Committed data observed outside can be rolled back by a later restore.
- **Acknowledgement.** An acknowledgement to the outside is an external effect. It should be given only after the commit containing the input is applied. It confirms that the commit was applied, not that it is irreversible: a later restore to an earlier prefix removes the commit, and the acknowledgement is not taken back (DEM D7).
- **Observing arrivals.** A view is fixed when the right is acquired: commits under a held right keep its observation position and its recorded arrivals (DEM D-V2; others' writes become arrivals, D-V1). D-T guarantees that an execution computed from that view stays committable; it does not make messages that arrived later visible. To observe new messages, the Worker releases its right and acquires a new one. A boundary Worker may run continuously as a process, but it does not hold one right continuously. No refresh operation and no special right are added.
- **Executability.** An executor that waits for external input does not declare $()$ (E12.3), so it stays executable on its unchanged context. Alternatively, a boundary executor receives the input and passes it on as a channel message, which changes the waiting executor's context and makes it executable again.
- **Hypotheses.** That an input came from the party it claims, or that an effect happened once, is a hypothesis on the boundary executor's Worker (S6), never a consequence of the model.

**External interaction of any executor.** Any executor's program may take external input or perform external effects, such as a Model executor calling an LLM API or a Tool executor calling an external service. Each does so under its own SEM S6 contract, with the hypotheses on its own Worker, under the ingress, egress, acknowledgement and restore rules above. A guarantee about a program that interacts with the outside world states that program's S6 hypotheses; a guarantee about a program that does not needs none. The actual system's initial entry point is Core's (`core.md` C7).

**Exposure.** Which executors the External API exposes, at the start and later, is a configuration of the interface, not a model notion. The actual system's configuration is Core's (`core.md` C7).

**Logical duplicates.** D-3 prevents a commit $(x,n)$ from being applied twice. It does not prevent the same external request from being processed again under a new right after a Worker failure, creating a second executor. A program that must process a request once has to say so in its own request contract (for example, by recording handled requests in its data in the same commit).

## K5. Initial configuration

A **CEM initial configuration** is a state $M_0$ with:

1. every executor typed with an initial state of its type (SEM `InitiallyTyped`, for the conforming set of each guarantee);
2. channel names in $E_0$ (K3.1).

Initial payloads are not restricted; G5 assumes $h=0$ in $M_0$ as its own hypothesis. Which executors the External API exposes at the start is a configuration of that interface (K4), not part of the state.

**The actual system's initial configuration** (two ordinary executors, the user executor $u$ and Root, with one channel) is Entelia-Core's bootstrap (`core.md` C7). G1–G6 hold for every CEM initial configuration.

## K6. Composition (derived)

Every management action is a composition of M5 steps by one executor, committed atomically (design rule 6). No action is an operation kind.

| Action | Composition | Needs |
|---|---|---|
| **Create** | $\mathsf{spawn}(v,e,\sigma)$: the child starts with data $v$ and holds one end of the new channel $e$; the creator keeps the other end | $v$ a typed initial state (SEM clause 4) |
| **Connect** $a$ to $b$ | an executor $c$ holding channels to both: $\mathsf{dup}$ across its end to $b$ (Rule 5.5), giving $b$ one end of a new channel $f$ and $c$ the other, then $\mathsf{xfer}$ of that end to $a$ over $c$'s channel to $a$ | $c$ holds both channels |
| **Register** | $c$ records in its data a name for an endpoint $q=\langle e,\sigma\rangle$ it holds (an endpoint, not a channel: $c$ may hold both ends of $e$) | the actual channel name $e$: one in the view, or one allocated in the same commit under $\operatorname{CanonicalNames}$ (K3.2) |
| **Discover** | a request read on a channel to $c$; $c$ answers by Connect, across the registered endpoint $q$, to the executor that currently owns $\bar q$ (Rule 5.5) | the request was written to that channel (G5) |
| **Give access to $c$** | a creator holding an endpoint $q$ whose dual $c$ owns: $\mathsf{dup}$ across $q$ gives $c$ one end of a new channel and the creator the other, which it transfers to the new child over the spawn channel, in the commit that creates it. The child's channel then runs directly to $c$, not through the creator | — |
| **Unregister** | $c$ removes the entry from its data | — |
| **End** | in earlier commits, the executor hands each endpoint to the owner of its dual (transfer over the channel itself, $p=q$ in Rule 5.6) or closes channels it owns at both ends; then, in a new activation with an empty, hence closed, view, it commits $\mathsf{term}$ ($n=0$, DEM D3) | the executor's own decision |

Create, connect, register and hand over in one commit are one atomic step: the DEM commit is atomic, and K3.2 lets the record name the channel being allocated.

## K7. Lifecycle (derived)

- **Independent lifecycles.** Creation is not a lifecycle dependency. A creator may end while its children run on, and a child may end while its creator runs on. Only the executor itself can end itself (Rule 4.15); a request to stop is a message, which a program may honour.
- **Unregistering is not ending.** Removing a registry entry stops new discoveries. It closes no connection already made, and ends nothing.
- **Ending needs no endpoint, and a fresh activation.** An executor ends only when it owns no endpoint (Rule 4.15). So it first transfers each of its ends or closes channels it owns at both ends; a channel is never half-closed (Rule 4.14), so every channel it shared survives with both ends owned by other executors. Then it commits $\mathsf{term}$ as the first commit of a new activation, from a closed view ($n=0$, DEM D3). Usually the Worker releases its right after handing its endpoints back and acquires a new one. D-I guarantees that a closed view hides no endpoint, so concurrency cannot end an executor that still owns one (`ClosedObservedViewExact`, `terminate_refused_open_view`).
- **After ending.** The right is removed with the executor (`terminate_ends_right`), and a commit proposed by its earlier Worker is refused. Its children are unaffected: their channels to others, including access channels given at creation (K6), do not run through it.
- **Safety, not liveness.** Wrong termination is excluded. Termination itself is not guaranteed: an executor asked to stop may not, and one that keeps receiving endpoints from others may never reach a closed, empty view. Unused channels are not collected. No forced termination or garbage collection is added: no requirement for them is established.
- **What remains for a non-conforming executor.** It cannot be forced to end. Whoever holds a channel to it can stop serving it and keep its own end; nothing it holds is taken.

## K8. Guarantees

**General guarantees.** These hold for every CEM run, for every $\mathcal T$, with no conformance:

| | Guarantee | Hypotheses |
|---|---|---|
| G1 | Structural safety of the Foundations, EM and DEM | CEM run |
| G2 | Prescribed-name realizability: every $\operatorname{LExec}_n$ under a held right is committable with the names of K3.1 | CEM run; an infinite space of executor names (the DEM's hypothesis for realizing spawns, `[Infinite U]`) |
| G3 | Freshness: allocated names are never reused, restores included. Over the whole physical run, abandoned branches included: a commit under right $x$ with number $n$ happens at most once (D-3); a name becomes live only as a new allocation $(x,n,i)$ of a non-empty commit under $(x,n)$, or as the replay by a restore of an allocation recorded in the journal; so no name is newly allocated twice. Over allocation occurrences, live at the end of their commit or not: two allocations of the same name are the same step of the same commit | CEM run |
| G4 | Name preservation under $\operatorname{CanonicalNames}$ (K3.2) | CEM run; the commit has canonical names |
| G5 | Message provenance, over the history the current journal replays: in every state, $h(p)$ is the multiset of message occurrences written to $p$ minus those read from $p$; so every occurrence read was written to $p$ by the owner of $p$ at that time and had not been read before. Occurrences, not values: the same value may be written several times. After a restore, an occurrence read in an abandoned branch of the physical execution may be read again; the statement is about the replayed history, not the physical one | CEM run; $C_{\mathrm{CEM}}$ free; $h=0$ in $M_0$ |
| G6 | SEM S-1–S-3 for a conforming set $A$, with the program clauses assumed only where the proof uses them (in the SEM Lean, S-1 uses only `typeKept` and `childrenTyped`): clause 3 for the types of $A$, and for every commit that creates an executor of $A$ (whoever its creator is), that the spawn allocating it is a typed initial state (clause 4 for that spawn only) | CEM run conforming for $A$ |

**Distributed segments.** A valid segment (`distributed.md` D15) from a CEM-reachable state, whose every non-empty commit chooses the allocation names of its right (K3.1), is a CEM run: each event is the CEM transition of its label (`segment_refines_cem`). The run realizes a commit from its party's record by recomputing read remainders only, which keeps every allocated name (`prescribedNames_rerealize`). The CEM's naming contract is the only coordination requirement the lift adds; it is a condition on each commit's own choices, not between parties.

**Composition guarantees.** These are proved for the concrete witness programs of K9; Core uses them as lemmas for its normative programs (`core.md` C11.1–C11.3). Each names its conforming set $A$, and whether it assumes $\operatorname{CanonicalNames}$ for $A$:

| Guarantee | Statement |
|---|---|
| Initial validity and executability | $M_0^{\mathrm{CEM}}$ is a valid SEM initial state, and $u$ and $r$ are executable in $\operatorname{dinit}(M_0^{\mathrm{CEM}})$ |
| Interaction | a request committed by $u$ on $e_0$ is readable by $r$ from a right acquired after that commit; an answer committed by $r$ is readable by $u$ from a right acquired after that commit. No guarantee that a program answers: that needs its conformance and E12's progress conditions |
| Registration consistency (witness registry: entry ownership) | every registry entry $D(n)=q$ is an endpoint the registry owns (proved for a registry that is an executor of $M_0$, the role of Root) |
| Discovery (witness lookup) | a lookup that the registry answers gives the requester an endpoint of a new channel whose other end is owned by the executor that owns $\bar q$ at that commit, not necessarily the one first registered |
| Provisioning (witness provider) | a child created by a conforming provisioning commit exists with exactly the typed initial state the program chose (S-2), and the requester holds an endpoint to it |
| Access (witness provider) | a provisioning commit whose registry connection has its far end owned by the registry gives the child, in the commit that creates it, an endpoint of a channel whose other end the registry owns. This channel does not depend on the provider: it stays when the provider is unregistered or ends, as long as the child and the registry keep their ends and no restore rolls it back |
| Worker-fault safety | acquire, release, revoke and Worker failure keep each invariant; a failed Worker makes no transition |
| Restore safety | each invariant holds after a restore: it is kept for the replay of every journal prefix, as SEM S-1 is |

**Limits.**
- *Registration consistency* says that the registry owns the endpoint. The owner of its dual is always a live executor (every endpoint of a valid state is owned by a live executor), but not necessarily the executor first registered: the peer can move its end away (Rule 5.6), and it must give up its endpoints before it can end (Rule 4.15). That the peer is the registered provider holds only while the provider conforms.
- *Atomicity* of create, register and hand over is not a separate guarantee. It is DEM commit atomicity together with G4.

## K9. Concrete programs

These are ordinary types of $\mathcal T$, given as examples and **witnesses of the machine's expressive power, not normative definitions**: the normative User, Registry and Provider are Core's (`core.md` C11.1–C11.3). They show that registration, discovery, provisioning and access are compositions of ordinary programs, and they make the composition guarantees non-vacuous (design rule 8). An implementation may supply them as reference programs; nothing in CEM depends on them.

**User.** State: external requests accepted but not yet answered. Program: on external input, write a request to Root over $e_0$ (or over a channel Root connected it to), and commit; acknowledge externally only after the commit is applied (K4). To observe an answer, release the right and acquire a new one, then read it. Do not declare $()$ while external requests may still arrive (E12.3).

**Witness registry program** (`RegistryProgram`, `RegistryStep`; the role Root plays in K-L4). State: a registry of endpoints it owns, initially empty, and a policy. The registry is an entry relation $D\subseteq\mathrm{Name}\times\mathrm{Endpoint}$, represented in the Lean as a list; names need not be unique. Registration consistency does not need unique names. A production registry's policy for name conflicts is Core's (`core.md` C11.2). Program, each step one commit with canonical names:
1. *create and register:* on a request $\mathsf{create}(n)$ read on a channel, if the policy allows, spawn a provider with a typed initial state, keep its end $q$ of the new channel, give the provider access to itself through that channel, and record $D(n)=q$;
2. *register:* on a request $\mathsf{register}(n)$ read through an endpoint $q$ it owns, if the policy allows, record $D(n)=q$;
3. *lookup and connect:* on $\mathsf{lookup}(n)$ read on a channel to a requester, if the policy allows and $D(n)=q$, connect the requester to the current owner of $\bar q$ (K6);
4. *unregister:* remove an entry; the endpoint stays owned, and a provider ending later hands its end back to the registry over that channel, which the registry may then close.
5. *reply:* on a request read on a channel, answer with a message on the same channel. Entries are unchanged.

**Witness provider program** (`ProviderStep`). State: a provision policy $\operatorname{Prov}\subseteq S\times R\times\sum_{\tau'}\operatorname{Init}_{\tau'}$ (requests $R$) and a channel to the registry. On a request $r$ read on a channel $p$, in one commit: choose $(\tau',s_0')$ with $\operatorname{Prov}(s,r,(\tau',s_0'))$; spawn the child with $\{\langle\tau',s_0'\rangle\}$; keep one end of its channel; give the child access to the registry (a dup across the provider's registry endpoint, transferred to the child; K6); give the requester an endpoint to the child, by a dup across the kept end and a transfer over $p$. To end, the provider hands every endpoint back over its own channel and commits $\mathsf{term}$ in a new activation (K6, K7).

**Roles, not types.** Registry and provider are roles of ordinary programs. The registry spawns whatever initial states its program allows, and a provider whatever typed initial states its policy allows, of any type; the composition guarantees of K8 mention no type. The types of the concrete run of K-L4 are a witness.

**Policies and authentication.** A policy is part of the state of the executor that applies it. A program that must tell its peers apart can do it by channel, from K1 and G5, with no CEM support: it records which channel it handed to whom, and the holder of the far end is that party or someone it passed the endpoint on to. Nothing like this is part of CEM.

## K10. Lean formalization

| Part | Content |
|---|---|
| K-L1 | $C_{\mathrm{CEM}}$, $\ell_{\mathrm{CEM}}$, $E_{\mathrm{CEM}}$, open types, $\operatorname{dec}_{\mathrm{CEM}}$; CEM initial configurations and CEM runs; G2 (prescribed-name realizability for every $\operatorname{LExec}_n$), G3, G4; G6 (S-1 with clause 3 for the types of $A$ and typed spawns for the creation of $A$'s executors). `CEM/ChannelNames.lean`, `CEM/Machine.lean`, `CEM/Instance.lean`, `CEM/Proofs/` |
| K-L2 | G5: message provenance in the free payload monoid, over the replayed history (kept through restore): `CEM/Proofs/Provenance.lean` |
| K-L3 | The registry and provider programs of K9; the composition guarantees, including Worker faults and restore: `CEM/WitnessPrograms.lean`, `CEM/Proofs/RegistrationConsistency.lean`, `CEM/Proofs/Composition.lean`; initial validity, executability and interaction are about $M_0^{\mathrm{CEM}}$ and are shown in K-L4 |
| K-L4 | A concrete typed CEM run of the actual CEM instance from $M_0^{\mathrm{CEM}}=\{u,r\}$ with $e_0$: typed initialization, initial validity and executability; $u$ asks Root to create a provider; Root creates and registers $P$ in one commit and answers; release and reacquisition by the User Worker to observe the answer; discovery connects $u$ to $P$; $u$ asks $P$ for executors; $P$ creates $a$ and $b$ typed, with endpoints for $u$ and access channels to Root; $a$ requests registration; Root unregisters $P$; $P$ hands its endpoints back and ends in a new activation, $a$'s access kept; a commit from $P$'s earlier Worker is refused; $a$ continues; $b$ violates its program; a new provider is created; a Worker failure; a restore, after which executors, channels and registry agree. S-1, S-2, registration consistency, G5 and G3 applied to the run; the guarantees for the conforming executors hold despite $b$: `CEM/Run.lean` |
| K-L5 | Axiom audit and `leanchecker`: `#print axioms` shows only `propext` and `Quot.sound`; `leanchecker` accepts the library |

**Lean names.**

| Label | Meaning | Lean |
|---|---|---|
| G1 | structural safety | every DEM theorem, through `CEMStep.toDEMStep` |
| G2 | prescribed-name realizability | `prescribed_name_realizability` |
| G3 | freshness of allocation names | `prescribed_names_fresh`; over the whole run `commit_at_most_once`, `newly_live_name_cases`, `allocated_name_never_reallocated`, `restore_allocates_nothing`; allocation occurrences `AllocationOccurrence`, `allocationOccurrence_of_commit`, `allocationOccurrence_name`, `allocationOccurrence_same_position`, `allocationOccurrence_unique` |
| G4 | name preservation | `name_preservation` |
| G5 | message provenance | `message_provenance`, `read_occurrences_written`, `payload_provenance`; the identity behind it, in any monoid, `payload_accounting_journal`, `payload_accounting` |
| G6 | S-1–S-3 for a conforming set, with clause hypotheses only where used | `type_stability_in`, `typed_creation_in`, `others_preserved_in`; for any DEM run `type_stability_of_kept_types` |
| K2.3 | the decoder | `cemInstance`, `cemInstance_dec_single`, `cemInstance_dec_iff` |
| K3.1, K3.2 | allocation names; canonical names | `ChannelName` (`initial`, `allocated`), `PrescribedNames`, `CEMStep`, `CEMReachable`; `CanonicalNames`, `rpath_id_of_canonical` |
| K8 distributed segments | a valid segment whose commits choose their right's names is a CEM run | `segment_refines_cem`, `eventStep_cemStep`, `prescribedNames_rerealize` (`CEM/Proofs/Segment`) |
| K8 composition | registration consistency, discovery, provisioning and access of the witness programs | `registry_entries_owned`, `registry_program_entries_owned`, `lookup_connects_requester`, `provision_connects_child`, `provisioned_child_reaches_registry`, `owner_kept_step`, `owner_kept_along_segment` |
| K-L4 | the concrete run | `Entelia.CEM.Run` |

**Reading the Lean (K-L1).**
- *CEM runs.* `CEMStep` is a DEM transition that is not a non-empty commit, or a DEM commit whose realization $t$ satisfies `PrescribedNames x n 1 t`: its step $i$, if it allocates, allocates $(x,n,i)$ (K3.1). `CEMStep.toDEMStep` makes every CEM step a DEM step, so every DEM theorem holds for CEM runs (G1); `CEMReachable` is reachability by CEM steps.
- *Names.* `ChannelName E0 X` is $E_0\sqcup(X\times\mathbb N\times\mathbb N)$; `InitialNames` states that $M_0$ has only initial names (K5).
- *Payloads.* `MessageMultiset M` is the free commutative monoid on $M$, finite multisets as lists up to permutation, with `count`. `cemInstance` is the instance $(C_{\mathrm{CEM}},\ell_{\mathrm{CEM}}=\top,\mathcal T,\operatorname{dec}_{\mathrm{CEM}})$: an executor's data decodes when it is a single message that the open decoder accepts (`cemInstance_dec_single`).
- *G2* (`prescribed_name_realizability`): in a CEM-reachable state, every $\operatorname{LExec}_n$ under a held right $(x,n)$ is committable by a CEM commit. The realization is the DEM one with the names $(x,n,i)$ prescribed (`build_prescribed`); they are fresh by G3.
- *G3* (`prescribed_names_fresh`): under a held right $(x,n)$ no name $(x,n,i)$ is live. This is the form G2 uses; the invariant behind it (`FreshnessInvariant`) says every allocated name $(y,m,i)$ has $m$ smaller than the number of any held right $y$, and it is kept by restore. Over the whole run: `commit_at_most_once` (D-3 for CEM runs), `newly_live_name_cases` (a step makes a name live only as a new allocation $(x,n,i)$ under its right, or by restore), `allocated_name_never_reallocated` (a name newly allocated by a commit is never newly allocated by a later commit, restores and abandoned branches included) and `restore_allocates_nothing` (a restore allocates nothing: every live name is initial or replays a recorded allocation of an issued right). Allocation occurrences (`AllocationOccurrence`: a position of a CEM commit's realized execution that allocates a name, whether or not the channel stays live): `allocationOccurrence_name` (the occurrence at index $j$ of a commit under $(x,n)$ allocates $(x,n,j+1)$), `allocationOccurrence_same_position` (in one commit, same name means same position), `allocationOccurrence_unique` (never in two commits of a run, restores and abandoned branches included), and `allocationOccurrence_of_commit` (every allocating position of a non-empty CEM commit is an occurrence). Derived from `PrescribedNames` and D-3; no relation between journal records and commits is added.
- *Decoder* (`cemInstance_dec_iff`): when the open decoder is the partial inverse of the encoding, $\operatorname{dec}(d)=(\tau,s)$ if and only if $d=\{\langle\tau,s\rangle\}$, both directions of K2.3.
- *G4* (`name_preservation`): for a non-empty CEM commit with canonical names, the $m$-th local step and the $m$-th realized step allocate the same name, position by position.
- *G6* (`type_stability_in`, `typed_creation_in`, `others_preserved_in`): S-1 with clause 3 only for a set $T$ of types (`TypeKeptFor`), initial executors of $A$ typed in $T$ (`InitTypedIn`), and every commit, by any creator, that creates an executor of $A$ giving it a typed initial state of a type in $T$ (`CommitCreatesTyped`). `type_stability_of_kept_types` is the same statement for any DEM run. S-2 assumes clause 4 only for $T$ (`ChildrenTypedFor`), for a commit that conforms with a type of $T$. S-3 needs no conformance. The SEM is not changed: these are its statements, with weaker hypotheses.

**Reading the Lean (K-L2).**
- *The identity.* `payloadAt M p` is the payload at $p$, or $0$ when $p$ is not live; `journalWrites p J` and `journalReads p J` sum the values the records of $J$ write at $p$ and read from $p$. For every legal journal, in any commutative monoid, $\mathrm{pl}(\operatorname{Replay}(M,J),p)+\mathrm{reads}(p)=\mathrm{pl}(M,p)+\mathrm{writes}(p)$ (`payload_accounting_journal`). A channel is removed only with empty payloads (Rule 4.14) and created with empty payloads, so no hypothesis on names is needed. `payload_accounting` states it for every DEM-reachable state at every prefix of its journal, so restores included.
- *G5* (`message_provenance`, `read_occurrences_written`, `payload_provenance`): in `MessageMultiset` with empty payloads in $M_0$, for every message $m$, $\#_m h(p)+\#_m\mathrm{reads}(p)=\#_m\mathrm{writes}(p)$, at every journal prefix. So the occurrences of $m$ read from $p$ up to any record are at most those written at $p$ up to it. The writer of each occurrence is the owner of $p$ at that step: that is the legality of the write step (`LegalStep`), not a further statement.

**Reading the Lean (K-L3).**
- *Programs* (`WitnessPrograms.lean`). The policy is a parameter of the program (a predicate on names), fixed for the program rather than stored in its state; the optional closing of a returned channel (K9, step 4) is not among the witness program's steps. A program reads its state through a decoding of its own and ends each non-empty commit by writing its new state. `RegistryStep` is the registry's, with its parameters in `RegistryProgram`: create and register on $\mathsf{create}(n)$, register on $\mathsf{register}(n)$ through the endpoint read, lookup and connect on $\mathsf{lookup}(n)$, each if a policy on names allows, unregister, and reply; it spawns only initial data its parameter `child` allows; its entries are `RegistryEntry`. `ProviderStep` is the provider's provisioning commit, with its policy `Prov` and its registry connection `regEnd`. The commit shapes are `connectSteps` and `provisionSteps`.
- *No renaming* (`rpath_id_of_canonical`). A commit with canonical names is realized with the identity renaming: every local step acts on the same endpoints in the actual state.
- *Registration consistency* (`registry_entries_owned`, `registry_program_entries_owned`). In every state of a CEM run in which the registry's commits keep its entries among its endpoints on its view (`KeepsEntriesOwned`, which `RegistryStep` satisfies: `registryStep_keepsEntriesOwned`) and have canonical names, every entry of the registry's data is an endpoint the registry owns. The invariant holds at every journal prefix and on the view of a held right of the registry. So it is kept by acquire, release, revoke, commits of any other executor, conforming or not (no executor can take another's endpoint or change its data), and restore. These are the Worker-fault and restore safety of this invariant.
- *Discovery* (`lookup_connects_requester`). A CEM commit `connectSteps` with canonical names gives the owner of $\bar p$ one end of a new channel and the owner of $\bar q$ at that commit the other.
- *Provisioning and access* (`provision_connects_child`, `provisioned_child_reaches_registry`). A CEM commit `provisionSteps` with canonical names creates a child with the data the program chose. The requester holds an end of a new channel whose other end the child owns. The child holds an end of a new channel whose other end is owned by the owner of $\bar q_R$ at that commit, and the provider keeps its end of the child's channel. That $\bar q_R$ is not the provider's is not enough for access to the registry: `provisioned_child_reaches_registry` assumes it is owned by the registry, and then the child's channel is to the registry itself. S-2 (`typed_creation_in`) adds that the data is a typed initial state when the program conforms.
- *Access later* (`owner_kept_step`, `owner_kept_along_segment`). An endpoint stays with its owner across every step of other executors (from `path_owner_keep`), right transitions and empty commits, as long as its owner's own commits keep it and no restore happens. So the provider's hand-back and `terminate` do not remove the child's channel to the registry; that it stays usable afterwards is conditional on the child and the registry keeping their ends.

**Reading the Lean (K-L4).** `CEM/Run.lean` is a witness: the general results are parametric in the types, and the run fixes four only to exercise them. It is a CEM run (`run`) of the actual CEM instance with types `user`, `root` (the registry program), `prov` (the provider program) and `dev` (a developer program): states, initial states (Root starts with an empty registry), programs including the empty execution, and the decoding with both directions of K2.3 (`dec_iff`). Each program step is locally legal on the view, and the witness types are SEM types: clauses 1–4 of S2.2 hold (`programs`; clause 3 is `kept`, clause 4 `children`); $u$ and $r$ start typed (`initTypedIn_M0`). Its steps:
- *Request and creation.* $u$ writes $\mathsf{create}(7)$ and a status request on $e_0$; a right of $r$ acquired afterwards sees them (`interaction_request`). Root reads $\mathsf{create}(7)$, spawns $P$ with $\{\mathsf{prov}\ e_1^-\}$ and records $(7,e_1^+)$ in one commit (`created_P`), and answers the status request (`RegistryStep.reply`); $u$'s held right does not show the answer (`reply_hidden`), a new right does (`interaction_response`).
- *Discovery.* $u$ asks for $\mathsf{lookup}(7)$; Root, in a new right, connects $u$ to $P$ (`discovered`, from `lookup_connects_requester`; `discovered_u_P`).
- *Provisioning for the requester.* $u$ writes $\mathsf{make}(1),\mathsf{make}(2)$ on its end; $P$ provisions $a$ with $\{\mathsf{dev}\ 1\}$ and, in a new right, $b$ with $\{\mathsf{dev}\ 2\}$; $u$, the actual requester, gets an end of a channel to each (`provision_run`, `requester_u`, `provisioned_a`, `provisioned_b`), and each child a channel to Root (`access_run`, from `provisioned_child_reaches_registry`).
- *Registration.* $a$ sends $\mathsf{register}(9)$ over its access channel; Root records it and then unregisters $P$ (`registered`).
- *End of the provider.* $P$ hands its endpoints back over $e_1$ (`handed_back`) and ends from a closed view in a new activation (`P_ended`); a commit from its earlier Worker is refused (`stale_P_refused`). $a$'s access channel is kept through this, derived from `owner_kept_along_segment` (`access_kept`), and $a$ goes on to write to $u$ (`a_continues`).
- *Non-conformance.* $b$ was created typed (`b_typed`, S-2 on $P$'s conforming commit; likewise `a_typed`); with type $\mathsf{dev}$ it then commits outside $\mathcal B_{\mathsf{dev}}$ (`b_violates`).
- *Failure and restore.* Root creates a provider for $\mathsf{create}(8)$ (`created_P2`), its Worker fails, and a restore to the prefix after both provisions makes executors, channels and registry agree (`restored`).
- *On the whole run.* S-1 for the conforming set, every executor but $b$, from `type_stability_in` with conformance of every commit of the set and typed creation of every commit: right after $b$'s violation, where $b$'s data decodes as no type (`type_stability_despite_b`), and after the restore (`type_stability_after_restore`); registration consistency in every state (`registration_run`, applied in `registration_used` with $a$'s registration, after $b$'s violation, and after the restore); G5 at every prefix of the final journal (`provenance_run`); G3 at the restore (`restore_replays`).

## K11. Design choices

1. **Data (K2.1).** Payloads are finite multisets of messages, for message provenance (G5).
2. **Computation unrestricted, open types (K2.2, K2.3).** The CEM has no system types.
3. **Allocation names from rights (K3.1)**, as a contract on the CEM Runtime, applying to every commit.
4. **Canonical names (K3.2)**, because conformance cannot fix local names (`ConformingCommit` reads only the view). It is an SDK convention, assumed only by the guarantees that depend on name preservation. Prescribed-name realizability holds for every legal local execution.
5. **Termination (K7): a limit.** A non-conforming executor cannot be forced to end (Rule 4.15).
6. **A common execution environment.** CEM is data, open programs, a uniform execution contract, interfaces and an initial configuration. Registration, discovery, provisioning, connection and termination are compositions of ordinary programs (K6, K9).

7. **Exact statements, no further concept.** G5 is stated over the replayed history and for occurrences (a restore can make a read occurrence readable again). G6 assumes typed creation only for spawns that create executors of $A$, whoever creates them. Termination follows DEM D3 ($n=0$, closed view) and D-I. The registry records endpoints, not channels, and discovery connects to the current owner of the dual. Initial empty payloads are a hypothesis of G5 only; exposure of entry executors is an External API configuration. Lifecycle limits (K7) are safety, not liveness. The K-L4 run covers the whole lifecycle.

8. **Initial configuration $\{u,r\}$** (Core's bootstrap, `core.md` C7). Two ordinary executors and one empty channel; only $u$ is exposed; types and programs are parameters. The User Worker's right is ordinary. Since commits under a held right do not observe new arrivals (DEM D-V2), a Worker that must see an answer releases and reacquires its right; no refresh operation or special right. Committed external input survives a restore only within the retained journal prefix; an acknowledgement confirms that a commit was applied, not that it is irreversible.

**Not in the CEM (design rule 0: no requirement established at the CEM level):**
- **Principal identity.** An observable identity assigned by a trusted creator, with K3.1 names as identities. A program that needs to identify peers keeps its own table (K9).
- **Authentication by channel and `bound` messages.** Root writing $\mathsf{bound}(e,\iota)$ to tell an executor whom a channel belongs to, with a theorem authenticating principals. Programs can build it from K1 and G5.
- **The trusted lineage $A_{\mathrm{sys}}$.** The executors of $M_0$ and every system-typed executor they created. Each guarantee names its conforming set, as in the SEM.
- **System types Root and Provider.** Registry and provider are concrete programs (K9) and roles.
- **CEM-level authorization.** A policy is part of a program.
- **External authentication.** External credentials are a program's concern and a hypothesis on its Worker (S6; K4, K9).

**Why not creation in two commits.** Allocating in one commit, then recording and handing over from the updated view in the next, splits an atomic step, and an activation that ends in between leaves an abandoned allocation that cannot be recognised later. K3.1 and K3.2 avoid it.
