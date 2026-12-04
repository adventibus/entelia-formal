# Entelia — Engine

**Runtime specification draft** · Depends on [`kernel.md`](kernel.md).

## 0. Role and principles

### E0.1 (Role)

The Kernel defines which committed transitions are legal. The Engine defines how independent programs on real, failure-prone machines realize them. The goal is that the failure of a physical machine is never the failure of a logical executor.

The model has two parts, built the way the Foundation is built: define mathematical objects, define a reduction relation on them, and prove properties of that relation.

- **Distributed machine (§1).** A minimal model of a physical execution environment: general-purpose machines, an asynchronous network, faults and an ACID Store. It has no Entelia notion.
- **Entelia Runtime (§2–§7).** One instance of that model. One Engine, any number of Workers and any number of Users are machines of the same kind, distinguished only by their programs. The Engine's program is defined here. Workers and Users are arbitrary programs, constrained only by contracts.

The obligations (§8) center on refinement. Here $\pi_E$ decodes the Store into a Kernel state, and $\to_K^{=}$ is zero or one Kernel step:

$$\mathcal E\in\mathsf{DistributedMachine},\qquad \pi_E(d)=\operatorname{Decode}_K(s),\qquad d\to_{\mathcal E}d'\implies\pi_E(d)\to_K^{=}\pi_E(d').$$

The Engine's legality is not assumed. Its local steps, messages and Store requests are defined independently, and the theorem proves that their composition with any Workers and Users makes only legal Kernel transitions:

$$\operatorname{WorkerContracts}(W)\implies\operatorname{SafeRuntime}(E,W,U,S).$$

The Worker contract is needed only for the trusted checking mode (E4.6). The structural, authority and lifecycle safety of the Kernel state holds for every Worker and User program.

The Engine adds no Kernel semantics, and the Kernel is used as defined (§9).

**The Engine is a specialization of the Kernel, not a new execution semantics.** The Kernel defines which operations are legal and how they change the state: creating and removing executors and channels, moving endpoints, executing, granting and revoking. It does not define who physically performs them. The Engine defines exactly that: who performs which Kernel operation, under which protocol and contracts. Every logical change the Engine makes is a Kernel execution, so $\mathcal R_E\subseteq\mathcal R_K$, and the Kernel's invariants, journal and restore are inherited unchanged.

**Execution and job are different units.** A Kernel execution is one legal transition $(b,V)\leadsto_s(b',W,\kappa)$. What it means (the start, a step or the end of some work) is decided by the specification, not by the Kernel. A **Worker job** is a semantic unit the Engine puts on top: two Kernel executions *of the executor itself*, with an external effect between them.
$$\mathsf{Idle}(b)\xrightarrow{\ \mathsf{Start}(x,c)\ }_K\mathsf{Running}(b,x,c)\qquad c\xRightarrow{\ W\ }r\qquad \mathsf{Running}(b,x,c)\xrightarrow{\ \mathsf{Done}(x,r)\ }_K\mathsf{Idle}(b')\quad\text{or}\quad\xrightarrow{\ \mathsf{Fail}(x)\ }_K\mathsf{Idle}(b).$$
- $\mathsf{Running}$ is no Kernel primitive. It is ordinary private data of the executor, with a meaning the Engine gives it. The Engine and the Worker perform these executions physically (Roles, below), but their logical subject is the executor. So no other executor reads its private data, and $\mathsf{Start}$ consumes nothing: it records the observation $c$.
- Formally, the Engine's Kernel instance wraps each Worker-run specification $s$ into $s^E$, whose private data is $\mathsf{Idle}(b)\sqcup\mathsf{Running}(b,x,c)$. $s^E$ admits $\mathsf{Start}$ from $\mathsf{Idle}$ with no inputs or outputs. It admits $\mathsf{Done}$ exactly when $s$ admits the step from $b$. It admits $\mathsf{Fail}$ with no inputs or outputs. It admits nothing else from $\mathsf{Running}$. Root's registry is read through the wrapping. The boundary $\omega$ is not Worker-run, and its specification is not wrapped: a User's commit is one execution of $\omega$ (E6.2).
- The Worker's computation $c\Rightarrow r$ is an external effect, not a Kernel transition. Kernel executions stay atomic and one at a time. Concurrency comes from the external effects: many Workers compute at once while other executions run.
- $\mathsf{Done}(r)$ is legal exactly when $(b,V)\leadsto_s(b',W,\kappa)$ holds at the state where it commits, for the selection $V$ taken there (K1.3).
- **Restore needs no rule of its own.** A restore to a point between $\mathsf{Start}$ and $\mathsf{Done}$ restores $\mathsf{Running}(b,x,c)$. The Engine then waits for a Worker still computing, commits a valid result by $\mathsf{Done}$, or ends the job by $\mathsf{Fail}$. A result whose $\mathsf{Start}$ is not in the current history matches no $\mathsf{Running}$ state, so it cannot be committed. The physical Worker is not restored, and external effects are not undone.

**Roles.** The executions of a job have fixed performers. Performing an execution is not writing the Store: every atomic change of the Store is a transaction the Engine builds (E0.2).

| Execution | Performer | Transition |
|---|---|---|
| $\mathsf{Start}(x,c)$ | The Engine only | $\mathsf{Idle}(b)\to\mathsf{Running}(b,x,c)$ |
| $\mathsf{Done}(x,r)$ | A Worker the job was dispatched to computes $r$; the Engine checks and applies it | $\mathsf{Running}(b,x,c)\to\mathsf{Idle}(b')$ |
| $\mathsf{Fail}(x)$ | The Engine, or a Worker of the job by a $\mathsf{Fail}$ message; the Engine applies it | $\mathsf{Running}(b,x,c)\to\mathsf{Idle}(b)$ |

$x$ identifies the job: it is the reference of the $\mathsf{Start}$ record (K1.5), so it never repeats, not even across a restore, because references carry the generation. $\mathsf{Fail}(x)$ is the logical end of the job, not the end of a physical Worker. A Worker still alive may later send a result for $x$. It is refused, because $x$ is no longer running. $\mathsf{Done}(x)$ and $\mathsf{Fail}(x)$ may race, and at most one applies: both need $\mathsf{Running}(\cdot,x,\cdot)$ and both leave it. So in every history (every journal), $\#\mathsf{Done}(x)+\#\mathsf{Fail}(x)\le 1$. A restore that removes the termination record makes $x$ running again in the new history; that is restore, not a second termination in one history.

**The Engine is recoverable, the Worker may fail.** The Engine is a recoverable execution manager; a Worker is an external computation that may fail. With $s$ the Store state and $z$ the Engine's local state, a crash and a restart are
$$(s,z)\xrightarrow{\ \mathsf{Crash}\ }(s,\bot),\qquad (s,\bot)\xrightarrow{\ \mathsf{Restart}\ }(s,\operatorname{init}(s)).$$
Every authoritative datum the Engine needs is in $s$: the Kernel state with its running jobs, the dispatch records and the associations. $z$ holds only caches, requests in flight and messages being handled. Losing it breaks no logical invariant and never makes execution impossible. A Worker's survival is not assumed. The Engine can always end a job whose Worker is lost by $\mathsf{Fail}$, or dispatch the same job again.

**What the Engine must prove** is only what the separation of roles and the time between $\mathsf{Start}$ and $\mathsf{Done}$ add.

| Property | Meaning |
|---|---|
| Role safety | Each execution is performed only by its performers above. Every logical change is a Kernel execution ($\mathcal R_E\subseteq\mathcal R_K$) |
| Start uniqueness | An executor has at most one running job: $\mathsf{Start}$ needs $\mathsf{Idle}$ |
| Termination exclusivity | In every history, at most one $\mathsf{Done}(x)$ or $\mathsf{Fail}(x)$ |
| Correct observation | $\mathsf{Start}$ records committed data of the executor as $c$ |
| Effect independence | A Worker's computation changes no Kernel state and no Store key. Other executors execute while a job runs |
| Frame stability | $\mathsf{Done}$ applies the result legally at the current state, and data that arrived meanwhile stay, by the frame property below |
| Atomicity | Each execution is one atomic Store transaction |
| Engine recoverability | After a crash, the Engine resumes from the Store alone |
| Worker recoverability | A job whose Worker is lost can always be ended or dispatched again |
| Restore compatibility | After a Kernel restore the same rules apply: a running job ends by $\mathsf{Done}$ or $\mathsf{Fail}$, and a result whose $\mathsf{Start}$ is not in the history is refused |

The frame property is the Kernel's selected-input rule (K1.3; `ord_stable` for ordinary results):
$$\frac{(\mathsf{Running}(b,x,c),\,Q)\xrightarrow{\ \mathsf{Done}(r)\ }(\mathsf{Idle}(b'),\,Q')}{(\mathsf{Running}(b,x,c),\,Q+F)\xrightarrow{\ \mathsf{Done}(r)\ }(\mathsf{Idle}(b'),\,Q'+F)}.$$
While a job runs, only $\mathsf{Done}$ or $\mathsf{Fail}$ apply to its executor. So its private data and its endpoints are fixed, and the payloads it reads only grow: only the owner reads its incoming payloads. The Worker contract, $(c,z)\Rightarrow(r,z')$ with $r$ a legal result for the observation $c$, is what connects the external computation to the frame property. The frame property alone is not the whole Worker contract.

So $\mathsf{Engine}=\mathsf{Kernel}+\mathsf{ExecutionRoles}+\mathsf{EffectContracts}+\mathsf{Recoverability}$, with no new logical reduction and no new restore semantics.

**Revision status (2026-12-04).** The abstract level is revised to this model: §3.3, §7.1–§7.2 and §10.2–§10.5. The concrete level (§2, §4–§5, §7.3) still describes the earlier design: attempts and jobs as Engine state outside the Kernel, with stamps. It is revised with the implementation refinement (E10.7). The Lean model is the earlier design until stage S7a (E10.8).

**Two levels.** §10 states the Engine over an abstract ACID Store whose state is the logical Kernel state. It keeps the same machines, faults, Workers and protocol, and that level is the current verification target. Several parts of §2–§7 are the concrete level, a later implementation refinement (E10.7):
- the Store layout and representation (E2.3–E2.5);
- the Indexer and the commit transaction (E4.3–E4.4);
- objects and bounded commits (§5).

| Layer | Owns |
|---|---|
| Kernel | Legal data transitions, Provider, authority, atomic commit, history, restore |
| Distributed machine (§1) | Machines, messages, APIs as message reductions, faults, the Store |
| Entelia Runtime (§2–§7) | Data representation in the Store, the Engine program, Worker and User contracts, protocols, validation, bounded commit, recovery |
| Core | Agent execution model (execution, handler, event, job), standard Providers, SDK, external-effect contracts |

**Why committing late is sound.** A computation in progress is an external effect between $\mathsf{Start}$ and $\mathsf{Done}$. It may finish much later, while other executions interleave. This is sound by the frame property above: $\mathsf{Done}$ is judged on the state where it commits, depends only on the values it selects, and leaves in place every value that arrived meanwhile.

### E0.2 (Principles)

1. **Durable state.** Every logical datum needed for recovery is in the Store. No other machine holds authoritative state.
2. **Non-authoritative execution.** The Engine and the Workers hold only volatile state, so losing any of them loses no logical executor and no committed datum. A logical executor has no permanent physical machine: it runs on $W_i$ now and on $W_j$ after a failure. The Engine itself may be restarted on another machine.
3. **Bounded atomic commit.** However long a computation runs, the state change it causes is one Store transaction of bounded size and bounded cost (§5).
4. **The Engine is the only path to the Kernel.** Every change of the Kernel state is a Store transaction submitted by the Engine. The Engine does not control what Workers do. It controls how their results enter the Kernel.

There are three distinct bounds, not one:

| Object | Requirement |
|---|---|
| A step of an arbitrary machine (§1) | Local to that machine; no bound |
| A step of the Engine | Bounded control work (E4.5) |
| A Store transaction submitted by the Engine | Bounded key set and bounded atomic cost (E1.8, §5) |

Workers may compute for as long as they like; the Engine observes only their results.

### E0.3 (Discipline)

The model is mathematical throughout:
- programs are transition relations, not terms of a programming language, and there is no DSL;
- there is no shared memory except the Store, no instantaneous delivery and no global synchronous step.

Safety holds under every interleaving, every fault of §1, and every Worker and User program, with semantic safety conditional only on the specification check (E4.6). Progress needs explicit hypotheses (E7.5). The scope has four limits:
- deterministic safety under faults is claimed; a probability of failure is not;
- the Store's ACID contract is an assumption;
- the formal model is separate from the conformance of a real implementation (Rust, HTTP, a concrete database);
- there is one Engine, so multi-Engine coordination is out of scope (E2.1).

## 1. Distributed machine

### E1.1 (Machine)

A machine is

$$P=(X,\ x^0,\ \delta^{\tau},\ \delta^{\mathsf{snd}},\ \delta^{\mathsf{rcv}}),$$

with a local state space $X$, an initial state $x^0\in X$, and a program made of three relations. They have different types, so they are separate components, not one union:

$$\delta^{\tau}\subseteq X\times X,\qquad \delta^{\mathsf{snd}}\subseteq X\times(I\times\mathit{Msg})\times X,\qquad \delta^{\mathsf{rcv}}\subseteq X\times(I\times\mathit{Msg})\times X.$$

$\delta^\tau$ is local computation. $(x,(j,v),x')\in\delta^{\mathsf{snd}}$ means: in state $x$ the machine may send $v$ to $j$ and move to $x'$. $(x,(i,v),x')\in\delta^{\mathsf{rcv}}$ means: in state $x$ it may receive $v$ from $i$ and move to $x'$.

Every machine shares the same physical contract:
- it changes its own local state;
- it sends and receives messages;
- a fault loses its local state;
- it can restart from its initial state.

At this level there is no Engine, Worker or User. Those are programs (§2).

### E1.2 (Network)

A packet is $m=(i,j,v)$, with sender $i$, receiver $j$ and content $v$. The network state is a finite multiset $n$ of packets. Sending and receiving are separate reductions, so a successful send never implies a receipt. Any machine may send to any machine. Restrictions on who talks to whom belong to programs, not to this model.

### E1.3 (API)

An API of a machine is a set of request kinds it receives and response kinds it sends, with the reductions of its program that handle them. A call is

$$P_j[x]+N[n+(i,j,\mathit{req})]\ \to\ P_j[x']+N[n]\qquad\cdots\qquad P_j[y]+N[n']\ \to\ P_j[y']+N[n'+(j,i,\mathit{res})],$$

a receipt and, possibly much later, a send. Any number of steps of any machine and any faults may occur in between, so an API call is never atomic. An API is not a separate mathematical object. HTTP, RPC and streaming are ways to implement one.

### E1.4 (Faults)

Machine states are extended with $\bot$ (crashed), and $\mathit{inc}_i\in\mathbb N$ counts the restarts of machine $i$; the initial state is a function $x^0:\mathbb N\to X$ of the incarnation. The fault reductions are:

| Fault | Reduction |
|---|---|
| Crash of $i$ | $P_i[x]\to P_i[\bot]$ |
| Restart of $i$ | $P_i[\bot]\to P_i[x_i^0(\mathit{inc}_i+1)]$, with $\mathit{inc}_i:=\mathit{inc}_i+1$ |
| Loss | $N[n+m]\to N[n]$ |
| Duplication | $N[n+m]\to N[n+m+m]$ |

The initial state takes the incarnation number as a parameter, modelling a fresh process identity. A machine restarted on different hardware is the same machine $i$ at a new incarnation: no machine keeps state across a crash, so physical identity plays no role.

Delay and reordering are the absence of a step, since packets are unordered. For safety, a partition is a pattern of losses and delays. Connectivity enters only the liveness hypotheses (E7.5). A crashed machine takes no step. Packets it already sent stay in $n$, including Store requests, which may still be applied after it crashed. A crash cancels nothing.

### E1.5 (Store)

The Store $\sigma$ is a distinguished service that does not crash. Its state is a finite map

$$s:\mathit{Key}\rightharpoonup\mathit{Val}.$$

A transaction is

$$T=(R,\varphi,W),\qquad R\subseteq\mathit{Key}\text{ finite},\quad \varphi:(R\rightharpoonup\mathit{Val})\to\mathbb B,\quad W:\mathit{Key}\rightharpoonup\mathit{Val}\cup\{\mathsf{del}\}\text{ finite}.$$

It is applied as

$$s\xrightarrow{T}\begin{cases}s[W]&\text{if }\varphi(s|_R)\\ s&\text{otherwise}\end{cases},\qquad\text{returning }(s|_R,\ \varphi(s|_R)).$$

A read is a transaction with $W=\varnothing$. The access policy $\operatorname{Allowed}(i,T)$ is a predicate on the submitting machine and the transaction. A request $\mathsf{Req}(t,T)$ carries a tag $t$, and the response is $\mathsf{Resp}(t,\mathit{res})$. The Store reduction is

$$S[s]+N[n+(i,\sigma,\mathsf{Req}(t,T))]\ \to\ S[s']+N[n+(\sigma,i,\mathsf{Resp}(t,\mathit{res}))],$$

with $s'$ and $\mathit{res}$ as above if $\operatorname{Allowed}(i,T)$, and otherwise $s'=s$ and $\mathit{res}=\mathsf{denied}$. Sending the request, applying it, and receiving the response are three separate reductions. A response may be lost or duplicated, so a machine may never learn whether its transaction was applied.

**ACID contract.** The model assumes the Store's internal implementation and proves nothing about it:

| Property | In the model |
|---|---|
| Atomicity | A transaction is one reduction: all of $W$ or nothing |
| Consistency | Only the key-value constraints of the map. The Kernel's semantic consistency is not a Store property: the Engine proves it (E4.7) |
| Isolation | Reductions are interleaved one at a time, so concurrent transactions are serializable by construction |
| Durability | $\sigma$ does not crash; applied data survive every machine fault |

Replication of the Store is a later refinement. Objects are ordinary keys whose values may be large (E1.8, §5).

### E1.6 (Distributed machine system)

A distributed machine system is

$$\mathcal D=(P,\ \sigma,\ \operatorname{Allowed}),\qquad P=(P_i)_{i\in I},$$

with finitely many machines $P_i=(X_i,\delta_i,x_i^0)$. Its states are

$$d=(p,\ \mathit{inc},\ s,\ n),\qquad p_i\in X_i\cup\{\bot\},$$

that is, $D=(P,S,N)$ in context notation. The initial state is $d^0=((x_i^0(0))_i,\ 0,\ s^0,\ \varnothing)$. The reduction is the union

$$\to_{\mathcal D}\ =\ \bigcup_i\to_{P_i}\ \cup\ \to_{\mathsf{Store}}\ \cup\ \to_{\mathsf{Network}}\ \cup\ \to_{\mathsf{Fault}}.$$

Each part changes only what it names and preserves the rest:

| Reduction | Premise | Effect |
|---|---|---|
| Local$(i)$: $P_i[x]\to P_i[x']$ | $(x,x')\in\delta_i^\tau$ | |
| Send$(i,j,v)$: $P_i[x]+N[n]\to P_i[x']+N[n+(i,j,v)]$ | $(x,(j,v),x')\in\delta_i^{\mathsf{snd}}$ | |
| Receive$(i,j,v)$: $P_j[y]+N[n+(i,j,v)]\to P_j[y']+N[n]$ | $(y,(i,v),y')\in\delta_j^{\mathsf{rcv}}$ | |
| Store$(i,t,T)$ | E1.5 | Changes $s$ only if $\operatorname{Allowed}(i,T)$ |
| Loss, Duplication, Crash, Restart | E1.4 | |

A packet's sender is the machine that took the Send step. This models authenticated transport, which is runtime identity, not Kernel authority.

### E1.7 (Basic facts)

1. Only Store reductions change $s$, and only by a transaction with $\operatorname{Allowed}(i,T)$ for its sender $i$.
2. Every other reduction leaves $s$ unchanged; in particular $d\xrightarrow{\mathsf{Crash}_i}d'\implies s'=s$.
3. A transaction applied after its sender crashed is applied with its original condition. Conditions, not the sender being alive, protect correctness.

### E1.8 (Cost)

A cost model has three parts:
- $|v|$, the size of a value;
- $\operatorname{cost}(\tau)$, the control cost of a machine step;
- $\operatorname{Cost}_{\mathrm{atomic}}(T)=\sum_{k\in R\cup\operatorname{dom}W}|s(k)|+|W(k)|$, the atomic cost of a transaction.

A bounded key set $|R\cup\operatorname{dom}W|\le L$ is not enough for bounded atomic cost, since one key might hold the whole system. So the Engine also bounds the size of every value that a bounded transaction reads or writes ($|v|\le V_{\max}$), and keeps large data only in object values that commits name but never copy (§5).

## 2. The Entelia Runtime

### E2.1 (Instance)

The Entelia Runtime $\mathcal E$ is the distributed machine system with

$$I=\{E\}\sqcup W\sqcup U,$$

where $E$ is the Engine, $W$ the Workers and $U$ the Users. They are machines of E1.1, and only their programs differ:

| Role | Count | Program |
|---|---|---|
| Engine $E$ | One | $P_E$, defined in this specification (E4.5) |
| Worker $W_k$ | Any | Any program satisfying the Worker contract (§3); Workers need not share a program |
| User $U_l$ | Any | Any program at all; a person, a web client or another server |

The Runtime adds constraints that the general model of §1 does not have:

1. **One Engine.** $E$ is the only machine running $P_E$. After a crash it restarts at a new incarnation, possibly on other hardware, and resumes from the Store (E7.1). An Engine's logical uniqueness is separate from the permanence of a physical machine.
2. **One executor per Worker.** A Worker runs at most one attempt at a time (E3.2). A physical machine runs one role: the Engine or one Worker.
3. **Only the Engine writes the Store.**
   $$\operatorname{Allowed}(i,T)\iff i=E.$$
   Workers and Users do not read the Store either. They receive data through the Engine's API. Large Worker results are staged by the Engine (E5.3).
4. **The Engine is the only path to the Kernel.** The Engine's API is the only interface whose effects can reach the Kernel state. Users reach Entelia only through it.

The Runtime restricts what can change the Kernel, not who may talk to whom:

| Communication | Status |
|---|---|
| User ↔ Engine | The Entelia interface (§6) |
| Worker ↔ Engine | The execution protocol (§4) |
| Engine ↔ Store | Store requests (E1.5) |
| User → a Worker's own extension API; Worker → another Worker's extension API; Worker → external systems | Allowed; effects outside the Kernel, part of the Worker's environment $z$ (E3.1), outside Kernel history and restore |
| Worker or User → Store | Denied by $\operatorname{Allowed}$ |

**Why one Engine.** Several Engines would add competition between Engines, leader election and distributed control, none of which this verification needs. Workers still compute in parallel. Every Store transaction the Engine submits is conditional on what it read, so safety does not obviously rely on uniqueness. That is a remark, not a theorem here: multi-Engine models are outside the current roadmap.

### E2.2 (Data model)

Logical data and physical representation are separate.

**Logical data: the Engine's Kernel instance.** The payload monoid is
$$C_E=\mathit{Atom}\to\mathbb N,$$
multisets of atoms added pointwise. An atom is one of:
- an envelope header $\mathsf{hdr}(s,\alpha,\mathrm{cre})$;
- a lifted atom of private data $\mathsf{priv}(a)$, or of a field $\mathsf{field}(i,a)$;
- an opaque blob $\mathsf{blob}(b)$;
- a reference, a creation reference, a specification identifier or a name as data;
- a placeholder $\mathsf{ph}(\tau)$;
- a registry slot $\mathsf{reg}(n,j)$, whose multiplicity is the slot's value;
- a protocol constant.

The encoding is a fixed function, $\operatorname{enc}(s,\alpha,\mathrm{cre},b)=[\mathsf{hdr}(s,\alpha,\mathrm{cre})]+\mathsf{priv}(b)$, and it is injective. Substitution replaces top-level placeholders. The registry of name $n$ is read from five slots. No object identifier occurs in logical data. Occurrences and channels are named by identifiers $(\iota,n)$, registry names by $\mathbb N$.

**Physical values: what the Store holds.** A physical atom is an atom whose blobs are object identifiers. A physical value is a list of rows (atom, multiplicity), held inline or in a tree of immutable Store nodes. A physical record is a Kernel record over physical values.

**Resolution.** $\operatorname{resolve}_s$ maps a physical value to a logical one, replacing each object identifier by the object's content in $s$. It is a function of the Store. Two identifiers with equal content resolve to the same logical value, so the Kernel never sees identifiers. Decoding (E2.4) applies $\operatorname{resolve}_s$ to every record.

**Fresh identifiers.** Every identifier the Engine allocates is $(\iota,n)$: its incarnation and a sequence number, which starts at 1 in every incarnation. Incarnations never repeat (E1.4), so identifiers are unique without a Store counter. $(0,0)$ is the genesis version. A restart's incarnation number models a fresh process identity; an implementation obtains it, for example, by a conditional increment of a Store epoch before its first request.

This instance replaces, for the Engine, the K-A1 model $C=\mathbb N\to\mathbb N$, whose parts and residuals are not boundedly representable. Its model contract (injective $\operatorname{enc}$) is proved for every parameter choice. K-A1, a valid genesis for some parameter choice, is an Engine obligation (E-T1).

### E2.3 (Store layout)

| Keys | Values | Role |
|---|---|---|
| $\mathsf{head}$ | $(v,\eta)$ | Current version and generation |
| $\mathsf{pos}(n)$ | Version identifier | The ancestor of the head at depth $n$, for $n\le\mathit{depth}(\mathit{head})$ |
| $\mathsf{ver}(v)$ | $(\mathit{parent},\mathit{depth},\mathit{record},\mathit{idx},\mathit{objs},\mathit{origin},\mathit{job})$ | Immutable version: parent, journal length, physical record, root of the Indexer's cache, objects the record names, the attempt and job it came from |
| $\mathsf{node}(v,i)$ | Inner node, leaf of rows, or cache node | Immutable tree nodes of fixed depth, for large physical values and for the Indexer's cache. A node is named by the version $v$ whose commit wrote it and an index $i$, so a commit writes only fresh nodes |
| $\mathsf{att}(x)$ | $f(x)$ (E4.1) | Attempts, with their full context; immutable and never deleted |
| $\mathsf{ast}(x)$ | $\mathsf{active}\mid\mathsf{committed}\mid\mathsf{failed}\mid\mathsf{released}$ | Attempt status |
| $\mathsf{assoc}(\kappa)$ | $(l,p,\chi_p,\mathit{operator})$, or $\mathsf{closed}$ | Connection associations, with the User that opened them (E6.1); closing leaves a tombstone, so a connection never reopens |
| $\mathsf{obj}(o)$ | Blob, possibly large | Immutable objects |
| $\mathsf{stage}(o)$ | Attempt $x$ or connection $\kappa$ | Staging mark: $o$ is not yet published |
| $\mathsf{rc}(o)$ | Count | Reference count: versions naming $o$ plus unreleased attempts pinning it |

The Indexer's cache of a version (E4.3) maps fixed-width logical keys to bounded values:
- channel entries $e\mapsto(\text{owners},\text{allocating ref})$;
- message rows $(e,\pm,\mathit{mid})\mapsto\mathsf{msg}(o)$, one row per occurrence, which together represent the payloads;
- occurrence entries $a\mapsto(\Gamma\text{ atom},\ \nu_a,\ \#O_a)$;
- the index entries of E2.5.

The cache is persistent: a commit copies only the paths to changed entries, and unchanged nodes are shared between versions. It is a checked copy of the Kernel state, not its definition: decoding replays the records (E2.4).

**The $\mathsf{pos}$ invariant.** For every $n\le\mathit{depth}(\mathit{head})$, $\mathsf{pos}(n)$ is the head's ancestor at depth $n$. A commit at depth $n+1$ writes $\mathsf{pos}(n+1)$. A restore to depth $i$ leaves $\mathsf{pos}(1..i)$ untouched; entries above $i$ are meaningless until overwritten, and reads guard them by $n\le\mathit{depth}(\mathit{head})$. So the ancestor at any depth is one read, with no history traversal.

### E2.4 (Representation)

**Decoding.** The chain of $v$ follows parent pointers to the genesis version, checking that each version is one deeper than its parent and that only genesis has no record. With $\mathsf{head}=(v,\eta)$:

$$\operatorname{Decode}_K(s)=\bigl(\operatorname{replay}(J),\ J,\ \eta\bigr),\qquad J=\text{the records on the chain of }v,\text{ each resolved by }\operatorname{resolve}_s.$$

It is undefined if the head or its chain is malformed. The projection of a system state is $\pi_E(d)=\operatorname{Decode}_K(s)$. The genesis Store decodes to $k_0$.

**Invariants.** $S_{\mathrm{valid}}$ is the set of Store states satisfying:

1. The head decodes.
2. The $\mathsf{pos}$ invariant holds.
3. Objects:
   - every object a version or an unreleased attempt names exists;
   - versions list the objects their records name (requests included), and attempts the objects their contexts name;
   - every attempt record has a status;
   - staged objects exist and have reference count 0;
   - $\mathsf{rc}(o)$ equals the number of present keys referring to $o$ (versions naming it, unreleased attempts pinning it).
4. The Indexer's cache agrees with the decoded states it describes, a predicate supplied with the Indexer (E4.3).

Each Store transaction the Engine may submit is one of four kinds, each with a known effect on $\operatorname{Decode}_K$ (E4.7):
- a **commit** creates a version whose parent is the head and moves the head to it: a Kernel commit;
- a **restore** moves the head to $\mathsf{pos}(i)$ and increments $\eta$: a Kernel restore;
- an **attempt**, **association** or **collection** transaction changes only attempts, associations, reference counts, unreferenced objects or versions off the head's chain: $\operatorname{Decode}_K$ unchanged;
- a **staging** transaction adds an object no version names: $\operatorname{Decode}_K$ unchanged.

Reads change nothing.

### E2.5 (Indexes)

These are entries of the Indexer's cache. Every Kernel premise the Engine checks is answered by a bounded number of lookups, and each record updates the cache by a bounded amount.

| Index | Answers (Kernel) | Updated by |
|---|---|---|
| $\mathrm{cre}\mapsto a$ | $\operatorname{Live}(k,\mathrm{cre})$ (K2.3) | Provision, termination |
| $a\mapsto(\nu_a,\#O_a)$ | Data stamp; endpoint count (termination premise) | Every record where $a$ is the initiator or its $\Gamma(a)$ changes |
| $e\mapsto(\text{allocating ref},\text{control?})$ | $\operatorname{ChanAlloc}$, $\operatorname{Chan}$, $\operatorname{Ctl}$, $\operatorname{Protected}$ (K2.3, K4.2) | Records allocating or removing channels |
| $\mathrm{rq}\mapsto(\operatorname{RequestInfo},\text{outcome?})$ | $\operatorname{RequestInfo}$, $\operatorname{HasOutcome}$ (K2.4) | Request and resolving records |
| $g\mapsto(\text{subject},\alpha,\text{issuer},\text{attributed?},\text{revoked?})$ | $\operatorname{Issued}$, $\operatorname{IssuerOf}$, $\operatorname{Attributed}$, $\operatorname{Revoked}$, $\operatorname{GrantOK}$ (K2.5) | Issuance, provision, revocation |
| $\mathrm{cre}\mapsto\text{endorsed?}$ | $\operatorname{Trusted}$ (with $A_0$) | Endorsement |
| $n\mapsto R(n)$ | Root's registry (K4.3) | Publication, unpublication, registration, termination |

**Data stamp.** $\nu_a$ is the identifier of the version created by the last record where $a$ was the initiator or $\Gamma(a)$ changed. Version identifiers are unique across branches, so equal stamps mean the same data on the same lineage, even across a restore.

**Authority witnesses.** $\operatorname{Authorized}(k,\mathrm{cre},x)$ is an existential over unboundedly many held grants. A proposal names its witness grant $\mathit{gid}$, and the Engine checks $\operatorname{Held}(J,\mathrm{cre},\mathit{gid})\land\neg\operatorname{Revoked}(J,\mathit{gid})\land\operatorname{Permits}(\alpha,x)$ in bounded steps. A wrong witness only rejects the result.

## 3. Workers

### E3.1 (A Worker is an arbitrary program)

A Worker $W_k=(X_k,\delta_k,x_k^0)$ is a machine of §1. Workers need not share a program: one may run a Python agent, another a Rust Provider, another an external language model. A Worker may:
- call external APIs and expose its own;
- access files and networks;
- keep internal state and run for a long time;
- be nondeterministic and cause external side effects.

The Engine does not interpret a Worker's internal steps. It observes only the interface relation

$$c\xRightarrow{W_k}r\quad\text{or}\quad c\xRightarrow{W_k}\mathsf{fail},$$

meaning: after receiving $\mathsf{Execute}(x,c)$, some run of the Worker sends $\mathsf{Result}(x,r,\cdot)$, or $\mathsf{Fail}(x,\cdot)$; some runs send nothing. In Kernel terms this relation is an external effect (E0.1): no step of it is a Kernel transition, and its result enters the Kernel only through a commit the Engine checks. With the Worker's internal state and its external environment as $z$, the full behavior is $(c,z)\Rightarrow(r,z')$. $z$ may be changed by anything outside the Kernel, including Users or other Workers calling the Worker's own API. This abstracts the interface; it does not assume purity.

### E3.2 (Worker contract)

$\operatorname{WorkerContract}(W_k)$ constrains only the Worker's behavior towards the Engine. At the Engine interface a Worker's state is observed as

$$\mathsf{Idle}\ \sqcup\ \mathsf{Running}(x,c,z)\ \sqcup\ \mathsf{Completed}(x,r),$$

with the reductions

| Reduction | Kind |
|---|---|
| $\mathsf{Idle}\to\mathsf{Running}(x,c,z_0)$ | Receive $\mathsf{Execute}(x,c)$ from $E$ |
| $\mathsf{Running}(x,c,z)\to\mathsf{Running}(x,c,z')$ | Local, or any interaction outside the Kernel |
| $\mathsf{Running}(x,c,z)\to\mathsf{Completed}(x,r)$ | Local |
| $\mathsf{Completed}(x,r)\to\mathsf{Idle}$ | Send $\mathsf{Result}(x,r,\mathit{ev})$ to $E$ |
| $\mathsf{Running}(x,c,z)\to\mathsf{Idle}$ | Send $\mathsf{Fail}(x,\cdot)$ to $E$, or receive $\mathsf{Cancel}(x)$ |
| $\mathsf{Execute}$ received while not $\mathsf{Idle}$ | Discarded, or answered by $\mathsf{Busy}(x)$; the state is unchanged |

A Worker runs one attempt at a time and has no permanent link to any executor: after one attempt it may run an attempt of any other executor. It sends $\mathsf{Result}$ and $\mathsf{Fail}$ only to $E$; the contract says nothing of its other messages. In the job model (E0.1) the Worker performs the computation of $\mathsf{Done}(x)$ and may end its job by $\mathsf{Fail}(x)$; the Engine checks and applies both, and the Worker never writes the Store. Its survival is not assumed: the Engine can end or re-dispatch any job without it.

| Property | Required | How |
|---|---|---|
| Internal computation pure, deterministic or stateless | No | — |
| Termination in finite time | No | Not assumed for safety |
| No change to the Kernel state | Yes | Enforced: $\operatorname{Allowed}$ (E2.1) |
| A returned result satisfies the specification | Yes | Checked by the Engine, or trusted (E4.6) |
| A result is attributed to its attempt | Yes | Enforced: token, and sender equals the attempt's Worker (E4.3) |
| No logical output before commit | Yes | Enforced: only commit transactions write logical outputs |
| Duplicate $\mathsf{Execute}$ handled | Yes, for retry classes $\mathsf{keyed}$ and $\mathsf{never}$ | Worker contract (E3.3) |

"Stateless" means non-authoritative: a Worker holds no authoritative executor state, and its uncommitted result is disposable. Only the trusted mode of the specification check and the handling of duplicate $\mathsf{Execute}$ rest on the Worker. The rows marked "Enforced" hold for every program, including ones that break the contract.

### E3.3 (Jobs, dispatches and retry)

There are two identities (E0.1):
- a **logical job** $x$: the reference of a $\mathsf{Start}$ record. The job runs while its executor's private data is $\mathsf{Running}(b,x,c)$, and ends with $\mathsf{Done}(x)$ or $\mathsf{Fail}(x)$;
- a **physical dispatch** $(x,n)$: one sending of $\mathsf{Execute}(x,c)$ to a Worker $W_k$, recorded in the Store as $\mathsf{disp}(x,n)=k$. Only a Worker holding a dispatch of $x$ may answer for $x$.

A retry either keeps the job or replaces it:
- **Dispatch again.** The job is sent again, as $(x,n+1)$, to the same or another Worker. Job and observation stay the same, and no Kernel execution happens.
- **End and start anew.** $\mathsf{Fail}(x)$, then $\mathsf{Start}(x',c')$: a new job with a new observation.

Uniqueness has three parts:
- **Per executor.** At most one job runs: $\mathsf{Start}$ needs $\mathsf{Idle}$.
- **Per job, in one history.** $x$ ends at most once: $\mathsf{Done}(x)$ and $\mathsf{Fail}(x)$ both need $x$ running and both end it.
- **Not across a restore.** A restore to a point between $\mathsf{Start}(x)$ and its end makes $x$ running again, and it may end again in the new history. That is restore semantics, not a duplicate: the discarded end is not in the history.

A job of class $\mathsf{never}$ that has external effects must account for this in its Core protocol (E7.4).

The network may duplicate $\mathsf{Execute}(x,c)$, and a Worker that became $\mathsf{Idle}$ may receive a copy and run $x$ again. Each specification version declares a **retry class**:

| Class | Worker obligation | Engine may dispatch $x$ again, or end it and start anew |
|---|---|---|
| $\mathsf{free}$ | None (no external effect, or a read-only one) | Always |
| $\mathsf{keyed}$ | External effects idempotent under key $x$; repeated $\mathsf{Execute}(x)$ is one execution | Yes |
| $\mathsf{never}$ | Repeated $\mathsf{Execute}(x)$ is one execution; at most one execution per $x$ unless resolved | Only after the outcome of the earlier dispatches is resolved by its Core protocol |

**Engine recovery** preserves the logical state, running jobs included, and dispatches them again or ends them. **Worker recovery**, which handles external effects, duplicate execution and intermediate results, belongs to the Worker's contract (Core).

## 4. Execution protocol

### E4.1 (Attempts)

$$f(x)=(j,\ k,\ c,\ \mathit{objs}),\qquad \mathsf{ast}(x)\in\{\mathsf{active},\mathsf{committed},\mathsf{failed},\mathsf{released}\}.$$

$f(x)$ is immutable; the status is a separate key. An attempt goes from $\mathsf{active}$ to $\mathsf{committed}$ or $\mathsf{failed}$, then to $\mathsf{released}$ when it is collected. Its record is never deleted, so an attempt identifier is never created twice.

- $j=(\mathrm{cre}_a,\nu_a)$ is the job.
- $k$ is the Worker $W_k$ it was sent to.
- $c$ is the context, stored in full:
  - the version $v$ it was built from;
  - $a$'s envelope $(s,\alpha,\mathrm{cre}_a)$ with its physical private data;
  - the endpoint list: at most $B$ pairs $(p,\chi_p)$, with $p\in O_a$ and $\chi_p$ the allocating reference of $p$'s channel;
  - the window: rows (identifier, endpoint, atom, multiplicity) of the endpoints' payloads, at most $B$ in all.
- $\mathit{objs}$ are the objects the context names. The attempt pins them: their reference counts include it until it is released.

Since $c$ is stored and its objects are pinned, a restarted Engine retransmits exactly the same $\mathsf{Execute}(x,c)$ (the $\mathsf{resend}$ choice), and every object it names can still be fetched. The Worker fetches object contents through the Engine ($\mathsf{Fetch}$), which serves only objects of an active attempt of that Worker.

A context need not cover all of $a$'s view: the selected-input contract makes a partial view sound, since a result may not depend on unseen or absent values. Choosing the endpoints and rows is scheduling policy.

Several attempts per executor, or per job, are safe for the logical state: at most one result per job commits in the current history (E3.3). Limiting attempts is scheduling policy, or a retry-class obligation.

### E4.2 (Engine–Worker API)

| Message | Direction | Content |
|---|---|---|
| $\mathsf{Register}(\Sigma_k,\mathit{modes},\mathit{classes})$ / $\mathsf{Registered}$ | W→E / E→W | Supported specification versions, checking modes (E4.6), retry classes. Runtime registration only; logical Provider registration is a Root commit |
| $\mathsf{Execute}(x,c)$ | E→W | Attempt token and context |
| $\mathsf{Busy}(x)$ | W→E | The Worker is running another attempt |
| $\mathsf{Fetch}(x,o)$ / $\mathsf{Object}(x,o,b)$ | W→E / E→W | Content of an object in the context |
| $\mathsf{Put}(x,\ell,b)$ / $\mathsf{Staged}(x,\ell,o)$ | W→E / E→W | Large result content $b$ under a Worker label $\ell$; the Engine stages it and returns its identifier (E5.3) |
| $\mathsf{Result}(x,\hat r,\mathit{ev})$ | W→E | Proposal $\hat r$ (K1.5: placeholders, staged object identifiers, small inline values) and evidence: authority witnesses, and specification evidence if needed |
| $\mathsf{Fail}(x,\mathit{reason})$ | W→E | The Worker gives up |
| $\mathsf{Heartbeat}(x)$ | W→E | Liveness hint |
| $\mathsf{Cancel}(x)$ | E→W | Advisory; the attempt is already failed in the Store |
| $\mathsf{Outcome}(x,o)$ | E→W | $o\in\{\mathsf{committed},\mathsf{failed},\mathsf{unknown}\}$ |

Any message may be lost, duplicated, delayed or reordered.

### E4.3 (Validation and the Indexer)

The Engine splits validation between conditions it puts into its own transactions and checks it delegates to its **Indexer**: the component that keeps the cache of E2.5 and answers premises from it.

**Read plans.** An Indexer read plan is a function from the reads so far to the next keys to read, or to an answer. Each read is one read-only transaction of at most $L$ keys, and a plan takes at most $Q$ reads (`ConfBounded`). Reads happen at different times. Every read agrees with any later Store on the immutable keys (versions, nodes, objects, attempt records) that are still present, so a plan built from them stays meaningful. Everything else the answer depends on goes into the transaction's condition.

**The checks.** On $\mathsf{Result}(x,\hat r,\mathit{ev})$ from $W_k$, the Engine allocates the identifier $v'$ of the version it may create, then runs the validation plan for $v'$, which reads the attempt, the head and the cache entries it needs. It answers a commit plan only if:

1. **Current attempt.** $f(x)$ is active.
2. **Same data.** $a$ is live with its specification version, and its stamp $\nu_a$ equals the job's.
3. **Same endpoints.** Every endpoint in $\hat r$, including the endpoints named by the kind, is in the attempt's list, still owned by $a$, with allocating reference $\chi_p$.
4. **Inputs from the window, still present.** For each $p\in\operatorname{dom}V$: $V(p)\preceq\mathit{win}(p)$ and $h(\bar p)=u_p+V(p)$. Rows that arrived after the start are in $u_p$ and stay.
5. **Objects.** Every object identifier in $\hat r$ is staged for $x$, or already published.
6. **Kernel premises.** $\operatorname{GenAdm}$ and $\operatorname{AdmKind}$ hold on the decoded head, using the cache and the witnesses $\mathit{ev}$. The specification premise holds by E4.6.
7. **Bounded.** $\operatorname{Bounded}_B(\hat r)$ (E5.1).

**The commit plan** carries:
- the head $(v,\eta)$ it was checked against, and the depth;
- the physical record $(\eta,r,w,\gamma)$: instantiation, witness of $\operatorname{Realize}_{Op}$ with the remainders of check 4, and $\operatorname{RecOK}$ record;
- the job it commits (none for a commit of $\omega$);
- the objects the record names, with their reference counts as read;
- the staged objects it publishes;
- the cache root and the new cache nodes $(v',i)$.

The Engine turns it into $T_{\mathrm{commit}}$ (E4.4) itself. If there is no plan, the attempt fails.

**Read provenance.** The contracts are stated against where reads come from, not against agreement. A *history* $S$ is a set of valid Store states that agree on immutable keys (`Hist`); a plan's reads come from $S$ when each is the restriction of a state of $S$ (`ReadFrom`). In a run, the run's states form a history (`hist_run`, from `imm_agree`), and every read the Engine receives is a restriction of one of them (`readFrom_run`, from `Prov.VJ.trace`, which follows from the reductions alone, independently of the contracts). Agreement on immutable keys (`AgreeImm`) follows from provenance but is not evidence of it: the genesis Store agrees with almost every read.

**What the Indexer must guarantee** (`Engine/Obligations.lean`), for every history $S$ its reads came from. Conditions that must hold when a transaction applies are stated at the application state, which is in $S$; facts about what a plan describes hold at a state of $S$ the reads came from:
- `ValSound`: if the commit transaction of a plan applies, the result is valid and decodes to a Kernel commit of the decoded state. In the trusted mode this is required only for results the mode admits (E4.6);
- `ValWindow`: the plan commits the stored attempt's job and executor, names only the attempt's endpoints, and selects only window rows (checks 3–4);
- `ValStamp`: the job's stamp is the executor's stamp at the plan's base: the last version on the base's chain that the executor initiated or whose envelope for it changed (`StampOK`). So a job commits at most once along a chain (check 2);
- `ValFaithful`: the plan's record carries exactly the validated proposal;
- `BoundarySafe`: the Engine's own proposals for a connection are commits of $\omega$ on the connection's endpoint only, its kind's endpoints and channels included, and plain ordinary commits unless the association carries operator decisions; $\operatorname{admit}$ never gives one endpoint to two Users; and $\omega$ has no draft, so no Worker runs as $\omega$;
- `AllocSound`: $\operatorname{allocOK}(k,p,\chi)$ holds only when allocation $\chi$ of $p$'s channel is current in $k$; the Engine asks it before a User's commit and before delivery;
- `CtxSound`: a dispatch draft's context is committed data of the version it was read from, at a state of $S$: the executor's envelope, owned endpoints with their allocations, window rows present, the job's stamp; the objects it names are among the draft's objects. Whether those objects are still available is a current condition, not a historical one: the creation transaction checks their counts;
- `RestoreSound`: a restore target's transaction yields a Kernel restore, with $\operatorname{RecoveryAuthorized}$;
- `CacheFrame`, `GenesisValid`: on a valid Store, the cache invariant survives each auxiliary transaction kind of the Engine (attempt, staging, association, collection transactions; `Aux`), and the genesis Store is valid;
- `ValComplete`, `CtxComplete`: on a quiet Store, the plan's own reads (`runQ`) give a plan whose commit applies, when the Kernel admits the step with a bounded proposal covered by the attempt's context and a current stamp; or a draft whose objects are available. Recovery uses the same two contracts: a good result is not by itself an admissible commit, so admissibility, coverage, boundedness, evidence and object availability are hypotheses of E-T12, not a separate acceptance contract.

The trivial configuration, whose plans never answer, keeps every contract (`trivial_contracts`), so they are satisfiable; a useful Indexer must also keep the completeness contracts.

These obligations say what the Indexer's answers mean in Kernel terms. The Engine program never refers to $\operatorname{Decode}_K$ or to Kernel legality. Proving them for a concrete Indexer is the Reference Engine's task.

### E4.4 (The commit transaction)

$$T_{\mathrm{commit}}=(R,\varphi,W):$$

- $R$: $\mathsf{head}$, $\mathsf{ver}(v')$, $\mathsf{att}(x)$ and $\mathsf{ast}(x)$ (or $\mathsf{assoc}(\kappa)$ for a commit of $\omega$), the staging marks of the published objects, the reference counts of the named objects, and the new cache nodes;
- $\varphi$:
  - $\mathsf{head}=(v,\eta)$ as read;
  - $v'$ and the nodes $(v',i)$ are absent;
  - $\mathsf{ast}(x)=\mathsf{active}$, and $f(x)$ has the plan's job and the sender as its Worker; for a commit of $\omega$, $\mathsf{assoc}(\kappa)$ is present and of the sending User;
  - every published object is still staged for $x$ (or $\kappa$);
  - every reference count is as read, and at least 1 unless the object is published by this commit (a referenced object cannot be collected);
- $W$:
  - the new version $\mathsf{ver}(v')$ with parent $v$, depth $|J(v)|+1$, the physical record, the named objects, origin $x$ and job $j$;
  - $\mathsf{pos}(|J(v)|+1):=v'$ and $\mathsf{head}:=(v',\eta)$;
  - $\mathsf{ast}(x):=\mathsf{committed}$;
  - the staging marks removed and the reference counts incremented;
  - the plan's cache nodes, at $(v',i)$.

$v'$ is a fresh identifier $(\iota,n)$, allocated before validation. A commit of $\omega$ (E6.2) has no attempt; its published objects are staged for its connection. If $\varphi$ fails, validation restarts with a new $v'$.

Every commit and restore writes $\mathsf{head}$. So $\mathsf{head}=(v,\eta)$ at application implies that the whole represented state is the one validated: the transaction is applied to exactly the state its checks read. If $\varphi$ fails because another commit came first, the Engine re-reads and rebuilds the commit; the Worker's computation is not repeated.

The single head key serializes commits. That is inherent in the Kernel's totally ordered journal. Computation stays parallel, and only the bounded commit sections are ordered. A partitioned journal would need commutation of independent commits, a Kernel extension (K7.5).

### E4.5 (The Engine program $P_E$)

The Engine's program is defined exactly, as a machine of E1.1 (`engineMachine`). Its local state holds:
- its incarnation $\iota$ and a sequence number $n$, for fresh identifiers $(\iota,n)$ and request tags;
- pending requests: tag $\mapsto$ purpose, with the data needed to continue;
- an inbox and an outbox.

Nothing in it is authoritative. Its three relations are:

| Relation | Definition |
|---|---|
| $\delta_E^{\mathsf{rcv}}$ | Append the packet to the inbox |
| $\delta_E^{\mathsf{snd}}$ | Remove any one outbox entry and send it |
| $\delta_E^{\tau}$ | Either handle any one inbox entry, $x'=\operatorname{handle}(x,e)$, or make a scheduling choice, $x'=\operatorname{act}(x,\mathit{ch})$ |

$\operatorname{handle}$ and $\operatorname{act}$ are functions. The Engine's only nondeterminism is which entry it handles, which choice it makes, and which outbox entry it sends. A Store interaction is a request put in the outbox, sent, applied, and later a response handled. Other machines' steps and faults interleave between any two of these.

**Scheduling choices.**

| Choice | Effect |
|---|---|
| $\mathsf{dispatch}(a,k)$ | Start the dispatch read plan for $a$ |
| $\mathsf{resend}(x)$ | Read $f(x)$ and $\mathsf{ast}(x)$; if active, send $\mathsf{Execute}(x,c)$ again |
| $\mathsf{timeout}(x)$ | Read $f(x)$ and $\mathsf{ast}(x)$; if active, fail it |
| $\mathsf{deliver}(\kappa)$ | Read $\mathsf{assoc}(\kappa)$, then the outbox plan; send $\mathsf{Deliver}$ for each entry |
| $\mathsf{close}(\kappa)$ | Read $\mathsf{assoc}(\kappa)$; close it (tombstone) and send $\mathsf{Close}(\kappa)$ to its User |
| $\mathsf{recover}(t)$ | For a request whose response may be lost: drop its pending entry. For a commit, probe: read $\mathsf{ver}(v')$ and the origin's keys, and continue as for a commit that did not apply now |
| $\mathsf{collect}$ an object, a version or an attempt | E5.3 |

**Handling messages and responses.** Each purpose continues as follows.

| Purpose | On its response |
|---|---|
| Dispatch plan | Next read, or with a draft: allocate $x$, read the reference counts of its objects |
| Pin | Request the attempt creation: $f(x)$ and $\mathsf{ast}(x)$ absent, reference counts as read and at least 1; write $f(x)$, $\mathsf{ast}(x):=\mathsf{active}$, increment the counts |
| Create | If applied: read $f(x)$ back and send $\mathsf{Execute}(x,c)$ from the stored record |
| Fetch | If $f(x)$ is active, of this Worker, and names $o$: send $\mathsf{Object}$ |
| Stage | If applied: send $\mathsf{Staged}$ |
| Validation plan | Next read; or with a plan, request $T_{\mathrm{commit}}$; or fail the attempt |
| Commit | If applied, or $\mathsf{ver}(v')$ is present (an earlier copy applied): send $\mathsf{Outcome}(\mathsf{committed})$, or $\mathsf{Accepted}$ to a User. If not, and the origin may still commit (as read): validate again from the start; the Worker's computation is not repeated. Otherwise start a fail read, which reports the outcome |
| Fail read | If active, and of the sender: request "if active and of that Worker then $\mathsf{ast}(x):=\mathsf{failed}$". Otherwise send $\mathsf{Outcome}$ from the status to the sender: $\mathsf{unknown}$ if released or of another Worker |
| Fail | If applied: send $\mathsf{Cancel}$ and $\mathsf{Outcome}(\mathsf{failed})$ |
| User message | E6.1–E6.2 |
| Restore plan | Next read, or request $T_{\mathrm{restore}}$ (E7.3) |
| Collection | E5.3 |

The messages handled directly are:
- $\mathsf{Register}$, answered;
- $\mathsf{Result}$, which starts validation;
- $\mathsf{Fail}$ or $\mathsf{Busy}$, which start a fail read;
- $\mathsf{Fetch}$, $\mathsf{Put}$ (staging) and the User messages.

A response whose tag belongs to another incarnation, or has no pending purpose, is discarded.

**Bounded control work.** Every handler and choice does a bounded number of local operations, puts at most one Store request and a bounded number of messages in the outbox. Every request reads and writes at most $8+2L$ keys (E-T7). The exceptions are fetching and staging an object, whose cost grows with the object, outside any commit.

**Timeouts.** A timeout is a scheduling choice; clocks are not in the safety model. A restarted Engine needs no scan of active attempts:
- a live Worker's later messages name its attempt;
- any attempt can be timed out;
- a job can be dispatched again under its retry class.

**Requests of an earlier incarnation.** Requests sent before an Engine crash may be applied after the restart. Each is conditional on what it read, so it applies only if that is still the state.

### E4.6 (Checking the specification premise)

The Kernel assumes no decidability of $\leadsto_s$. Registration declares a mode per specification version:

- **Bounded checker:** a verified procedure deciding $(b,V)\leadsto_s(b',W,\kappa)$ in bounded steps on descriptors.
- **Checkable evidence:** a certificate in $\mathit{ev}$, verified in bounded steps.
- **Trusted:** results are accepted as conforming.

Refinement (E4.7) is a theorem for the first two modes, for every Worker program. For the third, it holds under the Worker contract that every accepted result satisfies $\leadsto_s$. In Lean the mode is a relation $\mathit{adm}$ on context, proposal and evidence: `ValSound` is required for admitted results, `Admitted` says every result a Worker sent to the Engine in the run is admitted for its attempt as stored now (a commit request may outlive the Engine incarnation that validated it, so admission is needed along the run, not only for results in flight), trivially for $\mathit{adm}=\top$ (`admitted_checked`), and `E_Trusted` derives it from contract-keeping, conforming Workers. Structural, authority, lifecycle and selected-input premises are always checked by the Engine, in every mode.

### E4.7 (Refinement)

For every reachable $d\to_{\mathcal E}d'$, $s\in S_{\mathrm{valid}}$ implies $s'\in S_{\mathrm{valid}}$, and

$$\pi_E(d')=\pi_E(d)\quad\lor\quad\pi_E(d)\to_K\pi_E(d').$$

Only the application of a commit transaction (E4.4, or a commit of $\omega$, E6.2) or of a restore transaction (E7.3) changes $\pi_E$: the first is one Kernel commit, the second one Kernel restore. Every step of every Worker and User, every fault, every other Engine step and every other transaction leaves $\operatorname{Decode}_K$ unchanged.

With K-A1 for $C_E$ and K-C3, every reachable state projects to a valid Kernel state. Executions overlap in real time, and their effects are serialized by the Store's application order. This is logical serializability of commits, not a claim of exactly-once external effects.

## 5. Bounded atomic commit

### E5.1 (Bounded proposals)

Computation happens outside any transaction, with no Store lock held:

$$T_{\mathrm{execution}}=T_{\mathrm{compute}}+T_{\mathrm{commit}}.$$

A count of endpoints is not enough, since one endpoint may carry many messages. Boundedness is counted in rows, the units the Store changes. A physical proposal $\hat r$ is **bounded**, $\operatorname{Bounded}_B(\hat r)$ (`BoundedP`), when:
- it has at most $B$ selected inputs and outputs;
- every value in it is inline, with no tree;
- its values have at most $B$ rows in all.

Each row names at most a bounded number of objects, and object contents are never copied into a commit.

Two kinds change rows that the proposal does not list:
- **Close** selects exactly the current contents of both directions (K5.3). So a bounded close is one whose channel holds at most $B$ rows. A fuller channel is drained by ordinary executions first.
- **Termination** absorbs the control link's remaining payload, and removes every registry entry naming the terminated executor (K5.4). The Engine realizes a termination only when both are at most $B$ rows. Root drains the control link and unpublishes the executor's names in earlier commits.

The Kernel allows commits of any size, and the Engine realizes the bounded ones:

$$\operatorname{Adm}_K(k,r)\ \land\ \operatorname{Bounded}_B(\hat r)\ \land\ \operatorname{resolve}(\hat r)=r\implies\operatorname{Realizable}_E(k,r)\qquad(\text{E-T5}).$$

A specification that needs more uses several executions. Safety (E4.7) is unaffected: an unbounded proposal is simply not committed.

### E5.2 (Bounds per commit)

For a bounded proposal:
- every Kernel operation's witness has at most $2B+c_{\mathrm{op}}$ steps, each changing a bounded number of rows;
- each changed cache entry copies at most a fixed number of nodes;
- the plan's cache writes, named objects and staged objects number at most $L$; its record has a proposal bounded by $L$ rows and at most $L$ witness steps; each cache node has at most $L$ entries; a draft's context at most $L$ endpoints and rows (`ConfBounded`).

So every transaction the Engine requests reads and writes at most

$$8+2L\ \text{keys}\qquad(\text{E-T7}),$$

independent of the computation's duration, the size of the state or journal, and the size of any object. With values of bounded size ($V_{\max}$, records of a bounded proposal included), the atomic cost is bounded by $(8+2L)\cdot V_{\max}$. Fixed-size commit means bounded work in the atomic section, not a constant duration.

### E5.3 (Objects by reference)

| Datum | Representation |
|---|---|
| Private data $b$ | Rows naming objects; large data, such as Root's registry, as a tree of nodes (E2.2) |
| Message, output value | An object, referenced by a message row |
| Journal record | Descriptors of $r$, $w$, $\gamma$; bounded size |
| Large result | Sent to the Engine by $\mathsf{Put}$, staged, then published by the commit |

**Life cycle of an object.**
1. **Stage.** On $\mathsf{Put}(x,\ell,b)$ from $W_k$, the Engine allocates $o$ and requests: if $\mathsf{ast}(x)=\mathsf{active}$ and $f(x)$ is of $W_k$, and $o$ has no object, mark or count, write $\mathsf{obj}(o):=b$ and $\mathsf{stage}(o):=x$. For a User's input, the mark names the connection $\kappa$, and the condition is that $\kappa$ is the sending User's. Its cost grows with the object, but it is not a commit.
2. **Publish.** A commit requires $\mathsf{stage}(o)$ to name its origin ($\varphi$). It removes the mark and increments $\mathsf{rc}(o)$, as every version that names an object does.
3. **Pin.** Creating an attempt increments the reference counts of the objects its context names; each must be at least 1 as read, so only referenced objects are pinned. A commit that names an unstaged object requires the same.
4. **Collect**, by scheduling choice, each with a read and then a conditional transaction:
   - an **object** with reference count 0 is deleted if its mark is stale (its attempt is no longer active, or its connection is closed), or if it is unstaged;
   - a **version** is deleted if it is not an ancestor of the head: deeper than the head, or not at $\mathsf{pos}$ of its depth. The condition re-reads the head, the head's version, $\mathsf{pos}$ and the version itself, and checks all of it: the version's depth and objects are those read, and the head's depth or $\mathsf{pos}$ shows it off the chain. The reference counts of exactly its objects are decremented. Versions on the head's chain are never collected, since the journal is part of the Kernel state;
   - a **finished attempt** ($\mathsf{committed}$ or $\mathsf{failed}$) is released, unpinning exactly its objects (the condition checks the counts named are those of the stored record). Its record stays.

   Each collection condition checks everything the transaction relies on, so its effect on the representation invariants follows from the condition alone. Likewise, attempt creation checks that the counts it raises are exactly the attempt's objects.

**Obligations.**
- **Durability before visibility.** A version names only objects present when it is created: $\varphi$ checks them, and nothing deletes a referenced object.
- **Invisibility of uncommitted data.** An object named by no version reachable from the head affects neither $\pi_E$ nor any context, since contexts are built only from committed versions.
- **No collection race.** Pinning and collection both read $\mathsf{rc}(o)$, and are evaluated serializably. A pin requires a count of at least 1 and collection a count of 0, so an object is either collected before the pin, which then fails $\varphi$, or pinned, after which collection's condition fails. Publishing a staged object reads its mark, which collection removes, so the same holds.
- **Validity.** Objects named by the head's chain are retained, so every prefix stays restorable.
- **Leaks.** Tree nodes and released attempt records are not collected, and an attempt whose Worker died stays until it is timed out. These cost space, not safety.

## 6. Users and the boundary

### E6.1 (Engine–User API)

| Message | Direction | Content |
|---|---|---|
| $\mathsf{Open}(\mathit{cred})$ / $\mathsf{Opened}(\kappa)$ | U→E / E→U | Opens connection $\kappa$ |
| $\mathsf{Send}(\kappa,\mathit{seq},m)$ / $\mathsf{Accepted}(\kappa,\mathit{seq})$ | U→E / E→U | Input $m$ with a per-connection sequence number |
| $\mathsf{Deliver}(\kappa,\mathit{seq},m)$ / $\mathsf{Ack}(\kappa,\mathit{seq})$ | E→U / U→E | Output, delivered at least once |
| $\mathsf{Close}(\kappa)$ | either | Ends the connection |

A User is any program that can use this API; safety holds against every User program. A physical connection is not a logical channel.

**Association.** On $\mathsf{Open}(\mathit{cred})$ from User $l$, the policy parameter $\operatorname{admit}(l,\mathit{cred})$ gives an endpoint $p$ of $\omega$, its allocating reference, and whether the connection may carry operator decisions. Core instantiates it with authentication and Sessions. The Engine records
$$\mathsf{assoc}(\kappa)=(l,p,\chi_p,\mathit{operator})$$
for a fresh $\kappa$. Closing writes a tombstone; the key is never deleted, so a delayed copy of the opening transaction cannot reopen it.

**Access.** $\mathsf{Send}$, $\mathsf{Ack}$, $\mathsf{Close}$ and restore requests on $\kappa$ are accepted only from the User recorded in $\mathsf{assoc}(\kappa)$. The sender is authenticated by transport (E1.6). Another User that names $\kappa$ is ignored. Every validation started for a connection carries an association of the sending User (`E_UserIso`).

Associations are in the Store, so a connection survives an Engine restart: the same User continues with the same association.

### E6.2 (The boundary executor)

$\omega$ is an ordinary Kernel executor whose computations are bounded and run inside Engine reductions; each result is validated by E4.3 and committed by E4.4.

- **Input.** On $\mathsf{Send}(\kappa,\mathit{seq},m)$ from the associated User, the Engine stages $m$ as an object for $\kappa$. It then validates the proposal $\operatorname{omegaIn}(\mathsf{assoc}(\kappa),\mathit{seq},o)$ and commits it: an ordinary commit of $\omega$ that writes the message to $p$ if $\mathit{seq}$ is new for $\kappa$ (recorded in $b_\omega$). An operator decision is an $\mathsf{issue}$, $\mathsf{revoke}$ or request commit of $\omega$ under $A_0$ (K2.5, K4.1).
- **Output.** A commit of $\omega$ selects at most $B$ rows from associated endpoints and appends them to an outbox in $b_\omega$, with sequence numbers per connection.
- **Delivery.** $\mathsf{Deliver}$ sends one outbox entry and changes nothing. On $\mathsf{Ack}$, a commit removes that entry.

Delivery is at least once and survives Engine crashes, because the outbox is committed data; the User deduplicates by $\mathit{seq}$. The boundary contract (`BoundaryContracts`) is stated against the boundary's outbox view $\mathit{outbox}(k,p)$: each entry the outbox plan answers is an entry of the connection's endpoint in the decoded state of a Store state its reads came from (`OutSound`). Deduplicating input by $\mathit{seq}$ is the boundary specification's ($\omega$) and the User's business; no Engine theorem rests on it, and after a restore an input whose commit was discarded may legitimately be committed again in the new branch. Every $\mathsf{Deliver}$ to a User then carries an entry of one of its own connections (`E_UserOut`). All external I/O through Entelia is a sequence of $\omega$ commits, so it follows the Kernel's rules for data, authority and history. A User receives no Kernel data except what is delivered from its associated endpoint.

### E6.3 (Reaching managed executors)

Binding excludes $\omega$ (K4.5): binding uses both parties' control links, and $\omega$ has none. External traffic reaches a managed executor $b$ through a connector, with existing operations:

1. $\omega$ requests from $\rho$ the provision of a connector $g$ with a service link. In K3.3's case $p=\rho\ne a$, the service endpoint is transferred to $\omega$ over the boundary link.
2. $g$ requests a binding to $b$'s registration (K4.5).
3. $g$ transfers its endpoint of the bound channel to $\omega$ over the service link (K5.2).

$\omega$ then holds a direct channel to $b$. Core defines the connector specification.

## 7. Faults and recovery

### E7.1 (Machine faults)

- **Engine crash.** $(s,z)\to(s,\bot)$: the local state is lost. Running jobs are in the Kernel state, dispatches and associations in the Store. The Engine restarts at a new incarnation, possibly on other hardware, as $(s,\operatorname{init}(s))$ with an empty local state. A live Worker's later result is checked as usual: it applies only if its job is still running and the Worker holds a dispatch of it. A running job with no live Worker is dispatched again or ended by $\mathsf{Fail}$. Requests the crashed incarnation already sent may still be applied, and their conditions make that safe (E1.7).
- **Worker crash.** The computation is lost, and the job stays running. The Engine dispatches it again, on any compatible Worker under its retry class (E3.3), from the observation $c$ stored in $\mathsf{Running}$, or ends it by $\mathsf{Fail}$. Intermediate computation state is neither recovered nor needed.
- **Uncertain transaction.** If a response is lost, the Engine reads the Kernel state. $\mathsf{Start}(x)$ applied exactly when the executor is $\mathsf{Running}(\cdot,x,\cdot)$ or its journal has $x$, because $x$ is the reference the Engine computed before submitting. $\mathsf{Done}(x)$ or $\mathsf{Fail}(x)$ applied exactly when the journal holds an end of $x$. A repeated transaction cannot apply twice, because its condition names the token it read.
- **Partition.** A Worker cut off from the Engine cannot affect the Store. Its messages, if delivered later, are judged by the Kernel state (is $x$ running?) and the dispatch records.

Every fault leaves $s$ unchanged (E1.7).

### E7.2 (Restore is data restore)

A restore is the Kernel restore (K7.2). $\mathsf{Running}$ is data, so a restore also restores which jobs run. It does not resurrect or cancel computations, and the general rules apply afterwards:

- **$x$ is running and a Worker of $x$ answers.** The result is checked at the restored state and applies by $\mathsf{Done}(x)$ when $\operatorname{chk}$ accepts it there.
- **The Worker is lost, or the result does not pass.** The Engine dispatches $x$ again or ends it by $\mathsf{Fail}(x)$.
- **The result's $\mathsf{Start}$ is not in the restored history.** No executor is $\mathsf{Running}(\cdot,x,\cdot)$, so the result is refused. A new $\mathsf{Start}$ at the same journal position has another generation, and so another reference: a match is never accidental.

There is no special rule for running computations and no generation check. Validity comes from the job reference, and external effects are not undone (E7.4).

### E7.3 (Restore transaction)

On an operator request to restore the prefix of length $i$:

$$T_{\mathrm{restore}}=(\{\mathsf{head},\mathsf{pos}(i),\mathsf{ver}(t),\mathsf{assoc}(\kappa)\},\ \varphi,\ \{\mathsf{head}:=(t,\eta+1)\}),$$

where $t=\mathsf{pos}(i)$ as read. $\varphi$ requires the head as read, $\mathsf{pos}(i)=t$, $\mathsf{ver}(t)$ present, and $\mathsf{assoc}(\kappa)$ an operator connection of the requesting User. The Indexer's restore plan has checked $i\le\mathit{depth}(\mathit{head})$ and $\operatorname{RecoveryAuthorized}(J,i)$ (a bounded policy parameter, E9.2), as `RestoreSound` requires. The version at $\mathsf{pos}(i)$ is the head's ancestor at depth $i$ by the $\mathsf{pos}$ invariant, so it is a prefix of the current journal, found without traversal. This projects to the Kernel restore (K7.2).

Nothing else is iterated:
- associations whose endpoint was allocated in the discarded branch fail their allocation check;
- the outbox is restored with $b_\omega$, and outputs already delivered from the discarded branch carry their generation (K7.4);
- discarded versions become unreachable and are collected.

New version identifiers never repeat, so a new version at depth $i+1$ is distinct from the discarded one.

### E7.4 (External effects)

For external Worker or Tool behavior, the environment $z$ and its transitions are modeled separately, including effects reached through Workers' own APIs. Engine recovery and Kernel restore return logical data, not $z$. If a retry may repeat an external action, the job's retry class and its Core protocol decide. Recovery never asserts exactly-once execution or undoes an irreversible action. The closed-world recovery theorem excludes external side effects.

### E7.5 (Conditional recovery)

Safety holds under every fault. Resuming execution needs explicit hypotheses, and recovery is logical: it resumes the executor's committed data, never a computation or an external effect.

**Recovery is possible (E-T12).** From a reachable state, possibly after faults (the Engine may be crashed, attempts lost), suppose that executor $a$ is live in the decoded state, a Worker is up and idle, the Indexer is complete (`CtxComplete`, `ValComplete`), and for the draft the Indexer gives on the current Store the Worker would answer with a result whose commit is admissible there: stamp current, covered by the context, bounded, with acceptable evidence. Then some run of the Runtime commits a new record of $a$. The run restarts the Engine if needed, dispatches $a$ to the Worker, and follows the plans to the commit.

**Eventual progress under fairness** is a stronger, separate obligation, not yet stated in Lean. Every fair run must commit. Its hypotheses must include Engine fairness: queued messages are sent, received entries are handled, and no request whose response is in flight is dropped by $\mathsf{recover}$. They must also isolate $a$: no other commit keeps its stamp stale, and plans read a quiet Store. Without these, an Engine that only dispatches and never sends keeps every other hypothesis and never commits.

Worker computation stays arbitrary: the Engine assumes nothing of it beyond the answer it needs. No recovery theorem asserts exactly-once execution or undoes an external effect (E7.4).

## 8. Verification

### E8.1 (Order)

| Step | Subject |
|---|---|
| 1 | General-purpose machine (E1.1) |
| 2 | Network and communication reductions; APIs (E1.2, E1.3) |
| 3 | Faults and restart (E1.4) |
| 4 | ACID Store (E1.5) |
| 5 | Distributed machine system (E1.6, E1.7) |
| 6 | Worker semantics and contract (§3) |
| 7 | Engine program and its Store representation (E2.2–E2.5, §4) |
| 8 | Users and the Engine–User API (§6) |
| 9 | The composed Runtime (E2.1) |
| 10 | Kernel refinement, atomicity, bounded commit, recovery (E4.7, §5, §7) |

The Lean specification (`lean/Entelia/Engine/`), by dependency:

| Module | Contents |
|---|---|
| `Machine` | Machine, packets, Store transactions, system, reduction `Step`; basic facts (E1.7) |
| `Data` | The Engine's Kernel instance: atoms, $C_E$, $\operatorname{enc}$ (injective), registry, protocol messages; physical values |
| `Store` | Keys, values, attempts, associations, versions, messages, machine identifiers |
| `Representation` | $\operatorname{resolve}$, chains, $\operatorname{Decode}_K$, $S_{\mathrm{valid}}$, the genesis Store (decodes to $k_0$) |
| `Runtime` | Indexer interface, Engine state, transactions, $\operatorname{handle}$, $\operatorname{act}$, the Engine machine, the Runtime system |
| `Worker` | Worker contract, trusted-mode conformance, answering Workers, a contract-keeping Worker |
| `Obligations` | Stamps, Indexer contracts, completeness and acceptance, bounded proposals, traces and runs, E-T1 … E-T12, User isolation, trusted mode, `SafeRuntime` and the main implication `E_Main` |
| `Witness` | A concrete run: an Engine request reaches the Store and is answered; the contracts are satisfiable |
| `Proofs` | Obligations that are invariants of the Engine program: User isolation |
| `Bounds` | Bounded commit (E-T7): bounds per transaction kind and the system invariant |
| `Protocol` | Attempt records are immutable (`att_mono`); every $\mathsf{Execute}$ carries its stored attempt's context (`e_T3_execute`) |
| `Origin` | Every version from attempt $x$ answers a $\mathsf{Result}(x)$ that $x$'s Worker sent earlier in the run (`e_T3_origin`); E-T3 whole (`e_T3`) |
| `Fresh` | Versions and objects, the deletable keys, are never written again with another value: their identifiers are fresh `(ι, seq)` of the Engine's incarnation (`FJ.trace`, `fid_agree`), the base of read agreement (`AgreeImm`) for E-T4 |
| `Agree` | Attempt records and tree nodes never change once present (`raw_mono`); all Store states of a run agree on immutable keys (`imm_agree`), so every read taken in a run satisfies `AgreeImm` against the run's last Store (`agreeImm_of_run`) |
| `Frame` | Decoding reads only the head, the head chain's versions, tree nodes and the objects the chain names (`decode_keep`, `headChain_keep`) |
| `Valid` | Every auxiliary transaction (read, staging, failure, connection, close, object/version/attempt collection, create given the context's objects) keeps `S_valid` and leaves the decoded Kernel state unchanged (`valid_*`) |
| `Safety` | Only the Engine's built transactions change the Store (`built_change`, `built_invariant`); at most one version per attempt (`e_T10_attempt`) |
| `Prov` | Provenance along a run (`VJ.trace`): every transaction the Engine requests is a commit of a plan answered on reads of the run, a restore, a create from a draft so answered, or an auxiliary transaction; every read the Engine received is restricted from a Store state of the run; every $\mathsf{Deliver}$ is an outbox entry so answered |
| `Refine` | Every step keeps $S_{\mathrm{valid}}$ and projects to at most one Kernel step (`e_T4`); every reachable Store is valid (`e_T6`) and, with K-A1, decodes to a valid Kernel state (`e_T4_valid`) |
| `Input` | A commit leaves the payload of every endpoint its witness does not mention (`e_T11`) |
| `NoDup` | Along the head's chain no job commits twice (`JJ.trace`, `e_T10`) |
| `Main` | `SafeRuntime` under the contracts (`safeRuntime`) and the main implication (`e_Main`) |
| `Trusted` | Contract-keeping, conforming Workers make every result in flight admitted (`e_Trusted`) |
| `UserOut` | Every $\mathsf{Deliver}$ to a User carries an outbox entry of its own connection (`e_UserOut`) |
| `Record` | A version's record carries the proposal its attempt's Worker sent (`e_T3_record`) |
| `Index/Know` | Indexer bottom layer: what reads say (`know`), provenance of known values (`know_from`), round-based read plans (`rounds`, `rounds_bounded`), their honest runs (`runQ_rounds`, `honest_has`) |
| `Index/Trie` | The cache as a persistent radix trie of fanout $F$ and depth $D$ in tree nodes: lookup (`tget`), path-copying update (`tput`, `tputs`), the updated code and every other code after an update (`tget_put_same`, `tget_put_other`, `tputs_rep`), lookups through agreeing getters (`tget_agree`, `tget_mono`) |
| `Index/Cache` | The cache invariant for a reference index $BI$ of physical journals (`CacheOK`); it survives every auxiliary transaction (`cacheFrame`), a move of the head to an ancestor (`cacheOK_prefix`) and a commit whose trie is right (`cacheOK_extend`); the genesis Store with an initial cache is valid (`genesis_valid_gen`, `initCache`, `genesis_cacheOK`) |
| `Index/Lookup` | Lookups at the head: one plan's lookups describe one state of the history (`lk_snapshot`), the application state when its head is the head read (`lk_at`); honest runs find them in $D+3$ rounds (`lk_honest`) |
| `Index/Write` | A commit's cache writes: the Store's nodes after the commit (`nget_txCommit`); a batch computed on the reads is the Store's batch, and represents the updated map (`tputs_plan`); with the Store's nodes on the updated paths the plan's batch is the Store's (`tputs_known`) |
| `Index/Codec` | Index entries in cache leaves, with a round-trip law (`Codec.decode_encode`) |
| `Genesis` | A parameter choice satisfying K-A1 (`e_T1_model`) |
| `Live` | Bounded realizability (`e_T5`, `e_T5_dispatch`): runs built from Store round trips, read-plan loops, Worker steps and Engine restarts; cache nodes accompany written versions (`NV.trace`); a reachable Store holds finitely many keys (`reach_supp`) |

Every definition builds with no `sorry` and no axiom beyond `propext` and `Quot.sound`.

### E8.2 (Obligations)

Stated in `Obligations.lean` for configuration $C$, Workers $W$, Users $U$ and Kernel parameters. "Proved" means proved for every instance.

| ID | Theorem | Status |
|---|---|---|
| E-T1 | Model validity: the Engine's Kernel instance satisfies the model contract (injective $\operatorname{enc}$); given two distinct specification identifiers and an authority value, some parameter choice satisfies K-A1. | Proved (`e_T1`; `e_T1_model`: specifications that admit every step, $\omega$ and $\rho$ on the boundary channel) |
| E-T2 | State ownership: every step leaves the Store unchanged or applies a transaction the Engine requested. | Proved (`e_T2`) |
| E-T3 | Protocol soundness and context integrity: a version from attempt $x$ answers a $\mathsf{Result}(x)$ sent by $x$'s Worker, and under the contracts its record carries that Result's proposal (`E_T3_record`, by `ValFaithful`); every $\mathsf{Execute}$ in flight carries its attempt's stored context; plans select only window rows (`ValWindow`); contexts are committed data (`CtxSound`). | Proved (`e_T3`, `e_T3_record`): `e_T3_origin` (a trace invariant: pending validations and commits, inbox Results and queued commit transactions all name an origin backed by a sent Result; an applied commit finds the attempt of that Worker) and `e_T3_execute` |
| E-T4 | Kernel refinement: every step keeps $S_{\mathrm{valid}}$ and projects to no Kernel step or to one; with K-A1 and K-C3, every reachable Store decodes to a valid Kernel state. | Proved, under `Contracts` and `Admitted` (`e_T4`, `e_T4_valid`): every request is backed by reads of the run (`VJ.trace`), which agree with the Store where the transaction applies (`agreeImm_of_run`), so the contracts apply |
| E-T5 | Bounded realizability, in two parts: a live executor whose Worker is up gets an active attempt (`E_T5_dispatch`, under `CtxComplete`); a Kernel commit with a bounded proposal, from an active attempt whose context covers it and whose stamp is current, is realized by a run in which the attempt's Worker answers with it (`E_T5`, under `ValComplete`). | Proved (`e_T5_dispatch`, also under `CtxSound`, which makes the job $a$'s and the counts to pin at least 1; `e_T5`): the Engine restarts so that its new identifiers are unused, then the run follows the plans on the unchanged Store |
| E-T6 | Atomic commit: every reachable Store is valid; no Store state represents a partial commit. | Proved, under `Contracts` and `Admitted` (`e_T6`) |
| E-T7 | Bounded commit: every transaction the Engine requests reads and writes at most $8+2L$ keys (under `ConfBounded`). | Proved (`e_T7`): a system invariant over the Store, the Engine's state and the network, kept by every step and fault |
| E-T8 | Fault isolation: every fault leaves the Store unchanged. | Proved (`e_T8`) |
| E-T9 | Machine replacement: a crashed Engine restarts at a new incarnation with every datum in the Store. | Proved (`e_T9`) |
| E-T10 | Recovery safety: at most one version per attempt; along the head's chain, no job commits twice (E3.3). | First part proved (`e_T10_attempt`, for every configuration, with no contract); second part proved, under `Contracts` and `Admitted` (`e_T10`): every chain the Store defines has distinct jobs, kept by `FaithfulPlan` and `StampPlan` (`JJ.trace`) |
| E-T11 | Input preservation: a commit leaves the payload of every endpoint its witness does not mention; on an endpoint it reads once, `read p u v`, it finds `u + v` and leaves exactly `u`, so rows that arrived during execution and were not selected stay. | Proved (`e_T11`: `commit_payload`, `commit_read`) |
| E-T12 | Conditional recovery, as a possibility (E7.5): from a reachable state, possibly with a crashed Engine, where an executor is live, a Worker is up and idle and would answer with an admissible result for the Indexer's draft, some run commits a new record of the executor. Eventual progress under fairness is a separate, stronger obligation, not yet stated. | Proved (`e_T12`, under `Contracts`, `CtxComplete`, `ValComplete`): restart, dispatch (`dispatch_run`), then E-T5 |
| User isolation | Every validation for a connection carries an association of the sending User (E6.1); every $\mathsf{Deliver}$ to a User carries an outbox entry of its own connection (`E_UserOut`, under `BoundaryContracts`). | Proved: `e_UserIso` (a local invariant of the Engine via `machine_invariant`) and `e_UserOut` |
| Trusted mode | Contract-keeping, conforming Workers make every result in flight admitted (`E_Trusted`); in the checked modes it holds trivially. | Proved (`admitted_checked`, `e_Trusted`) |
| Main | `E_Main`: under `Contracts` and `Admitted`, $\operatorname{WorkerContracts}(W)\Rightarrow\operatorname{SafeRuntime}$: only the Engine changes the Store, every reachable Store is valid, every step projects to at most one Kernel step, and no job commits twice. | Proved (`e_Main`, from `e_T2`, `e_T3`, `e_T4`, `e_T6`, `e_T10`) |

Also proved: the genesis Store decodes to $k_0$ (`decode_genesis`); a Store invariant preserved by Engine transactions holds forever (`store_invariant`); a contract-keeping Worker exists (`simpleWorker_contract`); the Indexer contracts are satisfiable (`trivial_contracts`, `trivial_outSound`).

**What remains.** Every protocol step, fault and contract of this document has a Lean definition, and every obligation is proved for every instance. Open:
- the abstract Engine semantics of §10, with its obligations A-T1 … A-T9 and its witness runs, which is the current plan (E10.8);
- the concrete, non-degenerate Indexer, now part of the implementation refinement (E10.7). Its bottom layer is built and proved (`Index/`, below). It is not extended for now;
- eventual progress under fairness (E7.5).

An independent review found that the earlier contracts were stated over every valid Store that agrees with a plan's reads. Genesis qualified, so `CtxSound` and `OutSound` allowed only genesis data, and `Accepts` contradicted the other contracts. The contracts now rest on read provenance, and `Accepts` is gone. A duplicated staging transaction for a User's input may re-stage an object after it was collected; it is collected again once the connection closes (space, not safety).

**The Indexer's bottom layer** (`Index/`). The runtime Indexer never replays the journal. The reference index $BI(J)$ of a physical journal is a mathematical function. The cache invariant `CacheOK` states that the trie of each version on the head's chain represents $BI$ of that version's journal. A plan reads the head, the head version and $D+1$ trie nodes per lookup, in $D+3$ rounds of at most $2+n(D+1)$ keys for $n$ lookups. A commit writes $D+1$ fresh nodes per changed entry and shares every other node. Processing is bounded the same way: each lookup and each update walks one path of $D+1$ nodes of at most $F$ children, independent of the journal's length. Two facts follow from the Store's keys and constrain the restricted instance:
- *A fixed key width.* Cache nodes are immutable and named by the version that wrote them, and the Store has no general mutable key. So a lookup can reach only the nodes reachable from the head version's root, and a fixed number of rounds of $L$ keys reaches at most a fixed number of nodes. Bounded lookups therefore need a fixed-width key space: the trie holds codes $c<F^D$, which matches the spec's "fixed-width logical keys" (E2.5). An index keyed by something that grows with the journal, such as a request's position $(\eta,i)$, makes that width a bound on journal length. Keys must be chosen so that only live entries need codes.
- *Physical and logical presence.* The Kernel compares payloads as multisets of logical atoms, while the Store holds object references. After a restore, the rows an attempt's window names can be absent from the head while rows with equal content under other object identifiers are present. The Kernel then admits the selection, but no bounded check can see it without comparing object contents. A completeness statement for validation must take this into account, for example by requiring the attempt's context version to be on the head's chain.

### E8.3 (Witnesses)

Construct finite runs for:
- two overlapping attempts completing in both orders, writing to each other while both are in flight;
- a Worker crash and re-execution on another Worker;
- an Engine crash and restart, with an attempt's result committed by the new incarnation;
- a commit request applied after the Engine crashed;
- a lost commit response, resolved by reading the attempt;
- a late result after Fail;
- a duplicate Result, a duplicate Execute, and Execute to a busy Worker;
- a large result put, staged and published by a bounded commit, and a staged object collected after its attempt failed;
- a restore with an active attempt that matches the restored state and commits, and one that does not and fails;
- User input, output and acknowledgement through $\omega$, with a duplicate Send;
- the connector path of E6.3.

Built so far (`Witness.lean`): from the initial state, the Engine makes a choice, sends its request, and the Store applies and answers it; the trivial configuration keeps every Indexer contract. The other runs need a concrete Indexer.

## 9. Kernel interface

### E9.1 (What the Engine uses)

The Engine uses the Kernel as defined, with no new transition or premise:

| Engine need | Kernel definition | Verdict |
|---|---|---|
| Commit a result computed earlier, concurrently with others | Commit judged on the state at commit (K1.6); selected input (K1.3) | Sufficient, with stamp and allocation checks (E4.3) |
| Partial, bounded contexts | Results depend only on selected values (K1.3) | Sufficient |
| Input arriving during a computation | Read remainder taken from the current payload (K1.3, K1.6) | Sufficient; the remainder is the residual rows |
| Same channel lifetime | $\operatorname{ChanAlloc}$, $\operatorname{Chan}$ (K2.3) | Sufficient |
| Bounded premise checks | Journal predicates indexable record by record; $\operatorname{Authorized}$ existential | Sufficient, with grant witnesses (E2.5) |
| Bounded commits | Commits of any size | The Engine realizes bounded proposals, counted in rows; closes and terminations with at most $B$ absorbed rows and registry entries (E5.1) |
| Large data | Data are values of $C$ | Sufficient: objects represent values through $\operatorname{Decode}_K$ (E2.4) |
| Commit-time names and references | $\operatorname{Inst}$ (K1.5) | Sufficient; Store counters give freshness |
| Restore without replay | Snapshots allowed if they equal replay (K6.2) | Sufficient (E2.3, E7.3) |
| Results across a restore | Generation $\eta$ (K7.2) | Sufficient: unique stamps decide validity (E7.2) |
| External input and output | $\omega$ as an ordinary executor (K4.1) | Sufficient; managed executors reached through a connector (E6.3) |
| Long computations, failure, retry | Not Kernel concepts; an uncommitted result changes nothing (K1.6, K7.1) | Sufficient |

### E9.2 (Assumptions on model parameters)

The model parameters the Engine evaluates must be computable in bounded steps on bounded descriptors:
- $\operatorname{Permits}$, $\operatorname{Accepts}$, $\operatorname{RevokeOK}$ and $\operatorname{RecoveryAuthorized}$;
- the registry reading, through its slots (E2.2);
- the substitution and the protocol messages;
- $\ell$, which must admit every computation the Engine commits, as it does when total (as in K-A1), or have a bounded check.

For $C_E$, the encoding, parts and residuals are bounded by construction (E2.2). Specifications are checked by E4.6.

These are assumptions of the runtime model, not Kernel changes. Two Store-level costs are deliberately outside the atomic section:
- staging, fetching and reading large objects, which grows with their size;
- the Store's own internal implementation of a bounded transaction.

## 10. Abstract Engine semantics

### E10.1 (Why a second level)

The Engine is the Kernel with fixed rules for who performs its operations (E0.1). A Worker's computation is an external effect between a dispatch and a commit, so it may last as long as it likes, use external services, keep internal state and cause external effects, while other commits run. The Engine records the start of a job by one Kernel execution of the executor and later applies the result by another. Its work does not depend on how long the computation ran, and it never holds a Store transaction open while the computation runs.

§2–§7 prove this together with a concrete representation: physical values, objects, reference counts, tree nodes, the persistent cache trie, and collection. That proves three things at once:
- semantic correctness;
- fault safety;
- bounded implementation cost.

The first two are semantic properties of the Engine. The third depends on data structures and algorithms. Combining them turned the verification of the Engine into the verification of a small database.

This section states the Engine at the level of the Foundation and the Kernel. It uses the same machines, network, faults and Engine protocol, over an abstract ACID Store whose state is logical. Verification has three levels:

| Level | Owns | Relation to the level above |
|---|---|---|
| Kernel | Legal logical transitions | — |
| Abstract Engine (this section) | Machines, Workers, the Engine–Worker API, the ACID Store, Start, Commit, Failure, recovery | Semantic refinement (E10.5); the current verification target |
| Concrete Engine (§2–§7 representation, `Index/`) | Store layout, physical values, objects, reference counts, collection, the Indexer, the trie, codecs | Implementation refinement (E10.7); a separate, later verification |

The Kernel is unchanged. The Store does not decide Kernel legality: the Engine checks it, as in §4. What the abstract level leaves out is how a bounded Store lookup or update is implemented.

### E10.2 (Abstract Store)

The general machine of §1 (`Machine`) is used as is. Its transactions $(R,\varphi,W)$ are generic in keys and values. The abstract Store has four kinds of keys:

| Key | Value |
|---|---|
| $\mathsf{kst}$ | The committed Kernel state $k=(\operatorname{replay}(J),J,\eta)$, one logical value; running jobs are part of it |
| $\mathsf{head}$ | The snapshot token $\tau(k)=(|J|,\eta)$ |
| $\mathsf{disp}(x,n)$ | The Worker of dispatch $n$ of job $x$; written once |
| $\mathsf{assoc}(\kappa)$ | User connections, as in E6.1 |

**The snapshot token** never repeats along a run. A commit raises $|J|$ at the same $\eta$, and a restore raises $\eta$. So $\mathsf{head}=\tau$ at application means that $\mathsf{kst}$ is the state that was read (`tok_step`).

**No attempt status and no stamps.** Whether a job runs, and with which observation, is in $\mathsf{kst}$. A job is named by its $\mathsf{Start}$ reference, which carries the generation, so it never repeats across restores. The dispatch keys only record which Workers may answer.

**All data are logical.** The following concrete notions have no counterpart at this level:
- object identifiers, staging, reference counts and collection;
- versions, $\mathsf{pos}$ and tree nodes;
- $\operatorname{Decode}_K$, $\operatorname{resolve}$ and $S_{\mathrm{valid}}$.

The projection is simply $\pi(d)=s(\mathsf{kst})$.

### E10.3 (Transactions)

Each transaction is one atomic Store step, built by the Engine:

| Transaction | Condition $\varphi$ | Writes $W$ |
|---|---|---|
| $\mathsf{start}(k',x,n,W)$ | $\mathsf{head}=\tau$ as read; $\mathsf{disp}(x,n)$ absent | $\mathsf{kst}:=k'$, $\mathsf{head}:=\tau(k')$, $\mathsf{disp}(x,n):=W$ |
| $\mathsf{dispatch}(x,n,W)$ | $\mathsf{disp}(x,n)$ absent | $\mathsf{disp}(x,n):=W$ |
| $\mathsf{done}(k',x,W)$ | $\mathsf{head}=\tau$ as read; some $\mathsf{disp}(x,n)=W$, the sending Worker | $\mathsf{kst}:=k'$, $\mathsf{head}:=\tau(k')$ |
| $\mathsf{fail}(k')$ | $\mathsf{head}=\tau$ as read | $\mathsf{kst}:=k'$, $\mathsf{head}:=\tau(k')$ |
| $\mathsf{commit}_\omega(\kappa,k')$ | $\mathsf{head}=\tau$ as read; $\mathsf{assoc}(\kappa)$ open and of the sending User | $\mathsf{kst}:=k'$, $\mathsf{head}:=\tau(k')$ |
| $\mathsf{restore}(k')$ | $\mathsf{head}=\tau$ as read; an operator association of the requester | $\mathsf{kst}:=k'$, $\mathsf{head}:=\tau(k')$ |
| $\mathsf{open}$, $\mathsf{close}$, read | As in E6.1; reads write nothing | — |

In $\mathsf{start}$, $\mathsf{done}$ and $\mathsf{fail}$, $k'$ is the Kernel state after the $\mathsf{Start}$, $\mathsf{Done}$ or $\mathsf{Fail}$ execution at the state read. The head condition makes the transaction apply to exactly that state. A dispatch does not check the head: dispatching a job that no longer runs is harmless, because its result is refused.

Only the Engine may submit transactions. Dispatch and association keys are written only when absent and are never deleted, so a delayed copy cannot apply twice.

### E10.4 (Engine program)

The Engine's local state and choices are those of E4.5: incarnation, fresh identifiers, pending requests, inbox and outbox. None of it is authoritative. Handlers and choices are functions, and each issues at most one Store request. The Worker interface is reduced to its core:

$$E\xrightarrow{\ \mathsf{Execute}(x,c)\ }W,\qquad W\xrightarrow{\ \mathsf{Result}(x,\hat r,\mathit{ev})\ \mid\ \mathsf{Fail}(x)\ }E.$$

$\mathsf{Busy}$, $\mathsf{Heartbeat}$, $\mathsf{Cancel}$ and $\mathsf{Outcome}$ are advisory. $\mathsf{Fetch}$, $\mathsf{Put}$ and $\mathsf{Staged}$ are implementation messages, because results carry logical values.

The Engine's operations:
- **Start$(a,W)$.** Read $\mathsf{kst}$ and $\mathsf{head}$. If $a$ is live, $\mathsf{Idle}$ and not $\omega$, compute $(x,c,k')=\operatorname{start}(k,a)$. Here $c$ is the observation, $x$ the reference the $\mathsf{Start}$ record gets, and $k'$ the state after it. Submit $\mathsf{start}(k',x,n,W)$ with a fresh $n$. If it applies, send $\mathsf{Execute}(x,c)$.
- **Dispatch$(x,W)$.** Read $\mathsf{kst}$. If $x$ runs with observation $c$, submit $\mathsf{dispatch}(x,n,W)$ with a fresh $n$. If it applies, send $\mathsf{Execute}(x,c)$.
- **Done.** On $\mathsf{Result}(x,\hat r,\mathit{ev})$ from $W$, read $\mathsf{kst}$, $\mathsf{head}$ and the dispatches of $x$. Run $\operatorname{chk}(k,x,\hat r,\mathit{ev})$. If it gives $k'$, submit $\mathsf{done}(k',x,W)$.
- **Fail.** On $\mathsf{Fail}(x)$ from a Worker holding a dispatch of $x$, or by the Engine's own choice (a timeout, a lost Worker, giving up): read $\mathsf{kst}$ and $\mathsf{head}$. If $x$ runs, submit $\mathsf{fail}(k')$ with $k'=\operatorname{fail}(k,x)$.
- **A round that did not apply.** If the head changed, the Engine reads and checks again at the new state; the Worker's computation is not repeated. If $\operatorname{chk}$ rejects, nothing is written, and the Engine may dispatch $x$ again or end it by $\mathsf{Fail}$.

Commits of $\omega$ (input, acknowledgement, operator decisions; E6.2) and restores (E7.3) follow the same read–check–submit pattern.

**Control work per step.** Apart from the checks, whose cost is the `Cost` contract, every step does bounded control work:
- pending requests are a finite map from tags to purposes, read and updated by one map operation;
- which inbox entry is handled and which outbox entry is sent are nondeterministic choices, not searches;
- a delivery sends at most $B_{\mathrm{out}}$ outbox entries (`outB`). Later entries go out with later deliveries, once acknowledged entries have left the outbox.

### E10.5 (Engine contracts and obligations)

**Contracts.** The Engine's checks are functions on Kernel states. Their contracts are stated directly in Kernel terms, with no reads, histories or agreement:
- `StartSound`: $\operatorname{start}(k,a)=(x,c,k')$ implies that $a$ is $\mathsf{Idle}(b)$ in $k$, and that $k\to_K k'$ is the $\mathsf{Start}$ execution of $a$, whose record has reference $x$, with private data $\mathsf{Running}(b,x,c)$ after it. It also implies that $c$ is committed data of $a$ in $k$: its envelope, owned endpoints with their allocations, and window rows present in their payloads (the former `CtxSpec`);
- `StartComplete`: for every live, $\mathsf{Idle}$ executor other than $\omega$, $\operatorname{start}$ gives one (the former `CtxComplete`);
- `ChkSound`: $\operatorname{chk}(k,x,\hat r,\mathit{ev})=k'$ implies that some executor is $\mathsf{Running}(b,x,c)$ in $k$, and that $k\to_K k'$ is its $\mathsf{Done}(x)$ execution. The record carries $\hat r$, with $\mathsf{Idle}(b')$ for its private data. The checking mode admits it (E4.6), and it stays within $c$ (`Covers`): every endpoint the proposal names, its kind's included, is an endpoint of $c$, and every selected input is within the window;
- `ChkComplete`: if the Kernel admits the $\mathsf{Done}(x)$ commit at $k$ with a bounded proposal that $c$ covers and acceptable evidence, then $\operatorname{chk}$ gives it;
- $\operatorname{fail}(k,x)$ is defined, not assumed: the $\mathsf{Fail}$ execution of the executor running $x$;
- `RestoreSound`, `RestoreComplete`: a restore is the Kernel restore to the requested prefix ($i\le|J|$), and every authorized one is found;
- `BoundarySafe`, `AllocSound`, `OutSound`: as in E6.2, on the logical state;
- `Cost`: $\operatorname{start}$, $\operatorname{chk}$ and every Store read and write they need take work bounded by a function of $|c|$, $|\hat r|$ and $|\mathit{ev}|$. The bound does not depend on the length of the journal or on any Worker. This is an assumption at this level, discharged by the implementation refinement (E10.7).

No stamp contract is needed: while $x$ runs, only $\mathsf{Done}(x)$ or $\mathsf{Fail}(x)$ apply to its executor, so its private data and endpoints cannot change.

Cost claims are kept apart, level by level:

| Property | How it is established |
|---|---|
| A Worker's internal computation causes no Engine work (A-T5) | Proved for the earlier design (`a_T5_frame`, `a_T5_commute`); carries over |
| Every Engine step issues at most one Store request and a bounded number of messages (A-T6) | Proved for the earlier design (`a_T6_step`) |
| Start and a validation round are a fixed number of Engine steps and Store round trips; every new round has a cause | Proved for the earlier design (`a_T6_round`, `a_T6_round_act`, `start_exec`, `val_round`) |
| A quantitative bound on the control work of one job over a whole trace | Not proved: contention can repeat rounds without bound. A count per cause is future work |
| The cost of one $\operatorname{start}$, one $\operatorname{chk}$, and the Store reads and writes they need | The `Cost` assumption: a cost contract of the Store and the implementation, not proved here. It is an abstract function, so it is not a time-complexity proof. `BoundedL` bounds only the number of input and output entries |

**Obligations, with their minimal assumptions.** Each row lists every assumption it uses. They are stated for the job model; the theorems of S1–S7 prove the earlier design's versions and are re-established in stage S7a (E10.8).

| ID | Property | Assumptions |
|---|---|---|
| A-T1 | Ownership and Engine recoverability: only the Engine's built transactions change the Store; faults leave it unchanged; a restarted Engine, $(s,\operatorname{init}(s))$, has every datum it needs in the Store. | The machine model and the access policy |
| A-T2 | Kernel refinement ($\mathcal R_E\subseteq\mathcal R_K$): every step projects to no Kernel step or to one: a $\mathsf{Start}$, $\mathsf{Done}$, $\mathsf{Fail}$ or boundary commit, or a restore. With K-A1, every reachable state projects to a valid Kernel state. | Store atomicity; `StartSound`, `ChkSound`, `RestoreSound`, `BoundarySafe`; admission (E4.6); a valid genesis |
| A-T3 | Atomicity, start uniqueness, termination exclusivity: each execution is one transaction; an executor has at most one running job; in every journal, $x$ ends at most once. | Store atomicity; the wrapped specifications $s^E$; `StartSound`, `ChkSound` |
| A-T4 | Role safety and integrity: only the Engine starts a job; a $\mathsf{Done}(x)$ record carries a proposal sent in a $\mathsf{Result}(x)$ by a Worker holding a dispatch of $x$; a $\mathsf{Fail}(x)$ comes from the Engine or from such a Worker; every $\mathsf{Execute}(x,c)$ carries the $c$ recorded in $\mathsf{Running}$. | Dispatch keys written once; `StartSound`, `ChkSound` |
| A-T5 | Effect independence: a Worker's local step changes only that Worker's state and commutes with every step of another machine, the Store and the network. Jobs of different executors run together. An interleaved execution makes a $\mathsf{Done}$'s condition fail, and it is checked again without re-execution. | The machine model only; no Worker contract |
| A-T6 | Engine control work is independent of Worker computation, as before: one transaction and a bounded number of messages per step; Start, Dispatch, Done and Fail are each a fixed number of round trips; every repeated round has a cause. The total is not bounded under contention. | The program's form only; `Cost` for the work of each step |
| A-T7 | Frame stability: $\mathsf{Done}$ removes exactly its selection, and data that arrived while the job ran stay. While $x$ runs, its executor's private data and endpoints are fixed and its incoming payloads only grow, so selected inputs present at $\mathsf{Start}$ stay present without a restore. An ordinary result the Kernel admits stays admitted after ordinary arrivals (`ord_stable`). | None beyond the Kernel (E-T11, `ord_stable`) |
| A-T8 | Worker recoverability and progress, as a possibility: from a reachable state after any faults, a running job whose Worker is lost is ended by $\mathsf{Fail}$ or dispatched again by some run. If $a$ is live and $\mathsf{Idle}$, and a Worker would answer with an admissible result, some run commits $\mathsf{Start}$ and then $\mathsf{Done}$ of $a$. Eventual progress under fairness stays separate (E7.5). | The Store does not crash; fresh dispatch numbers per incarnation; `StartComplete`, `ChkComplete`, `StartSound`, `ChkSound` |
| A-T9 | Restore compatibility: a restore is one Kernel restore. Afterwards a running job ends by $\mathsf{Done}$ exactly when $\operatorname{chk}$ accepts at the restored state, or by $\mathsf{Fail}$. A result whose $\mathsf{Start}$ is not in the history is refused. | `RestoreSound`, `ChkSound`, `ChkComplete` |
| A-Users | User isolation and output isolation (E6.1, E6.2). | Association keys written once (proved, not assumed); `BoundarySafe`, `AllocSound`, `OutSound` |

Neither problem found in the bottom layer (E8.2) arises at this level. The fixed key width is a property of one implementation. The gap between physical and logical presence comes from object identity. Both become obligations of the implementation refinement.

### E10.6 (What is kept)

| Kept as is | Restated over the abstract Store | The concrete level, kept and not extended for now |
|---|---|---|
| `Machine`; `Worker`; `Genesis`; `Input` (E-T11); `Data`, logical part ($\mathsf{Bag}$, $\operatorname{enc}$, registry, protocol messages) | `Store`, `Runtime`, `Obligations`, `Safety`, `Protocol`, `Origin`, `Record`, `Trusted`, `Prov`, `NoDup`, `Refine`, `Main`, `Live`, `Proofs`, `UserOut`, `Witness`. The proof ideas carry over. The proofs get shorter, because there is no decoding, read agreement or object accounting | `Representation`, `Frame`, `Agree`, `Fresh`, `Valid`, `Bounds` (E-T7), `Data`, physical part; `Index/*` |

The abstract level lives in `lean/Entelia/Engine/Semantics/`. The current modules stay in place and keep compiling. Every theorem proved so far remains proved, as a theorem about the concrete level.

### E10.7 (Implementation refinement, later)

The concrete Runtime of §2–§7 refines the abstract one through

$$\alpha(s)=\bigl(\operatorname{Decode}_K(s),\ \tau,\ f,\ \mathsf{ast},\ \mathsf{assoc}\bigr).$$

Its obligations are those already stated or proved at the concrete level:
- the Indexer contracts of E4.3;
- E-T6, the validity of every reachable Store;
- `Fresh` and `Agree`;
- the cache invariant and the bottom layer of `Index/`;
- E-T7 with E1.8, which discharges `Cost`.

The two problems found in the bottom layer belong here: the fixed key width, and physical versus logical presence after a restore. This refinement is not part of the current plan.

### E10.8 (Plan)

Each stage ends with:
- `lake build` passing;
- `#print axioms` showing only `propext` and `Quot.sound`;
- `lake env leanchecker Entelia` exiting 0;
- no `sorry`, `admit` or user axiom;
- one commit on this branch.

| Stage | Content | Modules (`Semantics/`) | Ported from |
|---|---|---|---|
| S1 | The abstract Store layout and transactions; the Engine program with Start, Commit, Failure, restore and boundary commits; the Runtime system; the contracts of E10.5 | `Store`, `Runtime`, `Contracts` | `Store`, `Runtime`, `Obligations` |
| S2 | Ownership and faults (A-T1); built transactions only; attempt keys written once; every $\mathsf{Execute}$ carries the stored context; provenance of every commit, from a sent Result (A-T4) | `Safety`, `Protocol`, `Prov` | `Safety`, `Protocol`, `Origin`, `Record`, `Prov` |
| S3 | Kernel refinement (A-T2); atomic results and no job twice (A-T3); restore (A-T9, safety part) | `Refine`, `NoDup` | `Refine`, `NoDup`, `Main` |
| S4 | Worker independence and overlap (A-T5); bounded control work (A-T6) | `Independence`, `Control` | New |
| S5 | Input preservation (A-T7, by `Input`); User isolation and output isolation; the trusted mode | `Boundary`, `Trusted` | `Proofs`, `UserOut`, `Trusted` |
| S6 | Recovery as a possibility (A-T8); restore followed by ordinary validation (A-T9, completeness part) | `Live` | `Live` |
| S7 | Witnesses: a concrete `chk` and `ctx` for an extension of the Genesis instance, keeping `ChkSound`, `ChkComplete` and `CtxSpec`, with no restriction on states. E8.3 runs at the abstract level: repeated and overlapping execution, input arriving during a computation, delivery from a non-empty outbox, Engine and Worker crashes, a lost response, a duplicate result, and a restore followed by a commit | `Witness` | `Witness`, `Genesis` |
| S7a | The job model (E0.1): wrapped specifications $s^E$ in the Engine instance; $\mathsf{Start}$, $\mathsf{Done}$, $\mathsf{Fail}$ as Kernel executions; dispatch keys in place of attempt keys; the contracts and obligations of E10.5 re-established on it. `ord_stable` and `arrival_commit_ord` carry over to $\mathsf{Done}$. Then the S7 witness and runs on this model | All of `Semantics/` | The current `Semantics/` |
| S8 | `E_Main` at the abstract level; spec E8 and README updated; final audit | `Main` | `Main` |

The witness `chk` in S7 may compute on the whole logical state. It must keep the soundness and completeness contracts, but not `Cost`: `Cost` belongs to the implementation refinement. Bind, termination, close and move may stay outside the witness instance, with no completeness claimed for them.

The bottom layer of the concrete Indexer is not extended during S1–S8.

**Progress.**

| Stage | Status |
|---|---|
| S1 | Done. `Semantics/Store`: keys, values, messages, the genesis Store, and the token (`tok_commit`, `tok_restore`, `tok_step`). `Semantics/Runtime`: `Conf` (`ctx`, `chk`, `restore`, `outbox`, the boundary), the transactions, the Engine program (Start, validation rounds, Failure, boundary commits, restore, delivery, recovery), the abstract Runtime, and the projection `proj`. `Semantics/Contracts`: stamps (`StampAt`), coverage, `CtxData`, `ChkSound`, `ChkComplete`, `CtxSpec`, `CtxComplete`, `RestoreSound`, `RestoreComplete`, `BoundarySafe`, `OutSound`, `GenesisOK`, admission, `Cost` and `CostBounded`. The trivial configuration keeps every soundness contract (`trivial_contracts`). Revised after review: `Covers` checks the current allocation of every endpoint named, the kind's included; `RestoreSound` fixes the prefix; pending requests are a map; delivery is bounded by `outB`. |
| S2 | Done. `Semantics/Prov`: one provenance invariant along every run, `VJ.trace`, from the reductions alone. It covers Store responses (restrictions of states of the run), received Results (sent by their Worker), pending validations (backed origins), every emitted request with its provenance (`TP`: a commit built by `chk` on a Kernel state and token read in the run for a sent result; a creation from `ctx` on a state read; a restore from `restore` on a state read; or a plain transaction), and every emitted `Execute` (a stored attempt record). `Semantics/Safety`: A-T1, ownership (`a_T1`, `built_change`, `built_invariant`); attempt records written once (`att_mono`, `att_trace`); A-T4, Execute integrity (`a_T4_execute`, `a_T4_execute_out`); A-T4, commit origin (`a_T4_commit`): a commit request for attempt $x$ of Worker $k$ was built by `chk` on the attempt $x$ stores now, for a `Result` that $k$ sent. With `ChkSound` (S3), its record carries that proposal. No contract or Worker contract is used. |
| S3 | Done. `Semantics/Refine`: the Store always holds a Kernel state and its token (`HeadOK`). Along a run the token never decreases, and two states with the same token hold the same Kernel state (`RJ.trace`). So a commit applies to exactly the state `chk` checked, and `ChkSound` makes it one Kernel commit; a restore is one Kernel restore (`RestoreSound`). A-T2: every step projects to no Kernel step or to one (`a_T2`); with K-A1 every state holds a valid Kernel state (`a_T2_valid`, by K-C3). Admission is trivial in the checked modes (`admitted_checked`). `Semantics/Atomic`: A-T3. A commit writes state, token and status in one transaction (`commit_apply`, `commit_sets`). Per attempt: a commit needs the attempt active, and a non-active status is final (`commit_active`, `ast_final`, `ast_trace`, `a_T3_attempt`). Every applied commit is one Kernel commit of the current state with the sent proposal, for the stored job with a current stamp, within the context (`commit_step`). Per job: while a job's record stays in the history, its stamp is gone and the job cannot commit again (`job_once`, `a_T3_job`). The safety part of A-T9 (a restore is one Kernel restore) is in `RJ.step`; linking the restored prefix to the operator's request is left to S6. |
| S4 | Done. `Semantics/Independence`: A-T5. `StepNot D i` is any system step not taken by machine $i$ (other machines' local steps, sends and receives, crashes and restarts, the Store, the network). A Worker's local step commutes with every such step (`local_diamond`, `a_T5_commute`): run in either order, the two reach the same state. It changes only that Worker's state: the Store, the network, the Engine and every other machine are unchanged (`a_T5_frame`). So any number of attempts compute at once, and nothing a Worker computes is seen until it sends a message. `Semantics/Control`: A-T6. Every Engine step, handling one inbox entry or taking one scheduling choice, adds at most one Store request and at most $\mathit{outB}+1$ outbox entries (`small_handle`, `small_act`, `a_T6_step`). A new validation round starts only on one of four causes (`a_T6_round`, `a_T6_round_act`): a Worker's `Result`; the response to a commit request that did not apply (a commit or restore that came first, or a refused condition); the response to a User's `Send` or `Ack`, after its association is read; a `recover` of a pending commit. Every other step leaves no new validation pending (`Keep`). A round is the fixed sequence read, $\operatorname{chk}$, commit, response, so its Engine work is constant apart from what `Cost` charges for `chk`, and no term depends on the Worker's steps. That the total is bounded is not claimed: contention can repeat rounds. |
| S5 | Done. `Semantics/Boundary`: A-T7. Every step of a run leaves the Kernel state, restores it, or commits. A commit leaves the payload of every endpoint its witness does not name, and on an endpoint it reads once, `read p u v`, finds $u+v$ and leaves exactly $u$ (`a_T7`). This is E-T11 (`commit_payload`, `commit_read`) applied to the Kernel steps of A-T2. Associations: every association in every state of a run was admitted by the policy for its User (`assoc_adm_trace`), and a connection key, once written, holds that association or its tombstone forever (`assoc_once`). Both are proved from the program; neither is assumed. A-Users, User isolation (`a_Users_iso`): a commit for a connection that applies was built by `chk` on a proposal of $\omega$ for the association stored on the connection. That association is the sending User's and was admitted for it. With `BoundarySafe`, the proposal names only the association's endpoint, and no other User is ever admitted to that endpoint. Restores and closes apply only on a connection of the requesting User, and restores only on an operator connection (`restore_auth`, `close_auth`). A-Users, output isolation (`a_Users_out`): with `OutSound`, every $\mathsf{Deliver}(\kappa,\mathit{seq},b)$ in flight to User $l$ is an entry of the outbox view of the endpoint of an association of $l$ on $\kappa$, at a Kernel state of the run. For this the provenance invariant now records, for every $\mathsf{Deliver}$, the association and Kernel state it was read from (`DelOK`), and, for every opening, the policy's admission (`TP.assoc`). `Semantics/Trusted`: the trusted mode. The Worker contract (`WorkerContract`) and conformance (`Conforming`) are stated on the abstract Worker machine; a Worker that keeps them exists (`simpleWorker_contract`). If every Worker keeps them, every `Result` sent in a run is admitted for its stored attempt in every state of the run (`a_Trusted`). So A-T2 holds in the trusted mode with no further assumption (`a_T2_trusted`, `a_T2_valid_trusted`), and so do A-T3 and A-T7, which take the same `Admitted` hypothesis. |
| S6 | Done. `Semantics/Recovery` builds runs explicitly, step by step: single steps of the Engine, the Store and a Worker, each leaving the other machines unchanged (`eng_*`, `store_head`, `wk_*`, `Steps`), and the Engine's Store round trip (`round_trip`). A validation round (`val_round`): from any state, restored or not, where the Engine is up, an attempt is active and its Worker's `Result` is in flight, if $\operatorname{chk}$ accepts at the current Kernel state then some run commits the checked state. If $\operatorname{chk}$ rejects, the round requests no commit and fails the attempt (`onVal_reject`). Every commit that applies is a commit of the current state (`commit_step`, S3). So after a restore an active attempt commits exactly when $\operatorname{chk}$ accepts at the restored state: the second half of A-T9. Start (`start_exec`): with a fresh next identifier, some run creates the attempt from $\operatorname{ctx}$'s draft and sends $\mathsf{Execute}$ with the stored context. A-T8 (`a_T8`): take any state of any run, after any faults, where the Engine is up with a fresh next identifier, an executor $a$ is live, and a Worker is up and would answer any $\mathsf{Execute}$ with an admissible result (a Kernel commit, admitted, with acceptable bounded evidence, of $a$, covered by the draft). Then some run commits a new record of $a$. Freshness is a hypothesis on the starting state; proving it as a reachable-state invariant is S7 item (5). After review, the Worker condition is per attempt and context (`AnswersAt`, S7). Fairness and eventual progress are not claimed (E7.5). A-T9 (`a_T9`): a restore that applies restores the current Kernel state to the prefix of exactly the length a User asked for in a $\mathsf{Restore}(\kappa,i)$, on an operator connection of that User, and is one Kernel restore. For this the provenance invariant now records every User message the Engine holds or acts on (`USent`), and every pending restore carries the request and the operator connection read (`OpRead`). |
| S7 | In progress, rescoped after review (2026-12-04). Goal: finish the Engine's verification without a general Kernel decision procedure. That procedure is not needed: `chk` must be complete only relative to the checking mode (trusted, certified, checked), and a general one is not even possible as stated. Specifications are arbitrary relations, and $\mathsf{Bag}$ is a function $\mathit{Atom}\to\mathbb N$, so `BagLe` is not decidable in general. **Done:** `Semantics/Witness` separates the Engine's premise from the Kernel's. Given a Kernel checker, a lookup and a stamp function, `chkOf` and `ctxOf` keep `ChkSound`, `ChkComplete`, `CtxSpec` and `CtxComplete` for every state. These are conditional theorems, not a witness, and they establish neither evidence checking nor cost (`evOK` and `BoundedL` only narrow completeness). `RestoreSound` now requires $i\le|J|$, and `a_T9` states it. A-T8's Worker condition is per attempt and context (`AnswersAt`), and the result may depend on the context. The cost claims are separated level by level (E10.5). **Open, high priority:** (1) *Input extension stability*: done (`Semantics/Stable`, see Arrival above): for ordinary results and ordinary arrivals, `ord_stable` and `arrival_commit_ord` replace the hypothesis `CommitOf K k' r k''` of `arrival_commit`, with GenAdm, AdmKind, the realization with residual $u+w$, `LegalPath` and `RecOK` all connected. (2) *Boundary contract*: done, see below. (3) *A restricted, nontrivial Kernel instance*: finite data and a decidable specification, with a computable `chk` that keeps `ChkSound` and `ChkComplete` there, and the E8.3 runs on it. The runs are long computation, input arriving, overlapping commits, faults, a lost response, a duplicate result, restore then commit or fail, and delivery. **Contract consistency, fixed after review (2026-12-04):** `CtxComplete` required a draft for every live executor, while `BoundarySafe` requires $\operatorname{ctx}(k,\omega)=\bot$; $\omega$ is live, so no configuration could keep both. `CtxComplete` now excludes $\omega$, `ctxOf` returns none at $\omega$ (`ctxOf_omega`), and `a_T8` takes $a\ne\omega$. **Boundary contract (item 2), done:** `BoundarySafe` now requires every proposal of $\omega$ for an association to be *for* it (`ForAssoc`). Its creator is $\omega$. Every endpoint it names, through its reads, writes or kind, is the association's endpoint, and every channel its kind names is that endpoint's channel. A non-operator association's proposals are plain ordinary commits (`.ord none`), so authority kinds (issue, revoke, publish, …) and operator decisions come only from operator associations. `BoundarySafe` also requires $\operatorname{ctx}(k,\omega)=\bot$. The configuration gains a decision `allocOK` for whether an association's allocation $\chi_p$ is current in a Kernel state, sound (`AllocSound`, in `Contracts`) and complete (`AllocComplete`, in `Complete`) against `ChanAlloc`. The Engine asks it before requesting a User's commit (`allocCur` in $\operatorname{onVal}$) and before delivering output. So `a_Users_iso` now states that a User commit that applies is a `chk` on the *current* Kernel state, at which the association's allocation is current, of a proposal `ForAssoc` the association. `a_Users_out` states that every delivery was read at a Kernel state where the allocation was current. No attempt for $\omega$ (`no_omega_att`): every attempt in every state of a run is for an executor other than $\omega$, so no Worker is ever dispatched as $\omega$. **Design for item (3), revised after review (2026-12-04), not yet coded.** *Aim.* No new mechanism. The instance shows that the Engine as defined realizes the asynchronous execution it was made for. *(a) Contract scope and finite data.* `ChkSound` and `ChkComplete` stay as stated, for every Kernel state, with $\mathsf{Bag}=\mathit{Atom}\to\mathbb N$ unchanged. The instance's Kernel checker `dec` decides plain ordinary results (`.ord none`) by their premises: the executor's envelope, ownership and presence of the selection, ownership of the outputs, the specification, and authority to operate. When they hold, `dec` answers the explicit state after the plain witness (`ord_plain`), with each read's remainder computed from the current payload. `DecSound` and `DecComplete` are proved for every state, with no representability hypothesis; the premises are decided as propositions. Decidability is a separate theorem, on representable inputs only. A finite bag is a list of atoms with multiplicities, and `toBag` maps it to a $\mathsf{Bag}$. Equality and $\preceq$ of `toBag` images are decided by Boolean functions on the lists. A state is represented by a list for each payload and each envelope's private data (`StRep`); a result by lists for its selection, outputs and new private data (`ResRep`). On represented inputs the premises equal one Boolean function of the representations (`decB_iff`). So the contract's universal range is kept, and only the claim of decidability is limited to representable inputs. A Result that crossed the wire is always representable. *(b) Admission and bootstrap.* Genesis has only $\omega$ and $\rho$, and an executor is created only by a provision. The instance therefore admits, besides `.ord none`, exactly the provision bootstrap. Root $\rho$, the only provider and not an issuer (`GenesisOK`), sends a provide request: `.ord (some decl)` with `via = none`, target $\rho$ and an application specification. One operator association issues the grant for it, through $\omega$, the only trusted issuer at genesis: `.issue (.request rq s') α`. Then $\rho$ provides it (`.prov`), which creates the child with its control link to $\rho$. Attempts of $\rho$ may propose the request and the provision; every other attempt only `.ord none`. All other Users are non-operator, so by `ForAssoc` their proposals are `.ord none`. For the three bootstrap kinds `dec` answers a commit exactly when one exists, chosen; this keeps `DecSound` and `DecComplete` for them trivially. That a bootstrap commit exists at the run's states follows from the Kernel's realizability theorems (`k_B1`, `k_B3`) at valid states, and the facts the runs use afterwards come from `prov_effect`. This is no general checker: one finite list of kinds, and only the plain one is decided through its premises. Two provisions give two application executors $a$ and $b$, each linked to $\rho$. `ctx` is `ctxOf`, with lookup and stamp defined by their specifications. *(c) Runs (E8.3), in priority order, in `Semantics/Traces`, built with the step lemmas of Recovery.* (1–3, one run) $\rho$ writes $u+v$ to $a$'s control link. An attempt of $a$ starts with selection $v$, and its Worker computes. Meanwhile $b$'s result commits, and $\rho$ commits $w$ to $a$'s link. Then $a$'s Result arrives and commits with no new execution: `arrival_commit_ord` and `ChkComplete` give the acceptance at the current state, and the payload is $u+w$ after the commit. (4) A conflict: two results of $a$ select the same $v$. After the first commits, the second's stamp is no longer current, so the check rejects it and the attempt fails (`onVal_reject`). The successful re-check is run (1–3). (5) A Worker crash, then a new attempt that commits; the Engine-crash run comes with item (5), which adds Restart. (6) A duplicate Result commits nothing a second time, and a lost Store response is recovered by the Engine's round trip with exactly one commit. (7) A restore, after which an active attempt's existing Result is accepted or rejected exactly as `chk` decides at the restored state (`val_round`, `onVal_reject`). After the runs: items (4) and (5), then S8. **Notes on items (4) and (5):** (4) should follow from `ChangesAt`: the stamp being current means no position after it changes the executor's envelope, so `EnvSame` holds step by step along the journal; the restore case needs the prefix lemma that a restore's replay equals the earlier state. (5) needs an invariant that every identifier in the Store and in flight is below the Engine's `seq` for its incarnation, and a Restart step that picks a fresh incarnation. **Open, medium priority:** (4) *Same job, same observation*: with `CtxData` at $k_0$ and the same stamp current at $k_1$ along the history, $\operatorname{EnvSame}(k_0,k_1,a)$, including across a restore through generations. (5) *Recovery*: freshness of the Engine's next identifier as a reachable-state invariant (incarnation numbers, identifiers below `seq`), and A-T8 from a crashed Engine through Restart. |
| S7a | Specified (2026-12-04), not coded. With it, S7 item (4) becomes structural: an executor's data and endpoints are fixed while its job runs. Item (5) reduces to the freshness of dispatch numbers, because job identifiers are Kernel references. The witness of item (3) is built on S7a: $\mathsf{Start}$, $\mathsf{Fail}$ and $\mathsf{Done}$ of a plain result are all `.ord none`, inside the checker's fragment, and the runs use $\mathsf{Start}$/$\mathsf{Done}$/$\mathsf{Fail}$ in place of attempts |
| S8 | Not started |

**Arrival.** A value arriving at a running executor is not a new reduction. It is what an ordinary Kernel commit of another executor $b$ does to an endpoint $p$ of the running executor $a$:

$$\mathsf{Arrival}(M,M',p,v):\quad h'(\bar p)=h(\bar p)+v,\qquad f'(x)=f(x).$$

The attempt record is unchanged by every transaction (`att_trace`). `Semantics/Arrival` proves that the arrival does not disturb the running attempt:

| Property | Theorem | Condition on the arriving commit |
|---|---|---|
| Window rows present before are present after: selected inputs stay available | `arrival_present` | None |
| The attempt's stamp stays current | `stamp_kept`, `stamp_kept_valid` | The commit is not $a$'s, and leaves $a$'s envelope unchanged. Payload is not private data, so a mere delivery satisfies this |
| The context's endpoints keep their allocations, so the context still covers the result | `alloc_kept`, `covers_kept` | The commit closes none of the context's channels |
| A result computed on the stored context, without the new value, still passes `chk` | `arrival_commit` | The two conditions above, and the Kernel admits the result at the new state (bounded, admitted, acceptable evidence), by `ChkComplete` |
| An ordinary result the Kernel commits before an ordinary arrival, it commits after it, and `chk` accepts it there (input extension stability, `Semantics/Stable`) | `ord_stable`, `arrival_commit_ord` | The arrival is an ordinary commit of another executor; the result is ordinary, declares no request through an endpoint, and is instantiated the same way at both states; $\operatorname{enc}$ is injective (proved for the Engine's instance, E-T1) |

So the Worker continues with the context it has, it need not include the new value, and its result commits when the other commit conditions hold. The commit then removes exactly its selection and leaves the rest of the payload, the arrival included (A-T7: `commit_read`, `e_T11`, Kernel-level lemmas in `Engine/Input.lean`). This is the event observation model the SDK can rely on.

What `arrival_commit` does not claim:
- that the Kernel admits the old result at the new state; that stays a hypothesis there, and depends on the result's other premises. For ordinary results and ordinary arrivals it is proved (`arrival_commit_ord`, below);
- anything about a commit of $a$ itself, a change of $a$'s envelope, or a close of a context channel. Each of these legitimately invalidates the attempt: by its stamp, by its stamp, or by coverage.

**Input extension stability** (`Semantics/Stable`, S7 item 1). An ordinary commit of executor $b$ is a plain path: reads of $b$'s selection, one computation of $b$, writes of $b$'s outputs. For every other executor $a$ it is an input extension (`InputExt`, `ord_inputExt`): $a$'s private data is unchanged, every endpoint $a$ owns stays $a$'s, and its incoming payload only grows. It also keeps every envelope but $b$'s (`ord_envSame`), removes no channel, and appends a record that revokes nothing, so $a$'s authority to operate is kept (`authorized_app`). An ordinary result committed at $k$ then commits at any $k'$ that extends its executor's inputs, keeps its authority and instantiates it the same way (`ord_stable`). The witness at $k'$ reads the same selection from the current payloads, so a residual $u$ becomes $u+w$ where $w$ arrived; the computation step, the writes and the record are those at $k$. With `arrival_commit` this gives `arrival_commit_ord`: no hypothesis on the state after the arrival remains but the instantiation. Same instantiation holds when the result names no placeholder; a result naming this commit's reference legitimately changes with its position. Not claimed: other kinds of result or arrival (moves, closes, provisions and bindings change ownership, channels or registrations; authority kinds read the journal in ways an arrival changes), and requests sent through an endpoint, whose message names the commit's reference and so changes the computation step.

The run-level statement, that Worker steps are invisible to the Engine and the Store, is A-T5 (`a_T5_frame`, `a_T5_commute`, S4).
