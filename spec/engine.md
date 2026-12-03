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

| Layer | Owns |
|---|---|
| Kernel | Legal data transitions, Provider, authority, atomic commit, history, restore |
| Distributed machine (§1) | Machines, messages, APIs as message reductions, faults, the Store |
| Entelia Runtime (§2–§7) | Data representation in the Store, the Engine program, Worker and User contracts, protocols, validation, bounded commit, recovery |
| Core | Agent execution model (execution, handler, event, job), standard Providers, SDK, external-effect contracts |

**Why committing late is sound.** A computation in progress is runtime state; the Kernel sees only committed results. A computation may read the state and finish much later, while other commits interleave. This is sound because of the Kernel's selected-input contract (K1.3): a result is judged on the state at commit and may depend only on the values it selects, and the commit leaves in place every value that arrived meanwhile.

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

$$P=(X,\ \delta,\ x^0),\qquad \delta=\delta^{\tau}\cup\delta^{\mathsf{snd}}\cup\delta^{\mathsf{rcv}},$$

with a local state space $X$, an initial state $x^0\in X$, and a program $\delta$ made of three relations:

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

Machine states are extended with $\bot$ (crashed), and $\mathit{inc}_i\in\mathbb N$ counts the restarts of machine $i$. The fault reductions are:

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

The Engine fixes a Kernel instance that has a finite, bounded representation:

- **Names.** Occurrences, channels, messages, versions, attempts and objects are named by $w$-bit identifiers drawn from Store counters. They are fresh until a counter is exhausted; exhaustion stops allocation, which is a progress limit, not a safety violation.
- **Payload monoid.** $C_E=\mathcal M_{\mathrm{fin}}(\mathit{Atom})$, finite multisets of atoms. An atom is an envelope atom $\mathsf{env}(s,\alpha,\mathrm{cre},o)$, a message atom $\mathsf{msg}(o)$ or a protocol-message atom; $o$ is an object identifier. $C_E$ is commutative and cancellative. A part is a sub-multiset ($v\preceq h$), and the residual is the multiset difference.
- **Encoding.** $\operatorname{enc}(s,\alpha,\mathrm{cre},b)=[\mathsf{env}(s,\alpha,\mathrm{cre},o_b)]$, where $o_b$ is an object holding $b$. Identifiers are assigned by the Store and objects are immutable, so $\operatorname{Decode}_K$ (E2.4) resolves $o_b$ to its content, and injectivity of $\operatorname{enc}$ holds on resolved values without any hash assumption.
- **Root's data.** Root's specification state is held structurally: its registry is a fixed-depth trie keyed by name (E2.3), and the rest is an object.

This instance replaces, for the Engine, the K-A1 model $C=\mathbb N\to\mathbb N$, whose parts and residuals are not boundedly representable. K-A1 for $C_E$ is part of the Engine obligations (E-T1).

### E2.3 (Store layout)

| Keys | Values | Role |
|---|---|---|
| $\mathsf{ver}(v)$ | $(\mathit{parent},\mathit{depth},\mathit{root},\mathit{rec})$ | Version $v$ with a unique identifier, its parent, its journal length, the root of its state trie and its record (descriptors, bounded size) |
| $\mathsf{node}(z)$ | At most $2^\beta$ child pointers or leaf entries | Immutable trie nodes of fixed depth $w/\beta$: every lookup and every path copy touches at most $w/\beta$ nodes |
| $\mathsf{head}$ | $(v,\eta)$ | Current version and generation |
| $\mathsf{pos}(n)$ | Version identifier | The ancestor of the head at depth $n$, for $n\le\mathit{depth}(\mathit{head})$ |
| $\mathsf{att}(x)$ | $f(x)$ (E4.1) | Attempts |
| $\mathsf{assoc}(\kappa)$ | $(p,\chi_p)$ | Connection associations (E6.1) |
| $\mathsf{obj}(o)$, $\mathsf{stage}(x,o)$, $\mathsf{rc}(o)$ | Object content (possibly large), staging marks, reference counts | Objects (§5) |
| $\mathsf{ctr}(\cdot)$ | Counters | Fresh identifiers |

The state trie of a version maps fixed-width logical keys to bounded values:
- channel entries $e\mapsto(\text{owners},\text{allocating ref})$;
- message rows $(e,\pm,\mathit{mid})\mapsto\mathsf{msg}(o)$, one row per occurrence, which together represent the payloads;
- occurrence entries $a\mapsto(\Gamma\text{ atom},\ \nu_a,\ \#O_a)$;
- the index entries of E2.5.

Tries are persistent: a commit copies only the paths to changed entries, and unchanged nodes are shared between versions.

**The $\mathsf{pos}$ invariant.** For every $n\le\mathit{depth}(\mathit{head})$, $\mathsf{pos}(n)$ is the head's ancestor at depth $n$. A commit at depth $n+1$ writes $\mathsf{pos}(n+1)$. A restore to depth $i$ leaves $\mathsf{pos}(1..i)$ untouched; entries above $i$ are meaningless until overwritten, and reads guard them by $n\le\mathit{depth}(\mathit{head})$. So the ancestor at any depth is one read, with no history traversal.

### E2.4 (Representation)

$S_{\mathrm{valid}}$ is the set of Store states satisfying the representation invariants:

1. Version chains are well formed (parents strictly shallower, depth one more than the parent's).
2. The $\mathsf{pos}$ invariant holds.
3. Each version's trie decodes to a raw state $M(v)$, and $M(v)=\operatorname{ApplyPath}(M(\mathit{parent}(v)),w_{\mathit{rec}(v)})$ with $M(\mathit{genesis})=M_0$.
4. The index entries equal their definitions on $J(v)$ and $M(v)$ (E2.5).
5. Every object named by a retained version exists, and $\mathsf{rc}$ counts its references (E5.3).

For $s\in S_{\mathrm{valid}}$ with $\mathsf{head}=(v,\eta)$:

$$\operatorname{Decode}_K(s)=\bigl(\widehat M(v),\ J(v),\ \eta\bigr),$$

where:
- $J(v)$ is the list of records along the chain from genesis to $v$;
- $\widehat M(v)$ is $M(v)$ with every object identifier resolved to its content;
- a registry entry of Root naming a creation reference that is not live in $M(v)$ reads as absent (E5.2).

The projection of a system state is $\pi_E(d)=\operatorname{Decode}_K(s)$. Each Store transaction the Engine may submit is one of four kinds, each with a known effect on $\operatorname{Decode}_K$ (E4.7):
- a **commit** creates a version whose parent is the head and moves the head to it: a Kernel commit;
- a **restore** moves the head to $\mathsf{pos}(i)$ and increments $\eta$: a Kernel restore;
- an **attempt**, **association** or **collection** transaction changes only control keys, objects no retained version names, or old versions: $\operatorname{Decode}_K$ unchanged;
- a **staging** transaction adds an object no version names: $\operatorname{Decode}_K$ unchanged.

Reads change nothing.

### E2.5 (Indexes)

Every Kernel premise the Engine checks is answered by a bounded number of trie lookups, and each record updates the indexes by a bounded amount.

| Index | Answers (Kernel) | Updated by |
|---|---|---|
| $\mathrm{cre}\mapsto a$ | $\operatorname{Live}(k,\mathrm{cre})$ (K2.3) | Provision, termination |
| $a\mapsto(\nu_a,\#O_a)$ | Data stamp; endpoint count (termination premise) | Every record where $a$ is the initiator or its $\Gamma(a)$ changes |
| $e\mapsto(\text{allocating ref},\text{control?})$ | $\operatorname{ChanAlloc}$, $\operatorname{Chan}$, $\operatorname{Ctl}$, $\operatorname{Protected}$ (K2.3, K4.2) | Records allocating or removing channels |
| $\mathrm{rq}\mapsto(\operatorname{RequestInfo},\text{outcome?})$ | $\operatorname{RequestInfo}$, $\operatorname{HasOutcome}$ (K2.4) | Request and resolving records |
| $g\mapsto(\text{subject},\alpha,\text{issuer},\text{attributed?},\text{revoked?})$ | $\operatorname{Issued}$, $\operatorname{IssuerOf}$, $\operatorname{Attributed}$, $\operatorname{Revoked}$, $\operatorname{GrantOK}$ (K2.5) | Issuance, provision, revocation |
| $\mathrm{cre}\mapsto\text{endorsed?}$ | $\operatorname{Trusted}$ (with $A_0$) | Endorsement |
| $n\mapsto R(n)$ | Root's registry (K4.3), read through liveness (E5.2) | Publication, unpublication, registration |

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

meaning: after receiving $\mathsf{Execute}(x,c)$, some run of the Worker sends $\mathsf{Result}(x,r,\cdot)$, or $\mathsf{Fail}(x,\cdot)$; some runs send nothing. With the Worker's internal state and its external environment as $z$, the full behavior is $(c,z)\Rightarrow(r,z')$. $z$ may be changed by anything outside the Kernel, including Users or other Workers calling the Worker's own API. This abstracts the interface; it does not assume purity.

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

A Worker runs one attempt at a time and has no permanent link to any executor: after one attempt it may run an attempt of any other executor.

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

### E3.3 (Jobs, attempts and retry)

There are two identities:
- a **logical job** $j=(\mathrm{cre}_a,\nu_a)$: the computation from the committed data of $a$ at stamp $\nu_a$;
- a **physical attempt** $x$: one dispatch of a job.

A retry keeps $j$ and gets a new $x$. A commit of $a$ changes $\nu_a$ and so begins a new job. Since $\nu_a$ is a version identifier, $j$ is unique across restores.

The network may duplicate $\mathsf{Execute}(x,c)$, and a Worker that became $\mathsf{Idle}$ may receive a copy and run $x$ again. Each specification version declares a **retry class**:

| Class | Worker obligation | Engine may start another attempt of the same $j$ |
|---|---|---|
| $\mathsf{free}$ | None (no external effect, or a read-only one) | Always |
| $\mathsf{keyed}$ | External effects idempotent under key $j$; repeated $\mathsf{Execute}(x)$ is one execution | Yes |
| $\mathsf{never}$ | Repeated $\mathsf{Execute}(x)$ is one execution; at most one execution per $j$ unless resolved | Only after the outcome of the previous attempts of $j$ is resolved by its Core protocol |

**Engine recovery** preserves the logical state and starts new attempts. **Worker recovery**, which handles external effects, duplicate execution and intermediate results, belongs to the Worker's contract (Core).

## 4. Execution protocol

### E4.1 (Attempts)

$$f(x)=(j,\ k,\ \mathit{eps},\ \mathit{win},\ \mathit{st}),\qquad \mathit{st}\in\{\mathsf{active},\mathsf{committed},\mathsf{failed}\}.$$

- $j=(\mathrm{cre}_a,\nu_a)$ is the job.
- $k$ is the Worker $W_k$ it was sent to.
- $\mathit{eps}$ is the endpoint list: at most $B$ pairs $(p,\chi_p)$ with $p\in O_a$ and $\chi_p$ the allocating reference of $p$'s channel.
- $\mathit{win}$ is the window: for some $p\in\mathit{eps}$, a set of message rows $\mathit{win}(p)$ of $h(\bar p)$, at most $B$ rows in total.

The context is

$$c=\bigl(\operatorname{enc}^{-1}\Gamma(a),\ \mathit{eps},\ (p,\mathit{win}(p))_{p}\bigr),$$

with data as object identifiers. It is built from the committed version at the head when the attempt starts. The Worker fetches object contents through the Engine's API ($\mathsf{Fetch}$), which serves only objects named in the context of an active attempt of that Worker.

A context need not cover all of $a$'s view: the selected-input contract makes a partial view sound, since a result may not depend on unseen or absent values. Choosing the endpoints and rows is scheduling policy.

Several attempts per executor, or per job, are safe for the logical state: at most one result per job can commit (E4.3, check 2). Limiting attempts is scheduling policy, or a retry-class obligation (E3.3).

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

### E4.3 (Validation)

When the Engine receives $\mathsf{Result}(x,\hat r,\mathit{ev})$ from $W_k$, it first stages any inline values that are too large for a commit (E5.3). It then reads, in one bounded read:
- $f(x)$ and the head $(v,\eta)$;
- the occurrence $a=\operatorname{Live}(\mathrm{cre}_a)$ in $v$, with $\nu_a$;
- the channel entries and message rows of the endpoints in $\hat r$;
- the index entries the premises of the kind need;
- the staging marks of the objects named in $\hat r$.

It then checks:

1. **Current attempt.** $f(x).\mathit{st}=\mathsf{active}$ and the sender is $W_{f(x).k}$.
2. **Same data.** $a$ is live with its specification version, and its stamp $\nu_a$ equals the job's. So the result was computed from the current data of $a$, and at most one result per job can commit.
3. **Same endpoints.** Every endpoint in $\hat r$ (selected inputs, outputs, and the endpoints named by the kind: move, close, request $\mathit{via}$) is in $\mathit{eps}$, is still owned by $a$, and its channel still has allocating reference $\chi_p$. Names may be reused, so allocations are compared, not names (K2.3).
4. **Inputs from the window, still present.** For each $p\in\operatorname{dom}V$:
   $$V(p)\preceq\mathit{win}(p)\qquad\text{and}\qquad h(\bar p)=u_p+V(p).$$
   The first says the result consumes only values the Worker was given; the second, that they are still present. In $C_E$ both are row membership checks, and $u_p$ is the remaining rows. Rows that arrived after the start are in $u_p$ and stay. The remainder chosen for the witness is exactly $u_p$.
5. **Objects.** Every object identifier in $\hat r$ is staged for $x$ (E5.3).
6. **Kernel premises.** $\operatorname{GenAdm}$ and $\operatorname{AdmKind}$ hold on $\operatorname{Decode}_K$ of version $v$, using the indexes and the witnesses $\mathit{ev}$; the specification premise holds by E4.6. The endpoints the Kernel chooses itself are taken from the indexes: Root's control-link endpoints, the transfer connections of a provision, and the Success route.
7. **Bounded.** $\operatorname{Bounded}_B(\hat r)$ (E5.1).

If every check passes, the Engine builds:
- the instantiation $\theta$ (fresh names from counters, references of K2.2 for depth $|J(v)|+1$ and generation $\eta$);
- the witness $w$ of $\operatorname{Realize}_{Op}$ with the remainders of check 4;
- the record $\gamma$ of $\operatorname{RecOK}$;
- the commit transaction of E4.4.

If a check fails, the attempt fails (E4.5).

### E4.4 (The commit transaction)

$$T_{\mathrm{commit}}=(R,\varphi,W):$$

- $R=\{\mathsf{head},\ \mathsf{att}(x)\}\cup\{\mathsf{stage}(x,o)\mid o\in\hat r\}$;
- $\varphi$: $\mathsf{head}=(v,\eta)$ as read, $f(x).\mathit{st}=\mathsf{active}$, and every staged object is present;
- $W$:
  - the new version $\mathsf{ver}(v')$ with parent $v$, depth $|J(v)|+1$ and record $(\eta,r,w,\gamma)$;
  - the copied trie paths for the changed entries;
  - $\mathsf{pos}(|J(v)|+1):=v'$ and $\mathsf{head}:=(v',\eta)$;
  - $f(x).\mathit{st}:=\mathsf{committed}$;
  - publication of the staged objects (E5.3);
  - the counters.

Every commit and restore writes $\mathsf{head}$. So $\mathsf{head}=(v,\eta)$ at application implies that the whole represented state is the one validated: the transaction is applied to exactly the state its checks read. If $\varphi$ fails because another commit came first, the Engine re-reads and rebuilds the commit; the Worker's computation is not repeated.

The single head key serializes commits. That is inherent in the Kernel's totally ordered journal. Computation stays parallel, and only the bounded commit sections are ordered. A partitioned journal would need commutation of independent commits, a Kernel extension (K7.5).

### E4.5 (The Engine program $P_E$)

The Engine's local state holds:
- its incarnation $\iota$;
- volatile caches and open connections;
- pending requests $t\mapsto\mathit{purpose}$, with tags $t=(\iota,\mathit{seq})$.

A response whose tag belongs to another incarnation is discarded. Each row below is one reduction of $\delta_E$; a Store interaction is a Send of $\mathsf{Req}$ and a later Receive of $\mathsf{Resp}$. The operations Read, Dispatch, Receive, Validate, Commit, Fail and Restore are sequences of these reductions, and other machines' steps and faults may interleave between any two of them.

| Reduction | Kind | Effect and sends |
|---|---|---|
| Register | Receive $\mathsf{Register}$ | Record the directory entry (an attempt transaction); send $\mathsf{Registered}$ |
| Dispatch$(a,k)$ | Local choice | Read the head, $a$ and a window; on response, request $\mathsf{att}(x):=f(x)$; on success, send $\mathsf{Execute}(x,c)$ to $W_k$ |
| OnFetch | Receive $\mathsf{Fetch}(x,o)$ from $W_k$ | If $x$ is an active attempt of $W_k$ naming $o$: read $\mathsf{obj}(o)$; send $\mathsf{Object}$ |
| OnPut | Receive $\mathsf{Put}(x,\ell,b)$ from $W_k$ | If $x$ is an active attempt of $W_k$: staging transaction (E5.3); send $\mathsf{Staged}$ |
| OnResult | Receive $\mathsf{Result}(x,\hat r,\mathit{ev})$ | Validation read (E4.3) |
| OnRead | Receive $\mathsf{Resp}(t,\cdot)$ for a validation read | Checks pass: send $\mathsf{Req}(t',T_{\mathrm{commit}})$. Checks fail: send $\mathsf{Req}(t',\text{if active then failed})$ |
| OnCommit | Receive $\mathsf{Resp}(t',\mathit{true})$ | Send $\mathsf{Outcome}(x,\mathsf{committed})$ |
| OnConflict | Receive $\mathsf{Resp}(t',\mathit{false})$ | Re-read and rebuild (back to OnRead), or report the attempt's status |
| Fail$(x)$ | Receive $\mathsf{Fail}(x,\cdot)$ or $\mathsf{Busy}(x)$, or local choice (timeout, lost heartbeats, cancellation) | Request "if active then failed"; send $\mathsf{Cancel}$ |
| Late$(x)$ | Message for an attempt that is not active | Read $f(x)$; send $\mathsf{Outcome}$ from its status |
| Resume | Local, after restart | Read up to $B$ active attempts from an index page; retransmit $\mathsf{Execute}$ or fail them |
| Restore$(i)$ | Receive an operator request (§6) | Restore transaction (E7.3) |
| Boundary | Receive a User message (§6) | E6.2 |
| Collect | Local | One collection transaction (E5.3) |

Every reduction does bounded control work: a bounded number of local operations and messages, and at most one request of bounded atomic cost. The exceptions are OnFetch and OnPut, whose cost grows with the object, outside any commit. A lost response is handled by reading $f(x)$ or the head again.

**Timeouts.** A timeout is a local nondeterministic choice; clocks are not in the safety model. Losing heartbeats is not evidence that a Worker stopped: Fail is the logical decision to accept no result for $x$.

**Requests of an earlier incarnation.** Requests sent before an Engine crash may be applied after the restart. They are conditional on the head and the attempt status they read, so each is applied only if the state is still the one it validated.

### E4.6 (Checking the specification premise)

The Kernel assumes no decidability of $\leadsto_s$. Registration declares a mode per specification version:

- **Bounded checker:** a verified procedure deciding $(b,V)\leadsto_s(b',W,\kappa)$ in bounded steps on descriptors.
- **Checkable evidence:** a certificate in $\mathit{ev}$, verified in bounded steps.
- **Trusted:** results are accepted as conforming.

Refinement (E4.7) is a theorem for the first two modes, for every Worker program. For the third, it holds under the Worker contract that every accepted result satisfies $\leadsto_s$. Structural, authority, lifecycle and selected-input premises are always checked by the Engine, in every mode.

### E4.7 (Refinement)

For every reachable $d\to_{\mathcal E}d'$, $s\in S_{\mathrm{valid}}$ implies $s'\in S_{\mathrm{valid}}$, and

$$\pi_E(d')=\pi_E(d)\quad\lor\quad\pi_E(d)\to_K\pi_E(d').$$

Only the application of a commit transaction (E4.4, or a commit of $\omega$, E6.2) or of a restore transaction (E7.3) changes $\pi_E$: the first is one Kernel commit, the second one Kernel restore. Every step of every Worker and User, every fault, every other Engine step and every other transaction leaves $\operatorname{Decode}_K$ unchanged.

With K-A1 for $C_E$ and K-C3, every reachable state projects to a valid Kernel state. Executions overlap in real time, and their effects are serialized by the Store's application order. This is logical serializability of commits, not a claim of exactly-once external effects.

## 5. Bounded atomic commit

### E5.1 (Bounded proposals)

Computation happens outside any transaction, with no Store lock held:

$$T_{\mathrm{execution}}=T_{\mathrm{compute}}+T_{\mathrm{commit}}.$$

A proposal is **bounded**, $\operatorname{Bounded}_B(\hat r)$, when $|V|+|W|\le B$ and every datum in it is an object identifier or a value of size at most $V_{\max}$. The Kernel allows a commit with any number of inputs and outputs, and the Engine realizes those whose proposal is bounded:

$$\operatorname{Adm}_K(k,r)\ \land\ \operatorname{Bounded}_B(r)\implies\operatorname{Realizable}_E(k,r).$$

A specification that needs more inputs or outputs uses several executions. Safety (E4.7) is unaffected: an unbounded proposal is simply not committed.

### E5.2 (Bounds per commit)

For a bounded proposal, every Kernel operation's witness has at most $2B+c_{\mathrm{op}}$ steps, each changing a bounded number of logical entries. Each entry change copies at most $w/\beta$ trie nodes of size at most $2^\beta$. Index updates per record are bounded. So:

$$|R\cup\operatorname{dom}W|\le L,\qquad \operatorname{Cost}_{\mathrm{atomic}}(T_{\mathrm{commit}})\le L'=L\cdot V_{\max},$$

with $L$ and $L'$ independent of the computation's duration, the size of the state or journal, and the size of any object. Fixed-size commit means bounded work in the atomic section, not a constant duration.

One Kernel premise has an unbounded footprint as written: termination removes every registry entry naming the terminated executor (K5.4, `Absorbs`). The representation makes it bounded. Creation references are never reused (K2.2), so $\operatorname{Decode}_K$ reads a registry entry as absent once its executor is not live (E2.4). Termination's removal of all entries is then realized by the liveness change alone, and the stored entries are collected later, a bounded number per step. Root's own participant step changes only a bounded part of its data.

### E5.3 (Objects by reference)

| Datum | Representation |
|---|---|
| Private data $b$ | An object; Root's registry as a trie (E2.2) |
| Message, output value | An object, referenced by a message row |
| Journal record | Descriptors of $r$, $w$, $\gamma$; bounded size |
| Large result | Sent to the Engine by $\mathsf{Put}$, staged, then published by the commit |

**Life cycle of an object.**
1. **Stage.** The Engine submits a staging transaction for an active attempt $x$. It writes $\mathsf{obj}(o)$ and $\mathsf{stage}(x,o)$, with $o$ from a counter, conditional on $f(x).\mathit{st}=\mathsf{active}$. Its cost grows with the object, but it is not a commit.
2. **Publish.** The commit transaction requires $\mathsf{stage}(x,o)$ present ($\varphi$). It removes the staging mark and sets $\mathsf{rc}(o)$ to the number of references in the new version.
3. **Collect.** One bounded transaction per step:
   - deletes a staged object only if its attempt is not $\mathsf{active}$ (condition on $\mathsf{att}(x)$);
   - deletes a published object only if $\mathsf{rc}(o)=0$;
   - removes an old version by decrementing the reference counts of its entries through a work queue, a bounded number per step.

**Obligations.**
- **Durability before visibility.** A version names only objects present when it is created: $\varphi$ checks them, and nothing deletes a referenced object.
- **Invisibility of uncommitted data.** An object named by no version reachable from the head affects neither $\pi_E$ nor any context, since contexts are built only from committed versions.
- **No collection race.** Commit and collection conditions are evaluated serializably, so an object is either collected before the commit, which then fails $\varphi$ and nothing is published, or published, after which collection's condition fails.
- **Validity.** Objects named by versions within the restorable horizon are retained.

## 6. Users and the boundary

### E6.1 (Engine–User API)

| Message | Direction | Content |
|---|---|---|
| $\mathsf{Open}(\mathit{cred})$ / $\mathsf{Opened}(\kappa)$ | U→E / E→U | Opens connection $\kappa$ |
| $\mathsf{Send}(\kappa,\mathit{seq},m)$ / $\mathsf{Accepted}(\kappa,\mathit{seq})$ | U→E / E→U | Input $m$ with a per-connection sequence number |
| $\mathsf{Deliver}(\kappa,\mathit{seq},m)$ / $\mathsf{Ack}(\kappa,\mathit{seq})$ | E→U / U→E | Output, delivered at least once |
| $\mathsf{Close}(\kappa)$ | either | Ends the connection |

A User is any program that can use this API; safety holds against every User program. A physical connection is not a logical channel. $\mathsf{assoc}(\kappa)=(p,\chi_p)$ names an endpoint $p$ of $\omega$ with its allocating reference. It is set by the Engine under a policy parameter that Core instantiates with authentication and Sessions; operator connections may carry operator decisions. Associations are in the Store, so a connection survives an Engine restart: the User reconnects with the same association.

### E6.2 (The boundary executor)

$\omega$ is an ordinary Kernel executor whose computations are bounded and run inside Engine reductions; each result is validated by E4.3 and committed by E4.4.

- **Input.** On $\mathsf{Send}(\kappa,\mathit{seq},m)$ with $\mathsf{assoc}(\kappa)$ current and $\mathit{seq}$ new for $\kappa$ (recorded in $b_\omega$), the Engine commits an ordinary commit of $\omega$ writing $m$, staged if large, to $p$. An operator decision is an $\mathsf{issue}$, $\mathsf{revoke}$ or request commit of $\omega$ under $A_0$ (K2.5, K4.1).
- **Output.** A commit of $\omega$ selects at most $B$ rows from associated endpoints and appends them to an outbox in $b_\omega$, with sequence numbers per connection.
- **Delivery.** $\mathsf{Deliver}$ sends one outbox entry and changes nothing. On $\mathsf{Ack}$, a commit removes that entry.

Delivery is at least once and survives Engine crashes, because the outbox is committed data; the User deduplicates by $\mathit{seq}$. All external I/O through Entelia is a sequence of $\omega$ commits, so it follows the Kernel's rules for data, authority and history. A User receives no Kernel data except what is delivered from its associated endpoint.

### E6.3 (Reaching managed executors)

Binding excludes $\omega$ (K4.5): binding uses both parties' control links, and $\omega$ has none. External traffic reaches a managed executor $b$ through a connector, with existing operations:

1. $\omega$ requests from $\rho$ the provision of a connector $g$ with a service link. In K3.3's case $p=\rho\ne a$, the service endpoint is transferred to $\omega$ over the boundary link.
2. $g$ requests a binding to $b$'s registration (K4.5).
3. $g$ transfers its endpoint of the bound channel to $\omega$ over the service link (K5.2).

$\omega$ then holds a direct channel to $b$. Core defines the connector specification.

## 7. Faults and recovery

### E7.1 (Machine faults)

- **Engine crash.** Volatile state is lost; every attempt, association and committed datum is in the Store. The Engine restarts at a new incarnation, possibly on other hardware, and runs Resume. Live Workers' results are validated as usual, and other attempts fail as usual. Requests the crashed incarnation already sent may still be applied, and their conditions make that safe (E1.7, E4.5).
- **Worker crash.** The computation is lost. The attempt stays $\mathsf{active}$ until the Engine fails it. The job is then dispatched again, on any compatible Worker, under its retry class (E3.3). Re-execution starts from the last committed data, and intermediate computation state is neither recovered nor needed.
- **Uncertain transaction.** If a response is lost, the Engine reads $f(x)$ or the head to learn the outcome. A repeated commit cannot apply twice, because of $\varphi$.
- **Partition.** A Worker cut off from the Engine cannot affect the Store. Its messages, if delivered later, are judged by the attempt's state.

Every fault leaves $s$ unchanged (E1.7).

### E7.2 (Restore is data restore)

A restore returns the committed data to a journal prefix. It does not resurrect or cancel computations. An attempt is just an attempt, and the general rules apply after a restore:

- **The attempt is still active and its Worker answers.** The result is validated by E4.3 against the restored state. It commits only if its job's stamp $\nu_a$, its endpoints' allocations and its selected rows are those of the restored state. That happens when the restore target lies at or after $a$'s last change and the inputs are still present. Stamps and allocating references are unique across branches, so a match is never accidental.
- **The Worker is lost, or the result does not match.** The attempt fails like any other, and the job is dispatched again.

There is no special rule for running computations, and no unconditional generation check. Validity comes from the stamps, which hold across restores.

### E7.3 (Restore transaction)

On an operator request to restore the prefix of length $i$:

$$T_{\mathrm{restore}}=(\{\mathsf{head},\mathsf{pos}(i)\},\ \varphi,\ \{\mathsf{head}:=(\mathsf{pos}(i),\eta+1)\}),$$

where $\varphi$ requires the head as read, $i\le\mathit{depth}(\mathit{head})$ and $\operatorname{RecoveryAuthorized}(J,i)$ (a bounded policy parameter, E9.2). The version at $\mathsf{pos}(i)$ is the head's ancestor at depth $i$ by the $\mathsf{pos}$ invariant, so it is a prefix of the current journal, found without traversal. This projects to the Kernel restore (K7.2).

Nothing else is iterated:
- associations whose endpoint was allocated in the discarded branch fail their allocation check;
- the outbox is restored with $b_\omega$, and outputs already delivered from the discarded branch carry their generation (K7.4);
- discarded versions become unreachable and are collected.

New version identifiers never repeat, so a new version at depth $i+1$ is distinct from the discarded one.

### E7.4 (External effects)

For external Worker or Tool behavior, the environment $z$ and its transitions are modeled separately, including effects reached through Workers' own APIs. Engine recovery and Kernel restore return logical data, not $z$. If a retry may repeat an external action, the job's retry class and its Core protocol decide. Recovery never asserts exactly-once execution or undoes an irreversible action. The closed-world recovery theorem excludes external side effects.

### E7.5 (Conditional recovery)

Safety holds under every fault. Resuming execution needs explicit hypotheses:

1. From some point on, the Engine and one compatible Worker are up, and messages between them and the Store are eventually delivered.
2. Workers eventually answer the attempts they receive.
3. The Engine's scheduling is fair: a ready executor is eventually dispatched.
4. Contention is finite: a commit rebuilt after a conflict eventually applies. With one Engine, conflicts come only from its own concurrent commits, so a commit queue removes them.
5. Faults eventually stop, or recur rarely enough for 1–4 to hold. Under faults that never end, nothing can be guaranteed.

Under these hypotheses, every executor that is ready at some point eventually has an attempt that commits, or fails a premise for a reason in the committed state. This is a liveness theorem, separate from safety.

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

A tentative Lean layout, by dependency:

```
Engine/
├── Machine.lean         -- machine, network, faults
├── Store.lean           -- transactions, Allowed, ACID reduction
├── Distributed.lean     -- system state, →_D
├── Worker.lean          -- Worker interface and contract
├── User.lean            -- User interface
├── Representation.lean  -- Store layout, S_valid, Decode_K
├── Runtime.lean         -- Engine program, the Runtime instance
├── Refinement.lean      -- E-T4
├── Atomicity.lean       -- E-T6, E-T7
└── Recovery.lean        -- E-T8 to E-T12
```

### E8.2 (Obligations)

| ID | Theorem |
|---|---|
| E-T1 | Model validity: $\mathcal D$ of §1 is a transition system on $D$ from $d^0$; the Runtime is an instance; K-A1 holds for the Kernel instance with $C_E$ (E2.2). |
| E-T2 | State ownership: only Store reductions change $s$, and only transactions of the Engine. |
| E-T3 | Protocol soundness and context integrity: a committed result came from $\mathsf{Result}(x)$ sent by $W_{f(x).k}$ for an active attempt; it consumes only window values ($V\preceq\mathit{win}$) still present; it names only endpoints of the attempt's list with unchanged allocations; contexts and fetched objects contain only $\Gamma(a)$, endpoint references and window rows of committed versions. |
| E-T4 | Kernel refinement: E4.7, including invariance of $S_{\mathrm{valid}}$, for every Worker and User program (trusted mode: under the Worker contract). With K-C3, every reachable state projects to a valid Kernel state. |
| E-T5 | Concurrent realizability: for every Kernel commit $k\to_K k'$ from a valid state with a bounded proposal, there is a run of $\mathcal E$ (a cooperative Worker, delivered messages) from any $d$ with $\pi_E(d)=k$ that realizes it. Witnesses: two overlapping attempts committing in either order while writing to each other. |
| E-T6 | Atomic commit: no reachable Store state represents a partially applied Kernel commit; a commit applies to exactly the state its validation read (E4.4). |
| E-T7 | Bounded commit: every commit transaction satisfies E5.2; staged objects are invisible, published objects durable, and collection never deletes a referenced object. |
| E-T8 | Fault isolation: every fault leaves $s$ unchanged; failed, cancelled, duplicate, late and earlier-incarnation results never change $\pi_E$ except by a valid commit. |
| E-T9 | Machine replacement: after any set of Engine and Worker crashes, a restarted Engine can resume every live executor on any compatible Worker; the data it needs are in the Store. |
| E-T10 | Recovery safety: at most one result per job commits; a result commits only if its stamps and selected rows match the committed state at application, across crashes, partitions and restores; a restore projects to a Kernel restore. |
| E-T11 | Input preservation: a commit removes exactly the selected rows; every other row, including rows that arrived after the attempt started, remains. |
| E-T12 | Conditional recovery: E7.5 under its hypotheses. |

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
| Bounded commits | Commits of any size | The Engine realizes bounded proposals (E5.1); termination's registry cleanup by liveness (E5.2) |
| Large data | Data are values of $C$ | Sufficient: objects represent values through $\operatorname{Decode}_K$ (E2.4) |
| Commit-time names and references | $\operatorname{Inst}$ (K1.5) | Sufficient; Store counters give freshness |
| Restore without replay | Snapshots allowed if they equal replay (K6.2) | Sufficient (E2.3, E7.3) |
| Results across a restore | Generation $\eta$ (K7.2) | Sufficient: unique stamps decide validity (E7.2) |
| External input and output | $\omega$ as an ordinary executor (K4.1) | Sufficient; managed executors reached through a connector (E6.3) |
| Long computations, failure, retry | Not Kernel concepts; an uncommitted result changes nothing (K1.6, K7.1) | Sufficient |

### E9.2 (Assumptions on model parameters)

The model parameters the Engine evaluates must be computable in bounded steps on bounded descriptors:
- $\operatorname{Permits}$, $\operatorname{Accepts}$, $\operatorname{RevokeOK}$ and $\operatorname{RecoveryAuthorized}$;
- the registry reading, through its trie;
- the substitution and the protocol messages;
- $\ell$, which must admit every computation the Engine commits, as it does when total (as in K-A1), or have a bounded check.

For $C_E$, the encoding, parts and residuals are bounded by construction (E2.2). Specifications are checked by E4.6.

These are assumptions of the runtime model, not Kernel changes. Two Store-level costs are deliberately outside the atomic section:
- staging, fetching and reading large objects, which grows with their size;
- the Store's own internal implementation of a bounded transaction.
