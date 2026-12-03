# Entelia — Engine

**Runtime specification draft** · Depends on [`kernel.md`](kernel.md).

## 0. Role and principles

### E0.1 (Role)

The Kernel defines which committed transitions are legal. The Engine defines how independent programs on real, failure-prone machines realize them, so that **the failure of a physical machine is never the failure of a logical executor**. The Engine adds no Kernel semantics. Every Engine step projects to one Kernel transition or to none (E4.6).

| Layer | Owns |
|---|---|
| Kernel | Legal data transitions, Provider, authority, atomic commit, history, restore |
| Distributed machine system (§1) | Machines, Store, network, faults; no Entelia notion |
| Engine (§2–§7) | Durable representation of the Kernel state, attempts, protocols, validation, bounded commit, recovery |
| Core | Agent execution model (execution, handler, event, job), standard Providers, SDK, external-effect contracts |

A computation in progress is Engine state: started, running, failed or timed out. The Kernel sees only committed results. A computation may observe the state and finish much later, while other commits interleave. This is sound because of the Kernel's selected-input contract (K1.3):
- a result is judged on the state at commit;
- it may depend only on the values it selects;
- the commit leaves in place every value that arrived meanwhile.

The Engine never commits a result whose validity depends on what is absent from a buffer.

### E0.2 (Principles)

1. **Durable state.** Every logical datum needed for recovery is in the Store (§1.3). That covers the Kernel state, the journal, the generation, attempts and boundary tables. No other machine holds authoritative state.
2. **Non-authoritative execution.** Engine nodes and Workers hold only volatile state. Losing any of them loses no logical executor and no committed datum. A logical executor has no permanent physical machine: $\operatorname{Dispatch}(a)=P_i$ now and $P_j$ after a failure.
3. **Bounded atomic commit.** However long a computation runs, the state change it causes is one Store transaction whose size is bounded by a constant (§5). Time is not bounded, only the work inside the atomic section.

### E0.3 (Bounded steps)

Every transition of every machine is a bounded local step:

1. It belongs to one machine and reads and writes only that machine's local state.
2. It receives at most one message and sends at most $c_{\mathrm{out}}$ messages.
3. It submits at most one Store transaction. That transaction has a read set, a condition and a write set of at most $c\cdot B$ keys.
4. It performs at most $c\cdot B$ primitive operations. A primitive operation is a map get, put or delete, a counter increment, or one evaluation of a model parameter declared bounded (E8.2).

$B$ is the **frame bound**: the maximum number of keys, descriptors, endpoints, selected inputs and outputs that one message, context, proposal or record may name (§5). The constants do not depend on the size of the Kernel state, the journal, the number of executors, attempts or machines, or the size of any data object. A step never scans the journal, replays it, iterates over executors or attempts, or waits. Unbounded work is either indexed incrementally (E2.3) or invalidated lazily by a stamp check (E4.3). Large data are referenced, not copied (§5).

### E0.4 (Discipline)

The system is an interleaving of bounded local steps and faults. There is no shared memory except the Store's transactions, no instantaneous delivery and no global synchronous step. Safety holds under every interleaving, every fault of §1.2, and every behavior of Workers and users. Progress needs explicit assumptions (E7.4). Deterministic safety under faults is claimed. Reducing the probability of failure is not: that needs a probabilistic reliability model. The formal runtime model and the conformance of a real implementation (Rust, HTTP, a concrete database) are separate obligations.

## 1. Distributed machine system

This section has no Entelia notion. It is the physical execution environment the Engine is built on.

### E1.1 (System)

$$\mathcal D=(P,S,N),\qquad P=(P_i)_{i\in I},\qquad P_i=(X_i,\delta_i).$$

Each machine $P_i$ has a local state $x_i\in X_i\cup\{\bot\}$ ($\bot$ when crashed) and a local transition relation $\delta_i$. Each local step may consume a message, send messages and submit one Store transaction. $S$ is the Store (E1.3) and $N$ the network (E1.2). Transitions:

$$\to_{\mathcal D}=\to_{\mathrm{local}}\cup\to_{\mathrm{store}}\cup\to_{\mathrm{network}}\cup\to_{\mathrm{fault}}.$$

A local step changes one $x_i$, may add messages to $N$, and may submit one transaction. A store step applies one submitted transaction atomically and puts its response in $N$. Network steps and faults are below. Machines may join, which enlarges $I$. A machine that leaves takes no more steps.

### E1.2 (Network and faults)

$N$ is a finite multiset of packets $(\mathit{src},\mathit{dst},m)$. Transport authentication identifies the sending machine; that is runtime identity, not Kernel authority. The fault model, all of it nondeterministic and unbounded in number:

| Fault | Transition |
|---|---|
| Machine crash | $x_i:=\bot$: local state lost; transactions already applied stay applied |
| Machine restart | $\bot\to x_i^{0}$, a fresh initial local state |
| Message loss | remove a packet |
| Message duplication | copy a packet |
| Message delay and reordering | no step is forced; packets are unordered |
| Network partition | packets between two sets of machines are lost, or not delivered, for a while |

Store responses are packets too, so a client may never learn whether its transaction was applied (an uncertain outcome). A machine fault never changes the Store.

### E1.3 (Store contract)

The Store holds a map $\mathit{Keys}\rightharpoonup\mathit{Vals}$ and applies transactions

$$T=(R,\varphi,W):\quad\text{read keys }R,\ \text{if }\varphi(\text{values of }R)\text{ then write }W,$$

and returns the read values and whether $\varphi$ held. Assumed contract, not proved:

- **Atomic:** a transaction is applied entirely or not at all.
- **Durable:** an applied transaction survives every machine fault.
- **Serializable:** applied transactions have a total order consistent with their effects (one logical Store state).
- **Conditional:** writes happen only when $\varphi$ holds on the current values (compare-and-set).
- **Recoverable:** after a Store restart its state is that of the applied transactions.

An **object area** holds immutable objects under content-derived names: $\mathit{put}(o)$ returns $\mathit{id}(o)$, and $\mathit{get}(\mathit{id})$ returns $o$ or nothing. An object becomes durable before $\mathit{put}$ returns. How the Store is replicated or distributed is a later refinement.

## 2. Engine architecture

### E2.1 (Components)

$$\mathcal E=\mathsf{Store}+\mathsf{EngineNodes}+\mathsf{Workers}+\mathsf{Users}+\mathcal P_{EW}+\mathcal P_{UE},$$

all of them machines of §1.

| Component | Holds |
|---|---|
| Store | The versioned Kernel state and journal, indexes, attempt table, boundary tables, objects (E2.2) |
| Engine node | Volatile: scheduling choices, open connections, caches. Any number of nodes; any node can process any message |
| Worker | Volatile: received contexts, its own computation state (§3) |
| User | Its own requests and responses (§6) |

The projection $\pi_E$ reads the Kernel state at the Store's head (E2.2). Only Store transactions submitted by Engine nodes change it.

### E2.2 (Durable representation)

The Store keeps a version $\Sigma(n)$ for every journal length $n$ still restorable, and a head:

$$\mathit{head}=(n,\eta),\qquad \Sigma(n)=(\widehat M_n,\widehat X_n).$$

- **Representation.** $\widehat M_n$ represents $M_n$. Keys hold the ownership and channel entries. Private data and payloads are held as descriptors: small values that refer to objects (§5).
- **Indexes.** $\widehat X_n$ are the indexes of E2.3.
- **Journal.** The journal is the chain of records from the head back to genesis, one record per version, each of bounded size (descriptors, not data).
- **Commits.** A commit writes version $n+1$ by changing a bounded number of keys; unchanged entries are shared (persistent maps).

Invariants:

$$\operatorname{Rep}(\widehat M_n)=\operatorname{Replay}(M_0,J_{\le n}),\qquad \widehat X_n=\operatorname{Idx}(J_{\le n},M_n).$$

$\operatorname{Rep}$ resolves descriptors through the object area. This is the snapshot allowance of K6.2, and it makes a restore one head change (E7.2). Versions older than the restorable horizon are collected, a bounded number per step.

### E2.3 (Indexes)

Every Kernel premise the Engine checks is answered by a bounded number of Store reads. Each record updates the indexes by a bounded amount.

| Index | Answers (Kernel) | Updated by |
|---|---|---|
| $\mathrm{cre}\mapsto a$ | $\operatorname{Live}(k,\mathrm{cre})$ (K2.3) | Provision, termination |
| $a\mapsto(\nu_a,\#O_a)$ | Commit counter of $a$ (incremented by every record that changes $\Gamma(a)$ or $O_a$); endpoint count (termination premise) | Those records |
| $e\mapsto(\text{allocating ref},\text{control?})$ | $\operatorname{ChanAlloc}$, $\operatorname{Chan}$, $\operatorname{Ctl}$, $\operatorname{Protected}$ (K2.3, K4.2) | Records allocating or removing channels |
| $\mathrm{rq}\mapsto(\operatorname{RequestInfo},\text{outcome?})$ | $\operatorname{RequestInfo}$, $\operatorname{HasOutcome}$ (K2.4) | Request and resolving records |
| $g\mapsto(\text{subject},\alpha,\text{issuer},\text{attributed?},\text{revoked?})$ | $\operatorname{Issued}$, $\operatorname{IssuerOf}$, $\operatorname{Attributed}$, $\operatorname{Revoked}$, $\operatorname{GrantOK}$ (K2.5) | Issuance, provision, revocation |
| $\mathrm{cre}\mapsto\text{endorsed?}$ | $\operatorname{Trusted}$ (with $A_0$) | Endorsement |
| $n\mapsto R(n)$ | Root's registry (K4.3), as a persistent map inside $b_\rho$'s representation | Publication, unpublication, registration, termination |

$\operatorname{Authorized}(k,\mathrm{cre},x)$ is an existential over held grants, and an executor may hold unboundedly many. So a proposal names its witness grant $\mathit{gid}$, and the Engine checks $\operatorname{Held}(J,\mathrm{cre},\mathit{gid})\land\neg\operatorname{Revoked}(J,\mathit{gid})\land\operatorname{Permits}(\alpha,x)$ in bounded steps. A wrong witness only rejects the result.

## 3. Workers

### E3.1 (A Worker is an arbitrary machine)

A Worker $\mathcal W=(X_W,\to_W)$ is a machine of §1 with any internal behavior. It may call external APIs, run model inference, access files and networks, keep internal state, run for a long time, be nondeterministic and cause external side effects. The Engine does not interpret its internal steps. It observes only the interface relation

$$c\xRightarrow{\mathcal W}r\qquad\text{or}\qquad c\xRightarrow{\mathcal W}\mathsf{fail},$$

from the $\mathsf{Execute}$ message carrying context $c$ to a $\mathsf{Result}$ or $\mathsf{Fail}$ message. Some runs return nothing. With the external environment $z$ (§7.3) the full behavior is $(c,z)\Rightarrow(r,z')$. This is an abstraction of the interface, not an assumption of purity.

### E3.2 (Worker contract)

| Property | Required |
|---|---|
| Internal computation pure, deterministic or stateless | No |
| Termination in finite time | No (not assumed for safety) |
| No direct change to the Kernel state | Yes, structurally: Workers submit no Store transaction except object puts, and objects are invisible until committed (§5) |
| A returned result satisfies the specification | Yes, checked by the Engine or trusted (E4.5) |
| A result is attributed to its attempt | Yes, structurally: by the attempt token (E4.1) |
| No logical output before commit | Yes, structurally: logical outputs are written only by the commit transaction |

"Stateless" means non-authoritative: a Worker holds no authoritative executor state. Its uncommitted result is disposable.

### E3.3 (Retry)

Re-running a computation is safe for the logical state, because an uncommitted result changes nothing. It may not be safe for the external environment. Each specification version declares a **retry class**:

| Class | Meaning | Engine may start a new attempt after an uncertain one |
|---|---|---|
| $\mathsf{free}$ | No external effect, or a read-only one | Always |
| $\mathsf{keyed}$ | Idempotent under the attempt's durable key | Yes, passing the same key |
| $\mathsf{never}$ | Irreversible or unknown effect | Only after the uncertainty is resolved by its Core protocol |

Engine recovery preserves the logical state and can start a new attempt. Worker recovery handles external effects, duplicate execution and intermediate results under the Worker's own contract (Core).

## 4. Execution protocol

### E4.1 (Attempts)

An attempt is a computation in flight, stored durably so that any Engine node can process it:

$$f(x)=(\mathrm{cre}_a,s_a,\eta,\nu_a,\mathit{win},\mathit{st}),\qquad \mathit{st}\in\{\mathsf{active},\mathsf{committed},\mathsf{failed}\}.$$

- **Token.** $x$ is a fresh token. It is also the durable key of the retry class $\mathsf{keyed}$.
- **Stamps.** $\eta$ and $\nu_a$ are the generation and $a$'s commit counter at the start.
- **Window.** $\mathit{win}$ is at most $B$ triples $(p,\chi_p,v_p)$: $p\in O_a$, $\chi_p$ the allocating reference of its channel, and $v_p\preceq h(\bar p)$ a part of the incoming value, as descriptors.

The context is $c=(\operatorname{enc}^{-1}\Gamma(a),(p,v_p)_{p\in\mathit{win}})$, with data as descriptors (§5). A window need not cover all of $a$'s view: the selected-input contract makes a partial view sound. Choosing endpoints and parts is scheduling policy. In a concrete $C$ of message occurrences (K-A1), a part is a set of message descriptors.

Several attempts for one executor are safe: the commit counter lets at most one of them commit (E4.3). At most one active attempt per executor is a scheduling policy.

### E4.2 (Messages $\mathcal P_{EW}$)

| Message | Direction | Content |
|---|---|---|
| $\mathsf{Register}(\Sigma_w,\mathit{modes})$ / $\mathsf{Registered}$ | W→E / E→W | Supported specification versions, checking modes (E4.5), retry classes. Runtime registration only; logical Provider registration is a Root commit |
| $\mathsf{Ready}(c)$ / $\mathsf{Hint}(c,\mathit{yes})$ | E→W / W→E | Advisory readiness; never a premise |
| $\mathsf{Execute}(x,c)$ | E→W | Attempt token and context |
| $\mathsf{Result}(x,\hat r,\mathit{ev})$ | W→E | Proposal $\hat r$ (K1.5, with placeholders and object descriptors) and evidence: authority witnesses, specification evidence if needed |
| $\mathsf{Fail}(x,\mathit{reason})$ | W→E | The Worker gives up |
| $\mathsf{Heartbeat}(x)$ | W→E | Liveness hint |
| $\mathsf{Cancel}(x)$ | E→W | Advisory; the attempt is already failed in the Store |
| $\mathsf{Outcome}(x,o)$ | E→W | $o\in\{\mathsf{committed},\mathsf{failed},\mathsf{unknown}\}$ |

Every message may be lost, duplicated, delayed or reordered. Every message names its attempt, and every Store transaction is conditional on that attempt's status, so late and duplicate messages are harmless. HTTP, OpenAPI, polling or streaming implement this protocol.

### E4.3 (Validation and commit)

On $\mathsf{Result}(x,\hat r,\mathit{ev})$, any Engine node:

1. **Reads** (bounded):
   - $f(x)$ and the head;
   - $a=\operatorname{Live}(\mathrm{cre}_a)$ with $\nu_a$;
   - the owners, allocations and incoming parts of the endpoints in $V,W$;
   - the index entries the premises of the kind need.
2. **Checks.**
   - Snapshot fidelity: $f(x).\mathit{st}=\mathsf{active}$, $f(x).\eta=\eta$, $a$ has specification version $s_a$, $\nu_a$ is unchanged, and every endpoint in $V,W$ is owned by $a$ with its channel's allocation unchanged. So the result was computed from the current data on the same channels. Names may be reused, so allocations are compared, not names (K2.3).
   - Presence: for each $p\in\operatorname{dom}V$, the residual $u$ with $h(\bar p)=u+V(p)$ (K1.3). Input that arrived after the start is part of $u$ and stays.
   - Every object descriptor in $\hat r$ names a durable object (§5).
   - $\operatorname{GenAdm}$ and $\operatorname{AdmKind}$ on the current state with the witnesses $\mathit{ev}$, and the specification premise by E4.5.
3. **Builds:**
   - the instantiation $\theta$ (fresh names from Store counters, references of K2.2);
   - the witness $w$ of $\operatorname{Realize}_{Op}$, with the residuals as read remainders, $|w|\le 2B+c_{\mathrm{op}}$;
   - the record $\gamma$ of $\operatorname{RecOK}$;
   - the changed keys of version $n+1$ and its index updates.
4. **Submits one transaction.** It is conditional on $\mathit{head}=(n,\eta)$, $f(x).\mathit{st}=\mathsf{active}$, $\nu_a$ and the read allocations being unchanged. If they hold, it writes version $n+1$, advances the head, increments the commit counters of the participants, and sets $f(x).\mathit{st}:=\mathsf{committed}$.

If the transaction's condition fails because another commit came first, the node re-reads and repeats from 1. Each repetition is a new bounded step. If a check of 2 fails, the node sets $f(x).\mathit{st}:=\mathsf{failed}$ by a conditional transaction.

There is no global revision check: other executors' commits in the meantime do not make a result stale. They interfere only through the checked premises: a revoked grant, a terminated requester, Root's data changed by a termination, and so on. Then the attempt fails and the executor may start again.

### E4.4 (Engine node transitions)

Each row is one bounded local step of a node with at most one transaction. Steps that submit a transaction are effective only if it applies.

| Step | Trigger and guard | Transaction | Sends | $\pi_E$ |
|---|---|---|---|---|
| Register | $\mathsf{Register}$ received | Directory entry (volatile, or a Store row for sharing between nodes) | $\mathsf{Registered}$ | stutter |
| Start$(a,i)$ | Scheduling choice; $a$ live; Worker $i$ supports $s_a$ | Put $f(x)$, $\mathit{st}=\mathsf{active}$ | $\mathsf{Execute}(x,c)$ | stutter |
| Commit$(x)$ | $\mathsf{Result}$ received; E4.3 passes | E4.3 step 4 | $\mathsf{Outcome}$; notifications for at most $B$ written endpoints | one commit $k\to_K k'$ |
| Fail$(x)$ | $\mathsf{Fail}$ received, a check failed, or a node decides (timeout, lost heartbeats, cancellation) | If $\mathit{st}=\mathsf{active}$ then $\mathit{st}:=\mathsf{failed}$ | $\mathsf{Cancel}$ / $\mathsf{Outcome}$ | stutter |
| Late$(x)$ | Message for an attempt that is not active | Read $f(x)$ | $\mathsf{Outcome}$ from its status, or $\mathsf{unknown}$ | stutter |
| Heartbeat$(x)$ | $\mathsf{Heartbeat}$ received | Optional lease renewal on $f(x)$ | — | stutter |
| Resume | Node restart, or takeover of another node's work | Read active attempts by an index page of at most $B$ entries | Retransmit $\mathsf{Execute}$ or start Fail | stutter |
| Collect | — | Delete at most $B$ finished or stale attempts, unreferenced objects or old versions | — | stutter |

Some rules for these steps:
- **Timeouts.** A timeout is a nondeterministic choice of a node; clocks are not in the safety model. Losing heartbeats is not evidence that a Worker stopped: Fail is the logical decision to accept no result for $x$.
- **Late results.** A late, duplicate or cancelled result is never committed, because every commit transaction is conditional on $\mathit{st}=\mathsf{active}$.
- **No fencing by node identity.** A node that was partitioned away and then submits an old commit is fenced by the conditions on the attempt, the head and the counters, not by node identity. No leader is needed for safety.

### E4.5 (Checking the specification premise)

The Kernel assumes no decidability of $\leadsto_s$. Registration declares a checking mode per specification version:

- **Bounded checker:** a verified procedure deciding $(b,V)\leadsto_s(b',W,\kappa)$ in bounded steps on descriptors.
- **Checkable evidence:** a certificate in $\mathit{ev}$, verified in bounded steps.
- **Trusted:** results are accepted as conforming.

E4.6 is a theorem for the first two modes. For the third it holds under the Worker contract that every accepted result satisfies $\leadsto_s$. Structural, authority, lifecycle and selected-input premises are always checked by the Engine, in every mode.

### E4.6 (Refinement)

$$S\to_{\mathcal E}S'\implies\pi_E(S)=\pi_E(S')\ \lor\ \pi_E(S)\to_K\pi_E(S').$$

The steps that change $\pi_E$ are the applied transactions of Commit and ω-Commit (E6.2), each one Kernel commit, and of Restore (E7.2), one Kernel restore. Every other step stutters: every Worker, user and network step, every fault, and every other node step. With K-A1 and K-C3, every reachable runtime state therefore projects to a valid Kernel state. Executions overlap in real time and their effects are serialized by the Store's transaction order. This is logical serializability of commits, not a claim of exactly-once external effects.

## 5. Bounded atomic commit

### E5.1 (Separating computation from commit)

$$T_{\mathrm{execution}}=T_{\mathrm{compute}}+T_{\mathrm{commit}}.$$

Computation happens outside any transaction, with no Store lock held. A commit is one transaction whose work is bounded:

$$\operatorname{Size}(\Delta\Sigma)\le L=c\cdot B,$$

counted in keys read and written, whatever $T_{\mathrm{compute}}$ and whatever the size of the data. Fixed-size commit means a bounded amount of work in the atomic section, not a constant duration.

### E5.2 (Large data by reference)

The Kernel allows data and outputs of any size, so a bounded commit cannot copy data. Large data are stored first and published by reference:

| Datum | Representation |
|---|---|
| Private data $b$ | A descriptor: an object id, or a persistent map of object ids for large structured data (Root's registry) |
| Message, output value | An object id; payloads are multisets of message descriptors |
| Journal record | Descriptors of $r$, $w$, $\gamma$; bounded size |
| State change | Bounded metadata: owners, descriptors, counters, index entries |
| Large result | Put into the object area before the $\mathsf{Result}$; the commit publishes its id |

Producing a result therefore has two phases:
1. the producer puts its objects, a Worker or a node;
2. the commit transaction makes the descriptors part of the Kernel state.

$\operatorname{Rep}$ (E2.2) maps descriptors to the Kernel's values.

### E5.3 (Reference obligations)

- **Durability before visibility.** A committed version names only objects already durable. Check 2 of E4.3 verifies existence; content-derived ids make the content unforgeable.
- **Invisibility of uncommitted data.** An object not named by any version reachable from the head affects neither $\pi_E$ nor any context. Contexts are built only from committed versions. A Worker may put any objects; they change nothing until committed.
- **Validity of references.** Collection deletes an object only if no version within the restorable horizon names it and no active attempt's context or result does. Objects named by a restorable version are retained.

## 6. External users and the boundary

### E6.1 (Connections and $\mathcal P_{UE}$)

| Message | Direction | Content |
|---|---|---|
| $\mathsf{Open}(\mathit{cred})$ / $\mathsf{Opened}(\kappa)$ | U→E / E→U | Opens connection $\kappa$ at some node |
| $\mathsf{Send}(\kappa,\mathit{seq},m)$ / $\mathsf{Accepted}(\kappa,\mathit{seq})$ | U→E / E→U | Input $m$ with a per-connection sequence number |
| $\mathsf{Deliver}(\kappa,\mathit{seq},m)$ / $\mathsf{Ack}(\kappa,\mathit{seq})$ | E→U / U→E | Output, delivered at least once |
| $\mathsf{Close}(\kappa)$ | either | Ends the connection |

A physical connection is not a logical channel. The Store keeps a boundary table $\mathit{Assoc}(\kappa)=(p,\chi_p)$: an endpoint $p$ of $\omega$ with its allocating reference. It is set by a node under a policy parameter that Core instantiates with authentication and Sessions; operator connections may carry operator decisions. If a node dies, the user reconnects to another node and resumes with the same association.

### E6.2 (The boundary executor)

$\omega$ is an ordinary Kernel executor whose Worker is the boundary adapter inside the nodes. Its computations are bounded and run inside one node step, so an $\omega$ result is validated by E4.3 and committed in that step:

- **ω-Commit (input).** On $\mathsf{Send}(\kappa,\mathit{seq},m)$ with $\mathit{Assoc}(\kappa)=(p,\chi_p)$ current and $\mathit{seq}$ new for $\kappa$ (recorded in $b_\omega$): an ordinary commit of $\omega$ writing $m$ (a descriptor) to $p$. An operator decision is an $\mathsf{issue}$, $\mathsf{revoke}$ or request commit of $\omega$ under $A_0$ (K2.5, K4.1).
- **ω-Commit (output).** A commit of $\omega$ that selects at most $B$ values from the incoming resources of associated endpoints and appends them to an outbox in $b_\omega$, with sequence numbers per connection.
- **Deliver** (stutter). Send one outbox entry. On $\mathsf{Ack}$, an ω-Commit removes that entry.

Delivery is at least once and survives node crashes, because the outbox is committed data; the user deduplicates by $\mathit{seq}$. All external I/O is a sequence of $\omega$ commits, so it follows the Kernel's rules for data, authority and history. A user receives no Kernel data except what is delivered from its associated endpoint.

### E6.3 (Reaching managed executors)

Binding excludes $\omega$ (K4.5): binding uses both parties' control links, and $\omega$ has none. External traffic reaches a managed executor $b$ through a connector, using existing Kernel operations:

1. $\omega$ requests from $\rho$ the provision of a connector $g$ with a service link (K3.3, case $p=\rho\ne a$: the service endpoint is transferred to $\omega$ over the boundary link).
2. $g$ requests a binding to $b$'s registration (K4.5).
3. $g$ transfers its endpoint of the bound channel to $\omega$ over the service link (K5.2), if $\omega$ accepts moves.

$\omega$ then holds a direct channel to $b$, and associations name its endpoint. Core defines the connector specification.

## 7. Faults and recovery

### E7.1 (Machine faults)

- **Engine node crash.** Its volatile state is lost; every attempt, association and committed datum is in the Store. Any other node continues: it receives later messages and resumes active attempts (Resume). Logical executors are unaffected.
- **Worker crash.** Its computation is lost. The attempt stays $\mathsf{active}$ until a node decides Fail. The executor is then started again on any compatible Worker, under its retry class (E3.3). Re-execution starts from the last committed data; intermediate computation state is not recovered and is not needed.
- **Uncertain transaction.** If the response to a commit is lost, the node, or any other node, reads $f(x).\mathit{st}$ to learn the outcome. A repeated commit cannot apply twice, because of the condition on $\mathit{st}$.
- **Partition.** Machines cut off from the Store cannot change it. When they reconnect, their stale transactions fail their conditions.

A fault changes no Store key, so it stutters.

### E7.2 (Restore)

On an operator request to restore the prefix of length $i$, with $i\le|J|$ and $\operatorname{RecoveryAuthorized}(J,i)$ (a bounded policy parameter): one transaction, conditional on the head, sets $\mathit{head}:=(i,\eta+1)$. This projects to the Kernel restore (K7.2). Nothing is iterated:
- active attempts fail their $\eta$ check;
- associations whose endpoint was allocated in the discarded branch fail their allocation check;
- the outbox is restored with $b_\omega$, and outputs already delivered from the discarded branch carry their generation (K7.4);
- stale entries are collected a bounded number per step.

Old Worker results are never applied to the restored state.

### E7.3 (External effects)

For external Worker or Tool behavior, the outside environment $z$ and its transitions are modeled separately. Engine recovery and Kernel restore return logical data, not $z$. If a retry may repeat an external action, the specification's retry class and its Core protocol decide. Possible contracts: read-only, idempotent with a durable key, compensatable, or irreversible/unknown. Recovery never asserts exactly-once execution or undoes an irreversible action. Uncertain outcomes are recorded and resolved by that protocol before a retry when required. The closed-world recovery theorem excludes external side effects.

### E7.4 (Conditional recovery)

Safety holds under every fault. Resuming execution needs conditions, which become explicit hypotheses:
- the Store is available;
- some compatible Worker and some Engine node are eventually up and connected;
- messages between them are eventually delivered;
- Workers eventually answer.

Under these conditions, every executor that is ready at some point eventually has an attempt that commits, or fails a premise for a reason in the committed state. This is a liveness statement and is separate from E-T1–E-T10.

## 8. Verification

### E8.1 (Obligations)

| ID | Theorem |
|---|---|
| E-T1 | Distributed machine validity: the system of §1 is a well-defined transition system; faults, network and Store steps are as specified; every machine step is bounded (E0.3). |
| E-T2 | State ownership: only applied Store transactions submitted by Engine nodes change $\pi_E$ or the Engine's durable tables. Workers and users change only objects, which are invisible until committed. |
| E-T3 | Protocol soundness: a committed result came from a $\mathsf{Result}$ for an active attempt; contexts contain only $\Gamma(a)$ and parts of $a$'s incoming values, fixed at Start; a user receives only outputs of its associated endpoint. |
| E-T4 | Kernel refinement: E4.6. With K-A1 and K-C3, every reachable runtime state projects to a valid Kernel state. The store and index invariants of E2.2 are part of the proof. |
| E-T5 | Concurrent realizability (witnesses): attempts of distinct executors overlap and commit in either order; one writes to the other while both are in flight, and both commit. For every Kernel commit from a valid state (K-B), some runtime execution realizes it. |
| E-T6 | Atomic commit: no reachable Store state represents a partially applied Kernel commit; contexts are built only from committed versions. |
| E-T7 | Bounded commit: every transaction changes at most $L$ keys, independent of computation time, state size and data size; uncommitted objects are invisible, committed ones durable. |
| E-T8 | Fault isolation: crashes, restarts, message faults and partitions never change $\pi_E$; failed, cancelled, duplicate and late results never change it. |
| E-T9 | Machine replacement: after any set of node and Worker crashes, every live executor can be started on another machine. The committed data it needs are in the Store. |
| E-T10 | Recovery safety: each attempt commits at most once; after a crash, partition or restore, no result of an attempt started before it is committed against a later generation; a restore projects to a Kernel restore. |
| E-T11 | Input preservation: a commit consumes exactly the selected values; every unselected value, including values that arrived after Start, remains. |
| E-T12 | Conditional recovery (liveness): E7.4, under its hypotheses. |

### E8.2 (Witnesses)

Construct finite runs for:
- two overlapping attempts completing in both orders, with messages exchanged while both are in flight;
- a Worker crash and re-execution on another Worker;
- an Engine node crash with the attempt finished by another node;
- a lost commit response resolved by reading the attempt;
- a late result after Fail;
- a duplicate Result;
- a partitioned node's stale commit;
- a large result put as an object and published by a bounded commit;
- a restore with an old Worker result in flight;
- user input, output and acknowledgement through $\omega$, with a duplicate Send;
- the connector path of E6.3.

## 9. Kernel interface

### E9.1 (What the Engine uses)

The Engine uses the Kernel as defined, with no new transition or premise:

| Engine need | Kernel definition | Verdict |
|---|---|---|
| Commit a result computed earlier, concurrently with others | Commit judged on the state at commit (K1.6); selected input (K1.3) | Sufficient, with commit-counter and allocation checks (E4.3) |
| Partial, bounded contexts | Results depend only on selected values (K1.3) | Sufficient |
| Input arriving during a computation | Read remainder taken from the current payload (K1.3, K1.6) | Sufficient; the Engine uses the residual as remainder |
| Same channel lifetime | $\operatorname{ChanAlloc}$, $\operatorname{Chan}$ (K2.3) | Sufficient |
| Bounded premise checks | Journal predicates indexable record by record; $\operatorname{Authorized}$ existential | Sufficient, with grant witnesses in proposals (E2.3) |
| Large data in bounded commits | Data are values of $C$ | Sufficient: descriptors represent values through $\operatorname{Rep}$ (E5.2) |
| Commit-time names and references | $\operatorname{Inst}$ (K1.5) | Sufficient; Store counters give freshness |
| Restore without replay | Snapshots allowed if they equal replay (K6.2) | Sufficient (E2.2) |
| Stale results after restore | Generation $\eta$ (K7.2) | Sufficient (attempts carry $\eta$) |
| External input and output | $\omega$ as an ordinary executor (K4.1) | Sufficient; managed executors are reached through a connector (E6.3) |
| Long computations, failure, retry | Not Kernel concepts; an uncommitted result changes nothing (K1.6, K7.1) | Sufficient |

### E9.2 (Assumptions on model parameters)

For bounded steps, the model parameters the Engine evaluates must be computable in bounded steps on descriptors of size at most $B$. These parameters are:
- $\operatorname{enc}$ and its decoder;
- $\operatorname{Permits}$, $\operatorname{Accepts}$, $\operatorname{RevokeOK}$ and $\operatorname{RecoveryAuthorized}$;
- the registry reading, through its index;
- the substitution and the protocol messages.

The payload monoid needs a bounded representation of parts and residuals; multisets of message descriptors satisfy this, as does the K-A1 model. $\ell$ needs one of:
- to admit every computation the Engine commits (true when total, as in K-A1);
- a bounded check.

Specifications are checked by E4.5. These are assumptions of the runtime model, not Kernel changes.
