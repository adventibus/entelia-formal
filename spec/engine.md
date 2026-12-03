# Entelia — Engine

**Runtime specification draft** · Depends on [`kernel.md`](kernel.md).

## 0. Role and discipline

### E0.1 (Role)

The Kernel defines which committed transitions are legal. The Engine defines how independent programs on real, distributed machines realize them. The parts are the Engine, the Workers, the external users, and an unreliable network. The Engine adds no Kernel semantics. Every Engine step projects to one Kernel transition or to none (E3.5).

| Layer | Owns |
|---|---|
| Kernel | Legal data transitions, Provider, authority, atomic commit, history, restore |
| Engine | Machines, messages, attempts, snapshots, validation, durable commit, crash and restore realization |
| Core | Agent execution model (execution, handler, event), standard Providers, SDK |

Running a computation, whether it starts, is still running, failed or timed out, is Engine state. The Kernel sees only committed results. A computation may observe a snapshot and finish later, while other commits interleave. It is sound because of the Kernel's selected-input contract (K1.3): a result is judged on the state at commit, it may depend only on the values it selects, and the commit leaves in place every value that arrived later. The Engine never commits a result whose validity depends on what is absent from a buffer.

### E0.2 (Bounded steps)

Every transition of every machine is a **bounded local step**:

1. It belongs to one machine and reads and writes only that machine's state.
2. It receives at most one message and sends at most a fixed number $c_{\mathrm{out}}$ of messages.
3. It performs at most $c\cdot B$ primitive operations, where $B$ is the frame bound below. A primitive operation is a get, put or delete on a finite map, an append to a log, a counter increment, or one evaluation of a model parameter declared bounded (E7.2).

The constants do not depend on the size of the Kernel state, the journal, the number of executors, or the number of attempts in flight. The **frame bound** $B$ bounds every protocol message, every context, every proposal ($|V|+|W|\le B$, encoded data at most $B$) and every journal record. A computation that needs more is split into several executions by its specification. A step never scans the journal, replays it, iterates over all executors or attempts, or waits. Anything that would need an unbounded loop is either indexed incrementally (E2.2) or invalidated lazily by a stamp check (E5).

### E0.3 (Discipline)

There is no shared memory between machines, no instantaneous delivery and no global synchronous step. The system is an interleaving of bounded local steps. Safety holds under every interleaving, every loss, duplication, reordering or delay of messages, and every crash. Progress needs explicit separate assumptions (E6.3). The formal runtime model and the conformance of a real implementation (Rust, HTTP, storage) are separate obligations.

## 1. Machines

### E1.1 (System state)

$$S=(e,(w_i)_{i\in I},(u_j)_{j\in H},N).$$

$e$ is the Engine, the $w_i$ are Workers, the $u_j$ are external users, and $N$ is the network. A step of $S$ is one bounded local step of one component. When the step receives a message, that message is removed from $N$; the messages it sends are added to $N$. The sets $I$ and $H$ may grow when machines join; a machine that leaves simply takes no more steps.

### E1.2 (Network)

$N$ is a finite multiset of packets $(\mathit{src},\mathit{dst},m)$ with $|m|\le B$. Besides delivery to a machine's receive step, the network has three steps: **lose** (remove a packet), **duplicate** (copy a packet) and **wait** (no change). Packets are unordered, so reordering is free. There is no delivery guarantee and no bound on delay. Transport authentication identifies the sending machine. That is runtime identity, not Kernel authority.

### E1.3 (Engine)

$$e=(D,X,F,R,\mathit{Conn},O).$$

- **Durable part.** $D=(\Sigma,\mathit{head},\beta,\mathit{ctr})$:
  - $\Sigma$ is the versioned Kernel store (E2.1).
  - $\mathit{head}$ is the current version, carrying $k=(M,J,\eta)$.
  - $\beta$ is the boot epoch.
  - $\mathit{ctr}$ is the fresh-name and token counters.
- **Derived indexes.** $X$, versioned with $\Sigma$ (E2.2).
- **Volatile part.**
  - $F$: attempts in flight (E2.3).
  - $R$: the Worker directory.
  - $\mathit{Conn}$: user connections and their associations (E4.1).
  - $O$: a bounded cache of recent attempt outcomes.

The projection is $\pi_E(S)=k(\Sigma,\mathit{head})$. Only Engine steps change $D$ or $X$.

### E1.4 (Worker)

$$w=(\Sigma_w,\mathit{jobs},\mathit{local}),$$

where $\Sigma_w$ is the set of supported specification versions, $\mathit{jobs}$ maps attempt tokens to received contexts, and $\mathit{local}$ is the Worker's private computation state. Worker steps:

- register;
- receive $\mathsf{Execute}(x,c)$;
- internal computation steps, each bounded, any number of them, possibly never finishing;
- send $\mathsf{Result}$, $\mathsf{Fail}$ or $\mathsf{Heartbeat}$;
- receive $\mathsf{Cancel}$;
- crash, which sets $\mathit{jobs}$ and $\mathit{local}$ to empty;
- restart.

A Worker has no step that touches $e$. Its only effect on the Kernel is a $\mathsf{Result}$ message, which the Engine may commit. A Worker may be wrong, slow, duplicated or malicious; safety does not depend on it, except through the specification check of E3.6.

### E1.5 (External users)

A user $u$ is an arbitrary machine: a person's client, a program or an external service. It sends and receives the messages of $\mathcal P_{UE}$ (E4). Its behavior is unconstrained, and safety holds against any user. A user is not a Kernel principal. Which logical endpoint a connection speaks for is Engine and Core policy (E4.1).

### E1.6 (Storage and crash)

$D$ survives an Engine crash; $F$, $R$, $\mathit{Conn}$ and $O$ are lost. Each Engine step writes $D$ in one atomic batch of bounded size, or not at all (the storage contract). Physical storage correctness is an assumption of this contract, not a theorem.

## 2. Engine state

### E2.1 (Versioned Kernel store)

$\Sigma$ keeps a version $\Sigma(n)$ for every journal length $n$ still restorable. Each version holds:
- the state $M_n$;
- the generation it was written in;
- the indexes $X(n)$.

The journal is the chain of records from the head back to genesis. A commit creates version $n+1$ from version $n$ by changing a bounded number of entries (persistent maps: unchanged entries are shared). Invariant:

$$\Sigma(n).M=\operatorname{Replay}(M_0,J_{\le n}).$$

This is the snapshot allowance of K6.2. It makes a Kernel restore one pointer change (E5.2) instead of a replay. Versions older than the restorable horizon are collected, a bounded number per step.

### E2.2 (Indexes)

Every Kernel premise the Engine checks is answered by a bounded number of lookups in indexes that each record updates by a bounded amount. Each index equals its definition on $J$ and $M$, an invariant kept by every commit and restore.

| Index | Answers (Kernel) | Updated by |
|---|---|---|
| $\mathrm{cre}\mapsto a$ | $\operatorname{Live}(k,\mathrm{cre})$ (K2.3) | Provision, termination |
| $a\mapsto(\nu_a,\#O_a)$ | Data version of $\Gamma(a)$; endpoint count (termination premise) | Every change of $\Gamma(a)$ or $O_a$ |
| $e\mapsto(\text{allocating ref},\text{control?})$ | $\operatorname{ChanAlloc}$, $\operatorname{Chan}$, $\operatorname{Ctl}$, $\operatorname{Protected}$ (K2.3, K4.2) | Records allocating or removing channels |
| $\mathrm{rq}\mapsto(\operatorname{RequestInfo},\text{outcome?})$ | $\operatorname{RequestInfo}$, $\operatorname{HasOutcome}$ (K2.4) | Request and resolving records |
| $g\mapsto(\text{subject},\alpha,\text{issuer},\text{attributed?},\text{revoked?})$ | $\operatorname{Issued}$, $\operatorname{IssuerOf}$, $\operatorname{Attributed}$, $\operatorname{Revoked}$, $\operatorname{GrantOK}$ (K2.5) | Issuance, provision, revocation |
| $\mathrm{cre}\mapsto\text{endorsed?}$ | $\operatorname{Trusted}$ (with $A_0$) | Endorsement |

$\nu_a$ is a counter that changes whenever $\Gamma(a)$ changes; equal counters mean equal data.

$\operatorname{Authorized}(k,\mathrm{cre},x)$ is an existential over held grants, and the grants an executor holds are unbounded in number. So the proposal names its witness grant $\mathit{gid}$ (E3.1). The Engine checks $\operatorname{Held}(J,\mathrm{cre},\mathit{gid})\land\neg\operatorname{Revoked}(J,\mathit{gid})\land\operatorname{Permits}(\alpha,x)$ in bounded steps. A wrong witness only rejects the result.

### E2.3 (Attempts)

An attempt is a computation in flight:

$$F(x)=(\mathrm{cre}_a,s_a,\nu_a,\eta,\mathit{win},i).$$

- The token $x=(\beta,n)$ is fresh: the boot epoch and a counter.
- $\nu_a$ is $a$'s data version at the start.
- $\eta$ is the generation at the start.
- $i$ is the Worker it was sent to.
- $\mathit{win}$ is the context window: at most $B$ triples $(p,\chi_p,v_p)$. Here $p\in O_a$, $\chi_p$ is the allocating reference of $p$'s channel, and $v_p\preceq h(\bar p)$ is a part of the incoming value, so $h(\bar p)=u+v_p$ for some $u$.

The context sent to the Worker is $c=(\operatorname{enc}^{-1}\Gamma(a),\ (p,v_p)_{p\in\mathit{win}})$. A window need not cover all of $a$'s view: the selected-input contract makes a partial view sound (a result may not depend on unseen or absent values anyway). Choosing which endpoints and which parts of their values to show is the Engine's scheduling policy. In a concrete $C$ with message occurrences (K-A1), a part is a set of messages.

At most one attempt per executor is a policy, not a safety condition. Two attempts for the same executor are safe, because the second result to arrive fails the data-version check (E3.2).

## 3. Engine–Worker protocol and commit

### E3.1 (Messages $\mathcal P_{EW}$)

| Message | Direction | Content |
|---|---|---|
| $\mathsf{Register}(\Sigma_w)$ / $\mathsf{Registered}$ | W→E / E→W | Supported specification versions; runtime registration only (no Kernel change; logical Provider registration is a Root commit) |
| $\mathsf{Ready}(c)$ / $\mathsf{Hint}(c,\mathit{yes})$ | E→W / W→E | Advisory readiness; never a premise |
| $\mathsf{Execute}(x,c)$ | E→W | Attempt token and context |
| $\mathsf{Result}(x,\hat r,\mathit{ev})$ | W→E | Proposal $\hat r$ (K1.5, with placeholders) and evidence $\mathit{ev}$: authority witnesses $\mathit{gid}$, and specification evidence if the check of E3.6 needs it |
| $\mathsf{Fail}(x,\mathit{reason})$ | W→E | The Worker gives up |
| $\mathsf{Heartbeat}(x)$ | W→E | Liveness hint |
| $\mathsf{Cancel}(x)$ | E→W | Advisory; the attempt is already gone at the Engine |
| $\mathsf{Outcome}(x,o)$ | E→W | $o\in\{\mathsf{committed},\mathsf{rejected},\mathsf{unknown}\}$ |

Every message may be lost, duplicated, delayed or reordered. Tokens make a late or duplicate message harmless (E3.3). HTTP, OpenAPI, polling or streaming are implementations of this protocol.

### E3.2 (Result validation)

For $\mathsf{Result}(x,\hat r,\mathit{ev})$ the Engine checks, each in bounded steps:

1. **Current attempt.** $F(x)$ exists, $x$ carries the current boot epoch $\beta$, and $F(x).\eta=\eta$.
2. **Same executor, same data.** $\operatorname{Live}(k,\mathrm{cre}_a)=a$, its specification version is $s_a$, and $\nu_a$ is unchanged since the start. So the data the result was computed from are the current data.
3. **Same channels.** Every endpoint in $V,W$ is owned by $a$, and its channel has the same allocating reference as at the start (an endpoint added since has its current reference). Names may be reused, so allocations are compared, not names (K2.3). For each $p\in\operatorname{dom}V$ the Engine computes the residual $u$ with $h(\bar p)=u+V(p)$ (presence, K1.3). Input that arrived after the start is part of $u$ and stays.
4. **Kernel premises.**
   - Instantiate $\theta$ from the counters and the current $k$ (K1.5).
   - Check $\operatorname{GenAdm}$ and $\operatorname{AdmKind}$ on the current state, using the indexes and the witnesses $\mathit{ev}$.
   - Check the specification premise by E3.6.
5. **Witness and record.** Build the witness $w$ of $\operatorname{Realize}_{Op}$, with the residuals of 3 as read remainders, and the record data $\gamma$ of $\operatorname{RecOK}$. $|w|\le 2B+c_{\mathrm{op}}$.

There is no global revision check: the commits of other executors in the meantime do not make a result stale. What they can change, they change only through 2–4: a revoked grant, a requester that terminated, a registry entry, Root's data changed by a termination. The result is then rejected and the executor may start again.

### E3.3 (Engine transitions)

Each row is one bounded local step of $e$.

| Step | Guard | Effect | Sends | $\pi_E$ |
|---|---|---|---|---|
| Register | $\mathsf{Register}$ received | Update $R$ | $\mathsf{Registered}$ | stutter |
| Start$(a,i)$ | $a$ live; $i\in R$ supports $s_a$ | Add $F(x)$ with fresh $x$ and window | $\mathsf{Execute}(x,c)$ | stutter |
| Commit$(x)$ | $\mathsf{Result}$ received; E3.2 passes | One atomic durable write: version $n+1$ with $k'$, $X'$; remove $F(x)$; record $x\mapsto\mathsf{committed}$ in $O$ | $\mathsf{Outcome}$; read-side notifications for the at most $B$ written endpoints | one commit $k\to_K k'$ |
| Reject$(x)$ | $\mathsf{Result}$ received; E3.2 fails | Remove $F(x)$; $O[x]:=\mathsf{rejected}$ | $\mathsf{Outcome}$ | stutter |
| Fail$(x)$ | $\mathsf{Fail}$ received, or the Engine decides (timeout, lost heartbeat, cancellation, shutdown) | Remove $F(x)$ | $\mathsf{Cancel}$ | stutter |
| Late$(x)$ | Message for $x\notin F$ | Answer from $O$, else $\mathsf{unknown}$ | $\mathsf{Outcome}$ | stutter |
| Heartbeat$(x)$ | $\mathsf{Heartbeat}$ received | Update liveness metadata | — | stutter |
| Collect | — | Drop one stale $F$, $O$ or old $\Sigma$ entry | — | stutter |

The external steps of E4 and the recovery steps of E5 complete the list.

- **Timeouts.** A timeout is a nondeterministic choice of the Engine. Clocks are not in the safety model, and losing heartbeats is not evidence that a Worker stopped.
- **Fail and Collect.** Fail is the Engine's logical decision to accept no result for $x$. Collect removes one stale entry per step: a stale attempt is one whose $\beta$ or $\eta$ no longer matches.
- **Late results.** A result for an attempt that failed, was rejected or committed, or came from an older epoch or generation, is never committed: it finds no $F(x)$, or fails check 1.

### E3.4 (Bounded size)

Start reads $\Gamma(a)$, at most $B$ window entries and their allocations. Commit performs at most $2B+c_{\mathrm{op}}$ witness steps, each a bounded number of map operations on the persistent store, plus a bounded number of index updates per record. The other steps are constant. No step depends on $|J|$, $|A|$, $|L|$ or $|F|$.

### E3.5 (Refinement)

$$S\to_E S'\implies\pi_E(S)=\pi_E(S')\ \lor\ \pi_E(S)\to_K\pi_E(S').$$

The only steps that change $\pi_E$ are:
- Commit and ω-Commit (E4.2), each one Kernel commit;
- Restore (E5.2), one Kernel restore.

Every other step of $e$, every Worker, user and network step, and every crash stutter. With K-A1 and K-C3, every reachable runtime state therefore projects to a valid Kernel state. Executions overlap in real time; their effects are serialized by commit order. This is logical serializability of commits, not a claim about physical parallel writes or exactly-once external effects.

### E3.6 (Checking the specification premise)

The Kernel assumes no decidability of $\leadsto_s$, so the Engine cannot decide arbitrary specifications. For each registered specification version, registration declares one checking mode:

- **Bounded checker:** a verified procedure deciding $(b,V)\leadsto_s(b',W,\kappa)$ in bounded steps.
- **Checkable evidence:** a certificate in $\mathit{ev}$ verified in bounded steps.
- **Trusted implementation:** results are accepted as conforming.

E3.5 is a theorem for the first two modes. For the third it holds under the Worker contract that every accepted result satisfies $\leadsto_s$. Structural, authority, lifecycle and selected-input premises are always checked by the Engine, whatever the mode.

## 4. External users and the boundary

### E4.1 (Connections and $\mathcal P_{UE}$)

| Message | Direction | Content |
|---|---|---|
| $\mathsf{Open}(\mathit{cred})$ / $\mathsf{Opened}(\kappa)$ | U→E / E→U | Opens physical connection $\kappa$ |
| $\mathsf{Send}(\kappa,\mathit{seq},m)$ / $\mathsf{Accepted}(\kappa,\mathit{seq})$ | U→E / E→U | Input $m$; per-connection sequence number for deduplication |
| $\mathsf{Deliver}(\kappa,\mathit{seq},m)$ / $\mathsf{Ack}(\kappa,\mathit{seq})$ | E→U / U→E | Output $m$, delivered at least once |
| $\mathsf{Close}(\kappa)$ | either | Ends the connection |

A physical connection is not a logical channel. The Engine keeps an association $\mathit{Assoc}(\kappa)=(p,\chi_p)$: an endpoint $p$ of $\omega$ with its allocating reference, or none. The association is set by an Engine step under a policy parameter, which Core instantiates with authentication and Sessions. An operator connection may additionally carry operator decisions. Connections and associations are volatile: after a crash, users reconnect.

### E4.2 (The boundary executor)

$\omega$ is an ordinary Kernel executor whose Worker is internal to the Engine: the boundary adapter. Its computations are bounded and run inside one Engine step, so an $\omega$ result is committed in the step that produces it:

- **ω-Commit (input).** On $\mathsf{Send}(\kappa,\mathit{seq},m)$ with $\mathit{Assoc}(\kappa)=(p,\chi_p)$, $\chi_p$ current, and $\mathit{seq}$ new for $\kappa$, the Engine builds an ordinary proposal of $\omega$ that writes $m$ to $p$ and records $\mathit{seq}$ in $b_\omega$. It validates the proposal by E3.2 (checks 2–5) and commits it as one Kernel commit. An operator decision becomes an $\mathsf{issue}$, $\mathsf{revoke}$ or request commit of $\omega$ under $A_0$ (K2.5, K4.1).
- **ω-Commit (output).** The Engine commits an $\omega$ proposal that selects values from the incoming resources of $\omega$'s associated endpoints and appends them to an outbox in $b_\omega$, with per-connection sequence numbers.
- **Deliver** (stutter). Send one outbox entry to its connection.
- **ω-Commit (ack).** On $\mathsf{Ack}$, commit the removal of that outbox entry.

Delivery is at least once: an entry is resent until acknowledged, survives a crash because it is committed data, and the user deduplicates by $\mathit{seq}$. All external I/O is a sequence of $\omega$ commits, so it follows the Kernel's rules for data, authority and history. A user gets no Kernel data except what is delivered from its associated endpoint.

### E4.3 (Reaching managed executors)

$\omega$ owns only the boundary link at genesis, and binding excludes $\omega$ (K4.5: binding uses both parties' control links, and $\omega$ has none). External traffic reaches a managed executor $b$ through a connector, using existing Kernel operations:

1. $\omega$ requests from $\rho$ the provision of a connector $g$ with a service link (K3.3, case $p=\rho\ne a$: the service endpoint is transferred to $\omega$ over the boundary link).
2. $g$ requests a binding to $b$'s registration (K4.5).
3. $g$ transfers its endpoint of the bound channel to $\omega$ over the service link (K5.2), if $\omega$ accepts moves.

$\omega$ then holds a direct channel to $b$, and associations name its endpoint. Core defines the connector specification. No Kernel change is needed.

## 5. Robustness and recovery

### E5.1 (Engine crash)

A crash loses the volatile part. Reboot is one step: $\beta:=\beta+1$ (a durable write), with $F$, $R$ and $\mathit{Conn}$ empty. The Kernel state is the last durable commit, so a crash stutters. Workers keep computing; their results carry tokens of the old epoch and fail check 1, and the answer is $\mathsf{unknown}$. The Engine starts new attempts. A crash restores no earlier generation and is not a Kernel restore.

### E5.2 (Restore)

On an operator request to restore the prefix of length $i$, with $i\le|J|$ and $\operatorname{RecoveryAuthorized}(J,i)$ (a bounded policy parameter): one atomic durable write sets $\mathit{head}$ to version $i$ and the generation to $\eta+1$. This projects to the Kernel restore (K7.2). Nothing is iterated:
- attempts in flight are invalid by their $\eta$ stamp (check 1);
- the outbox is restored with $b_\omega$, and outputs already delivered from the discarded branch carry their generation (K7.4);
- an association whose endpoint was allocated in the discarded branch fails its allocation check;
- stale entries are collected one per step.

Old Worker results are never applied to the restored state. References that leave through $\omega$ carry their generation (K7.4).

### E5.3 (External effects)

For external Worker or Tool behavior, model the outside environment $z$ and its transition relation separately. Kernel and Engine rollback restore logical data, not arbitrary $z$. If a retry may re-execute an external action, the implementation must declare its contract: read-only, idempotent with a durable key, compensatable, or irreversible/unknown. Recovery cannot silently assert exactly-once execution or undo an irreversible action. Record uncertain outcomes, and reconcile or report them before retrying when required. The closed-world recovery theorem excludes external side effects. The job lifecycle with external effects is Core's.

## 6. Verification

### E6.1 (Obligations)

| ID | Theorem |
|---|---|
| E-T1 | Initialization: the initial runtime state projects to $k_0$; its indexes and versions satisfy their invariants. |
| E-T2 | Bounded steps: every transition of every machine satisfies E0.2, with constants independent of the global state. |
| E-T3 | Ownership: only Engine steps change $D$ and $X$; no Worker, user or network step changes $\pi_E$. |
| E-T4 | Refinement: E3.5. With K-C3, every reachable runtime state projects to a valid Kernel state. |
| E-T5 | Index and store correctness: $X=\operatorname{Idx}(J,M)$ and $\Sigma(n).M=\operatorname{Replay}(M_0,J_{\le n})$ are invariant. |
| E-T6 | Context integrity: a Worker receives only $\Gamma(a)$ and parts of the incoming values of $a$'s endpoints, as fixed at Start. |
| E-T7 | Snapshot fidelity: a committed result for $x$ came from a $\mathsf{Result}$ for $x$, was computed from the data $\Gamma(a)$ current at commit, and uses only endpoints of the same channel lifetimes. |
| E-T8 | At most once: each token is committed at most once, under any loss, duplication and reordering. Failed, rejected, cancelled and late results never change $\pi_E$. |
| E-T9 | Input preservation: a commit consumes exactly the selected values; every value present in an incoming resource and not selected, including values that arrived after Start, remains. |
| E-T10 | Recovery: after a crash or a restore, no result of an attempt started before it is committed; a restore projects to a Kernel restore. |
| E-T11 | Boundary safety: user input changes $\pi_E$ only by $\omega$ commits that satisfy the Kernel rules; a user receives only outputs of its associated endpoint; delivery is at least once and deduplicated by sequence number. |
| E-T12 | Concurrency and realizability (witnesses): two attempts of distinct executors overlap and commit in either order; a commit of one writes to the other while the other is in flight, and the other still commits. For every Kernel commit from a valid state (K-B), there is a runtime execution with a cooperative Worker and delivered messages that realizes it. |

### E6.2 (Witnesses)

Construct finite runs for:
- two overlapping attempts that complete in both orders, with messages exchanged while both are in flight;
- a late result after Fail;
- a duplicate Result;
- a lost Execute followed by a retry;
- an Engine crash between Commit and Outcome;
- a restore with an old Worker result in flight;
- a user input, output and acknowledgement through $\omega$, with a duplicate Send;
- the connector path of E4.3.

### E6.3 (Safety and progress)

E-T1–E-T11 are safety properties. They hold for every interleaving, network behavior and crash, without fairness. E-T12 is existential. Liveness statements, such as eventual commit of a ready executor, need explicit hypotheses: eventual delivery, Worker termination and fair scheduling. They are not claimed here.

## 7. Kernel interface

### E7.1 (What the Engine uses)

The Engine uses the Kernel as defined, with no new transition or premise:

| Engine need | Kernel definition | Verdict |
|---|---|---|
| Commit a result computed earlier | Commit judged on the state at commit (K1.6); selected input (K1.3) | Sufficient, with data version and allocation checks (E3.2) |
| Partial, bounded contexts | Results depend only on selected values (K1.3) | Sufficient |
| Input arriving during a computation | Read remainder taken from the current payload (K1.3, K1.6) | Sufficient; the Engine chooses the residual as remainder |
| Same channel lifetime | $\operatorname{ChanAlloc}$, $\operatorname{Chan}$ (K2.3) | Sufficient |
| Bounded premise checks | Journal predicates are indexable record by record; $\operatorname{Authorized}$ is existential | Sufficient, with grant witnesses in proposals (E2.2) |
| Commit-time names and references | $\operatorname{Inst}$ (K1.5) | Sufficient; counters give freshness |
| Restore without replay | Snapshots allowed if they equal replay (K6.2) | Sufficient (E2.1) |
| Stale results after restore | Generation $\eta$ (K7.2) | Sufficient (Engine stamps attempts) |
| External input and output | $\omega$ as an ordinary executor (K4.1) | Sufficient; external traffic reaches managed executors through a connector (E4.3) |
| Long computations, failure, retry | Not Kernel concepts; a result never committed changes nothing (K1.6, K7.1) | Sufficient |

### E7.2 (Assumptions on model parameters)

For bounded steps, the model parameters the Engine evaluates must be computable in bounded steps for inputs of size at most $B$. These parameters are:
- $\operatorname{enc}$ and its decoder;
- $\operatorname{Permits}$, $\operatorname{Accepts}$, $\operatorname{RevokeOK}$ and $\operatorname{RecoveryAuthorized}$;
- the registry reading;
- the substitution and the protocol messages.

The payload monoid needs:
- decidable parts ($v\preceq h$);
- a computable residual, true for the K-A1 model.

$\ell$ needs one of:
- to admit every computation the Engine commits (true when it is total, as in K-A1);
- a bounded check.

Specifications are checked by E3.6. These are assumptions of the runtime model, not Kernel changes.
