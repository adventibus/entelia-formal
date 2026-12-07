# Entelia — EM and DEM redesign (rationale)

*Historical: its terms are those of 2026-12-05. Current terms: executor and channel identity (was creation reference $\mathit{Cre}$, $\mathit{ChanRef}$), context (EM) and local view (DEM), restore (the transition to a journal prefix) and recovery (continuing after Worker failure, revoke or restore), global step; see [`execution.md`](execution.md), [`distributed.md`](distributed.md) and the glossary of `reports/naming/proposal.md` §2.*

**Released in v0.1.0 (2026-12-08).** **Rationale, adopted 2026-12-05.** [`execution.md`](execution.md) and [`distributed.md`](distributed.md) are the specifications; where they differ from this document, they hold. This document keeps the reasons that led to them. Foundation ($\mathsf M_0$–$\mathsf M_5$) is unchanged.

**Audit of 2026-12-05** (`DESIGN_PRINCIPLES.md` §0: is this an actual problem?). Removed, with nothing put in their place:

- naming newly created resources inside data, and any substitution of references into data (R4.3, R8): no requirement; identity serves history, replay and restore, not addressing;
- the `RecoveryAuthorized` predicate on restore (R4.2): who may restore is not part of the meaning of restore;
- SEM encodings, type contracts and program contracts (R2), and a mandatory Root and operator boundary in genesis (R5): SEM is designed when that model is reached;
- Pending/Done, reconciliation and external-effect patterns (R6.6, D-7), the SDK (R6.7), and the Tool scenario of the Lean plan (S6): not DEM semantics;
- D-R under a total $\ell$ (R6.3): replaced by the transport result D-T of `distributed.md`, which holds for every $\ell$.

## R0. Diagnosis

The current EM defines thirteen result kinds. Seven of them are protocols: $\mathsf{rej}$, $\mathsf{publish}$, $\mathsf{unpublish}$, $\mathsf{endorse}$, $\mathsf{issue}$, $\mathsf{revoke}$, $\mathsf{bind}$. The structural ones ($\mathsf{prov}$, $\mathsf{term}$) are fixed compositions of $\mathsf M_5$ steps. All of them exist because the EM had no general notion of an atomic composition: every atomic unit had to be named.

This proposal starts from $\mathsf M_5$ instead. The EM adds no operation and does not interpret data. It adds atomic execution and history:

| Concept | $\mathsf M_5$ | EM |
|---|---|---|
| Executor | $a[d]$ | $a[d]$, unchanged: no type, no encoding |
| Execution | single reductions | a finite legal path of one executor's steps, taken as one atomic transition |
| Identity | coordinates, reusable after reduction | derived from history: the step that created the executor (R2) |
| History | none | one journal record per execution; replay and prefix restore |

$$D_E=D_5\ \text{(on resource states)},\qquad {\to_E}\subseteq{\to_5^{*}}.$$

The EM restricts no state. It recognizes certain $\mathsf M_5$ paths as atomic execution units and records them. The protocol kinds, Root, Providers, requests, registry and authority of the earlier EM are not EM or DEM concepts (R5).

Each model extends the one below to solve one problem, and adds only what that problem needs:

| Model | Problem it solves | Adds | Proves |
|---|---|---|---|
| Foundation ($\mathsf M_0$–$\mathsf M_5$) | How is computation structured? | Resources, channels, ownership, operations | Algebraic properties of the resource model |
| EM | How is computation executed atomically, traced and restored? | Atomic commit, history, replay, restore | Atomicity, lifecycle facts, commit safety, replay, restore |
| DEM | How is it executed safely when computation is concurrent and distributed? | Execution rights, activations, local views, durability | Concurrent execution safety, local-to-EM refinement, durability |
| SEM | How does the model become a useful system? | Designed when that model is reached | — |

"Robust" in the EM means logical: executions are atomic, the history explains every state, and any committed prefix can be restored. Survival of physical failures is the DEM's durability.

## R1. Resource configuration

The state is the $\mathsf M_5$ state $M=(L,o,h,\Gamma)$, with:

- resource coordinates $R_M=A\sqcup P_L$;
- private resources $a[\Gamma(a)]$ and directional resources $p[h(p)]$, all in one commutative monoid $C$.

A channel is notation for its two directional resources, given the topology:

$$e_{ac}[u,v]:=e^+[u]+e^-[v],\qquad o(e^+)=a,\ o(e^-)=c.$$

Two different operations are both written $+$:

- the $+$ between resources is disjoint union of configurations;
- the $+$ inside a resource is the monoid operation.

Access is Foundation Definition 4.7:

$$I_a=\{a\}\sqcup\overline{O_a},\qquad W_a=\{a\}\sqcup O_a.$$

The readable configuration of $a$ is

$$\mathcal R_a(M)=a[\Gamma(a)]+\sum_{p\in O_a}\bar p[h(\bar p)].$$

$a$ appends to its outgoing resources but cannot read them, unless it owns both ends.

## R2. Executor and identity

An EM executor is an $\mathsf M_5$ executor $a[d]$ with $d\in C$. The EM does not look inside $d$. There is no type set, no immutable specification, no encoding, no type preservation, and no validity check at Spawn.

**Identity is derived from history.** A coordinate $a\in U$ is not an identity, because labels may be reused after reduction. Identity is a function of the initial state and the journal:

$$\operatorname{Id}_{J}:A\rightharpoonup\mathit{Cre},$$

computed by replay. Every executor of $M_0$ gets $\mathsf{gen}(k)$. A Spawn step at position $n$ of record $i$, which creates label $c$, sets $\operatorname{Id}(c)=\mathsf{at}(\eta_i,i,n)$. Reduction of $c$ removes it. Nothing is stored in private data.

The invariant states that $\operatorname{Id}$ is defined exactly on the live executors and is injective. History $H(J,\mathrm{cre})$, references (R4.3) and, above the EM, execution rights are indexed by $\operatorname{Id}$.


## R3. Execution

### R3.1 Operations are $\mathsf M_5$ steps

The operations of the EM are the concrete $\mathsf M_5$ steps $t$ already in `GlobalStep.lean` (E6.1). Each has an *actor*, determined by the state before the step:

| Step | EM name | Actor | Effect |
|---|---|---|---|
| $\mathsf{comp}(a,d')$ | Compute | $a$ | $\ell(\Gamma(a),d')$ |
| $\mathsf{read}(\bar p,u,v)$, $p\in O_a$ | Receive | $o(p)=a$ | $h(\bar p)=u+v\ \to\ u$; $\Gamma(a)\to\Gamma(a)+v$ |
| $\mathsf{write}(p,d,v)$ | Send | $o(p)$ | $\Gamma(a)=d+v\ \to\ d$; $h(p)\to h(p)+v$ |
| $\mathsf{spawn}(a,c,v,e,\sigma)$ | Spawn | $a$ | requires $\Gamma(a)=d+v$; adds $c[v]$ and $e_{ac}[0,0]$ |
| $\mathsf{dup}(a,c,q,f,\sigma)$ | Duplicate | $a$ ($a\sim_q c$) | adds $f_{ac}[0,0]$ |
| $\mathsf{xfer}(p,q,c)$ | Transfer | $o(p)$ ($o(p)\sim_q c$) | $o\to o[p\mapsto c]$ |
| $\mathsf{redc}(e)$ | Close | the owner of both ends | requires both payloads $0$; removes $e$ |
| $\mathsf{rede}(a)$ | Terminate | $a$ | requires $O_a=\varnothing$; removes $a$ |

Receive moves data from a channel into the executor; it is not observation. The EM has no notion of observation. That is a DEM notion (R6.2).

**Transfer goes along a channel, not to a fixed executor.** The recipient of $\mathsf{xfer}(p,q,c)$ is whoever owns $\bar q$ at that step. The same holds for Send: data go to whoever owns the other end.

### R3.2 Execution and commit

An execution of $a$ is a finite sequence $\varepsilon=(t_1,\ldots,t_n)$, $n\ge1$, with

$$M_0\xrightarrow{t_1}_5M_1\xrightarrow{t_2}_5\cdots\xrightarrow{t_n}_5M_n,$$

such that:

1. **Single executor.** Every $t_i$ is legal at $M_{i-1}$ and its actor at $M_{i-1}$ is $a$.

Nothing else is required. $M_0$ and $M_n$ are valid $\mathsf M_5$ states because every step is legal.

$M_1,\ldots,M_{n-1}$ are not commit boundaries: no other execution starts from them, and the journal never shows them.

**Lifecycle.** Every step's actor is the same live executor $a$. After Terminate, $a$ has no further step, because a removed executor cannot be an actor. So an execution never spans two lifecycles of a label.

$$\frac{\varepsilon\ \text{an execution of}\ a\ \text{from}\ M\ \text{to}\ M'}{(M,J,\eta)\xrightarrow{a,\varepsilon}_E(M',\ J\mathbin\|(\eta,\operatorname{Id}_J(a),\varepsilon),\ \eta)}$$

The record is the concrete witness, as today; replay re-applies it (E6.4, unchanged).

### R3.3 One actor per commit

A commit fixes its actor. It does not limit the number or kind of steps.

**Why not mix actors.** An $\mathsf M_5$ path may interleave actors ($M_0\xrightarrow{a}M_1\xrightarrow{b}M_2\xrightarrow{a}M_3$), but the EM does not accept such a path as one execution.

- **Interaction stays asynchronous.** When $a$ sends to $b$, it changes a resource $b$ can read, but it does not run $b$. Folding $b$'s Receive into $a$'s commit would make $a$ and $b$ one joint actor, and channels would no longer be asynchronous.
- **The DEM can run executors concurrently.** E-T2 (an execution changes the private data of no executor but its actor) holds because of this rule.

A transaction over several executors would be a separate model, with rights to several executors held at once. None is needed now.

**Commit size is a semantic choice.** $\mathsf{Commit}_a([t_1,\ldots,t_4])$ and $\mathsf{Commit}_a([t_1,t_2]);\mathsf{Commit}_a([t_3,t_4])$ are both legal, but they differ:

- the second exposes an intermediate EM state to others;
- the second gives a recovery point in between.

The executor's program, not the EM, decides which one is meant.

### R3.4 What follows without extra rules

Each item below follows from the single-executor condition and step legality alone:

- **Transfer, then Send on the moved endpoint.** Rejected: the actor of that write is the new owner.
- **Spawn, then the child computes.** Rejected: the child is another actor.
- **Terminate, then any step.** Rejected: $a$ no longer exists.
- **Compute by another executor.** Rejected.
- **Order of steps.** The current EM's prescribed order (reads, compute, structural steps, cleanup, writes) is no longer prescribed; legality decides.
- **Spawn data.** The data of the new executor must already be in the parent's resource *at the Spawn step*: that is $\mathsf M_5$ rule 5.4. Preparing it (Compute), spawning, then removing the copy (Compute) is one execution. The "strict versus combined" question disappears: any legal order is one execution.
- **Multiple structural steps in one execution.** Allowed: several Duplicates, or Spawn then Transfer then Send.

### R3.5 Compositions that were kinds

| Former kind | Execution of one executor |
|---|---|
| ordinary | Receive*; Compute; Send* |
| provision | Receive*; Compute; Spawn; [Duplicate]; Transfer*; Compute; Send* (the creating executor's own steps) |
| bind | the intermediary's Duplicate along $a\sim_p c$, then Transfer of the new endpoint along $a\sim_q d$ |
| close | Receive of both directions; Compute; Close |
| termination | Transfer of the last endpoint along itself to its peer; Terminate (the peer later closes the channel in its own execution) |

The atomicity of a binding or a provision comes from the commit, not from a kind.

### R3.6 Units

| Unit | Defined by | Meaning |
|---|---|---|
| Operation | $\mathsf M_5$ | one resource transformation (a concrete step) |
| Execution | EM | a legal composition of one executor's operations |
| Commit | EM | one execution applied atomically and recorded |
| Activation | DEM | a period during which a Worker holds the right to propose one executor's executions; any number of commits |

## R4. EM state, history and references

### R4.1 State

$k=(M,J,\eta)$, unchanged. Each record is $(\eta_j,\mathrm{cre}_j,\varepsilon_j)$, where $\mathrm{cre}_j=\operatorname{Id}(a)$ is the actor's derived identity. The participants are the actor and the executors it creates.

### R4.2 Restore

Prefix restore with generation increment and $\operatorname{Reach}$ are kept. The earlier $\operatorname{RecoveryAuthorized}$ predicate is removed: who may restore is not part of the meaning of restore.

### R4.3 References

An execution can create several executors and channels. References are positions in the journal, with two types:

$$\mathit{Cre}::=\mathsf{gen}(k)\mid\mathsf{at}(\eta,i,n),\qquad \mathit{ChanRef}::=\mathsf{gen}(e)\mid\mathsf{at}(\eta,i,n).$$

Here $\eta$ is the record's generation, $i$ its index, and $n$ the position of the allocating step in $\varepsilon_i$.

- **One Spawn, two resources.** A Spawn step at position $n$ allocates both the executor $\mathsf{at}(\eta,i,n):\mathit{Cre}$ and its channel $\mathsf{at}(\eta,i,n):\mathit{ChanRef}$. The two types keep them apart. A Duplicate allocates only a channel.
- **Genesis.** Executors of $M_0$ are $\mathsf{gen}(k)$, numbered in $M_0$. Channels of $M_0$ are $\mathsf{gen}(e)$, named by their channel name.
- **Replaces E2.2.** These references replace the eight tags of E2.2.
- **Identity.** The creation reference of an executor is $\operatorname{Id}$ of R2.
- **Channel resolution.** $\operatorname{Chan}(k,r)=e$ if $r$ allocated $e$ and no later step removed it, as E2.3 does now.

## R5. What leaves the EM

The thirteen result kinds, executor types and their encodings, Root, $\omega$, control links, the registry, Providers, requests and outcomes, issuance, revocation, endorsement and authority, recipient acceptance, and Root's computation at termination. None of them is moved to another model by this design. Genesis is any valid $\mathsf M_5$ state.

## R6. DEM

**Why a model above the EM.** The EM is the ideal model with no time between observation and execution. Each execution is computed from, and applied to, the actor's current readable resources at one logical instant. This does not mean every executor knows the whole system; it means an actor's view and the state it executes on coincide.

The DEM is the model in which they differ. A Worker computes from what it observed when its activation began, while other executors commit. The DEM's task is to preserve the meaning of the execution the Worker built from its observation when that execution is applied to the actual, later state. Its central result is therefore a simulation between the Worker's local execution and the concurrent EM execution (D-Sim, R6.3). Commit legality alone is not enough.

The DEM uses the EM unchanged. It has no types and no providers. Which program runs a given executor is chosen by the implementation, from the executor's data; the abstract DEM needs no such map. Creating an executor (a Spawn in some commit) and running it (an activation) are independent events.

It adds:

- execution rights;
- activations with a local view;
- proposals and their realization;
- durability.

Workers compute; only the DEM applies.

| Held by the DEM and Store | Done by a Worker |
|---|---|
| Executor data, channel data, ownership, creation and removal, commits and journal; execution rights | The executor's computation |

### R6.1 Execution rights

For each live executor the Store holds at most one right:

$$\operatorname{Right}(\mathrm{cre})\in\{\bot\}\sqcup(\mathcal W\times X),$$

where $x\in X$ is the identity of the right. A right acquired again, even by the same Worker, gets a new identity, so the earlier right is never usable again. Expiry and time limits are implementation choices; the definition has none.

- **Not endpoint ownership.** Endpoint ownership (EM) says what an executor may access. An execution right (DEM) says who may propose the executor's executions. A holder can do nothing that the executor itself could not.
- **DEM metadata.** Rights are Store data outside the EM state: they are never journaled or replayed, and no EM premise reads them.

| DEM change | Effect |
|---|---|
| Acquire | $\operatorname{Right}(\mathrm{cre}):\bot\mapsto(w,x)$ with a fresh $x$; starts an activation |
| Release | the Worker gives the right back, alone or atomically with its last commit |
| Revoke | the DEM sets the right to $\bot$ |
| Restore | ends every right; a Worker continues only after a new Acquire (R6.5) |

An **activation** is $\mathsf{Acquire};\mathsf{Commit}_1;\cdots;\mathsf{Commit}_n;\mathsf{Release}$ (or Revoke, or Restore), with $n\ge0$. Workers of different executors compute concurrently. Concurrency lies in the computation between commits, never inside one.

### R6.2 Activation and local view

At Acquire the DEM observes the executor once. Observation changes nothing. Its result is the activation's *local view*:

$$\Lambda=(\mathrm{cre},d,\ O^\Lambda,\ (h^\Lambda(\bar p))_{p\in O^\Lambda}).$$

During the activation the Worker computes only from $\Lambda$. The DEM does not deliver later arrivals to a running activation.

After each of the activation's own commits, $\Lambda$ is updated by that commit's own operations only:

- the new data $d'$;
- what it received is removed;
- the endpoints it created or gave away are added or removed;
- payloads on channels it owns at both ends follow its own sends and receives.

Changes by other executors stay outside $\Lambda$ until a later activation. That covers both data that arrive and endpoints that others give $a$ by Duplicate or Transfer. In the actual state,

$$O_a(k)=O^\Lambda\sqcup O^{\mathrm{hidden}}_a,$$

where hidden endpoints are present in the EM but not observed by this activation.

The activation's own Spawns and Duplicates add their new endpoints to $\Lambda$ at once, under symbolic names inside the proposal. After commit, the instantiation $\theta$ (R6.3) maps those names to the actual allocations and references, and $\Lambda$ uses those from then on.

**Local-view relation.** $\operatorname{Rel}(\Lambda,k)$ holds when:

1. $\operatorname{Id}(a)=\mathrm{cre}$ and $\Gamma_k(a)=d$;
2. $O^\Lambda\subseteq O_a(k)$;
3. for every $p\in O^\Lambda$, $h_k(\bar p)=h^\Lambda(\bar p)+w_p$ for some $w_p$, the unobserved arrivals;
4. if both ends of a channel are in $O^\Lambda$, both of its payloads equal their local values ($w_p=0$ on that channel).

At Acquire, $\operatorname{Rel}$ holds with every $w_p=0$.

**Why clause 4 holds.** Clause 4 needs no new mechanism. When $a$ owns both ends, no other executor can write to, read from, move or close that channel, so only $a$'s own operations change it. This holds whether $a$ owned both ends at Acquire or built the channel in its own executions.

Clause 1 holds at commit boundaries: the Worker's computation since its last commit is not yet in either state.

**D-V (the relation is maintained).** $\operatorname{Rel}$ is preserved:

- by every commit of another actor (*external commit preservation*), by E-E1: $\Lambda$ itself is unchanged, and the actual state only adds unobserved data and hidden endpoints;
- by every commit of the activation, realized as in R6.3.

So for each incoming resource the actual payload is the local payload plus what arrived unobserved.

Two consequences:

- **Absence carries no guarantee.** The Worker may compute from anything in $\Lambda$, including the absence of a message in $\Lambda$. Messages may have arrived unobserved since.

### R6.3 Proposals and realization

A Worker cannot write the concrete EM execution:

- read residuals depend on unobserved arrivals;
- intermediate private values (received values, staged outputs and children) are bookkeeping of the witness;
- fresh names are fixed only at commit.

It proposes an abstract execution instead, and the commit realizes it.

**Abstract execution.** $\hat\varepsilon=(\hat o_1,\ldots,\hat o_m;\ d')$, where $d'$ is the final data ($\bot$ if the executor terminates). Its premises are checked step by step on the local view as the earlier operations change it:

| Operation | Premise on the running local view |
|---|---|
| $\mathsf{receive}(p,v)$ | $p$ owned; its payload is $r+v$ for some $r$ |
| $\mathsf{send}(p,v)$ | $p$ owned |
| $\mathsf{spawn}(v)\Rightarrow(x_c,x_e)$ | none |
| $\mathsf{dup}(q)\Rightarrow x_f$ | $q$ owned, its other end owned by another executor |
| $\mathsf{xfer}(p,q)$ | $p,q$ owned; $q$'s other end owned by another executor |
| $\mathsf{close}(e)$ | both ends owned; both payloads empty |
| $\mathsf{terminate}$ | no endpoints; last operation |

Arguments are endpoints of the view or symbolic names bound by earlier operations of $\hat\varepsilon$. A Receive may therefore take data the same execution sent earlier on a channel it owns at both ends, or use a channel it created.

**Projection.** A concrete execution maps to an abstract one:

- $\mathsf{read}(\bar p,u,v)\mapsto\mathsf{receive}(p,v)$, dropping the residual;
- $\mathsf{write}(p,d,v)\mapsto\mathsf{send}(p,v)$;
- $\mathsf{spawn}(a,c,v,e,\sigma)\mapsto\mathsf{spawn}(v)$;
- $\mathsf{dup}$, $\mathsf{xfer}$, $\mathsf{redc}$ and $\mathsf{rede}$ map to $\mathsf{dup}$, $\mathsf{xfer}$, $\mathsf{close}$ and $\mathsf{terminate}$;
- Compute steps map to nothing; the final data give $d'$.

**Realization.** $\operatorname{Realize}(k,a,\hat\varepsilon,\theta,w)$ holds when:

- $w$ is an EM execution of $a$ from the current $k$ (R3.2);
- its projection is $\theta(\hat\varepsilon)$, where $\theta$ instantiates the symbolic names with fresh labels, channel names and the references of R4.3;
- each read leaves the unobserved arrivals in place: where the local payload is $r+v$ and the actual payload is $r+v+w_p$, the read is $\mathsf{read}(\bar p,r+w_p,v)$.

In a commutative monoid such a decomposition always exists. Where $C$ is not cancellative there may be other decompositions, and the realization must choose this one. The record keeps $w$, and replay never re-chooses.

**Each operation under external extension.** The actual state differs from the local view only by unobserved data, hidden endpoints, and changed peers on channels whose other end $a$ does not own.

| Operation | Stable under external extension? | Reason |
|---|---|---|
| Compute (own data) | yes | private data change only by $a$ (E-E1) |
| $\mathsf{receive}(p,v)$ of observed data | yes | the actual payload is $r+v+w_p$; residual $r+w_p$ |
| $\mathsf{send}(p,v)$ on an owned endpoint | yes | $p$ is still owned; the recipient is the current owner of $\bar p$ |
| $\mathsf{close}(e)$, both ends in $O^\Lambda$ | yes | clause 4: payloads are exactly the local ones |
| $\mathsf{spawn}(v)$ | yes, given fresh names | allocation needs only absence from the current state |
| $\mathsf{xfer}(p,q)$, moving $p$ | the moved endpoint: yes | unobserved data on $\bar p$ move with $p$ to its new owner and are not lost; $\Lambda$ drops $p$ |
| $\mathsf{dup}(q)$, $\mathsf{xfer}(\cdot,q)$ | depends on the peer | needs $q$'s other end owned by another executor; it may meanwhile have come to $a$ (co-located) |
| $\mathsf{terminate}$ | can break | needs $O_a=\varnothing$; hidden endpoints make it false |

These per-operation facts are proved first, from $\mathsf M_5$ legality and E-E1. They decide what the DEM can and cannot guarantee. The EM gets no reservation, lock, mode or "terminating" state to make the last two rows stable. That would restrict the EM to solve a DEM problem.

**D-R (realizability, superseded by D-T of `distributed.md`).** Assume $\ell$ admits every computation, and that labels and channel names are unbounded, so fresh ones can be chosen absent from the current state. If $\operatorname{Rel}(\Lambda,k)$ holds and every premise of $\hat\varepsilon$ holds on the running local view, then a realization exists at $k$, unless a step of the last two rows fails on the actual state. Computes are inserted where a Send or Spawn needs a value staged and where a staged copy must be removed.

**D-Sim (activation simulation).** Fix an activation with local views $\Lambda_0\xrightarrow{\hat\varepsilon_1}\Lambda_1\xrightarrow{\hat\varepsilon_2}\cdots$, and any interleaving of other actors' commits with its own commits in the EM ($M_0\xrightarrow{B}M_1\xrightarrow{\varepsilon_1}M_2\xrightarrow{C}M_3\xrightarrow{\varepsilon_2}\cdots$). Then, as long as each realization exists:

- $\operatorname{Rel}(\Lambda_j,M)$ holds at every point;
- each $\varepsilon_j$ realizes $\hat\varepsilon_j$: it has the same new data $d'$, the same consumed values and the same outputs;
- the only difference is that unobserved data are kept in the EM: locally $(d,x)\to(d',r,z)$, and actually $(d,x+y)\to(d',r+y,z)$.

What D-Sim does *not* say: that re-running the program on the newer input $x+y$ gives the same result. It says that the execution built from $x$ is applied soundly to the extended state.

In programming terms, a Worker considers only its own input and its own operations. It never restarts, patches its state, or rebuilds a result because other executors acted meanwhile.

**Recipient.** A realized $\mathsf{xfer}$ or $\mathsf{send}$ goes to whoever owns the other end at commit, which may differ from the owner when the view was taken (R3.1). D-R guarantees legality and preserved arrivals, not the same recipient.

### R6.4 Commit

A commit from Worker $w$ under right $x$, carrying the activation's commit number $n$ and a proposal $\hat\varepsilon$, is applied atomically and durably if all of the following hold. Otherwise nothing changes.

1. $\operatorname{Right}(\mathrm{cre})=(w,x)$;
2. exactly $n$ commits have been applied under $x$;
3. a realization of $\hat\varepsilon$ exists at the current state, and the Store records the one it chooses.

A successful commit updates $\Lambda$ (R6.2) and may release the right in the same atomic step. Condition 2 identifies the proposal within its right, so a retry after a lost reply cannot apply twice.

### R6.5 Guarantees

| ID | Statement | Rests on |
|---|---|---|
| D-1 Soundness | Every DEM change of the EM state is an EM commit or restore. Rights and their changes alter no EM state. | Definition |
| D-2 Exclusive rights | At most one valid right per executor. After Release, Revoke or Restore, commits under the old right are rejected. | Condition 1; fresh identities |
| D-3 At most once | Each proposal applies at most once. The commits of an activation form a chain. | Condition 2 |
| D-4 Input stability | Arrivals and endpoints gained during an activation are preserved and never consumed by a proposal that did not see them. A proposal valid on its local view is rejected only in the cases of D-R, and is otherwise applied with the same meaning (D-Sim). | D-V, D-R, D-Sim, E-D1 |
| D-5 Restore | No commit uses a right or local view from before a restore, because Restore ends every right. | Restore rule of R6.1 |
| D-6 Durability and restart | Applied commits and rights survive crashes. DEM memory may be lost at any time; restart reads the Store. | Store contract |

**Implementation choices.** When to acquire or revoke, leases and expiry, heartbeats, timeouts, scheduling, priorities, epochs, and whether a Worker runs in the DEM's process or remotely.

## R7. Theorems

### R7.1 EM

| ID | Statement | Proof idea |
|---|---|---|
| E-A1 | A model exists: an $\mathsf M_5$ instance with $\ell$ admitting every computation and any valid $M_0$ | trivial; no envelope or policy |
| E-A2 | $k\to_E k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$ | each step is legal: `legalStep_rawStep5` |
| E-T1 Identity | a surviving executor keeps its identity $\operatorname{Id}$; each new executor gets the reference of its Spawn step | definition of $\operatorname{Id}$ by replay |
| E-T2 Isolation | an execution of $a$ leaves every other existing executor's private data unchanged | per step: only `comp`, `read` and `write` touch $\Gamma$, and only the actor's |
| E-T3 Creation | new executors appear only by Spawn steps of the actor; provenance back to $M_0$ | per step |
| E-T4 Removal | only the initiator can be removed, and only with no endpoints | `rede` actor and premise |
| E-T5 Preservation | $\operatorname{Valid}_E$ is preserved by commit and restore | invariant: valid $\mathsf M_5$ state, $\operatorname{Id}$ defined exactly on live executors and injective, replay, generations, allocation identity |
| E-C Capability | every step uses only endpoints its actor owns at that step; an executor gains an endpoint only by Spawn, Duplicate or Transfer from a connected executor | per step |
| **E-E1** View monotonicity | if $k\to_E k'$ by an initiator other than $a$, then $\Gamma'(a)=\Gamma(a)$, $O_a\subseteq O'_a$, and every $h(\bar p)$ with $p\in O_a$ only grows | per step: only $o(p)$ moves $p$, only the owner of both ends closes, and only $a$ receives on its endpoints |
| E-D1–D3 | replay, prefix recovery, reference safety | as now, with references $(\eta,i,n)$ |
| E-P Restriction | every EM invariant of reachable states, and every safety property of all executions, holds for any restriction of $\to_E$ by a higher model. Existence results (E-A1, realizability of a given execution) do not carry over | the restricted reachable states are EM-reachable |

**What becomes trivial.** Realizability (group B) becomes almost empty: an execution *is* its $\mathsf M_5$ path, so no kind-specific witness construction is needed.

**Independence from the DEM.** None of these statements mentions observation, proposals, rights or Workers. E-E1 is a general fact about commits of different actors; the DEM uses it but it was not added for the DEM.

**E-E1 in the current EM.** It fails only for a child's $\mathsf{term}$ against Root. That case is why `ord_stable` needed extra assumptions.

### R7.2 What is lost

1. **EM-atomic authority.** Authority becomes atomic only at an executor that decides and acts in one execution, and through endpoint possession. Revocation that must bind another executor needs a forwarder.
2. **EM-level types.** Type preservation and the validity of a child's data are no longer EM guarantees.
3. **EM-level guarantees from Root.** Reachability from Root, registry liveness and one outcome per request are no longer EM guarantees.
4. **Existing proofs.** Every kind-specific proof (E-B1–B4 cases, E-C2, Root and grant clauses of $\operatorname{Valid}_E$) is deleted, not migrated.

## R8. Boundary conditions

| Item | Resolution |
|---|---|
| Data | The EM does not interpret data (R2) |
| Identity | Derived from history by replay: $\operatorname{Id}(c)$ is the reference of the Spawn step that created $c$ (R2) |
| Spawn | $\mathsf M_5$ rule 5.4 as is: the child's data must be in the parent's resource at the Spawn step; preparing and cleaning up are Computes of the same execution (R3.4) |
| Composition | One live actor for every step; legality is checked step by step; one lifecycle (R3.2, R3.3) |
| Fresh references | Typed $\mathsf{at}(\eta,i,n)$ for executors and channels, and $\mathsf{gen}$ for genesis (R4.3) |
| Proposal and witness | DEM: the Worker proposes an abstract execution; commit realizes it on the current state, keeping unobserved arrivals as read residuals; the record keeps the concrete witness (R6.3, D-R) |
| Observation | DEM only: once per activation, at Acquire; the local view changes only by the activation's own commits; data and endpoints from others stay hidden until a later activation (R6.2, D-V) |
| Topology changes | Own Spawn, Duplicate, Transfer and Close update the view; Close of a channel owned at both ends is stable; Duplicate and Transfer depend on the peer; Terminate can fail on hidden endpoints. No EM restriction is added for these (R6.3) |
| Execution rights | One right per executor, identified by a fresh $x$; acquire, release, revoke; Store metadata outside the EM (R6.1) |
| Stale and duplicate proposals | Rejected by the right identity and the commit number within the right (R6.4, D-2, D-3) |
| Restore | Ends every right, so no pre-restore right or view can commit (D-5) |
| Transfer recipient | The current owner of the other end (R3.1) |

Lean stages: `execution.md` E10 and `distributed.md` D10.
