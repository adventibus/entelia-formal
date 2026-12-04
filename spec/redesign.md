# Entelia — Kernel and Engine redesign (proposal)

**Proposal, revised 2026-12-05.** The Kernel part (R1–R5, R7) is complete without any Engine notion; the Engine part (R6) builds on it. Not yet adopted: `kernel.md` and `engine.md` stay authoritative until they are rewritten from this document. R8 settles the remaining boundary conditions. Foundation ($\mathsf M_0$–$\mathsf M_5$) is unchanged.

## R0. Diagnosis

The current Kernel defines thirteen result kinds. Seven of them are protocols: $\mathsf{rej}$, $\mathsf{publish}$, $\mathsf{unpublish}$, $\mathsf{endorse}$, $\mathsf{issue}$, $\mathsf{revoke}$, $\mathsf{bind}$. The structural ones ($\mathsf{prov}$, $\mathsf{term}$) are fixed compositions of $\mathsf M_5$ steps. All of them exist because the Kernel had no general notion of an atomic composition: every atomic unit had to be named.

This proposal starts from $\mathsf M_5$ instead. The Kernel adds no operation. It gives meaning to what $\mathsf M_5$ already has:

| Concept | $\mathsf M_5$ | Kernel |
|---|---|---|
| Executor | $a[d]$ with arbitrary data | $a[s,b]$: an immutable type $s$ and changing data $b$ |
| Lifecycle | Spawn copies data; reduction removes a resource | Spawn creates a well-formed executor; termination is the executor's own last step |
| Execution | single reductions | a finite legal path of one executor's steps, taken as one atomic transition |
| History | none | one journal record per execution; replay and prefix restore |

$$D_K\subseteq D_5,\qquad {\to_K}\subseteq{\to_5^{*}}.$$

The Kernel restricts the state space and recognizes certain $\mathsf M_5$ paths as execution units. Root, Providers, requests, registry and authority grants are not Kernel concepts. They are Core protocols, run by executors whose types define them (R5).

Each layer keeps the meaning of the layers below it and adds one question:

| Layer | Question | Adds |
|---|---|---|
| Foundation ($\mathsf M_0$–$\mathsf M_5$) | What can be transformed? | Executors, private and channel resources, ownership-based steps |
| Kernel | What is one legal atomic execution? | Executor types, lifecycle, single-executor atomic composition, history |
| Engine | Who may perform it? | Execution ownership, concurrent computation, durable store |
| SDK | How is it programmed? | A context that builds an execution and commits it |
| Core | What system do executions make? | Concrete types (Root, Provider, Auth, Session, Agent, Tool), their programs and protocols |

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

## R2. Executor

Fix a set of executor types $S$, a set of creation references $\mathit{Cre}$ (R4.3), and an injective encoding

$$\operatorname{enc}:S\times\mathit{Cre}\times C\hookrightarrow C,\qquad a[s,b]:=a[\operatorname{enc}(s,\mathrm{cre},b)].$$

The creation reference is fixed for the executor's life, like $s$. It is needed because a coordinate $a\in U$ is not an identity: labels may be reused after reduction. History, and the Engine's execution rights (R6), are indexed by $\mathrm{cre}$. The notation $a[s,b]$ leaves it implicit.

The Kernel state space is

$$D_K=\{M\in D_5\mid \forall a\in A.\ \exists s,\mathrm{cre},b.\ \Gamma(a)=\operatorname{enc}(s,\mathrm{cre},b)\},$$

with creation references unique among live executors.

A type has no structure in the Kernel: no $B_s$, $I_s$, role or kind. The Kernel does not say what program an executor runs, only that its type does not change during its life.

**Program contracts are Core.** Core gives each type a program contract $\mathsf{Prog}_s$ and restricts the Kernel to executions that meet it:

$$\to_{\mathrm{Core}}\ =\ \{(k,k')\in{\to_K}\mid\text{the execution meets }\mathsf{Prog}_{s_a}\}.$$

Core invariants, for example "Root's registry names live executors" or "one outcome per request", are proved over $\to_{\mathrm{Core}}$. Kernel safety theorems and invariants carry over to it (K-P, R7.1).

A contract should be stated over what the execution received and produced, not over the residuals a concrete witness contains. Otherwise it could depend on the absence of a message. The projection $\pi$ of R6.3 is one way to state it; it is a function on concrete executions that the Kernel itself does not need.

## R3. Execution

### R3.1 Operations are $\mathsf M_5$ steps

The operations of the Kernel are the concrete $\mathsf M_5$ steps $t$ already in `Witness.lean` (K6.1). Each has an *actor*, determined by the state before the step:

| Step | Kernel name | Actor | Effect |
|---|---|---|---|
| $\mathsf{comp}(a,d')$ | Compute | $a$ | $\ell(\Gamma(a),d')$ |
| $\mathsf{read}(\bar p,u,v)$, $p\in O_a$ | Receive | $o(p)=a$ | $h(\bar p)=u+v\ \to\ u$; $\Gamma(a)\to\Gamma(a)+v$ |
| $\mathsf{write}(p,d,v)$ | Send | $o(p)$ | $\Gamma(a)=d+v\ \to\ d$; $h(p)\to h(p)+v$ |
| $\mathsf{spawn}(a,c,v,e,\sigma)$ | Spawn | $a$ | requires $\Gamma(a)=d+v$; adds $c[v]$ and $e_{ac}[0,0]$ |
| $\mathsf{dup}(a,c,q,f,\sigma)$ | Duplicate | $a$ ($a\sim_q c$) | adds $f_{ac}[0,0]$ |
| $\mathsf{xfer}(p,q,c)$ | Transfer | $o(p)$ ($o(p)\sim_q c$) | $o\to o[p\mapsto c]$ |
| $\mathsf{redc}(e)$ | Close | the owner of both ends | requires both payloads $0$; removes $e$ |
| $\mathsf{rede}(a)$ | Terminate | $a$ | requires $O_a=\varnothing$; removes $a$ |

Receive moves data from a channel into the executor; it is not observation. The Kernel has no notion of observation. That is an Engine notion (R6.2).

**Transfer goes along a channel, not to a fixed executor.** The recipient of $\mathsf{xfer}(p,q,c)$ is whoever owns $\bar q$ at that step. The same holds for Send: data go to whoever owns the other end. A protocol that needs a particular recipient states that in Core.

### R3.2 Execution and commit

An execution of $a$ is a finite sequence $\varepsilon=(t_1,\ldots,t_n)$, $n\ge1$, with

$$M_0\xrightarrow{t_1}_5M_1\xrightarrow{t_2}_5\cdots\xrightarrow{t_n}_5M_n,$$

such that:

1. **Single executor.** Every $t_i$ is legal at $M_{i-1}$ and its actor at $M_{i-1}$ is $a$.
2. **Endpoints.** $M_0,M_n\in D_K$, and $\Gamma_0(a)=\operatorname{enc}(s,\mathrm{cre},b)$.
3. **Type and identity preserved.** If $a$ survives, $\Gamma_n(a)=\operatorname{enc}(s,\mathrm{cre},b')$ with the same $s$ and $\mathrm{cre}$.
4. **Birth.** Every executor created by $\varepsilon$ is $c[\operatorname{enc}(t,\mathrm{cre}_c,d)]$ with $t\in S$ and $\mathrm{cre}_c$ the reference this step allocates (R4.3).

$M_1,\ldots,M_{n-1}$ are $\mathsf M_5$ states, not Kernel states. No other execution starts from them.

**Encoding.** Decodability is required only at the two ends of an execution. In between, $\Gamma(a)$ may be $\operatorname{enc}(s,\mathrm{cre},b)+v$: received values, outputs before their Send, or a staged child before Spawn and its cleanup. No property of $\operatorname{enc}$ beyond injectivity is assumed; in particular, $\operatorname{enc}$ need not respect $+$.

**Lifecycle.** Every step's actor is the same live executor $a$. After Terminate, $a$ has no further step, because a removed executor cannot be an actor. So an execution never spans two lifecycles of a label.

$$\frac{\varepsilon\ \text{an execution of}\ a\ \text{from}\ M\ \text{to}\ M'}{(M,J,\eta)\xrightarrow{a,\varepsilon}_K(M',\ J\mathbin\|(\eta,\mathrm{cre}_a,\varepsilon),\ \eta)}$$

The record is the concrete witness, as today; replay re-applies it (K6.4, unchanged).

### R3.3 One actor per commit

A commit fixes its actor. It does not limit the number or kind of steps.

**Why not mix actors.** An $\mathsf M_5$ path may interleave actors ($M_0\xrightarrow{a}M_1\xrightarrow{b}M_2\xrightarrow{a}M_3$), but the Kernel does not accept such a path as one execution.

- **Interaction stays asynchronous.** When $a$ sends to $b$, it changes a resource $b$ can read, but it does not run $b$. Folding $b$'s Receive into $a$'s commit would make $a$ and $b$ one joint actor, and channels would no longer be asynchronous.
- **The Engine can run executors concurrently.** K-T2 (an execution changes the private data of no executor but its actor) holds because of this rule.

A transaction over several executors would be a separate model, with rights to several executors held at once. None is needed now.

**Commit size is a semantic choice.** $\mathsf{Commit}_a([t_1,\ldots,t_4])$ and $\mathsf{Commit}_a([t_1,t_2]);\mathsf{Commit}_a([t_3,t_4])$ are both legal, but they differ:

- the second exposes an intermediate Kernel state to others;
- the second gives a recovery point in between.

The type's behaviour, not the Kernel, decides which one is meant.

### R3.4 What follows without extra rules

Each item below follows from the single-executor condition and step legality alone:

- **Transfer, then Send on the moved endpoint.** Rejected: the actor of that write is the new owner.
- **Spawn, then the child computes.** Rejected: the child is another actor.
- **Terminate, then any step.** Rejected: $a$ no longer exists.
- **Compute by another executor.** Rejected.
- **Order of steps.** The current Kernel's prescribed order (reads, compute, structural steps, cleanup, writes) is no longer prescribed; legality decides.
- **Spawn data.** The data of the new executor must already be in the parent's resource *at the Spawn step*: that is $\mathsf M_5$ rule 5.4. Preparing it (Compute), spawning, then removing the copy (Compute) is one execution. The "strict versus combined" question disappears: any legal order is one execution.
- **Multiple structural steps in one execution.** Allowed: several Duplicates, or Spawn then Transfer then Send.

### R3.5 Compositions that were kinds

| Former kind | Execution of one executor |
|---|---|
| ordinary | Receive*; Compute; Send* |
| provision | Receive*; Compute; Spawn; [Duplicate]; Transfer*; Compute; Send* (the provider's own steps) |
| bind | the intermediary's Duplicate along $a\sim_p c$, then Transfer of the new endpoint along $a\sim_q d$ |
| close | Receive of both directions; Compute; Close |
| termination | Transfer of the last endpoint along itself to its peer; Terminate (the peer later closes the channel in its own execution) |
| reject, publish, issue, … | Receive; Compute; Send (data of Core protocols) |

The atomicity of a binding or a provision comes from the commit, not from a kind.

### R3.6 Units

| Unit | Defined by | Meaning |
|---|---|---|
| Operation | $\mathsf M_5$ | one resource transformation (a concrete step) |
| Execution | Kernel | a legal composition of one executor's operations |
| Commit | Kernel | one execution applied atomically and recorded |
| Activation | Engine | a period during which a Worker holds the right to propose one executor's executions; any number of commits |
| Protocol | Core | an interaction made of executions of several executors |

## R4. Kernel state, history and references

### R4.1 State

$k=(M,J,\eta)$, unchanged. Each record is $(\eta_j,\mathrm{cre}_j,\varepsilon_j)$; the participants are the initiator and the executors it creates.

### R4.2 Restore

Prefix restore with generation increment, $\operatorname{RecoveryAuthorized}$ and $\operatorname{Reach}$ are unchanged (K7.2).

### R4.3 References

An execution can create several executors and channels, and its data may need to name them, for example a provider storing its child's identity. References are positions in the journal, with two types:

$$\mathit{Cre}::=\mathsf{gen}(k)\mid\mathsf{at}(\eta,i,n),\qquad \mathit{ChanRef}::=\mathsf{gen}(e)\mid\mathsf{at}(\eta,i,n).$$

Here $\eta$ is the record's generation, $i$ its index, and $n$ the position of the allocating step in $\varepsilon_i$.

- **One Spawn, two resources.** A Spawn step at position $n$ allocates both the executor $\mathsf{at}(\eta,i,n):\mathit{Cre}$ and its channel $\mathsf{at}(\eta,i,n):\mathit{ChanRef}$. The two types keep them apart. A Duplicate allocates only a channel.
- **Genesis.** Executors of $M_0$ are $\mathsf{gen}(k)$, numbered in $M_0$. Channels of $M_0$ are $\mathsf{gen}(e)$, named by their channel name.
- **Replaces K2.2.** These references replace the eight tags of K2.2.
- **Within one execution.** An execution's own steps refer to what it creates by these references, which are fixed by the record's position. How a Worker names resources before commit is an Engine matter (R6.3).
- **Channel resolution.** $\operatorname{Chan}(k,r)=e$ if $r$ allocated $e$ and no later step removed it, as K2.3 does now.

## R5. What leaves the Kernel

| Concept | Where it goes |
|---|---|
| Root, $\omega$, control links, registry, binding | Core types. Genesis is any $M_0\in D_K$; Core fixes a genesis with an operator boundary and a Root |
| Provider role, $B_s$, $I_s$, $T_s$ | The program contract of the parent's type (Core) decides what it may spawn |
| Requests, outcomes, rejection | Messages; the handler records outcomes in its own data |
| Issuance, revocation, endorsement, $\alpha$, $\mathsf{operate}$ | Capability authority (R7.1); Auth types in Core |
| Recipient acceptance | Dropped: an unwanted endpoint can be handed back along itself |
| Root's participant computation in termination | Gone: no execution changes another executor's private data |

## R6. Engine

**Why a layer above the Kernel.** The Kernel is the ideal model with no time between observation and execution. Each execution is computed from, and applied to, the actor's current readable resources at one logical instant. This does not mean every executor knows the whole system; it means an actor's view and the state it executes on coincide.

The Engine is the model in which they differ. A Worker computes from what it observed when its activation began, while other executors commit. The Engine's task is to preserve the meaning of the execution the Worker built from its observation when that execution is applied to the actual, later state. Its central result is therefore a simulation between the Worker's local execution and the concurrent Kernel execution (E-Sim, R6.3). Commit legality alone is not enough.

The Engine uses the Kernel unchanged. It adds:

- execution rights;
- activations with a local view;
- proposals and their realization;
- durability.

Workers compute; only the Engine applies.

| Held by the Engine and Store | Done by a Worker |
|---|---|
| Executor data, channel data, ownership, creation and removal, commits and journal; execution rights | The executor's computation and its external effects |

### R6.1 Execution rights

For each live executor the Store holds at most one right:

$$\operatorname{Right}(\mathrm{cre})\in\{\bot\}\sqcup(\mathcal W\times X),$$

where $x\in X$ is the identity of the right. A right acquired again, even by the same Worker, gets a new identity, so the earlier right is never usable again. Expiry and time limits are implementation choices; the definition has none.

- **Not endpoint ownership.** Endpoint ownership (Kernel) says what an executor may access. An execution right (Engine) says who may propose the executor's executions. A holder can do nothing that the executor itself could not.
- **Engine metadata.** Rights are Store data outside the Kernel state: they are never journaled or replayed, and no Kernel premise reads them.

| Engine change | Effect |
|---|---|
| Acquire | $\operatorname{Right}(\mathrm{cre}):\bot\mapsto(w,x)$ with a fresh $x$; starts an activation |
| Release | the Worker gives the right back, alone or atomically with its last commit |
| Revoke | the Engine sets the right to $\bot$ |
| Restore | ends every right; a Worker continues only after a new Acquire (R6.5) |

An **activation** is $\mathsf{Acquire};\mathsf{Commit}_1;\cdots;\mathsf{Commit}_n;\mathsf{Release}$ (or Revoke, or Restore), with $n\ge0$. External effects happen between commits. Workers of different executors compute concurrently. Concurrency lies in the computation between commits, never inside one.

### R6.2 Activation and local view

At Acquire the Engine observes the executor once. Observation changes nothing. Its result is the activation's *local view*:

$$\Lambda=(s,\mathrm{cre},b,\ O^\Lambda,\ (h^\Lambda(\bar p))_{p\in O^\Lambda}).$$

During the activation the Worker computes only from $\Lambda$. The Engine does not deliver later arrivals to a running activation.

After each of the activation's own commits, $\Lambda$ is updated by that commit's own operations only:

- the new data $b'$;
- what it received is removed;
- the endpoints it created or gave away are added or removed;
- payloads on channels it owns at both ends follow its own sends and receives.

Changes by other executors stay outside $\Lambda$ until a later activation. That covers both data that arrive and endpoints that others give $a$ by Duplicate or Transfer. In the actual state,

$$O_a(k)=O^\Lambda\sqcup O^{\mathrm{hidden}}_a,$$

where hidden endpoints are present in the Kernel but not observed by this activation.

The activation's own Spawns and Duplicates add their new endpoints to $\Lambda$ at once, under symbolic names inside the proposal. After commit, the instantiation $\theta$ (R6.3) maps those names to the actual allocations and references, and $\Lambda$ uses those from then on.

**Local-view relation.** $\operatorname{Rel}(\Lambda,k)$ holds when:

1. $\Gamma_k(a)=\operatorname{enc}(s,\mathrm{cre},b)$;
2. $O^\Lambda\subseteq O_a(k)$;
3. for every $p\in O^\Lambda$, $h_k(\bar p)=h^\Lambda(\bar p)+w_p$ for some $w_p$, the unobserved arrivals;
4. if both ends of a channel are in $O^\Lambda$, both of its payloads equal their local values ($w_p=0$ on that channel).

At Acquire, $\operatorname{Rel}$ holds with every $w_p=0$.

**Why clause 4 holds.** Clause 4 needs no new mechanism. When $a$ owns both ends, no other executor can write to, read from, move or close that channel, so only $a$'s own operations change it. This holds whether $a$ owned both ends at Acquire or built the channel in its own executions.

Clause 1 holds at commit boundaries: the Worker's computation since its last commit is not yet in either state.

**E-V (the relation is maintained).** $\operatorname{Rel}$ is preserved:

- by every commit of another actor (*external commit preservation*), by K-E1: $\Lambda$ itself is unchanged, and the actual state only adds unobserved data and hidden endpoints;
- by every commit of the activation, realized as in R6.3.

So for each incoming resource the actual payload is the local payload plus what arrived unobserved.

Two consequences:

- **Absence carries no guarantee.** The Worker may compute from anything in $\Lambda$, including the absence of a message in $\Lambda$. Messages may have arrived unobserved since, so a type that must react to absence (a timeout or a cancel) needs it as an explicit message of its protocol.
- **Delivery of later arrivals.** An implementation may realize "no later arrivals" by recording an epoch at Acquire and excluding messages after it. That mechanism is a choice, not part of the definition.

### R6.3 Proposals and realization

A Worker cannot write the concrete Kernel execution:

- read residuals depend on unobserved arrivals;
- intermediate private values depend on the encoding;
- fresh names are fixed only at commit.

It proposes an abstract execution instead, and the commit realizes it.

**Abstract execution.** $\hat\varepsilon=(\hat o_1,\ldots,\hat o_m;\ b')$, where $b'$ is the final data ($\bot$ if the executor terminates). Its premises are checked step by step on the local view as the earlier operations change it:

| Operation | Premise on the running local view |
|---|---|
| $\mathsf{receive}(p,v)$ | $p$ owned; its payload is $r+v$ for some $r$ |
| $\mathsf{send}(p,v)$ | $p$ owned |
| $\mathsf{spawn}(t,d)\Rightarrow(x_c,x_e)$ | none |
| $\mathsf{dup}(q)\Rightarrow x_f$ | $q$ owned, its other end owned by another executor |
| $\mathsf{xfer}(p,q)$ | $p,q$ owned; $q$'s other end owned by another executor |
| $\mathsf{close}(e)$ | both ends owned; both payloads empty |
| $\mathsf{terminate}$ | no endpoints; last operation |

Arguments are endpoints of the view or symbolic names bound by earlier operations of $\hat\varepsilon$. A Receive may therefore take data the same execution sent earlier on a channel it owns at both ends, or use a channel it created.

**Projection.** A concrete execution maps to an abstract one:

- $\mathsf{read}(\bar p,u,v)\mapsto\mathsf{receive}(p,v)$, dropping the residual;
- $\mathsf{write}(p,d,v)\mapsto\mathsf{send}(p,v)$;
- $\mathsf{spawn}(a,c,\operatorname{enc}(t,\mathrm{cre}_c,d),e,\sigma)\mapsto\mathsf{spawn}(t,d)$;
- $\mathsf{dup}$, $\mathsf{xfer}$, $\mathsf{redc}$ and $\mathsf{rede}$ map to $\mathsf{dup}$, $\mathsf{xfer}$, $\mathsf{close}$ and $\mathsf{terminate}$;
- Compute steps map to nothing; the final data give $b'$.

**Realization.** $\operatorname{Realize}(k,a,\hat\varepsilon,\theta,w)$ holds when:

- $w$ is a Kernel execution of $a$ from the current $k$ (R3.2);
- its projection is $\theta(\hat\varepsilon)$, where $\theta$ instantiates the symbolic names with fresh labels, channel names and the references of R4.3;
- each read leaves the unobserved arrivals in place: where the local payload is $r+v$ and the actual payload is $r+v+w_p$, the read is $\mathsf{read}(\bar p,r+w_p,v)$.

In a commutative monoid such a decomposition always exists. Where $C$ is not cancellative there may be other decompositions, and the realization must choose this one. The record keeps $w$, and replay never re-chooses.

**Each operation under external extension.** The actual state differs from the local view only by unobserved data, hidden endpoints, and changed peers on channels whose other end $a$ does not own.

| Operation | Stable under external extension? | Reason |
|---|---|---|
| Compute (own data) | yes | private data change only by $a$ (K-E1) |
| $\mathsf{receive}(p,v)$ of observed data | yes | the actual payload is $r+v+w_p$; residual $r+w_p$ |
| $\mathsf{send}(p,v)$ on an owned endpoint | yes | $p$ is still owned; the recipient is the current owner of $\bar p$ |
| $\mathsf{close}(e)$, both ends in $O^\Lambda$ | yes | clause 4: payloads are exactly the local ones |
| $\mathsf{spawn}(t,d)$ | yes, given fresh names | allocation needs only absence from the current state |
| $\mathsf{xfer}(p,q)$, moving $p$ | the moved endpoint: yes | unobserved data on $\bar p$ move with $p$ to its new owner and are not lost; $\Lambda$ drops $p$ |
| $\mathsf{dup}(q)$, $\mathsf{xfer}(\cdot,q)$ | depends on the peer | needs $q$'s other end owned by another executor; it may meanwhile have come to $a$ (co-located) |
| $\mathsf{terminate}$ | can break | needs $O_a=\varnothing$; hidden endpoints make it false |

These per-operation facts are proved first, from $\mathsf M_5$ legality and K-E1. They decide what the Engine can and cannot guarantee. The Kernel gets no reservation, lock, mode or "terminating" state to make the last two rows stable. That would restrict the Kernel to solve an Engine problem.

**E-R (realizability).** Assume $\ell$ admits every computation, and that labels and channel names are unbounded, so fresh ones can be chosen absent from the current state. If $\operatorname{Rel}(\Lambda,k)$ holds and every premise of $\hat\varepsilon$ holds on the running local view, then a realization exists at $k$, unless a step of the last two rows fails on the actual state. Computes are inserted where a Send or Spawn needs a value staged and where a staged copy must be removed.

**E-Sim (activation simulation).** Fix an activation with local views $\Lambda_0\xrightarrow{\hat\varepsilon_1}\Lambda_1\xrightarrow{\hat\varepsilon_2}\cdots$, and any interleaving of other actors' commits with its own commits in the Kernel ($M_0\xrightarrow{B}M_1\xrightarrow{\varepsilon_1}M_2\xrightarrow{C}M_3\xrightarrow{\varepsilon_2}\cdots$). Then, as long as each realization exists:

- $\operatorname{Rel}(\Lambda_j,M)$ holds at every point;
- each $\varepsilon_j$ realizes $\hat\varepsilon_j$: it has the same new data $b'$, the same consumed values and the same outputs;
- the only difference is that unobserved data are kept in the Kernel: locally $(b,x)\to(b',r,z)$, and actually $(b,x+y)\to(b',r+y,z)$.

What E-Sim does *not* say: that re-running the program on the newer input $x+y$ gives the same result. It says that the execution built from $x$ is applied soundly to the extended state.

In programming terms, a Worker considers only its own input and its own operations. It never restarts, patches its state, or rebuilds a result because other executors acted meanwhile.

**Recipient.** A realized $\mathsf{xfer}$ or $\mathsf{send}$ goes to whoever owns the other end at commit, which may differ from the owner when the view was taken (R3.1). E-R guarantees legality and preserved arrivals, not the same recipient.

### R6.4 Commit

A commit from Worker $w$ under right $x$, carrying the activation's commit number $n$ and a proposal $\hat\varepsilon$, is applied atomically and durably if all of the following hold. Otherwise nothing changes.

1. $\operatorname{Right}(\mathrm{cre})=(w,x)$;
2. exactly $n$ commits have been applied under $x$;
3. a realization of $\hat\varepsilon$ exists at the current state, and the Store records the one it chooses.

A successful commit updates $\Lambda$ (R6.2) and may release the right in the same atomic step. Condition 2 identifies the proposal within its right, so a retry after a lost reply cannot apply twice.

### R6.5 Guarantees

| ID | Statement | Rests on |
|---|---|---|
| E-1 Soundness | Every Engine change of the Kernel state is a Kernel commit or restore. Rights and their changes alter no Kernel state. | Definition |
| E-2 Exclusive rights | At most one valid right per executor. After Release, Revoke or Restore, commits under the old right are rejected. | Condition 1; fresh identities |
| E-3 At most once | Each proposal applies at most once. The commits of an activation form a chain. | Condition 2 |
| E-4 Input stability | Arrivals and endpoints gained during an activation are preserved and never consumed by a proposal that did not see them. A proposal valid on its local view is rejected only in the cases of E-R, and is otherwise applied with the same meaning (E-Sim). | E-V, E-R, E-Sim, K-E1 |
| E-5 Restore | No commit uses a right or local view from before a restore, because Restore ends every right. | Restore rule of R6.1 |
| E-6 Durability and restart | Applied commits and rights survive crashes. Engine memory may be lost at any time; restart reads the Store. | Store contract |
| E-7 Effects | An external effect changes the Kernel state only through a later commit. The Engine infers nothing about an effect from a failed or lost activation. | Only commits change $k$ |

**Implementation choices.** When to acquire or revoke, leases and expiry, heartbeats, timeouts, scheduling, priorities, epochs, and whether a Worker runs in the Engine's process or remotely.

### R6.6 External effects

The Engine does not interpret external effects. It manages only rights and the legality of commits. Success, retry, compensation and idempotency belong to the type's program.

A type may record an intent before an effect and the outcome after it, for example $\mathsf{Pending}(\mathit{key})$ then a result. This is an optional pattern of individual Core types, not an Engine or Kernel requirement.

A failed commit does not undo an effect that already happened.

### R6.7 SDK

| API | Meaning |
|---|---|
| `ctx.view` | the local view $\Lambda$; reading it changes nothing |
| `ctx.state = …` | the next private data |
| `ctx.receive(p, v)` | take selected data from the view |
| `ctx.send(p, v)` | append outgoing data |
| `ctx.spawn(t, d)` | create an executor; returns symbolic names for the child and its channel |
| `ctx.duplicate(q)`, `ctx.transfer(p, q)`, `ctx.close(e)`, `ctx.terminate()` | structural operations |
| `ctx.commit({release})` | submit the built proposal; on success the view reflects the activation's own operations |

None of these calls changes anything until `ctx.commit()`. `bind` and `provide` can be SDK helpers that build the corresponding operations. They are not Kernel operations.

## R7. Theorems

### R7.1 Kernel

| ID | Statement | Proof idea |
|---|---|---|
| K-A1 | A model exists (with $\ell$ admitting every computation) and $M_0\in D_K$ | as now, smaller |
| K-A2 | $k\to_K k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$ | each step is legal: `legalStep_rawStep5` |
| K-T1 Type and identity | a surviving executor keeps $s$ and $\mathrm{cre}$ | commit condition 3 |
| K-T2 Isolation | an execution of $a$ leaves every other existing executor's private data unchanged | per step: only `comp`, `read` and `write` touch $\Gamma$, and only the actor's |
| K-T3 Creation | new executors appear only by Spawn steps of the initiator, well formed | condition 4; provenance back to $M_0$ |
| K-T4 Removal | only the initiator can be removed, and only with no endpoints | `rede` actor and premise |
| K-T5 Preservation | $\operatorname{Valid}_K$ is preserved by commit and restore | far smaller invariant: $D_K$, unique cre, replay, generations, allocation identity |
| K-C Capability | every step uses only endpoints its actor owns at that step; an executor gains an endpoint only by Spawn, Duplicate or Transfer from a connected executor | per step |
| **K-E1** View monotonicity | if $k\to_K k'$ by an initiator other than $a$, then $\Gamma'(a)=\Gamma(a)$, $O_a\subseteq O'_a$, and every $h(\bar p)$ with $p\in O_a$ only grows | per step: only $o(p)$ moves $p$, only the owner of both ends closes, and only $a$ receives on its endpoints |
| K-D1–D3 | replay, prefix recovery, reference safety | as now, with references $(\eta,i,n)$ |
| K-P Restriction | every Kernel invariant of reachable states, and every safety property of all executions, holds for $\to_{\mathrm{Core}}$, for any program contracts. Existence results (K-A1, realizability of a given execution) do not carry over: a contract may forbid the execution | $\mathrm{Reach}_{\mathrm{Core}}\subseteq\mathrm{Reach}_K$; $\to_{\mathrm{Core}}\subseteq\to_K$ |

**What becomes trivial.** Realizability (group B) becomes almost empty: an execution *is* its $\mathsf M_5$ path, so no kind-specific witness construction is needed.

**Independence from the Engine.** None of these statements mentions observation, proposals, rights or Workers. K-E1 is a general fact about commits of different actors; the Engine uses it but it was not added for the Engine.

**K-E1 in the current Kernel.** It fails only for a child's $\mathsf{term}$ against Root. That case is why `ord_stable` needed extra assumptions.

### R7.2 What is lost

1. **Kernel-atomic authority.** Authority becomes atomic only at an executor that decides and acts in one execution, and through endpoint possession. Revocation that must bind another executor needs a forwarder.
2. **Kernel-level guarantees from Root.** Every executor reachable from Root, registry liveness and one outcome per request become properties of Core types, proved per type over $\to_{\mathrm{Core}}$.
3. **Existing proofs.** Every kind-specific proof (K-B1–B4 cases, K-C2, Root and grant clauses of $\operatorname{Valid}_K$) is deleted, not migrated.

## R8. Boundary conditions

| Item | Resolution |
|---|---|
| Encoding | $\Gamma(a)=\operatorname{enc}(s,\mathrm{cre},b)$ at Kernel states only; arbitrary in between; injectivity only (R3.2) |
| Spawn | The child's encoding must be in the parent's resource at the Spawn step ($\mathsf M_5$ 5.4). Preparing and cleaning up are Computes of the same execution. No extra Kernel rule (R3.4) |
| Composition | One live actor for every step; legality is checked step by step; one lifecycle (R3.2, R3.3) |
| Fresh references | Typed $\mathsf{at}(\eta,i,n)$ for executors and channels, and $\mathsf{gen}$ for genesis (R4.3) |
| Proposal and witness | Engine: the Worker proposes an abstract execution; commit realizes it on the current state, keeping unobserved arrivals as read residuals; the record keeps the concrete witness (R6.3, E-R) |
| Observation | Engine only: once per activation, at Acquire; the local view changes only by the activation's own commits; data and endpoints from others stay hidden until a later activation (R6.2, E-V) |
| Topology changes | Own Spawn, Duplicate, Transfer and Close update the view; Close of a channel owned at both ends is stable; Duplicate and Transfer depend on the peer; Terminate can fail on hidden endpoints. No Kernel restriction is added for these (R6.3) |
| Execution rights | One right per executor, identified by a fresh $x$; acquire, release, revoke; Store metadata outside the Kernel (R6.1) |
| Stale and duplicate proposals | Rejected by the right identity and the commit number within the right (R6.4, E-2, E-3) |
| Restore | Ends every right, so no pre-restore right or view can commit (E-5) |
| Transfer recipient | The current owner of the other end; a fixed recipient is a Core protocol matter (R3.1) |
| Program contracts | Core, as a restriction of $\to_K$ (R2, K-P) |

Lean stages:

| Stage | Work |
|---|---|
| S1 | Delete the old Engine |
| S2 | Actor, execution, commit and record on `Witness`; remove kinds |
| S3 | K-T1–T5, K-C, K-E1 per step, lifted to executions |
| S4 | Replay and restore with new references |
| S5a | Per-operation behaviour under external extension (the table of R6.3), from $\mathsf M_5$ legality and K-E1, before any Engine definition |
| S5b | Engine: rights, activation and local view, abstract executions, projection, realization, commit rule; E-V, E-R, E-Sim, E-1–E-7 |
| S6 | Model and run: a genesis with $\omega$ and a Root type, a provision and a binding as single executions, a Pending/Done tool step, termination, a revoked right rejected, restore ending rights |
| S7 | Specs, README, axiom audit |
