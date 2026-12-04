# Entelia — Kernel and Engine redesign (proposal)

**Proposal, revised 2026-12-05.** Not yet adopted: `kernel.md` and `engine.md` stay authoritative until they are rewritten from this document. R8 settles the remaining boundary conditions. Foundation ($\mathsf M_0$–$\mathsf M_5$) is unchanged.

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

The creation reference is fixed for the executor's life, like $s$. It is needed because a coordinate $a\in U$ is not an identity: labels may be reused after reduction. History and the Engine's version (R6) are indexed by $\mathrm{cre}$. The notation $a[s,b]$ leaves it implicit.

The Kernel state space is

$$D_K=\{M\in D_5\mid \forall a\in A.\ \exists s,\mathrm{cre},b.\ \Gamma(a)=\operatorname{enc}(s,\mathrm{cre},b)\},$$

with creation references unique among live executors.

A type has no structure in the Kernel: no $B_s$, $I_s$, role or kind. The Kernel does not say what program an executor runs, only that its type does not change during its life.

**Program contracts are Core.** Core gives each type a program contract $\mathsf{Prog}_s(b,\hat\varepsilon)$ over the executor's data and an abstract execution (R3.7). The Core system is the Kernel restricted to executions that meet the contract:

$$\to_{\mathrm{Core}}\ =\ \{(k,k')\in{\to_K}\mid\text{the execution meets }\mathsf{Prog}_{s_a}\}.$$

Since $\mathrm{Reach}_{\mathrm{Core}}\subseteq\mathrm{Reach}_K$, every Kernel theorem holds in every Core system (K-P, R7.1). Core invariants, for example "Root's registry names live executors" or "one outcome per request", are proved over $\to_{\mathrm{Core}}$.

**Selected input.** An abstract execution records each Receive as $(p,v)$, the value taken, and never the residual left in the channel. So $\mathsf{Prog}_s$ cannot see unreceived payloads, and a contract cannot depend on the absence of a message. A concrete witness does contain residuals, which is why contracts are stated over $\hat\varepsilon$, not over the witness. See R6.4 for what this means for Workers.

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

Receive moves data from a channel into the executor; it is not observation. Observation (R6) changes nothing.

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

A Worker does not submit this concrete path; it submits an abstract execution, and commit chooses the path (R3.7).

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
| Activation | Engine implementation | a period during which a Worker holds the right to execute one executor; any number of commits |
| Protocol | Core | an interaction made of executions of several executors |

### R3.7 Abstract execution and concrete witness

A Worker cannot write the concrete path. Read residuals depend on what arrives before commit, intermediate private values depend on the encoding, and fresh names are fixed only at commit. The Kernel therefore separates the two.

**Abstract execution.** $\hat\varepsilon=(\hat o_1,\ldots,\hat o_m;\ b')$, where $b'$ is the final data ($\bot$ if the executor terminates). Each operation is one of:

| Operation | Premise at the running state |
|---|---|
| $\mathsf{receive}(p,v)$ | $p$ owned; its incoming payload is $r+v$ for some $r$ |
| $\mathsf{send}(p,v)$ | $p$ owned |
| $\mathsf{spawn}(t,d)\Rightarrow(x_c,x_e)$ | none (fresh names) |
| $\mathsf{dup}(q)\Rightarrow x_f$ | $a\sim_q c$ for some $c\ne a$ |
| $\mathsf{xfer}(p,q)$ | $p,q$ owned; $a\sim_q c$ |
| $\mathsf{close}(e)$ | both ends owned; both payloads empty |
| $\mathsf{terminate}$ | no endpoints; last operation |

Endpoint arguments are existing endpoints or symbolic names bound by earlier operations of the same $\hat\varepsilon$. Premises are checked at the *running* state, after the earlier operations. So a Receive may take data the same execution sent earlier on a channel it owns at both ends, or use a channel it created earlier. Receives are not restricted to data in the initial context.

**Projection.** A concrete execution $w$ (R3.2) projects to an abstract one:

- $\mathsf{read}(\bar p,u,v)\mapsto\mathsf{receive}(p,v)$, dropping the residual $u$;
- $\mathsf{write}(p,d,v)\mapsto\mathsf{send}(p,v)$;
- $\mathsf{spawn}(a,c,\operatorname{enc}(t,\mathrm{cre}_c,d),e,\sigma)\mapsto\mathsf{spawn}(t,d)$;
- $\mathsf{dup}$, $\mathsf{xfer}$, $\mathsf{redc}$ and $\mathsf{rede}$ map to $\mathsf{dup}$, $\mathsf{xfer}$, $\mathsf{close}$ and $\mathsf{terminate}$;
- Compute steps project to nothing; the final data give $b'$.

**Realization.** $\operatorname{Realize}(k,a,\hat\varepsilon,\theta,w)$ holds when $w$ is an execution of $a$ from the current $M$ whose projection is $\theta(\hat\varepsilon)$, where $\theta$ instantiates the symbolic names (fresh labels, fresh channel names, references of R4.3). The commit chooses, from the current state and not from the Worker's context:

- the residual of each read;
- the remainder of each write;
- each intermediate Compute result.

The record keeps $w$, and replay never re-chooses.

**K-R (realizability).** In a model where $\ell$ admits every computation and names are unbounded, a realization exists if and only if every operation's premise holds at its running state. Computes are inserted where a Send or a Spawn needs the value staged and where a staged copy must be removed.

**K-S (stability).** Let $\hat\varepsilon$ be realizable at $k_o$, and let $k$ be reached from $k_o$ by commits of other actors in one generation. Then $\hat\varepsilon$ is realizable at $k$, except when a premise that depends on other executors fails:

- the peer condition of a $\mathsf{dup}$ or $\mathsf{xfer}$;
- "no endpoints" for $\mathsf{terminate}$, if another executor gave $a$ an endpoint.

*Proof.* By K-E1, each receive's residual grows by what arrived ($u+v+w$ is realized by $\mathsf{read}(\bar p,u+w,v)$ instead of $\mathsf{read}(\bar p,u,v)$). Owned endpoints persist, and a channel $a$ owns at both ends receives writes only from $a$. The old witness is not reused; a new one is built from the current state.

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
- **Proposals.** A proposal names what it creates by symbolic local names; commit instantiates them (R3.7).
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

The Engine holds all logical state durably and decides who may propose an execution. Workers compute; only the Engine applies.

| Held by the Engine and Store | Done by a Worker |
|---|---|
| Executor data, channel data, ownership, creation and removal, commits and journal | The executor's computation and its external effects |

### R6.1 Execution ownership

For each live executor the Store keeps a holder:

$$\operatorname{Holder}(\mathrm{cre})\in\{\bot\}\sqcup\mathcal W.$$

- **What it is.** The holder is the one Worker, if any, that may propose executions of $\mathrm{cre}$.
- **Not endpoint ownership.** Endpoint ownership (Kernel) says what an executor may access. Execution ownership (Engine) says who may propose its executions. A holder can do nothing that the executor itself could not.
- **Where it lives.** It is Store data outside the Kernel state: it is never journaled, replayed or restored, and no Kernel premise reads it.

| Engine change | Effect |
|---|---|
| Acquire | $\operatorname{Holder}(\mathrm{cre}):\bot\mapsto w$, with a fresh lease number |
| Release | the holder gives the right back, alone or atomically with its last commit |
| Revoke | the Engine sets the holder back to $\bot$; the Worker's later commits are rejected |

An **activation** is $\mathsf{Acquire};\mathsf{Commit}_1;\cdots;\mathsf{Commit}_n;\mathsf{Release}$ (or Revoke), with $n\ge0$. External effects happen between commits. Workers of different executors compute concurrently. Concurrency lies in the computation between commits, never inside one.

### R6.2 Observation, version and commit

**Observe.** Observation changes nothing:

$$\operatorname{Observe}(k,\mathrm{cre})=(\mathrm{cre},\operatorname{Ver}(k,\mathrm{cre}),s,b,O_a,\mathcal R_a(M)).$$

**Version.**

$$\operatorname{Ver}(k,\mathrm{cre})=(\eta,\ \text{index of the last record whose participants include }\mathrm{cre}).$$

**Proposal.** A proposal is an execution $\hat\varepsilon$ with symbolic names for the resources it creates.

**Commit.** The Store applies a proposal from Worker $w$, with lease $\lambda$ and context version $v$, atomically and durably if all of the following hold. Otherwise nothing changes.

1. $\operatorname{Holder}(\mathrm{cre})=(w,\lambda)$;
2. $\operatorname{Ver}(k,\mathrm{cre})=v$;
3. a realization of the instantiated proposal exists at the current state (R3.7). The Store records the realization it chooses.

A successful commit returns the new context. A commit marked "release" also clears the holder in the same atomic step.

### R6.3 Guarantees

| ID | Statement | Rests on |
|---|---|---|
| E-1 Soundness | Every Engine change of the Kernel state is a Kernel commit or restore. The holder, acquire, release and revoke change no Kernel state. | Definition |
| E-2 Exclusive ownership | At most one valid holder per executor; a revoked or released Worker's commits are rejected. | Condition 1; leases are fresh |
| E-3 No duplicate application | The commits of one executor form a chain; each commit consumes its context's version, so the same proposal cannot apply twice. | Condition 2; Ver strictly increases |
| E-4 Observation consistency | While the version matches, $b$ is unchanged, observed endpoints are still owned, and observed payloads have only grown. A proposal realizable at the observed state stays realizable, except for the cases of K-S. It is then rejected, never misapplied. The realization is rebuilt from the current state. | K-E1, K-S |
| E-5 Restore | Restore increments $\eta$ and invalidates every context. Within one generation, observed endpoints cannot be removed or renamed, so allocation identity needs no separate check. Holders may stay. | K-E1, K7.2 |
| E-6 Durability and restart | Applied commits survive crashes. Engine memory may be lost at any time; restart reads the Store. The holders in the Store stay valid until the Engine revokes them. | Store contract |
| E-7 Effects | An external effect changes the Kernel state only through a later commit. | Only commits change $k$ |

**What the Kernel needs.** Safety of the Kernel state needs only conditions 2 and 3. E-2 adds the ownership guarantee: a Worker the Engine has given up on cannot commit.

**Implementation choices.** When to acquire or revoke, heartbeats, timeouts, scheduling, priorities, and whether a Worker runs in the Engine's process or remotely.

### R6.4 Observation contract

A Worker sees the whole readable configuration $\mathcal R_a(M)$, but a commit takes only what its Receives select.

- **Arrivals.** Data that arrive after observation stay in the channel ($u+v+w\xrightarrow{\mathsf{Receive}(v)}u+w$). Nothing is lost when a Worker dies before committing.
- **Absence.** A Worker may compute from unselected data, including the absence of a message, but that dependence carries no guarantee. The commit is judged on what the execution received, not on what the Worker saw. A type that must act on absence (a timeout or a cancel) needs it as an explicit message of its protocol (K1.3).
- **Worker contract.** A Worker for type $s$ proposes, from its context, an abstract execution that is realizable at the observed state and meets $\mathsf{Prog}_s(b,\hat\varepsilon)$. Both are properties of the proposal, so meeting them does not depend on when it is committed.

### R6.5 External effects

The Engine does not interpret external effects. It manages only the holder and the legality of commits. Success, retry, compensation and idempotency belong to the type's program.

A type may record an intent before an effect and the outcome after it, for example $\mathsf{Pending}(\mathit{key})$ then a result. This is an optional pattern of individual Core types, not an Engine or Kernel requirement.

A failed commit does not undo an effect that already happened.

### R6.6 SDK

| API | Meaning |
|---|---|
| `ctx.observe()` | the readable configuration; changes nothing |
| `ctx.state = …` | the next private data (Compute) |
| `ctx.receive(p, v)` | take selected incoming data |
| `ctx.send(p, v)` | append outgoing data |
| `ctx.spawn(t, d)` | create an executor; returns symbolic names for the child and its channel |
| `ctx.duplicate(q)`, `ctx.transfer(p, q)`, `ctx.close(e)`, `ctx.terminate()` | structural steps |
| `ctx.commit({release})` | submit the built execution; returns the next context, or fails with nothing applied |

None of these calls changes anything until `ctx.commit()`. `bind` and `provide` can be SDK helpers that build the corresponding steps. They are not Kernel operations.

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
| K-P Restriction | every Kernel theorem holds for $\to_{\mathrm{Core}}$, for any program contracts | $\mathrm{Reach}_{\mathrm{Core}}\subseteq\mathrm{Reach}_K$ |

**What becomes trivial.** Realizability (group B) becomes almost empty: an execution *is* its $\mathsf M_5$ path, so no kind-specific witness construction is needed.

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
| Fresh references | Typed $\mathsf{at}(\eta,i,n)$ for executors and channels, and $\mathsf{gen}$ for genesis; a proposal uses symbolic names that commit instantiates (R4.3) |
| Proposal and witness | The Worker submits an abstract execution; commit chooses residuals, remainders, intermediate Computes and names at the current state; the record keeps the concrete witness (R3.7, K-R, K-S) |
| Observation | Observation changes nothing; Receive consumes what it selects; dependence on unselected data carries no guarantee (R6.4) |
| Execution ownership | Holder with a lease, Store data outside the Kernel; acquire, release and revoke (R6.1) |
| Context consistency | Version $(\eta,\text{last participation})$; arrivals leave the version unchanged and only grow the view (E-4); a commit returns the next context |
| Restore | Increments $\eta$, so every context is invalid; holders are untouched (E-5) |
| Program contracts | Core, as a restriction of $\to_K$ (R2, K-P) |

Lean stages:

| Stage | Work |
|---|---|
| S1 | Delete the old Engine |
| S2 | Actor, execution, commit and record on `Witness`; remove kinds |
| S3 | K-T1–T5, K-C, K-E1 per step, lifted to executions; abstract executions, projection, K-R and K-S |
| S4 | Replay and restore with new references |
| S5 | Engine: holder, version, commit rule, E-1–E-7 |
| S6 | Model and run: a genesis with $\omega$ and a Root type, a provision and a binding as single executions, a Pending/Done tool step, termination, restore rejecting a stale context |
| S7 | Specs, README, axiom audit |
