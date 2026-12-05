# Entelia — Engine

**Mathematical specification draft, rewritten 2026-12-05** · Depends on the Kernel ([`kernel.md`](kernel.md)), used unchanged. Rationale: [`redesign.md`](redesign.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

The earlier Engine, with roles, Start and Done/Fail jobs and attempts, is in the Git history at `4ff51d2`.

## E0. Purpose

**Problem.** How are Kernel executions realized safely when computation is concurrent and distributed?

In the Kernel an execution is computed from, and applied to, one state. In a running system a Worker computes for an executor while other executors commit. The Engine is the model in which these two states differ.

**Inherited unchanged.** The Kernel: its state $k=(M,J,\eta)$, commits, restore, identities, $\operatorname{Valid}_K$ and its theorems. The Engine changes the Kernel state only by Kernel commits and Kernel restores.

**Added.**

- Execution rights: who may propose an executor's executions.
- Activations, each with a local view observed once, and the journal position of that observation.
- Local executions on the local view, and their realization on the actual Kernel state.
- The commit rule.
- Durability: the Engine state is the Store's content.

**Central result.** A simulation between an activation's local execution and the changing authoritative Kernel state (E-T, E-4).

**Not in the Engine.** Executor types, programs, providers, protocols, scheduling policy, leases, heartbeats, timeouts, and anything a Worker does outside the model while it computes.

## E1. Engine state

$$e=(k,\ \mathrm{Right},\ \mathrm{Issued}).$$

| Component | Meaning |
|---|---|
| $k$ | the authoritative Kernel state |
| $\mathrm{Right}:\mathit{Cre}\rightharpoonup\mathcal W\times X\times\mathbb N\times\mathit{View}\times\mathbb N$ | at most one right per executor |
| $\mathrm{Issued}\subseteq X$ | right identities issued so far |

$\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ means:

- Worker $w$ holds the right $x$;
- $n$ commits have been applied under it;
- $\Lambda$ is the activation's current local view;
- $j$ is the length of the journal when $\Lambda$ was observed. It is fixed for the whole activation, across its own commits.

$\mathcal W$ (Workers) and $X$ (right identities) are sets; $X$ is infinite.

- **Not endpoint ownership.** Ownership (Kernel) says what an executor may access. A right (Engine) says who may propose its executions. A holder can do nothing the executor itself could not.
- **Not Kernel state.** Rights are never journaled or replayed, and no Kernel premise reads them.
- **Why $j$.** The arrivals at a known endpoint since observation are determined by the journal (E4), but only from the observation onwards. The journal does not record acquires, and $n$ only locates the activation's own commits. Arrivals between an acquire and the first commit lie between the executor's previous record and its next one, with nothing marking the boundary. So $j$ cannot be derived, and it is the only state added for arrivals.

## E2. Local view

At Acquire the Engine observes the executor $a$ once. Observing changes nothing.

$$\Lambda=(d,\ O^\Lambda,\ h^\Lambda)$$

| Component | At Acquire | Meaning |
|---|---|---|
| $d$ | $\Gamma(a)$ | private data |
| $O^\Lambda$ | $O_a$ | the endpoints known to the activation, by channel name |
| $h^\Lambda(p)$ | $h(\bar p)$ | the incoming payload of a known endpoint |

**What the Worker observes.** The Worker's observable input is exactly $(d,\ O^\Lambda,\ h^\Lambda|_{O^\Lambda})$. $h^\Lambda$ is a total function only as a representation of the view: its values outside $O^\Lambda$ have no meaning and are not part of what the Worker observes. No local premise, no effect on a known endpoint, no relation and no update reads a value outside $O^\Lambda$, and none is normalized: an allocation sets the value of its new endpoint before the endpoint enters $O^\Lambda$.

Two views agree, $\Lambda_1\sim\Lambda_2$, when $d_1=d_2$, $O^{\Lambda_1}=O^{\Lambda_2}$ and $h^{\Lambda_1}|_{O^{\Lambda_1}}=h^{\Lambda_2}|_{O^{\Lambda_2}}$.

**E-O (observation).** If $\Lambda_1\sim\Lambda_2$ and $\operatorname{LExec}(\Lambda_1,\hat w,\Lambda_1')$, then $\operatorname{LExec}(\Lambda_2,\hat w,\Lambda_2')$ for some $\Lambda_2'$, with $\Lambda_1'=\bot\iff\Lambda_2'=\bot$, and $\Lambda_1'\sim\Lambda_2'$ otherwise. Local execution therefore depends only on what the Worker observes.

**Observe.** $\operatorname{Observe}(k,a)$ is the view built from $k$ by the second column, with $j=\lvert J\rvert$. Only the executor's data, its own endpoints and their incoming payloads are observed.

**Only own changes.** During the activation, $\Lambda$ changes only by the activation's own commits (E5), and the update after a commit exposes no external arrival and no hidden endpoint. Data and endpoints that other executors add stay outside $\Lambda$ until a later activation:

$$O_a(k)=O^\Lambda\sqcup O^{\mathrm{hidden}}_a.$$

**Channel names and identity.** A channel name can be reused after a reduction, but not while $a$ owns an end of it: by K-E1 no other executor removes such a channel, so the identity $\operatorname{CId}_J$ of every known channel stays fixed while it is known. The view therefore stores no identity: the allocation of a known channel is read from the current journal (E4).

## E3. Local execution

A Worker computes a local execution: a finite sequence $\hat w=(\hat t_1,\ldots,\hat t_m)$, $m\ge1$, of local steps. Each local step is legal on the local view reached so far.

The premises are exactly those of the $\mathsf M_5$ rules seen from the executor, as in Foundation Definition 5.2 (`localOpEnabled_iff_view`), plus Close. A local step names no other executor and no actual fresh name.

| Local step | Premise on $\Lambda=(d,O,h)$ | Effect on $\Lambda$ |
|---|---|---|
| $\mathsf{comp}(d')$ | $\ell(d,d')$ | $d:=d'$ |
| $\mathsf{write}(p,d_0,v)$ | $p\in O$, $d=d_0+v$ | $d:=d_0$; $h(\bar p):=h(\bar p)+v$ (meaningful only if $\bar p\in O$) |
| $\mathsf{read}(p,u,v)$ | $p\in O$, $h(p)=u+v$ | $h(p):=u$; $d:=d+v$ |
| $\mathsf{spawn}(v,e,\sigma)$ | $d=d_0+v$ for some $d_0$; $e$ names no channel of $O$ | $O:=O\cup\{e^\sigma\}$; $h(e^\sigma):=0$ |
| $\mathsf{dup}(q,f,\sigma)$ | $q\in O$, $\bar q\notin O$; $f$ names no channel of $O$ | $O:=O\cup\{f^\sigma\}$; $h(f^\sigma):=0$ |
| $\mathsf{xfer}(p,q)$ | $p,q\in O$, $\bar q\notin O$ | $O:=O\setminus\{p\}$ |
| $\mathsf{close}(e)$ | $e^+,e^-\in O$, $h(e^+)=h(e^-)=0$ | $O:=O\setminus\{e^+,e^-\}$ |
| $\mathsf{term}$ | $O=\varnothing$ | the view ends ($\bot$); no step may follow |

$\operatorname{LExec}(\Lambda,\hat w,\Lambda')$: every step is legal in turn, and $\Lambda'$ is the result ($\bot$ after $\mathsf{term}$).

**The same $\ell$.** A local execution contains its Computes, under the same $\ell$ as the Kernel. Nothing is assumed about $\ell$ (review 7.2).

**What it cannot express.**

- Consuming data that are not in $\Lambda$: a read needs $h(p)=u+v$ on the local payload (review 7.1).
- Naming the child, the peer, or an actual fresh name.

## E4. Local-view relation

**Arrivals.** For a journal $J$, a position $j$, an identity $\mathrm{cre}$ and an endpoint $p$:

$$\operatorname{Arr}_J(j,\mathrm{cre},p)=\sum_{\substack{i>\max(j,\ i_J(p))\\ \mathrm{cre}_{j_i}\ne\mathrm{cre}}}\ \ \sum_{\mathsf{write}(\bar p,d,v)\in\varepsilon_{j_i}} v,$$

where $i_J(p)$ is the record index of $\operatorname{CId}_J(p.\mathrm{chan})=\mathrm{at}(g,i,n)$, and $0$ for a genesis channel. It is the total that other executors wrote to $h(\bar p)$ in records after the observation and after the allocation of $p$'s channel. It is derived from the journal, and nothing accumulates it.

- **Own writes excluded.** Records of $\mathrm{cre}$ are the activation's own: rights are exclusive, so after $j$ every record of $\mathrm{cre}$ is a commit of this activation.
- **Allocation lifetime.** While $p\in O^\Lambda$, $p$ is $a$'s, so no other executor can close its channel (K-E1), and in every later record the name denotes that channel. Before the allocation the name may have denoted another channel, which is why counting starts after $i_J(p)$.
- **Scope.** Only endpoints of $O^\Lambda$ are concerned. An endpoint that leaves the view is no longer tracked.
- **No cancellativity.** Nothing is subtracted, so $C$ needs no cancellation.

$\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$, for $\Lambda\ne\bot$, holds when, with $a=\operatorname{Live}(k,\mathrm{cre})$:

1. $a$ exists and $\Gamma_k(a)=d$;
2. every $p\in O^\Lambda$ satisfies $o_k(p)=a$;
3. for every $p\in O^\Lambda$, $h_k(\bar p)=h^\Lambda(p)+\operatorname{Arr}_J(j,\mathrm{cre},p)$;
4. if $p,\bar p\in O^\Lambda$, then $\operatorname{Arr}_J(j,\mathrm{cre},p)=0$: a channel known at both ends receives nothing from other executors. With clause 3 this gives $h_k(\bar p)=h^\Lambda(p)$. The weaker form $h_k(\bar p)=h^\Lambda(p)$ alone is not enough: it gives only $h^\Lambda(p)+\operatorname{Arr}=h^\Lambda(p)$, which without cancellation does not make $\operatorname{Arr}$ zero. A later read then leaves the residual $u+\operatorname{Arr}\ne u$, and a later close finds a non-zero payload.

At Acquire, $\operatorname{Rel}(\operatorname{Observe}(k,a),\lvert J\rvert,k,\mathrm{cre})$ holds: no record follows $\lvert J\rvert$, so every $\operatorname{Arr}$ is $0$.

**Why clause 4 holds.** When $a$ owns both ends of a channel, only $a$ can write to it, read from it, move either end or close it. This needs no mechanism.

**E-V1 (external commits).** If $\operatorname{Valid}_K(k)$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$, $j\le\lvert J\rvert$ and $k\xrightarrow{c,\varepsilon}_K k'$ with $c\ne\operatorname{Live}(k,\mathrm{cre})$, then $\operatorname{Rel}(\Lambda,j,k',\mathrm{cre})$, with the same view. What $c$ wrote to $h(\bar p)$ is exactly the new term of $\operatorname{Arr}$. This follows from K-E1, K-T1 and the steps of $\varepsilon$.

**Absence carries no guarantee.** A Worker may compute from anything in $\Lambda$, including the absence of a message. Data may have arrived unobserved since. The realized commit keeps them exactly (E5).

## E5. Realization

A local execution names neither residuals of unobserved data, nor the child or the peer, nor actual fresh names. The commit realizes it as a Kernel execution.

**The realization walk.** The local execution is walked step by step with two maps. They are a witness of the realization, not Engine state:

- $\rho:E\to E$, from local channel names to actual ones. It starts as the identity, so every observed channel keeps its name. Each local allocation sets $\rho(e):=e'$, the actual fresh name of that allocation. A local name that is reused therefore denotes the new allocation. The correspondence of an allocation whose last known endpoint has left the view is simply no longer used.
- $\alpha$, the recorded arrivals of each endpoint. It starts as $\alpha(p)=\operatorname{Arr}_J(j,\mathrm{cre},p)$. On a local allocation of $e$ it becomes $0$ for $e^\pm$: a channel allocated in the execution being realized has no external arrivals.

A local step $\hat t$ corresponds to a concrete step $t$ of actor $a$, with $\rho p=(\rho(p.\mathrm{chan}),p.\mathrm{sign})$:

| $\hat t$ | $t$ | maps after |
|---|---|---|
| $\mathsf{comp}(d')$ | $\mathsf{comp}(a,d')$ | — |
| $\mathsf{write}(p,d_0,v)$ | $\mathsf{write}(\rho p,d_0,v)$ | — |
| $\mathsf{read}(p,u,v)$ | $\mathsf{read}(\overline{\rho p},\,u+\alpha(p),\,v)$ | — |
| $\mathsf{spawn}(v,e,\sigma)$ | $\mathsf{spawn}(a,c,v,e',\sigma)$ | $\rho(e):=e'$; $\alpha(e^\pm):=0$ |
| $\mathsf{dup}(q,f,\sigma)$ | $\mathsf{dup}(a,c,\rho q,f',\sigma)$ | $\rho(f):=f'$; $\alpha(f^\pm):=0$ |
| $\mathsf{xfer}(p,q)$ | $\mathsf{xfer}(\rho p,\rho q,c)$ | — |
| $\mathsf{close}(e)$ | $\mathsf{redc}(\rho(e))$ | — |
| $\mathsf{term}$ | $\mathsf{rede}(a)$ | — |

- **Read residual.** A read consumes exactly the value $v$ the Worker consumed locally. Its residual is the local residual $u$ plus the recorded arrivals $\alpha(p)$, not an arbitrary decomposition. Locally $u+v\to u$; actually $(u+v)+\operatorname{Arr}\to u+\operatorname{Arr}$.
- **Free choices.** The child $c$ of a Spawn, the actual fresh names $e'$ and $f'$, and the peer $c$ of a Duplicate or Transfer are fixed by the legality of $t$: fresh labels, or the current owner of $\overline{\rho q}$.
- **Private data are not interpreted.** Nothing in $d$ is substituted or read.

**Realize.** $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$ holds when the walk from the identity and the recorded arrivals corresponds $\hat w$ to $w$ step by step and ends with $\rho$, and $\operatorname{Exec}(M_k,a,w,M')$ for some $M'$.

**The view after the commit.** $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$ holds when $\Lambda''$ keeps $d'$, has the endpoints $\rho(O^{\Lambda'})$ and the local payloads $h''(\rho p)=h'(p)$. Its values outside its endpoints are unconstrained (E2). No external arrival or hidden endpoint enters it. Such a $\Lambda''$ exists because $\rho$ is injective on the channels of $O^{\Lambda'}$; a left inverse of $\rho$ on those channels, built with $\rho$, gives $h''$.

**Recipients.** A realized Send or Transfer goes to whoever owns the other end at commit, which may differ from the owner when the view was taken. The Engine guarantees legality and the exact read residual, not the same recipient.

**Transport, by operation.** The actual state differs from $\Lambda$ only by recorded arrivals, hidden endpoints, and peers on channels whose other end is not in $O^\Lambda$.

| Local step | Transports to the actual state? | Reason |
|---|---|---|
| $\mathsf{comp}$, $\mathsf{write}$, $\mathsf{spawn}$ (data) | yes | clause 1: the same private data, so the same $\ell$ and decompositions |
| $\mathsf{read}$ | yes | clause 3: actual payload $(u+v)+\alpha(p)=(u+\alpha(p))+v$ |
| $\mathsf{spawn}$, $\mathsf{dup}$ (names) | yes, if $U$ and $E$ are infinite | fresh actual names exist, and $\rho$ maps the local name to them |
| $\mathsf{xfer}(p,\cdot)$, the moved endpoint | yes | clause 2; recorded arrivals on $\bar p$ stay in place for the new owner |
| $\mathsf{close}$ | yes | clause 4: payloads are exactly the local zeros |
| $\mathsf{dup}(q,\cdot)$, $\mathsf{xfer}(\cdot,q)$ | yes, unless $\bar q$ is hidden | see the side conditions |
| $\mathsf{term}$ | only if $O^{\mathrm{hidden}}_a=\varnothing$ | hidden endpoints make $O_a\ne\varnothing$ |

**Side conditions.** They are checked along $\hat w$. $N$ holds the local names allocated so far in $\hat w$, and starts empty:

- a $\mathsf{dup}(q,\cdot)$ or $\mathsf{xfer}(\cdot,q)$ needs $q.\mathrm{chan}\in N$, or $\bar q\in O^\Lambda$, or $o_k(\bar q)\ne a$. The only obstacle is $\bar q\in O_a(k)\setminus O^\Lambda$: the peer of an observed connection is actually $a$'s, but hidden.
  - A step on a channel allocated in $\hat w$ concerns a new allocation, whose peer is the child or an earlier peer, never $a$. An earlier allocation under the same local name does not matter.
  - If $\bar q\in O^\Lambda$, the local premise $\bar q\notin O^\Lambda$ at that step means an earlier local step moved it to another executor, and the realization moves it too.
- a $\mathsf{term}$ needs $O_a(k)=O^\Lambda$: no hidden endpoint.
- $\mathsf{spawn}(\cdot,e,\cdot)$ and $\mathsf{dup}(\cdot,f,\cdot)$ add $e$ and $f$ to $N$.

$\operatorname{SideOK}(k,a,\Lambda,\hat w)$ holds when every condition holds.

**E-T (transport).** Let $U$ and $E$ be infinite (fresh executor and channel names exist), and $\ell$ arbitrary. If $\operatorname{Valid}_K(k)$, $j\le\lvert J\rvert$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$ with $a=\operatorname{Live}(k,\mathrm{cre})$, $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ and $\operatorname{SideOK}(k,a,\Lambda,\hat w)$, then for some $w$, $\rho$ and $k'$: $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$, $k\xrightarrow{a,w}_K k'$, and if $\Lambda'\ne\bot$ some $\Lambda''$ has $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$.

**E-T at the Engine (applicable commit).** Let $U$ and $E$ be infinite and $M_0$ valid. In a reachable Engine state, if $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$, $a=\operatorname{Live}(k,\mathrm{cre})$, $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ and $\operatorname{SideOK}(k,a,\Lambda,\hat w)$, then $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ is applicable. It follows from E-4 and E-T.

**E-T exactness.** If $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$ also holds, under the same hypotheses without $\operatorname{SideOK}$, then $\operatorname{SideOK}$ holds. A realization fails only because of a hidden endpoint, an existing semantic condition, and never because of how names correspond. The Kernel gets no reservation, lock or mode to remove these cases: that would restrict the Kernel to solve an Engine problem.

**E-V2 (own commits).** If $\operatorname{Valid}_K(k)$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$ with $a=\operatorname{Live}(k,\mathrm{cre})$, $j\le\lvert J\rvert$, $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ with $\Lambda'\ne\bot$, $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$, $k\xrightarrow{a,w}_K k'$ and $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$, then $\operatorname{Rel}(\Lambda'',j,k',\mathrm{cre})$, with the same $j$. The new record is the activation's own, so the recorded arrivals carry over unchanged. A channel allocated by the commit has its identity at that record in $\operatorname{CId}_{J'}$, so its arrivals start after it.

## E6. Engine transitions

| Transition | Premise | Effect |
|---|---|---|
| $\mathsf{acquire}(\mathrm{cre},w,x)$ | $\mathrm{Right}(\mathrm{cre})=\bot$; $\operatorname{Live}(k,\mathrm{cre})=a$; $x\notin\mathrm{Issued}$ | $\mathrm{Right}(\mathrm{cre}):=(w,x,0,\operatorname{Observe}(k,a),\lvert J\rvert)$; $x$ is added to $\mathrm{Issued}$ |
| $\mathsf{release}(\mathrm{cre},w,x)$ | $\mathrm{Right}(\mathrm{cre})=(w,x,\cdot,\cdot,\cdot)$ | $\mathrm{Right}(\mathrm{cre}):=\bot$ |
| $\mathsf{revoke}(\mathrm{cre})$ | — | $\mathrm{Right}(\mathrm{cre}):=\bot$ |
| $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ | see below | $k\xrightarrow{a,w}_K k'$; the right advances, or ends with the executor |
| $\mathsf{restore}(i)$ | $i\le\lvert J\rvert$ | $k\xrightarrow{\mathsf{restore}(i)}_K k'$; every right ends |

**Commit.** The premises are:

1. $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$: the holder, the right and the commit number all match;
2. $a=\operatorname{Live}(k,\mathrm{cre})$;
3. $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$, which is local legality (review 7.1);
4. $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$. The Store chooses $w$ and $\rho$, and the record keeps $w$.

Then $k':=$ the Kernel commit of $w$ by $a$, and

$$\mathrm{Right}(\mathrm{cre}):=\begin{cases}\bot&\text{if }\Lambda'=\bot,\\(w,x,n+1,\Lambda'',j)\ \text{with}\ \operatorname{Upd}^{\rho}(\Lambda',\Lambda'')&\text{otherwise.}\end{cases}$$

Commit and release are separate transitions: a Worker that is done commits and then releases. No guarantee depends on the two being one step. A terminating commit ends the right, because the executor is gone.

Otherwise nothing changes.

An **activation** is $\mathsf{acquire};\mathsf{commit}_1;\cdots;\mathsf{commit}_n$, ended by a release, a terminating commit, a revoke or a restore, with $n\ge0$. Its observation position $j$ does not change. A restore ends it, so no observation position outlives a restore. Workers of different executors compute concurrently. Concurrency lies between commits, never inside one.

$$e_0=(k_0,\ \bot,\ \varnothing),\qquad \operatorname{Reach}_E(e)\iff e_0\to_E^{*}e.$$

## E7. Durability

The Engine state $e$ is the Store's content, and every transition of E6 is one atomic change of it. Nothing else is state:

- the Engine's memory and a Worker's memory are not part of $e$, so losing either changes nothing;
- a Worker that fails keeps its right until it is released or revoked;
- restart continues from $e$.

A concrete Store must make each transition atomic and durable. How it does so is not specified. This is a contract on the Store: the model proves nothing about physical storage or failure recovery beyond it.

## E8. Guarantees

The required results answer three questions: is execution exclusive, is local computation stable, is its realization sound.

| ID | Statement |
|---|---|
| E-1 Soundness | Every transition leaves $k$ unchanged, or is a Kernel commit or a Kernel restore of it. Hence every reachable Engine state has a $\operatorname{Reach}$-able Kernel state (stated and proved as its corollary), and K-S and K-D hold for it (K-P). |
| E-2 Exclusive rights | In every reachable state, a held right was issued and belongs to one executor. Along any run, a right that is no longer held is never held again, and a right held at two states belongs to the same executor and holder. |
| E-3 At most once | Along any run from a reachable state, a commit under right $x$ with number $n$ is applied at most once. A retried proposal after a lost reply is rejected. |
| E-4 Simulation | For a valid $M_0$, in every reachable state, every held right $(w,x,n,\Lambda,j)$ has $j\le\lvert J\rvert$ and $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$. |
| E-5 Restore | A restore ends every right, and no right held before it is held after it. A corollary of the restore rule and E-2. |
| E-V1, E-V2 | As in E4 and E5: other executors' commits leave the view unchanged and keep $\operatorname{Rel}$; the activation's own commits keep $\operatorname{Rel}$ for the updated view, with the exact recorded arrivals. |
| E-O Observation | As in E2: views that agree on $(d,O^\Lambda,h^\Lambda|_{O^\Lambda})$ admit the same local executions, with agreeing results. |
| E-T, E-T exactness | As in E5: a locally legal execution is realizable exactly when no hidden endpoint blocks it, and then a commit applies it, with an updated view if the activation continues. |

**Realizing the local computation.** By the correspondence, every applied commit has the Worker's Computes, written values and consumed values. Every read residual is the local residual plus the recorded arrivals, and the final data are the local ones (E-V2, clause 1). Locally $(d,i)\to(d',r,z)$; actually $(d,i+y)\to(d',r+y,z)$, where $y=\operatorname{Arr}$ is what other executors wrote. E-4 does not say that re-running the program on $i+y$ gives the same result. It says that a locally legal execution built from $i$ that meets $\operatorname{SideOK}(k,a,\Lambda,\hat w)$ at the current state is applied soundly to the extended state and keeps $y$ (E-T, E-T at the Engine). Under that condition, other executors' commits since the observation never force the Worker to restart or rebuild its result. When $\operatorname{SideOK}$ fails, the execution is not realizable at that state (E-T exactness): a hidden endpoint of $a$ blocks it, and the Worker cannot commit it under this right.

E-4 follows from the Acquire case, E-V1 and E-V2.

## E9. Sufficiency and minimality

| Definition | Needed for | New state or derived? |
|---|---|---|
| Right, holder, identity $x$ | exclusive rights (E-2) | Engine state |
| Commit number $n$ | at most once (E-3) | one number per right |
| Observation position $j$ | the exact recorded arrivals (E4) | one number per right; not derivable (E1) |
| Local view $\Lambda$ | the local side of the simulation; local legality (E-4, review 7.1) | Engine state, with the right |
| $\operatorname{Arr}$ | what other executors wrote since observation | derived from the journal |
| Local steps, $\operatorname{LExec}$ | what a Worker can compute from $\Lambda$ | the $\mathsf M_5$ premises seen from the executor |
| $\rho$, $\alpha$, correspondence, $\operatorname{Realize}$, $\operatorname{Upd}$, $\operatorname{SideOK}$ | applying a local execution to the actual state | relations and witnesses, not state |
| Channel identities of known channels | the start of arrivals (E4) | derived: $\operatorname{CId}_J$ of the current journal (E2) |
| $\mathrm{Issued}$ | fresh right identities | Engine state |

The Engine adds no Kernel restriction, no executor type, no program, no arrival buffer and no event log. It does not interpret data, and it assumes no cancellativity of $C$.

## E10. Lean plan

| Stage | Work |
|---|---|
| E-L1 | Definitions and statements (`lean/Entelia/Engine/`): views, local steps, `LExec`, `observe`, `Arr`, `Rel`, the realization walk, `Realize`, `UpdR`, `SideOK`, Engine state and transitions, `ReachE`; E-V1, E-V2, E-T, E-T exactness, E-T at the Engine, E-1–E-5 and the E-1 corollary; agreement of views and E-O. Done. |
| E-L2 | E-1, E-2, E-3, E-5 (`Proofs/Rights`), E-V1 and the Acquire case (`Proofs/External`). Done. |
| E-L3 | E-V2 (`Proofs/Own`: a walk invariant), E-4 (`Proofs/Sim`), E-T exactness (`Proofs/Exact`), E-T and the applicable commit (`Proofs/Transport`), E-O (`Proofs/Observe`). Done. |
| E-L5 | A concrete run (`Run`), with $C=(\mathbb N,\max,0)$, which is not cancellative: two executors holding rights at once; several commits under one right; a right acquired at a position $j>0$ that sees $5$, then an arrival of $3$ that leaves the payload at $5+3=5$, so the payload does not show it, and a read of $5$ whose realization leaves the recorded arrival $3$ where the local residual is $0$; a revoked right and its stale proposal rejected; a commit that allocates under a local name that is an actual channel hidden from the executor, so that $\rho$ renames it to a fresh name and the updated view is the renamed one (E-4 at that state); a retried proposal rejected; a release; an acquire of a spawned executor and a commit that ends with $\mathsf{term}$ and ends the right; a restore that ends two held rights. Done. |
| E-L6 | Axiom audit (`Checks.lean`: only `propext` and `Quot.sound`), `leanchecker`, README. Done. |

## E11. Review

The final review of the Engine, against its purpose: the safe realization of Kernel executions under concurrent and distributed computation.

| Check | Result |
|---|---|
| The Lean statements are the specification's | E-O, E-1 and its corollary, E-2, E-3, E-4, E-5, E-V1, E-V2, E-T, E-T exactness and E-T at the Engine in `Engine/Statements.lean` state the results of E4, E5 and E8 with the same hypotheses: $\operatorname{Valid}_K(k)$, $j\le\lvert J\rvert$ and $a=\operatorname{Live}(k,\mathrm{cre})$ where the statement concerns one Kernel state, a valid $M_0$ where it concerns reachable states, and infinite $U$ and $E$ for E-T and the applicable commit. E-T exactness is stated with fewer hypotheses than E-T: it needs neither $j\le\lvert J\rvert$ nor freshness. |
| The required theorems are proved | All of them (`Engine/Proofs/`). Axioms: `propext` and `Quot.sound` only; `leanchecker` accepts the library; no `sorry`, `admit` or `axiom`. |
| E-T gives an applicable commit, not only a Kernel execution | E-T builds the realization, the commit and, when the activation continues, the updated view; E-T at the Engine turns it into an applicable $\mathsf{commit}$ transition at every reachable state, using E-4. The renaming $\rho$ and its left inverse are needed only on the channels known along the walk, and are proof witnesses, not state. |
| The guarantees hold under the intended assumptions only | Exclusive rights, at most once and restore need nothing. The simulation needs a valid $M_0$. Transport needs fresh names. No hypothesis was added to make a proof go through, and $C$ is an arbitrary commutative monoid: the run uses the non-cancellative $(\mathbb N,\max,0)$. |
| The Worker observes only its own part | Its input is $(d,O^\Lambda,h^\Lambda|_{O^\Lambda})$; the total payload function is a representation. E-O proves that local execution depends on nothing else. No normalization, state or access control is added. |
| No unnecessary definition, state or mode | Removed in review: the channel-identity snapshot of the view, since identities come from $\operatorname{CId}_J$ of the current journal; normalization of the view outside its endpoints, since $h^\Lambda$ is total and meaningful only on $O^\Lambda$, and neither observation nor local computation reads it elsewhere; the release flag of a commit, since commit and release are separate transitions and $\mathsf{term}$ ends the right by itself. Each remaining definition is listed in E9 with what needs it. |
| Foundation and Kernel are unchanged | No file under `Foundation` or `Kernel` changed for the Engine. |
| The run exercises the semantics | `Engine/Run.lean`, as listed in E10: two concurrent rights; an arrival that the payload does not show, kept exactly in a non-cancellative monoid; an allocation under a name taken by a hidden actual channel, renamed by $\rho$, with the renamed view kept related (E-4 at that state); a stale and a retried proposal rejected; a release; a spawned executor acquired and terminated, ending its right; a restore ending two held rights. |

Statement corrections made while proving, all approved:
- $\operatorname{Rel}$ clause 4: a channel known at both ends has no arrivals. The earlier equality is not enough without cancellation.
- $\operatorname{Upd}^{\rho}$ constrains only the view's endpoints, so that it always exists.
- E8 no longer says without condition that a Worker never restarts: transport holds when $\operatorname{SideOK}$ holds.
- E-V1 and E-V2 state $\operatorname{Valid}_K(k)$, and E-V2 states $a=\operatorname{Live}(k,\mathrm{cre})$; E-4 states a valid $M_0$.

The Engine is complete. Core is the next layer.
