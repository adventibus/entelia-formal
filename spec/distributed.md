# Entelia — Distributed Execution Machine (DEM)

**Released in v0.1.0 (2026-12-07).** **Mathematical specification, rewritten 2026-12-05** · Depends on the EM ([`execution.md`](execution.md)), used unchanged. Rationale: [`redesign.md`](redesign.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

The earlier DEM, with roles, Start and Done/Fail jobs and attempts, is in the Git history at `4ff51d2`.

## D0. Purpose

**Problem.** How are EM executions realized safely when computation is asynchronous and distributed? The EM is the synchronous reference machine, with logically one Worker. The DEM distributes the realization over independent Workers, and preserves the EM's execution semantics and its robustness against Workers: it does not invent execution rules of its own. Execution rights make explicit the exclusivity that is implicit in the EM, where one Worker computes at a time.

In the EM an execution is computed from, and applied to, one state. In a running system a Worker computes for an executor while other executors commit. The DEM is the model in which these two states differ.

**Inherited unchanged.** The EM: its state $k=(M,J,\eta)$, commits, restore, identities, $\operatorname{Valid}_E$ and its theorems. The DEM changes the EM state only by EM commits and EM restores.

**Added.**

- Execution rights: who may propose an executor's executions.
- Activations, each with a local view observed once, and the journal position of that observation.
- Local executions on the local view, and their realization on the actual EM state.
- The commit rule.
- Durability: the DEM state is the Store's content.

**Central result.** A simulation between an activation's local execution and the changing authoritative EM state (D-T, D-4).

**Not in the DEM.** Executor types, programs, providers, protocols, scheduling policy, leases, heartbeats, timeouts, and anything a Worker does outside the model while it computes.

## D1. DEM state

$$e=(k,\ \mathrm{Right},\ \mathrm{Issued}).$$

| Component | Meaning |
|---|---|
| $k$ | the authoritative EM state |
| $\mathrm{Right}:\mathit{Cre}\rightharpoonup\mathcal W\times X\times\mathbb N\times\mathit{View}\times\mathbb N$ | at most one right per executor |
| $\mathrm{Issued}\subseteq X$ | right identities issued so far |

The key $\mathrm{cre}\in\mathit{Cre}$ is an executor identity (E4.1). $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ means (Lean `Right`, fields `holder`, `id`, `count`, `view`, `observedAt`):

- Worker $w$ holds the right $x$;
- $n$ commits have been applied under it;
- $\Lambda$ is the activation's current local view;
- $j$ is the length of the journal when $\Lambda$ was observed. It is fixed for the whole activation, across its own commits.

$\mathcal W$ (Workers) and $X$ (right identities) are sets; $X$ is infinite.

- **Not endpoint ownership.** Ownership (EM) says what an executor may access. A right (DEM) says who may propose its executions. A holder can do nothing the executor itself could not.
- **Not EM state.** Rights are never journaled or replayed, and no EM premise reads them.
- **Why $j$.** The arrivals at a known endpoint since observation are determined by the journal (D4), but only from the observation onwards. The journal does not record acquires, and $n$ only locates the activation's own commits. Arrivals between an acquire and the first commit lie between the executor's previous record and its next one, with nothing marking the boundary. So $j$ cannot be derived, and it is the only state added for arrivals.

## D2. Local view

At Acquire the DEM observes the executor $a$ once. Observing changes nothing.

$$\Lambda=(d,\ O^\Lambda,\ h^\Lambda)$$

| Component | At Acquire | Meaning |
|---|---|---|
| $d$ | $\Gamma(a)$ | the executor's data |
| $O^\Lambda$ | $O_a$ | the endpoints known to the activation, by channel name |
| $h^\Lambda(p)$ | $h(\bar p)$ | the incoming payload of a known endpoint |

**What the Worker observes.** The Worker's observable input is exactly $(d,\ O^\Lambda,\ h^\Lambda|_{O^\Lambda})$. $h^\Lambda$ is a total function only as a representation of the view: its values outside $O^\Lambda$ have no meaning and are not part of what the Worker observes. No local premise, no effect on a known endpoint, no relation and no update reads a value outside $O^\Lambda$, and none is normalized: an allocation sets the value of its new endpoint before the endpoint enters $O^\Lambda$.

Two views agree, $\Lambda_1\sim\Lambda_2$ (`LocalView.Agree`), when $d_1=d_2$, $O^{\Lambda_1}=O^{\Lambda_2}$ and $h^{\Lambda_1}|_{O^{\Lambda_1}}=h^{\Lambda_2}|_{O^{\Lambda_2}}$.

**D-O (observation).** If $\Lambda_1\sim\Lambda_2$ and $\operatorname{LExec}(\Lambda_1,\hat w,\Lambda_1')$, then $\operatorname{LExec}(\Lambda_2,\hat w,\Lambda_2')$ for some $\Lambda_2'$, with $\Lambda_1'=\bot\iff\Lambda_2'=\bot$, and $\Lambda_1'\sim\Lambda_2'$ otherwise. Local execution therefore depends only on what the Worker observes.

**Observe.** $\operatorname{Observe}(k,a)$ is the view built from $k$ by the second column, with $j=\lvert J\rvert$. Only the executor's data, its own endpoints and their incoming payloads are observed.

**Only own changes.** During the activation, $\Lambda$ changes only by the activation's own commits (D5), and the update after a commit exposes no external arrival and no hidden endpoint. Data and endpoints that other executors add stay outside $\Lambda$ until a later activation:

$$O_a(k)=O^\Lambda\sqcup O^{\mathrm{hidden}}_a.$$

**Channel names and identity.** A channel name can be reused after a reduction, but not while $a$ owns an end of it: by E-E1 no other executor removes such a channel, so the identity $\operatorname{CId}_J$ of every known channel stays fixed while it is known. The view therefore stores no identity: the allocation of a known channel is read from the current journal (D4).

## D3. Local execution

A Worker computes a local execution: a finite sequence $\hat w=(\hat t_1,\ldots,\hat t_m)$, $m\ge1$, of local steps. Each local step is legal on the local view reached so far.

The premises are exactly those of the $\mathsf M_5$ rules seen from the executor's context, as in Foundation Definition 5.2 (`localOperationEnabled_iff_context`), plus Close. A local step names no other executor and no actual fresh name.

| Local step | Premise on $\Lambda=(d,O,h)$ | Effect on $\Lambda$ |
|---|---|---|
| $\mathsf{comp}(d')$ | $\ell(d,d')$ | $d:=d'$ |
| $\mathsf{write}(p,d_0,v)$ | $p\in O$, $d=d_0+v$ | $d:=d_0$; $h(\bar p):=h(\bar p)+v$ (meaningful only if $\bar p\in O$) |
| $\mathsf{read}(p,u,v)$ | $p\in O$, $h(p)=u+v$ | $h(p):=u$; $d:=d+v$ |
| $\mathsf{spawn}(v,e,\sigma)$ | $d=d_0+v$ for some $d_0$; $e$ names no channel of $O$ | $O:=O\cup\{e^\sigma\}$; $h(e^\sigma):=0$ |
| $\mathsf{dup}(q,f,\sigma)$ | $q\in O$; $f$ names no channel of $O$ | $O:=O\cup\{f^\sigma\}$, and $f^{-\sigma}$ too if $\bar q\in O$; $h:=0$ on the new ends |
| $\mathsf{xfer}(p,q)$ | $p,q\in O$ | $O:=O\setminus\{p\}$, unless $\bar q\in O$ |
| $\mathsf{close}(e)$ | $e^+,e^-\in O$, $h(e^+)=h(e^-)=0$ | $O:=O\setminus\{e^+,e^-\}$ |
| $\mathsf{term}$ | $O=\varnothing$ | the view ends ($\bot$); no step may follow |

$\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ (`LocalExecution`): every step is legal in turn, and $\Lambda'$ is the result ($\bot$ after $\mathsf{term}$). The Lean constructors of `LocalStep` are `compute`, `write`, `read`, `spawn`, `duplicate`, `transfer`, `close` and `terminate`.

**Self-targets.** The target of a $\mathsf{dup}$ or $\mathsf{xfer}$ across $q$ is the owner of $\bar q$ (Rules 5.5, 5.6), which may be the executor itself. If $\bar q\in O$, it is the executor, and the view keeps the new peer end (dup) or $p$ (xfer). If $\bar q\notin O$, the view drops what goes to the target, even if the target is actually the executor: the view then has a subset of its endpoints, which $\operatorname{Rel}$ allows.

**Local executions under a right.** A view $\Lambda$ is *closed* (`LocalView.Closed`) if $\bar p\in O^\Lambda$ for every $p\in O^\Lambda$. Under a right with number $n$ (`LocalExecutionAtCount`):

$$\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\iff\operatorname{LExec}(\Lambda,\hat w,\Lambda')\wedge\bigl(\mathsf{term}\in\hat w\Rightarrow n=0\wedge\Lambda\text{ closed}\bigr).$$

The Worker checks it from its right and its view. It is needed because $\mathsf M_5$ reduces an executor only when it owns no endpoint, and other executors may give it endpoints after observation (Rules 5.5, 5.6 with target $o(\bar q)$). At $n=0$ the view is the observation; if it is closed, no other executor holds an end of a channel to the executor, so none can give it an endpoint (D-I).

**The same $\ell$.** A local execution contains its Computes, under the same $\ell$ as the EM. Nothing is assumed about $\ell$ (review 7.2).

**What it cannot express.**

- Consuming data that are not in $\Lambda$: a read needs $h(p)=u+v$ on the local payload (review 7.1).
- Naming the child, the peer, or an actual fresh name.

## D4. View relation

**Arrivals.** For a journal $J$, a position $j$, an identity $\mathrm{cre}$ and an endpoint $p$:

$$\operatorname{Arr}_J(j,\mathrm{cre},p)=\sum_{\substack{i>\max(j,\ i_J(p))\\ \mathrm{cre}_{j_i}\ne\mathrm{cre}}}\ \ \sum_{\mathsf{write}(\bar p,d,v)\in\varepsilon_{j_i}} v,$$

where $i_J(p)$ is the record index of $\operatorname{CId}_J(p.\mathrm{chan})=\mathrm{at}(g,i,n)$, and $0$ for a genesis channel. It is the total that other executors wrote to $h(\bar p)$ in records after the observation and after the allocation of $p$'s channel. It is derived from the journal, and nothing accumulates it.

- **Own writes excluded.** Records of $\mathrm{cre}$ are the activation's own: rights are exclusive, so after $j$ every record of $\mathrm{cre}$ is a commit of this activation.
- **Allocation lifetime.** While $p\in O^\Lambda$, $p$ is $a$'s, so no other executor can close its channel (E-E1), and in every later record the name denotes that channel. Before the allocation the name may have denoted another channel, which is why counting starts after $i_J(p)$.
- **Scope.** Only endpoints of $O^\Lambda$ are concerned. An endpoint that leaves the view is no longer tracked.
- **No cancellativity.** Nothing is subtracted, so $C$ needs no cancellation.

$\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$, for $\Lambda\ne\bot$, holds when, with $a=\operatorname{Live}(k,\mathrm{cre})$:

1. $a$ exists and $\Gamma_k(a)=d$;
2. every $p\in O^\Lambda$ satisfies $o_k(p)=a$;
3. for every $p\in O^\Lambda$, $h_k(\bar p)=h^\Lambda(p)+\operatorname{Arr}_J(j,\mathrm{cre},p)$;
4. if $p,\bar p\in O^\Lambda$, then $\operatorname{Arr}_J(j,\mathrm{cre},p)=0$: a channel known at both ends receives nothing from other executors. With clause 3 this gives $h_k(\bar p)=h^\Lambda(p)$. The weaker form $h_k(\bar p)=h^\Lambda(p)$ alone is not enough: it gives only $h^\Lambda(p)+\operatorname{Arr}=h^\Lambda(p)$, which without cancellation does not make $\operatorname{Arr}$ zero. A later read then leaves the residual $u+\operatorname{Arr}\ne u$, and a later close finds a non-zero payload.

At Acquire, $\operatorname{Rel}(\operatorname{Observe}(k,a),\lvert J\rvert,k,\mathrm{cre})$ holds: no record follows $\lvert J\rvert$, so every $\operatorname{Arr}$ is $0$.

**Why clause 4 holds.** When $a$ owns both ends of a channel, only $a$ can write to it, read from it, move either end or close it. This needs no mechanism.

**D-V1 (external commits).** If $\operatorname{Valid}_E(k)$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$, $j\le\lvert J\rvert$ and $k\xrightarrow{c,\varepsilon}_E k'$ with $c\ne\operatorname{Live}(k,\mathrm{cre})$, then $\operatorname{Rel}(\Lambda,j,k',\mathrm{cre})$, with the same view. What $c$ wrote to $h(\bar p)$ is exactly the new term of $\operatorname{Arr}$. This follows from E-E1, E-T1 and the steps of $\varepsilon$.

**Absence carries no guarantee.** A Worker may compute from anything in $\Lambda$, including the absence of a message. Data may have arrived unobserved since. The realized commit keeps them exactly (D5).

## D5. Realization

A local execution names neither residuals of unobserved data, nor the child or the peer, nor actual fresh names. The commit realizes it as an EM execution.

**The realization walk** (`RealizationWalk`). The local execution is walked step by step with two maps. They are a witness of the realization, not DEM state:

- $\rho:E\to E$, from local channel names to actual ones. It starts as the identity, so every observed channel keeps its name. Each local allocation sets $\rho(e):=e'$, the actual fresh name of that allocation. A local name that is reused therefore denotes the new allocation. The correspondence of an allocation whose last known endpoint has left the view is simply no longer used.
- $\alpha$, the recorded arrivals of each endpoint. It starts as $\alpha(p)=\operatorname{Arr}_J(j,\mathrm{cre},p)$. On a local allocation of $e$ it becomes $0$ for $e^\pm$: a channel allocated in the execution being realized has no external arrivals.

A local step $\hat t$ corresponds to a global step $t$ of actor $a$, with $\rho p=(\rho(p.\mathrm{chan}),p.\mathrm{sign})$:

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

**The view after the commit.** $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$ holds when $\Lambda''$ keeps $d'$, has the endpoints $\rho(O^{\Lambda'})$ and the local payloads $h''(\rho p)=h'(p)$. Its values outside its endpoints are unconstrained (D2). No external arrival or hidden endpoint enters it. Such a $\Lambda''$ exists because $\rho$ is injective on the channels of $O^{\Lambda'}$; a left inverse of $\rho$ on those channels, built with $\rho$, gives $h''$.

**Recipients.** A realized Send or Transfer goes to whoever owns the other end at commit, which may differ from the owner when the view was taken. The DEM guarantees legality and the exact read residual, not the same recipient.

**Transport, by operation.** The actual state differs from $\Lambda$ only by recorded arrivals, hidden endpoints, and peers on channels whose other end is not in $O^\Lambda$.

| Local step | Transports to the actual state? | Reason |
|---|---|---|
| $\mathsf{comp}$, $\mathsf{write}$, $\mathsf{spawn}$ (data) | yes | clause 1: the same private data, so the same $\ell$ and decompositions |
| $\mathsf{read}$ | yes | clause 3: actual payload $(u+v)+\alpha(p)=(u+\alpha(p))+v$ |
| $\mathsf{spawn}$, $\mathsf{dup}$ (names) | yes, if $U$ and $E$ are infinite | fresh actual names exist, and $\rho$ maps the local name to them |
| $\mathsf{xfer}(p,\cdot)$, the moved endpoint | yes | clause 2; recorded arrivals on $\bar p$ stay in place for the new owner |
| $\mathsf{close}$ | yes | clause 4: payloads are exactly the local zeros |
| $\mathsf{dup}(q,\cdot)$, $\mathsf{xfer}(\cdot,q)$ | yes | the target is the actual owner of $\overline{\rho q}$, possibly $a$ (Rules 5.5, 5.6); if $\bar q\in O^\Lambda$ it is $a$ |
| $\mathsf{term}$ | only if $O^{\mathrm{hidden}}_a=\varnothing$ | hidden endpoints make $O_a\ne\varnothing$ |

**The $\mathsf{term}$ condition.** $\operatorname{TermCond}(k,a,\Lambda,\hat w)$: if $\mathsf{term}\in\hat w$, then $O_a(k)\subseteq O^\Lambda$, no hidden endpoint. It concerns the actual state, so the Worker cannot check it; under a right it follows from $\operatorname{LExec}_n$ (D-I).

**D-T (transport).** Let $U$ and $E$ be infinite (fresh executor and channel names exist), and $\ell$ arbitrary. If $\operatorname{Valid}_E(k)$, $j\le\lvert J\rvert$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$ with $a=\operatorname{Live}(k,\mathrm{cre})$, $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ and $\operatorname{TermCond}(k,a,\Lambda,\hat w)$, then for some $w$, $\rho$ and $k'$: $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$, $k\xrightarrow{a,w}_E k'$, and if $\Lambda'\ne\bot$ some $\Lambda''$ has $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$.

**D-I (closed observed views are exact).** Let $M_0$ be valid. In a reachable DEM state, if $\mathrm{Right}(\mathrm{cre})=(w,x,0,\Lambda,j)$, $\Lambda$ is closed and $a=\operatorname{Live}(k,\mathrm{cre})$, then $O_a(k)\subseteq O^\Lambda$. By induction over the run: acquire observes exactly; while the right is held at number $0$, $O_a=O^\Lambda$ is closed, and a step of another actor gives $a$ an endpoint only as a fresh child (Rule 5.4), or across a connection $q$ of the actor with $o(\bar q)=a$ (Rules 5.5, 5.6); closedness would make $q$ itself $a$'s.

**D-T at the DEM (applicable commit).** Let $U$ and $E$ be infinite and $M_0$ valid. In a reachable DEM state, if $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$, $a=\operatorname{Live}(k,\mathrm{cre})$ and $\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')$, then $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ is applicable. It follows from D-4, D-I and D-T. There is no other condition: every local execution under a held right is committed, whatever other executors have committed since observation.

**D-T exactness.** If $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$ also holds, under the same hypotheses without $\operatorname{TermCond}$, then $\operatorname{TermCond}(k,a,\Lambda,\hat w)$ holds. So D-T assumes exactly what a realization needs: a realization fails only because of a hidden endpoint at $\mathsf{term}$, an existing semantic condition of $\mathsf M_5$, and never because of how names correspond. The EM gets no reservation, lock or mode for it: that would restrict the EM to solve a DEM problem.

**D-V2 (own commits).** If $\operatorname{Valid}_E(k)$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$ with $a=\operatorname{Live}(k,\mathrm{cre})$, $j\le\lvert J\rvert$, $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ with $\Lambda'\ne\bot$, $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$, $k\xrightarrow{a,w}_E k'$ and $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$, then $\operatorname{Rel}(\Lambda'',j,k',\mathrm{cre})$, with the same $j$. The new record is the activation's own, so the recorded arrivals carry over unchanged. A channel allocated by the commit has its identity at that record in $\operatorname{CId}_{J'}$, so its arrivals start after it.

## D6. DEM transitions

| Transition | Premise | Effect |
|---|---|---|
| $\mathsf{acquire}(\mathrm{cre},w,x)$ | $\mathrm{Right}(\mathrm{cre})=\bot$; $\operatorname{Live}(k,\mathrm{cre})=a$; $a\in\operatorname{Executable}_{\mathrm{EM}}(k)$ (D12); $x\notin\mathrm{Issued}$ | $\mathrm{Right}(\mathrm{cre}):=(w,x,0,\operatorname{Observe}(k,a),\lvert J\rvert)$; $x$ is added to $\mathrm{Issued}$ |
| $\mathsf{release}(\mathrm{cre},w,x)$ | $\mathrm{Right}(\mathrm{cre})=(w,x,\cdot,\cdot,\cdot)$ | $\mathrm{Right}(\mathrm{cre}):=\bot$ |
| $\mathsf{revoke}(\mathrm{cre})$ | — | $\mathrm{Right}(\mathrm{cre}):=\bot$ |
| $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ | see below | $k\xrightarrow{a,w}_E k'$; the right advances, or ends with the executor |
| $\mathsf{commit}(\mathrm{cre},w,x,n,())$, the empty commit (D12) | $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$; $\operatorname{Live}(k,\mathrm{cre})=a$; $V$ is $\Lambda$ restricted to its endpoints, $\operatorname{Rep}(\Lambda,V)$ | the EM empty commit $(a,(),V)$; $\mathrm{Right}(\mathrm{cre}):=(w,x,n+1,\Lambda,j)$ |
| $\mathsf{restore}(i)$ | $i\le\lvert J\rvert$ | $k\xrightarrow{\mathsf{restore}(i)}_E k'$; every right ends |

**Commit.** The premises are:

1. $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$: the holder, the right and the commit number all match;
2. $a=\operatorname{Live}(k,\mathrm{cre})$;
3. $\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')$, which is local legality (review 7.1) with the $\mathsf{term}$ condition of D3;
4. $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$. The Store chooses $w$ and $\rho$, and the record keeps $w$.

Then $k':=$ the EM commit of $w$ by $a$, and

$$\mathrm{Right}(\mathrm{cre}):=\begin{cases}\bot&\text{if }\Lambda'=\bot,\\(w,x,n+1,\Lambda'',j)\ \text{with}\ \operatorname{Upd}^{\rho}(\Lambda',\Lambda'')&\text{otherwise.}\end{cases}$$

Commit and release are separate transitions: a Worker that is done commits and then releases. No guarantee depends on the two being one step. A terminating commit ends the right, because the executor is gone.

Otherwise nothing changes.

An **activation** is $\mathsf{acquire};\mathsf{commit}_1;\cdots;\mathsf{commit}_n$, ended by a release, a terminating commit, a revoke or a restore, with $n\ge0$. Its observation position $j$ does not change. A restore ends it, so no observation position outlives a restore. Workers of different executors compute concurrently. Concurrency lies between commits, never inside one.

$$e_0=(k_0,\ \bot,\ \varnothing),\qquad \operatorname{Reach}_D(e)\iff e_0\to_D^{*}e.$$

## D7. Durability

The DEM state $e$ is the Store's content, and every transition of D6 is one atomic change of it. Nothing else is state:

- the DEM's memory and a Worker's memory are not part of $e$, so losing either changes nothing;
- a Worker that fails keeps its right until it is released or revoked;
- restart continues from $e$.

A concrete Store must make each transition atomic and durable. How it does so is not specified. This is a contract on the Store: the model proves nothing about physical storage or failure recovery beyond it.

## D8. Guarantees

The required results answer three questions: is execution exclusive, is local computation stable, is its realization sound.

| ID | Statement |
|---|---|
| D-1 Soundness | Every transition leaves $k$ unchanged, or is an EM transition of it: a commit, an empty commit or a restore. Hence every reachable DEM state has a $\operatorname{Reach}$-able EM state (stated and proved as its corollary), and E-S and E-D hold for it (E-P). |
| D-2 Exclusive rights | In every reachable state, a held right was issued and belongs to one executor. Along any run, a right that is no longer held is never held again, and a right held at two states belongs to the same executor and holder. |
| D-3 At most once | Along any run from a reachable state, a commit under right $x$ with number $n$ is applied at most once. A retried proposal after a lost reply is rejected. |
| D-4 Simulation | For a valid $M_0$, in every reachable state, every held right $(w,x,n,\Lambda,j)$ has $j\le\lvert J\rvert$ and $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$. |
| D-5 Restore | A restore ends every right, and no right held before it is held after it. A corollary of the restore rule and D-2. |
| D-V1, D-V2 | As in D4 and D5: other executors' commits leave the view unchanged and keep $\operatorname{Rel}$; the activation's own commits keep $\operatorname{Rel}$ for the updated view, with the exact recorded arrivals. |
| D-O Observation | As in D2: views that agree on $(d,O^\Lambda,h^\Lambda|_{O^\Lambda})$ admit the same local executions, with agreeing results. |
| D-T, D-T exactness | As in D5: a locally legal execution meeting $\operatorname{TermCond}$ is realizable, and a realizable one meets it; a commit applies it, with an updated view if the activation continues. |
| D-I | As in D5: a right with number $0$ and a closed view holds every endpoint of its executor. |
| D-T at the DEM | As in D5: in every reachable state, every $\operatorname{LExec}_n$ under a held right has an applicable commit. |
| Empty commit | In every reachable state, every held right commits $()$ with its view, whatever the actual context (D12, `empty_commit_applicable`). Its record exists: every held view has finitely many endpoints (observation gives the executor's finite set; local steps and the renaming keep it), so it is an EM context. |
| D-W | In every reachable state, a held right's view, as an EM context, has the executor's data, endpoints it owns, and their actual payloads up to the recorded arrivals (D12). |

**Realizing the local computation.** By the correspondence, every applied commit has the Worker's Computes, written values and consumed values. Every read residual is the local residual plus the recorded arrivals, and the final data are the local ones (D-V2, clause 1). Locally $(d,i)\to(d',r,z)$; actually $(d,i+y)\to(d',r+y,z)$, where $y=\operatorname{Arr}$ is what other executors wrote. D-4 does not say that re-running the program on $i+y$ gives the same result. It says that a local execution built from $i$ under the right, $\operatorname{LExec}_n$, is applied soundly to the extended state and keeps $y$ (D-T at the DEM). Other executors' commits since the observation never force the Worker to restart or rebuild its result.

D-4 follows from the Acquire case, D-V1 and D-V2.

## D9. Sufficiency and minimality

| Definition | Needed for | New state or derived? |
|---|---|---|
| Right, holder, identity $x$ | exclusive rights (D-2) | DEM state |
| Commit number $n$ | at most once (D-3) | one number per right |
| Observation position $j$ | the exact recorded arrivals (D4) | one number per right; not derivable (D1) |
| Local view $\Lambda$ | the local side of the simulation; local legality (D-4, review 7.1) | DEM state, with the right |
| $\operatorname{Arr}$ | what other executors wrote since observation | derived from the journal |
| Local steps, $\operatorname{LExec}$ | what a Worker can compute from $\Lambda$ | the $\mathsf M_5$ premises seen from the executor |
| $\operatorname{Rep}(\Lambda,V)$ | the empty commit's record: the right's view as an EM context (D12) | a relation, not state |
| Closed views, $\operatorname{LExec}_n$ | a $\mathsf{term}$ the Worker can check, committable against concurrent commits (D-I) | derived from the right's number and view |
| $\rho$, $\alpha$, correspondence, $\operatorname{Realize}$, $\operatorname{Upd}$, $\operatorname{TermCond}$ | applying a local execution to the actual state | relations and witnesses, not state |
| Channel identities of known channels | the start of arrivals (D4) | derived: $\operatorname{CId}_J$ of the current journal (D2) |
| $\mathrm{Issued}$ | fresh right identities | DEM state |

The DEM adds no EM restriction, no executor type, no program, no arrival buffer and no event log. It does not interpret data, and it assumes no cancellativity of $C$.

## D10. Lean plan

| Stage | Work |
|---|---|
| D-L1 | Definitions and statements (`lean/Entelia/Distributed/`): views, local steps, `LocalExecution`, `observe`, `arrivals`, `ViewRelated`, the realization walk, `Realize`, `ViewAfterCommit`, `TerminationCondition`, `Closed`, `LocalExecutionAtCount`, DEM state and transitions, `DEMReachable`; D-V1, D-V2, D-T, D-T exactness, D-I, D-T at the DEM, D-1–D-5 and the D-1 corollary; agreement of views and D-O. Done. |
| D-L2 | D-1, D-2, D-3, D-5 (`Proofs/Rights`), D-V1 and the Acquire case (`Proofs/OtherCommits`). Done. |
| D-L3 | D-V2 (`Proofs/OwnCommits`: a walk invariant), D-4 (`Proofs/Simulation`), D-T exactness (`Proofs/TerminationCondition`), D-I (`Proofs/ClosedViews`), D-T and the applicable commit (`Proofs/Transport`), the empty commit and D-W (`Proofs/EmptyCommit`), D-O (`Proofs/Observation`). Done. |
| D-L5 | A concrete run (`Run`), with $C=(\mathbb N,\max,0)$, which is not cancellative: two executors holding rights at once; several commits under one right; a right acquired at a position $j>0$ that sees $5$, then an arrival of $3$ that leaves the payload at $5+3=5$, so the payload does not show it, and a read of $5$ whose realization leaves the recorded arrival $3$ where the local residual is $0$; a revoked right and its stale proposal rejected; a commit that allocates under a local name that is an actual channel hidden from the executor, so that $\rho$ renames it to a fresh name and the updated view is the renamed one (D-4 at that state); a retried proposal rejected; a release; an acquire of a spawned executor whose view $\{2^-\}$ is not closed, so ending it is not a local execution under the right (`terminate_refused_open_view`), and a commit that transfers its endpoint to its parent; under the continued right no $\mathsf{term}$ is allowed (`terminate_refused_continued`); after a release, a fresh right with the closed (empty) view, where D-I holds (`closed_exact`), commits $\mathsf{term}$ and ends the right; a self-duplication and a self-transfer across a channel whose two ends are the executor's, with the new peer end and the transferred endpoint kept, in the view and actually (`self_targets`); an acquire of an executable executor, an empty commit $(3,(),\Lambda)$ after which $3$ is not executable, and an acquire of $3$ refused (`not_executable3`, `acquire_refused`); a restore that ends two held rights. Done. |
| D-L6 | Axiom audit (`Checks.lean`: only `propext` and `Quot.sound`), `leanchecker`, README. Done. |

### Lean names

Each statement is a proposition in `Distributed/Statements.lean` and a theorem of the same name in snake case:

| Label | Proposition | Theorem |
|---|---|---|
| D-O | `ObservationSuffices` | `observation_suffices` |
| D-V1 | `OtherCommitKeepsRelated` | `other_commit_keeps_related` |
| D-V2 | `OwnCommitKeepsRelated` | `own_commit_keeps_related` |
| D-T | `LocalExecutionRealizable` | `local_execution_realizable` |
| D-T exactness | `TerminationConditionNecessary` | `termination_condition_necessary` |
| D-I | `ClosedObservedViewExact` | `closed_observed_view_exact` |
| D-T at the DEM | `CommitApplicable` | `commit_applicable` |
| Empty commit (D12) | `EmptyCommitApplicable` | `empty_commit_applicable` |
| D-W | `HeldViewIsContext` | `held_view_is_context` |
| D-1 | `EMProjection` | `em_projection` |
| D-1, corollary | `ProjectsToEMReachable` | `projects_to_em_reachable` |
| D-2 | `ExclusiveRights` | `exclusive_rights` |
| D-3 | `AtMostOnce` | `at_most_once` |
| D-4 | `HeldViewsRelated` | `held_views_related` |
| D-5 | `RestoreEndsRights` | `restore_ends_rights` |

| Notation | Lean |
|---|---|
| $\Lambda$, $\Lambda_1\sim\Lambda_2$, closed | `LocalView`, `LocalView.Agree`, `LocalView.Closed` |
| $\operatorname{LExec}$, $\operatorname{LExec}_n$ | `LocalExecution`, `LocalExecutionAtCount` |
| $\operatorname{Observe}$ | `observe` |
| $\operatorname{Arr}$, $\operatorname{Rel}$ | `arrivals`, `ViewRelated` |
| the realization walk, $\operatorname{Realize}$, $\operatorname{Upd}^\rho$ | `RealizationWalk`, `Realize`, `ViewAfterCommit` |
| $\operatorname{TermCond}$ | `TerminationCondition` |
| $\operatorname{Rep}(\Lambda,V)$ | `LocalView.AsContext` |
| $e$, the transitions, $\to_D$, $\operatorname{Reach}_D$ | `DEMState`, `DEMStep`, `AnyDEMStep`, `DEMReachable` |

## D11. Review

The final review of the DEM, against its purpose: the safe realization of EM executions under concurrent and distributed computation.

| Check | Result |
|---|---|
| The Lean statements are the specification's | D-O, D-1 and its corollary, D-2, D-3, D-4, D-5, D-V1, D-V2, D-T, D-T exactness and D-T at the DEM in `Distributed/Statements.lean` state the results of D4, D5 and D8 with the same hypotheses: $\operatorname{Valid}_E(k)$, $j\le\lvert J\rvert$ and $a=\operatorname{Live}(k,\mathrm{cre})$ where the statement concerns one EM state, a valid $M_0$ where it concerns reachable states, and infinite $U$ and $E$ for D-T and the applicable commit. D-T exactness is stated with fewer hypotheses than D-T: it needs neither $j\le\lvert J\rvert$ nor freshness. |
| The required theorems are proved | All of them (`Distributed/Proofs/`). Axioms: `propext` and `Quot.sound` only; `leanchecker` accepts the library; no `sorry`, `admit` or `axiom`. |
| D-T gives an applicable commit, not only an EM execution | D-T builds the realization, the commit and, when the activation continues, the updated view; D-T at the DEM turns it into an applicable $\mathsf{commit}$ transition at every reachable state, using D-4. The renaming $\rho$ and its left inverse are needed only on the channels known along the walk, and are proof witnesses, not state. |
| The guarantees hold under the intended assumptions only | Exclusive rights, at most once and restore need nothing. The simulation needs a valid $M_0$. Transport needs fresh names. No hypothesis was added to make a proof go through, and $C$ is an arbitrary commutative monoid: the run uses the non-cancellative $(\mathbb N,\max,0)$. |
| The Worker observes only its own part | Its input is $(d,O^\Lambda,h^\Lambda|_{O^\Lambda})$; the total payload function is a representation. D-O proves that local execution depends on nothing else. No normalization, state or access control is added. |
| No unnecessary definition, state or mode | Removed in review: the channel-identity snapshot of the view, since identities come from $\operatorname{CId}_J$ of the current journal; normalization of the view outside its endpoints, since $h^\Lambda$ is total and meaningful only on $O^\Lambda$, and neither observation nor local computation reads it elsewhere; the release flag of a commit, since commit and release are separate transitions and $\mathsf{term}$ ends the right by itself. Each remaining definition is listed in D9 with what needs it. |
| Foundation and EM are unchanged | No file under `Foundation` or `Execution` changed to make a DEM proof go through. The Foundation was changed once, by decision (D12, option 3: self-targets in Rules 4.12, 5.5, 5.6), with the EM and DEM proofs adapted. |
| The run exercises the semantics | `Distributed/Run.lean`, as listed in D10: two concurrent rights; an arrival that the payload does not show, kept exactly in a non-cancellative monoid; an allocation under a name taken by a hidden actual channel, renamed by $\rho$, with the renamed view kept related (D-4 at that state); a stale and a retried proposal rejected; a release; a spawned executor acquired and terminated, ending its right; a restore ending two held rights. |

Statement corrections made while proving, all approved:
- $\operatorname{Rel}$ clause 4: a channel known at both ends has no arrivals. The earlier equality is not enough without cancellation.
- $\operatorname{Upd}^{\rho}$ constrains only the view's endpoints, so that it always exists.
- D8 no longer says without condition that a Worker never restarts: transport held when $\operatorname{SideOK}$ held. With option 3 (D12), $\operatorname{SideOK}$ is removed, and every $\operatorname{LExec}_n$ under a held right is committed (D-I, D-T at the DEM).
- D-V1 and D-V2 state $\operatorname{Valid}_E(k)$, and D-V2 states $a=\operatorname{Live}(k,\mathrm{cre})$; D-4 states a valid $M_0$.

The DEM is complete. SEM is the next model.

## D12. Preserving Executable (approved, done)

If E12 is adopted, the DEM preserves $\operatorname{Executable}$ and adds only its existing right:

$$\operatorname{Executable}_{\mathrm{DEM}}(e)=\{a\in\operatorname{Executable}_{\mathrm{EM}}(k_e)\mid \operatorname{Right}_e(a)=\bot\}.$$

- **What can be delegated.** These are the executors to which the DEM can delegate a new activation now. An executor in $\operatorname{Executable}_{\mathrm{EM}}(k_e)$ that holds a right is still to be executed, but it is already delegated, and its Worker continues.
- **No new state.** $\operatorname{Executable}_{\mathrm{EM}}$ is read from the journal, so it survives the loss of DEM or Worker local state: rights are lost, executability is not.
- **Quiescence.** $\operatorname{Executable}_{\mathrm{DEM}}(e)=\varnothing$ with no right held is the same as $\operatorname{Executable}_{\mathrm{EM}}(k_e)=\varnothing$ with no right held. It is a stop at the level of transitions: no acquire is possible, and no commit is possible without a right. Only a restore can follow. External input reaches the machine only through executors that never declare $()$, so a system with live external boundaries is never stopped.

**The existing semantics to keep.** A Worker computes on a view observed earlier. Changes by others since observation, such as arrivals and endpoints, stay outside the view, and a commit is realized on the later actual state with them kept exactly (D-T, D-4). Other executors' commits never force a Worker to restart.

None of this changes. A non-empty commit never affects $\operatorname{Executable}$ (E12.3), so every DEM commit that is applicable today stays applicable, and none of them can remove an executor from $\operatorname{Executable}$, whatever view it was computed on.

**The empty commit is accepted like any other.** A Worker that finds nothing to do on its view commits $()$ under its right. The record is $(a,(),\Lambda)$: the view $\Lambda$ the right holds, restricted to its endpoints, which is what the Worker processed. It is already in the journal's names: at observation they coincide, and after each commit `NextRight` stores the renamed view $\operatorname{Upd}^\rho(\Lambda',\Lambda'')$. No renaming is applied at the empty commit, and the right has no renaming component. The DEM checks nothing about the actual context. As an EM context (Definition 5.2), the record is $V$ with $\operatorname{Rep}(\Lambda,V)$: $V$ has the data of $\Lambda$, the endpoints $O^\Lambda$, and $h^\Lambda$ on them. The view observed at acquisition gives exactly the executor's context (`asContext_observe`).

Whatever differs between the actual context and $\Lambda$, arrivals or endpoints from others since observation, residuals left by the monoid (E12.3), or endpoints given to $a$ by its own commits under option 3 below, makes $a$ executable again by the EM's definition. No information is lost, and no condition the Worker cannot check is placed on its commit. The right already holds $\Lambda$, so the record needs no new state.

**Starting and continuing are separate.** $\operatorname{Executable}$ governs starting; the right governs continuing.

| Transition | Condition |
|---|---|
| acquire (the DEM delegates a new execution) | as today, and $a\in\operatorname{Executable}_{\mathrm{DEM}}(e)$ |
| non-empty commit | the right, $\operatorname{LExec}_n$ (D-T at the DEM) |
| empty commit | the right; the record carries the right's view $\Lambda$ as an EM context, $\operatorname{Rep}(\Lambda,V)$ (`empty_commit_applicable`) |
| release, revoke, restore | as today |

A commit under a held right is never checked against $\operatorname{Executable}$. An execution started while $a$ was executable is committed even if others' commits have since made $a$ not executable (E12.3). The DEM's projection to EM commits is unchanged.

Rule 2 for the acquire premise:
- **Why necessary:** without it, $\operatorname{Executable}_{\mathrm{DEM}}=\varnothing$ does not stop delegation, and an executor that declared it had nothing to do is activated again on the same context.
- **Why this model:** acquire, the delegation of a new execution, is a DEM transition. It realizes the EM's selection contract.
- **Why not derived:** acquire today requires only a live executor without a right.
- **What it excludes:** only acquiring an executor that declared $()$ on its unchanged current context. No existing DEM run is excluded: without empty records every live executor is executable.

**Boundaries correspond.** Only an empty commit removes $a$ from $\operatorname{Executable}$. It projects (D-1) to the EM's $(a,(),\bar V)$ with $\bar V=\Lambda$.
- Release and revoke change no EM state. An activation that ends without $()$ leaves $a$ executable, which is the safe direction.
- An activation with several commits projects to the same EM records, one by one.

**The EM's robustness, preserved.**

| EM contract (E12.4) | In the DEM |
|---|---|
| a failure does not change the committed state | a lost Worker's right is revoked; acquire, release and revoke project to no EM change (D-1) |
| an illegal execution is not applied | commit requires the realization of a locally legal execution (D-T) |
| atomic application | a DEM commit projects to one EM commit (D-1) |
| no silent removal from $\operatorname{Executable}$ | release and revoke are not boundaries; an empty commit declares on its view, and any difference from the actual context counts (D-W) |
| resumption from the committed state | the journal is the authority; a new activation observes it, and rights are DEM metadata |
| at most once (basis $(\eta,\lvert J\rvert)$) | a commit under right $x$ with number $n$ is applied at most once (D-3); the realized commit is an EM commit at the current basis |

**Results.**
- **D-W (no lost wakeup).** In every reachable DEM state, if $a$ is live and not in $\operatorname{Executable}_{\mathrm{EM}}(k_e)$, then $a$'s actual context equals the view, renamed to the journal's names, on which its last empty commit was declared. This is immediate from E12.3; what is proved (`held_view_is_context`) is that the right's view, restricted to its endpoints, is a context of $a$ in the journal's names, so that the comparison is meaningful (from D-4): the same data, endpoints $a$ owns, and their actual payloads up to the recorded arrivals.
- **D-E (a later observation).** Assume two contracts:
  - **Activation fairness:** an executor in $\operatorname{Executable}_{\mathrm{DEM}}$ from some point on is eventually activated.
  - **No right is held forever:** every right is eventually released or revoked. This does not require a program to terminate: a revoke needs no cooperation from the Worker.

  Then for every reachable state $e$ at which $a\in\operatorname{Executable}_{\mathrm{EM}}(k_e)$, with journal $J_e$, eventually one of these holds:
  - $a$ is no longer executable;
  - an activation of $a$ observes a journal of which $J_e$ is a prefix;
  - the journal no longer extends $J_e$, because a restore discarded a record of $J_e$. D-E then applies again from the restored state.

  It observes a context after the change, not every intermediate one: several changes may merge into one observation. D-E is a contract-conditional liveness statement; like E-F, it has no Lean statement, since Workers and their fairness are not modelled.
- **Commit progress.** D-T at the DEM gives an applicable commit for every non-empty $\operatorname{LExec}_n$ under a held right. Whether a commit is proposed is the Worker's choice.

**Core principle and its exact limit.** The principle is: a Worker's computation is checkable from what it observes, and a locally legal execution under a valid right is committable. Others' commits never cause a rejection.

$$\operatorname{ValidRight}\wedge\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\ \Longrightarrow\ \exists\,\text{commit}.$$

It is proved: D-T at the DEM for non-empty commits (with option 3), `empty_commit_applicable` for the empty commit. The paragraphs below record why option 3 was needed.

- $\operatorname{Executable}$ is the condition for delegation.
- The right is the authority to execute.
- The local view is the basis of checking.
- Realization is the DEM's responsibility.

Before option 3, the empty commit and every non-empty commit met this, except for one condition in the DEM, $\operatorname{SideOK}$ (D5). It is not checkable from the view. By D-T exactness it fails only for a hidden endpoint: an endpoint that became $a$'s after observation. It fails in two cases:

- **$\mathsf{term}$ while $a$ actually owns an endpoint.** $\mathsf M_5$ reduces an executor only when it owns no endpoint. A realization would have to drop the endpoint, against linearity.
- **$\mathsf{dup}$ or $\mathsf{xfer}$ along $q$ whose other end $\bar q$ became $a$'s.** The machine resolves the target to the complementary owner of $q$ (Rule 5.6), which is now $a$ itself, not the executor the Worker saw. The step would be legal with another meaning.

The cause is in the Foundation, not the DEM. Rule 5.6 is a push: $o'=o[p\mapsto b]$, without $b$'s participation. So an executor's ownership changes by others' steps, and the legality of its own $\mathsf{term}$, and the meaning of its own $\mathsf{dup}$ and $\mathsf{xfer}$, depend on what it cannot observe. No DEM definition can remove this without breaking $\mathsf M_5$ legality or changing the meaning of a step.

Three ways out, a decision for the user:
1. **State the principle with its exact limit.** It holds except when a hidden endpoint makes the step illegal or changes its meaning in $\mathsf M_5$. The Worker then re-observes, and the endpoint is in its new view. This is the present DEM, unchanged.
2. **Receiver-participating transfer (rule 4).** An endpoint is transferred into the channel and becomes the receiver's only by a step of the receiver. Then an executor's ownership changes only by its own steps, and $\operatorname{SideOK}$ always holds, $\mathsf{term}$ included. It adds an in-transit state to $\mathsf M_4$/$\mathsf M_5$ and changes their rules and proofs, then the EM and the DEM.
3. **Self-transfer and self-duplication, and a local condition on $\mathsf{term}$ (rule 4, proposed in review).** Described below. It keeps the state space and changes only two premises of the Foundation.

**Option 3 in detail.** Done in the specification (D3, D5, D6) and in Lean: `Foundation/CapabilityMachine.lean`, `Distributed/LocalExecution.lean` (`applyLocalStep`, `Closed`, `LocalExecutionAtCount`), `Distributed/Realization.lean` (`SideOK` removed), `Distributed/Proofs/ClosedViews.lean` (D-I), `Distributed/Proofs/Transport.lean`.

*Foundation.* Rules 5.5 and 5.6 take the premise $o(q)=a$ instead of $a\sim_q b$, with $b:=o(\bar q)$ and $b=a$ allowed. Rule 4.12 drops "distinct", so that 5.5 stays an instance of it (Theorem 5.8). Nothing else changes: Definition 5.3 ($\sim$, with $a\ne b$) stays for Theorem 5.11 and Corollary 5.13, which are restated for $b=a$. The relation $\to_5$ only grows: every existing run stays a run. Co-located channels already exist in $\mathsf M_5$ (Rule 5.6 with $p=q$, Rule 4.14), so the new steps add no new kind of state: self-transfer leaves $o$ unchanged, self-duplication adds a channel with both ends at $a$.

*Local steps.* $\mathsf{dup}(q,f,\sigma)$ and $\mathsf{xfer}(p,q)$ need only $q\in O^\Lambda$ (and $p\in O^\Lambda$, $f$ fresh in the view). Their local effect branches on the view:

| Step | $\bar q\in O^\Lambda$ | $\bar q\notin O^\Lambda$ |
|---|---|---|
| $\mathsf{xfer}(p,q)$ | ownership unchanged | $p$ removed |
| $\mathsf{dup}(q,f,\sigma)$ | both ends of $f$ added | $f^\sigma$ added |

Since $O^\Lambda\subseteq O_a$ (D-4), $\bar q\in O^\Lambda$ means $\bar q$ is actually $a$'s, so the first column is exact. In the second column the actual result is whatever $o(\bar q)$ is, possibly $a$; the view has a subset, which `ViewRelated` allows. The payload clause concerns only observed endpoints, and a new channel has payload $0$ and no arrivals. So the $\mathsf{dup}$ and $\mathsf{xfer}$ clauses of `SidePath` become true and are removed. `ViewRelated` and `arrivals` are unchanged. In the proof invariant `TransportInvariant` (not machine state), `peer` and `mine` are replaced by exactness, required only while a $\mathsf{term}$ is still to come: every actual endpoint of $a$ is the image of one in the view. It starts from $\operatorname{TermCond}$, and a $\mathsf{dup}$ or $\mathsf{xfer}$ keeps it, since its target is $a$ exactly when $\bar q$ is in the view.

*Fresh names.* No change. `LocalView.KnowsChannel` and the injectivity of $\rho$ concern only the endpoints in the view.

*$\mathsf{term}$.* Its condition cannot be removed by any change of meaning: reducing an executor that owns an endpoint drops the endpoint. The proposed local condition uses only the right and the view:

$$\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\iff\operatorname{LExec}(\Lambda,\hat w,\Lambda')\wedge\bigl(\mathsf{term}\in\hat w\Rightarrow n=0\wedge\forall p\in O^\Lambda.\ \bar p\in O^\Lambda\bigr).$$

Why it suffices: at $n=0$ the view is the observation at $j$, so $O^\Lambda=O_a(k_j)$. If every channel of $a$ has both ends at $a$, no other executor holds an end of a channel to $a$. Then no step of another executor after $j$ changes $d_a$, $O_a$ or $h(\bar p)$ for $p\in O_a$: a transfer or duplication towards $a$ needs such an end, and a write to $h(\bar p)$ needs $\bar p$. A restore ends the right. So at the commit the actual context of $a$ equals the view, every step is realized exactly, and $O^{\Lambda'}=\varnothing$ gives $O_a=\varnothing$. Channels with both ends at $a$ are allowed, so $(\mathsf{read},\mathsf{read},\mathsf{close},\mathsf{term})$ is allowed. There is no half-closed channel (Rule 4.14 removes both ends), so the condition needs no other case.

*What it excludes.* A $\mathsf{term}$ at $n>0$, or from a view with a channel to another executor, is rejected even when the DEM before option 3 accepted it. This is forced, not a choice of this condition: two DEM states can give $a$ the same right and view and differ only in whether another executor transferred an endpoint to $a$ after $j$; $\operatorname{SideOK}$ accepts the $\mathsf{term}$ in one and rejects it in the other. So no condition checkable by the Worker accepts every $\mathsf{term}$ that DEM accepted. Reachable resource states are preserved, existing atomic traces are not: a single commit that gives away $a$'s last outside endpoints and terminates is no longer one commit. Nothing becomes unreachable: an execution that gives away $a$'s outside endpoints is committed, the right is released, and a fresh right (Executable, since $a$'s last record is not empty) commits the $\mathsf{term}$ at $n=0$ if the new view is closed. If others keep giving $a$ endpoints, $a$ does not terminate, which is $\mathsf M_5$'s own rule.

Rule 2 for the $\mathsf{term}$ condition:
- **Why necessary.** Under the core principle, legality must be decided from the right and the view; $\mathsf{term}$ is the one step whose $\mathsf M_5$ legality depends on endpoints the view may lack.
- **Why the DEM.** Stale views exist only in the DEM. In the EM the view is the actual context and $\mathsf{term}$ needs only $O_a=\varnothing$.
- **Why not derived.** $\operatorname{LExec}$ checks $O^{\Lambda'}=\varnothing$, which is not $O_a=\varnothing$ once others may have acted.
- **What it excludes.** The commits described above, and nothing without $\mathsf{term}$.

*Consequence for E12.* With option 3, $a$'s own commit can give $a$ an endpoint its view lacks (the second column above). A position-based $\operatorname{Executable}$ would then miss it, and a review found a second counterexample independent of option 3 (residuals in a non-cancellative monoid). E12.3 now records the processed context in the empty record, which handles both: the endpoint is in the actual context and not in $\Lambda$, so $a$ stays executable, and a fresh right observes it.

*Rule 4.* Inside $\mathsf M_5$ alone, the restriction $a\ne b$ causes no problem: the view is exact, and the premise is checkable from it. The deficiency appears against the core principle: it makes the meaning of $\mathsf{dup}$ and $\mathsf{xfer}$ depend on whether $\bar q$ is $a$'s, which a stale view cannot show. That is the case for the change, for the user to accept or not.

**Decisions (approved 2026-12-06).** (7) The empty commit is accepted under a valid right, with no condition on the actual context, and its record carries the right's view $\Lambda$. (8) Acquire requires $a\in\operatorname{Executable}_{\mathrm{DEM}}(e)$. Commits are never checked against $\operatorname{Executable}$. (9) Option 3: self-transfer and self-duplication in the Foundation, the local $\mathsf{term}$ condition, and the empty record carrying the processed context (E12.3). All done: the Foundation part (`foundations.md` Rules 4.12, 5.5, 5.6), the DEM part of option 3 (D3, D5, D6, D-I), the acquire premise and the empty commit (D6), D-W, in specification and Lean.
