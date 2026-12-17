# Entelia — Distributed Execution Machine (DEM)

**Mathematical specification** · Depends on the Atomic Execution Model ([`execution.md`](execution.md)), used unchanged. Rationale: [`../reports/2026-12-05-redesign-rationale.md`](../reports/2026-12-05-redesign-rationale.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## Purpose

**Problem.** How are Atomic Execution Model executions realized safely when computation is asynchronous and distributed? The Atomic Execution Model is the synchronous reference machine, with logically one Worker. The Distributed Execution Model distributes the realization over independent Workers, and preserves the Atomic Execution Model's execution semantics and its robustness against Workers: it does not invent execution rules of its own. Execution rights make explicit the exclusivity that is implicit in the Atomic Execution Model, where one Worker computes at a time.

In the Atomic Execution Model an execution is computed from, and applied to, one state. In a running system a Worker computes for an executor while other executors commit. The Distributed Execution Model is the model in which these two states differ.

**Inherited unchanged.** The Atomic Execution Model: its state $k=(M,J,\eta)$, commits, restore, identities, $\operatorname{Valid}_E$ and its theorems. The Distributed Execution Model changes the Atomic Execution Model state only by Atomic Execution Model commits and Atomic Execution Model restores.

**Added.**

- Execution rights: who may propose an executor's executions.
- Activations, each with a local view observed once, and the journal position of that observation.
- Local executions on the local view, and their realization on the actual Atomic Execution Model state.
- The commit rule.
- Restorable points: the points the Store can still restore to, and a transition that forgets one ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)).
- Durability: the Store's content is a representation of the Distributed Execution Model state that keeps no journal ([durability](#durability), [restorable points and the Store's representation](#restorable-points-and-the-stores-representation)).

**Central result.** A simulation between an activation's local execution and the changing authoritative Atomic Execution Model state ([realizability of local executions](#realizability-of-local-executions), [validity of held views](#validity-of-held-views)). Derived from the transitions, with nothing added: commits commute when they interact only by writes and reads ([commutation of commits](#additivity-and-commutation-of-commits)), a transition depends only on its frame, and parties acting on partial information realize one Distributed Execution Model run ([locality of transitions and distributed executions](#locality-of-transitions-and-distributed-executions)).

**Not in the Distributed Execution Model.** Executor types, programs, providers, protocols, scheduling policy, leases, heartbeats, timeouts, and anything a Worker does outside the model while it computes.

## Distributed Execution Model state

$$e=(k,\ \mathrm{Right},\ \mathrm{Issued},\ F).$$

| Component | Meaning |
|---|---|
| $k$ | the authoritative Atomic Execution Model state |
| $\mathrm{Right}:\mathit{Cre}\rightharpoonup\mathcal W\times X\times\mathbb N\times\mathit{View}\times\mathbb N$ | at most one right per executor |
| $\mathrm{Issued}\subseteq X$ | right identities issued so far |
| $F\subseteq\{0,\dots,\lvert J\rvert\}$ | the forgotten points: journal positions to which no restore is possible ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)) |

The key $\mathrm{cre}\in\mathit{Cre}$ is an executor identity ([allocation identities](execution.md#allocation-identities)). $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ means (Lean `Right`, fields `holder`, `id`, `count`, `view`, `observedAt`):

- Worker $w$ holds the right $x$;
- $n$ commits have been applied under it;
- $\Lambda$ is the activation's current local view;
- $j$ is the length of the journal when $\Lambda$ was observed. It is fixed for the whole activation, across its own commits.

$\mathcal W$ (Workers) and $X$ (right identities) are sets; $X$ is infinite.

- **Not endpoint ownership.** Ownership (EM) says what an executor may access. A right (DEM) says who may propose its executions. A holder can do nothing the executor itself could not.
- **Not Atomic Execution Model state.** Rights and forgotten points are never journaled or replayed, and no Atomic Execution Model premise reads them.
- **Why $j$.** The arrivals at a known endpoint since observation are determined by the journal ([the view relation](#view-relation)), but only from the observation onwards. The journal does not record acquires, and $n$ only locates the activation's own commits. Arrivals between an acquire and the first commit lie between the executor's previous record and its next one, with nothing marking the boundary. So $j$ cannot be derived, and it is the only state added for arrivals.

## Local view

At Acquire the Distributed Execution Model observes the executor $a$ once. Observing changes nothing.

$$\Lambda=(d,\ O^\Lambda,\ h^\Lambda)$$

| Component | At Acquire | Meaning |
|---|---|---|
| $d$ | $\Gamma(a)$ | the executor's data |
| $O^\Lambda$ | $O_a$ | the endpoints known to the activation, by channel name |
| $h^\Lambda(p)$ | $h(\bar p)$ | the incoming payload of a known endpoint |

**What the Worker observes.** The Worker's observable input is exactly $(d,\ O^\Lambda,\ h^\Lambda|_{O^\Lambda})$. $h^\Lambda$ is a total function only as a representation of the view: its values outside $O^\Lambda$ have no meaning and are not part of what the Worker observes. No local premise, no effect on a known endpoint, no relation and no update reads a value outside $O^\Lambda$, and none is normalized: an allocation sets the value of its new endpoint before the endpoint enters $O^\Lambda$.

Two views agree, $\Lambda_1\sim\Lambda_2$ (`LocalView.Agree`), when $d_1=d_2$, $O^{\Lambda_1}=O^{\Lambda_2}$ and $h^{\Lambda_1}|_{O^{\Lambda_1}}=h^{\Lambda_2}|_{O^{\Lambda_2}}$.

<a id="sufficiency-of-the-observation"></a>**Sufficiency of the observation.** If $\Lambda_1\sim\Lambda_2$ and $\operatorname{LExec}(\Lambda_1,\hat w,\Lambda_1')$, then $\operatorname{LExec}(\Lambda_2,\hat w,\Lambda_2')$ for some $\Lambda_2'$, with $\Lambda_1'=\bot\iff\Lambda_2'=\bot$, and $\Lambda_1'\sim\Lambda_2'$ otherwise. Local execution therefore depends only on what the Worker observes.

**Observe.** $\operatorname{Observe}(k,a)$ is the view built from $k$ by the second column, with $j=\lvert J\rvert$. Only the executor's data, its own endpoints and their incoming payloads are observed.

**Only own changes.** During the activation, $\Lambda$ changes only by the activation's own commits ([realization](#realization)), and the update after a commit exposes no external arrival and no hidden endpoint. Data and endpoints that other executors add stay outside $\Lambda$ until a later activation:

$$O_a(k)=O^\Lambda\sqcup O^{\mathrm{hidden}}_a.$$

**Channel names and identity.** A channel name can be reused after a reduction, but not while $a$ owns an end of it: by [context monotonicity](execution.md#context-monotonicity) no other executor removes such a channel, so the identity $\operatorname{CId}_J$ of every known channel stays fixed while it is known. The view therefore stores no identity: the allocation of a known channel is read from the current journal ([the view relation](#view-relation)).

## Local execution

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

The Worker checks it from its right and its view. It is needed because $\mathsf M_5$ reduces an executor only when it owns no endpoint, and other executors may give it endpoints after observation (Rules 5.5, 5.6 with target $o(\bar q)$). At $n=0$ the view is the observation; if it is closed, no other executor holds an end of a channel to the executor, so none can give it an endpoint ([completeness of closed views](#completeness-of-closed-views)).

**The same $\ell$.** A local execution contains its Computes, under the same $\ell$ as the Atomic Execution Model. Nothing is assumed about $\ell$.

**What it cannot express.**

- Consuming data that are not in $\Lambda$: a read needs $h(p)=u+v$ on the local payload.
- Naming the child, the peer, or an actual fresh name.

## View relation

**Arrivals.** For a journal $J$, a position $j$, an identity $\mathrm{cre}$ and an endpoint $p$:

$$\operatorname{Arr}_J(j,\mathrm{cre},p)=\sum_{\substack{i>\max(j,\ i_J(p))\\ \mathrm{cre}_{j_i}\ne\mathrm{cre}}}\ \ \sum_{\mathsf{write}(\bar p,d,v)\in\varepsilon_{j_i}} v,$$

where $i_J(p)$ is the record index of $\operatorname{CId}_J(p.\mathrm{chan})=\mathrm{at}(g,i,n)$, and $0$ for a genesis channel. It is the total that other executors wrote to $h(\bar p)$ in records after the observation and after the allocation of $p$'s channel. It is derived from the journal. The Store's representation holds the same values accumulated, record by record ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)).

- **Own writes excluded.** Records of $\mathrm{cre}$ are the activation's own: rights are exclusive, so after $j$ every record of $\mathrm{cre}$ is a commit of this activation.
- **Allocation lifetime.** While $p\in O^\Lambda$, $p$ is $a$'s, so no other executor can close its channel ([context monotonicity](execution.md#context-monotonicity)), and in every later record the name denotes that channel. Before the allocation the name may have denoted another channel, which is why counting starts after $i_J(p)$.
- **Scope.** Only endpoints of $O^\Lambda$ are concerned. An endpoint that leaves the view is no longer tracked.
- **No cancellativity.** Nothing is subtracted, so $C$ needs no cancellation.

$\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$, for $\Lambda\ne\bot$, holds when, with $a=\operatorname{Live}(k,\mathrm{cre})$:

1. $a$ exists and $\Gamma_k(a)=d$;
2. every $p\in O^\Lambda$ satisfies $o_k(p)=a$;
3. for every $p\in O^\Lambda$, $h_k(\bar p)=h^\Lambda(p)+\operatorname{Arr}_J(j,\mathrm{cre},p)$;
4. if $p,\bar p\in O^\Lambda$, then $\operatorname{Arr}_J(j,\mathrm{cre},p)=0$: a channel known at both ends receives nothing from other executors. With clause 3 this gives $h_k(\bar p)=h^\Lambda(p)$. The weaker form $h_k(\bar p)=h^\Lambda(p)$ alone is not enough: it gives only $h^\Lambda(p)+\operatorname{Arr}=h^\Lambda(p)$, which without cancellation does not make $\operatorname{Arr}$ zero. A later read then leaves the residual $u+\operatorname{Arr}\ne u$, and a later close finds a non-zero payload.

At Acquire, $\operatorname{Rel}(\operatorname{Observe}(k,a),\lvert J\rvert,k,\mathrm{cre})$ holds: no record follows $\lvert J\rvert$, so every $\operatorname{Arr}$ is $0$.

**Why clause 4 holds.** When $a$ owns both ends of a channel, only $a$ can write to it, read from it, move either end or close it. This needs no mechanism.

<a id="view-preservation-by-other-commits"></a>**View preservation by other commits.** If $\operatorname{Valid}_E(k)$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$, $j\le\lvert J\rvert$ and $k\xrightarrow{c,\varepsilon}_E k'$ with $c\ne\operatorname{Live}(k,\mathrm{cre})$, then $\operatorname{Rel}(\Lambda,j,k',\mathrm{cre})$, with the same view. What $c$ wrote to $h(\bar p)$ is exactly the new term of $\operatorname{Arr}$. This follows from [context monotonicity](execution.md#context-monotonicity), [identity across a commit](execution.md#identity-across-a-commit) and the steps of $\varepsilon$.

**Absence carries no guarantee.** A Worker may compute from anything in $\Lambda$, including the absence of a message. Data may have arrived unobserved since. The realized commit keeps them exactly ([realization](#realization)).

## Realization

A local execution names neither residuals of unobserved data, nor the child or the peer, nor actual fresh names. The commit realizes it as an Atomic Execution Model execution.

**The realization walk** (`RealizationWalk`). The local execution is walked step by step with two maps. They are a witness of the realization, not Distributed Execution Model state:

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
- **Free choices.** The child $c$ of a Spawn, the actual fresh names $e'$ and $f'$, and the peer $c$ of a Duplicate or Transfer are fixed by the legality of $t$: fresh names, or the current owner of $\overline{\rho q}$.
- **Private data are not interpreted.** Nothing in $d$ is substituted or read.

**Realize.** $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$ holds when the walk from the identity and the recorded arrivals corresponds $\hat w$ to $w$ step by step and ends with $\rho$, and $\operatorname{Exec}(M_k,a,w,M')$ for some $M'$.

**The view after the commit.** $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$ holds when $\Lambda''$ keeps $d'$, has the endpoints $\rho(O^{\Lambda'})$ and the local payloads $h''(\rho p)=h'(p)$. Its values outside its endpoints are unconstrained ([local view](#local-view)). No external arrival or hidden endpoint enters it. Such a $\Lambda''$ exists because $\rho$ is injective on the channels of $O^{\Lambda'}$; a left inverse of $\rho$ on those channels, built with $\rho$, gives $h''$.

**Recipients.** A realized Send or Transfer goes to whoever owns the other end at commit, which may differ from the owner when the view was taken. The Distributed Execution Model guarantees legality and the exact read residual, not the same recipient.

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

**The $\mathsf{term}$ condition.** $\operatorname{TermCond}(k,a,\Lambda,\hat w)$: if $\mathsf{term}\in\hat w$, then $O_a(k)\subseteq O^\Lambda$, no hidden endpoint. It concerns the actual state, so the Worker cannot check it; under a right it follows from $\operatorname{LExec}_n$ ([completeness of closed views](#completeness-of-closed-views)).

<a id="realizability-of-local-executions"></a>**Realizability of local executions.** Let $U$ and $E$ be infinite (fresh executor and channel names exist), and $\ell$ arbitrary. If $\operatorname{Valid}_E(k)$, $j\le\lvert J\rvert$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$ with $a=\operatorname{Live}(k,\mathrm{cre})$, $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ and $\operatorname{TermCond}(k,a,\Lambda,\hat w)$, then for some $w$, $\rho$ and $k'$: $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$, $k\xrightarrow{a,w}_E k'$, and if $\Lambda'\ne\bot$ some $\Lambda''$ has $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$.

<a id="completeness-of-closed-views"></a>**Completeness of closed views.** Let $M_0$ be valid. In a reachable Distributed Execution Model state, if $\mathrm{Right}(\mathrm{cre})=(w,x,0,\Lambda,j)$, $\Lambda$ is closed and $a=\operatorname{Live}(k,\mathrm{cre})$, then $O_a(k)\subseteq O^\Lambda$. By induction over the run: acquire observes exactly; while the right is held at number $0$, $O_a=O^\Lambda$ is closed, and a step of another actor gives $a$ an endpoint only as a fresh child (Rule 5.4), or across a connection $q$ of the actor with $o(\bar q)=a$ (Rules 5.5, 5.6); closedness would make $q$ itself $a$'s.

<a id="realizability-under-a-held-right"></a>**Realizability under a held right.** Let $U$ and $E$ be infinite and $M_0$ valid. In a reachable Distributed Execution Model state, if $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$, $a=\operatorname{Live}(k,\mathrm{cre})$ and $\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')$, then $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ is applicable. It follows from [validity of held views](#validity-of-held-views), [completeness of closed views](#completeness-of-closed-views) and [realizability of local executions](#realizability-of-local-executions). There is no other condition: every local execution under a held right is committed, whatever other executors have committed since observation.

<a id="necessity-of-the-termination-condition"></a>**Necessity of the termination condition.** If $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$ also holds, under the same hypotheses without $\operatorname{TermCond}$, then $\operatorname{TermCond}(k,a,\Lambda,\hat w)$ holds. So [realizability of local executions](#realizability-of-local-executions) assumes exactly what a realization needs: a realization fails only because of a hidden endpoint at $\mathsf{term}$, an existing semantic condition of $\mathsf M_5$, and never because of how names correspond. The Atomic Execution Model gets no reservation, lock or mode for it: that would restrict the Atomic Execution Model to solve a Distributed Execution Model problem.

<a id="view-advancement-by-own-commits"></a>**View advancement by own commits.** If $\operatorname{Valid}_E(k)$, $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$ with $a=\operatorname{Live}(k,\mathrm{cre})$, $j\le\lvert J\rvert$, $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ with $\Lambda'\ne\bot$, $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$, $k\xrightarrow{a,w}_E k'$ and $\operatorname{Upd}^{\rho}(\Lambda',\Lambda'')$, then $\operatorname{Rel}(\Lambda'',j,k',\mathrm{cre})$, with the same $j$. The new record is the activation's own, so the recorded arrivals carry over unchanged. A channel allocated by the commit has its identity at that record in $\operatorname{CId}_{J'}$, so its arrivals start after it.

## Distributed Execution Model transitions

| Transition | Premise | Effect |
|---|---|---|
| $\mathsf{acquire}(\mathrm{cre},w,x)$ | $\mathrm{Right}(\mathrm{cre})=\bot$; $\operatorname{Live}(k,\mathrm{cre})=a$; $a\in\operatorname{Executable}_{\mathrm{EM}}(k)$ ([preservation of executability](#preserving-executable)); $x\notin\mathrm{Issued}$ | $\mathrm{Right}(\mathrm{cre}):=(w,x,0,\operatorname{Observe}(k,a),\lvert J\rvert)$; $x$ is added to $\mathrm{Issued}$ |
| $\mathsf{release}(\mathrm{cre},w,x)$ | $\mathrm{Right}(\mathrm{cre})=(w,x,\cdot,\cdot,\cdot)$ | $\mathrm{Right}(\mathrm{cre}):=\bot$ |
| $\mathsf{revoke}(\mathrm{cre})$ | — | $\mathrm{Right}(\mathrm{cre}):=\bot$ |
| $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ | see below | $k\xrightarrow{a,w}_E k'$; the right advances, or ends with the executor |
| $\mathsf{commit}(\mathrm{cre},w,x,n,())$, the empty commit ([preservation of executability](#preserving-executable)) | $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$; $\operatorname{Live}(k,\mathrm{cre})=a$; $V$ is $\Lambda$ restricted to its endpoints, $\operatorname{Rep}(\Lambda,V)$ | the Atomic Execution Model empty commit $(a,(),V)$; $\mathrm{Right}(\mathrm{cre}):=(w,x,n+1,\Lambda,j)$ |
| $\mathsf{restore}(i)$ | $i\le\lvert J\rvert$; $i\notin F$ | $k\xrightarrow{\mathsf{restore}(i)}_E k'$; every right ends; $F:=\{f\in F\mid f<i\}$ |
| $\mathsf{forget}(i)$ | $i\le\lvert J\rvert$ | $F:=F\cup\{i\}$ |

**Commit.** The premises are:

1. $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$: the holder, the right and the commit number all match;
2. $a=\operatorname{Live}(k,\mathrm{cre})$;
3. $\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')$, which is local legality with the $\mathsf{term}$ condition of [local execution](#local-execution);
4. $\operatorname{Realize}(k,a,\mathrm{cre},j,\hat w,w,\rho)$. The Store chooses $w$ and $\rho$, and the record keeps $w$.

Then $k':=$ the Atomic Execution Model commit of $w$ by $a$, and

$$\mathrm{Right}(\mathrm{cre}):=\begin{cases}\bot&\text{if }\Lambda'=\bot,\\(w,x,n+1,\Lambda'',j)\ \text{with}\ \operatorname{Upd}^{\rho}(\Lambda',\Lambda'')&\text{otherwise.}\end{cases}$$

Commit and release are separate transitions: a Worker that is done commits and then releases. No guarantee depends on the two being one step. A terminating commit ends the right, because the executor is gone.

Otherwise nothing changes. Every transition but restore and forget keeps $F$; forget changes nothing else. After a restore to $i$, the positions above $i$ are those of the next generation's records, so no forgotten point above $i$ is kept.

An **activation** is $\mathsf{acquire};\mathsf{commit}_1;\cdots;\mathsf{commit}_n$, ended by a release, a terminating commit, a revoke or a restore, with $n\ge0$. Its observation position $j$ does not change. A restore ends it, so no observation position outlives a restore. Workers of different executors compute concurrently. Concurrency lies between commits, never inside one.

$$e_0=(k_0,\ \bot,\ \varnothing,\ \varnothing),\qquad \operatorname{Reach}_D(e)\iff e_0\to_D^{*}e.$$

## Durability

Every transition of [machine transitions](#distributed-execution-model-transitions) is one atomic, durable change of the Store's content. The Store's content is a representation of the Distributed Execution Model state $e$ ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)): the summary of the current journal, the generation, a summary at each restorable point, the rights, the issued identities, and the accumulated arrivals of each held right at the endpoints of its view. Nothing else is state:

- The Distributed Execution Model's memory and a Worker's memory are not part of it, so losing either changes nothing;
- a Worker that fails keeps its right until it is released or revoked;
- restart continues from the Store's content.

The journal $J$ stays the logical history: The Atomic Execution Model's and every later model's theorems are stated over it, and the abstract transitions of [machine transitions](#distributed-execution-model-transitions) are stated on it. It is not Store content: the transitions on the representation read no journal, and they are exactly the transitions of [machine transitions](#distributed-execution-model-transitions) ([exactness of the representation](#exactness-of-the-representation)). A Store may keep records as well, for inspection or audit, or to build a summary from; that is its own matter. With no forgotten point, every journal prefix is restorable, and the Store must be able to rebuild the summary of each.

A concrete Store must make each transition atomic and durable. How it does so, and how it holds the summaries (checkpoints, records, shared structure), is not specified. This is a contract on the Store: the model proves nothing about physical storage or failure recovery beyond it.

## Guarantees

The required results answer three questions: is execution exclusive, is local computation stable, is its realization sound.

| ID | Statement |
|---|---|
| <a id="soundness-of-transitions"></a>Soundness of transitions | Every transition leaves $k$ unchanged, or is an Atomic Execution Model transition of it: a commit, an empty commit or a restore. Hence every reachable Distributed Execution Model state has a $\operatorname{Reach}$-able Atomic Execution Model state (stated and proved as its corollary), and [the invariant theorems](execution.md#theorems) and [the history theorems](execution.md#theorems) hold for it ([inheritance by restriction](execution.md#inheritance-by-restriction)). |
| <a id="exclusive-rights"></a>Exclusive rights | In every reachable state, a held right was issued and belongs to one executor. Along any run, a right that is no longer held is never held again, and a right held at two states belongs to the same executor and holder. |
| <a id="at-most-once-commit"></a>At-most-once commit | Along any run from a reachable state, a commit under right $x$ with number $n$ is applied at most once. A retried proposal after a lost reply is rejected. |
| <a id="validity-of-held-views"></a>Validity of held views | For a valid $M_0$, in every reachable state, every held right $(w,x,n,\Lambda,j)$ has $j\le\lvert J\rvert$ and $\operatorname{Rel}(\Lambda,j,k,\mathrm{cre})$. |
| <a id="end-of-rights-at-restore"></a>End of rights at restore | A restore ends every right, and no right held before it is held after it. A corollary of the restore rule and [exclusive rights](#exclusive-rights). |
| [The results on restorable points](#restorable-points-and-the-stores-representation), [the results on the horizon](#restorable-points-and-the-stores-representation) | Restorable points and the Store's representation ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)): a restore only to a restorable point; forget changes no Atomic Execution Model state; the representation's transitions are exactly the Distributed Execution Model's; full history is the instance without forget; a horizon is a policy of forgets kept by every other transition; under it, a base summary and the kept records give every saved summary, and the kept records are the journal's; sequential right identities are one counter; the base, the kept records and the counter suffice for [exactness of the representation](#exactness-of-the-representation). |
| [View preservation by other commits](#view-preservation-by-other-commits), [view advancement by own commits](#view-advancement-by-own-commits) | As in [the view relation](#view-relation) and [realization](#realization): other executors' commits leave the view unchanged and keep $\operatorname{Rel}$; the activation's own commits keep $\operatorname{Rel}$ for the updated view, with the exact recorded arrivals. |
| [Sufficiency of the observation](#sufficiency-of-the-observation) | As in [local view](#local-view): views that agree on $(d,O^\Lambda,h^\Lambda|_{O^\Lambda})$ admit the same local executions, with agreeing results. |
| [Realizability of local executions](#realizability-of-local-executions), [necessity of the termination condition](#necessity-of-the-termination-condition) | As in [realization](#realization): a locally legal execution meeting $\operatorname{TermCond}$ is realizable, and a realizable one meets it; a commit applies it, with an updated view if the activation continues. |
| [Completeness of closed views](#completeness-of-closed-views) | As in [realization](#realization): a right with number $0$ and a closed view holds every endpoint of its executor. |
| [Realizability under a held right](#realizability-under-a-held-right) | As in [realization](#realization): in every reachable state, every $\operatorname{LExec}_n$ under a held right has an applicable commit. |
| Empty commit | In every reachable state, every held right commits $()$ with its view, whatever the actual context ([preservation of executability](#preserving-executable), `empty_commit_applicable`). Its record exists: every held view has finitely many endpoints (observation gives the executor's finite set; local steps and the renaming keep it), so it is an Atomic Execution Model context. |
| [No lost wakeup](#no-lost-wakeup) | In every reachable state, a held right's view, as an Atomic Execution Model context, has the executor's data, endpoints it owns, and their actual payloads up to the recorded arrivals ([preservation of executability](#preserving-executable)). |

**Realizing the local computation.** By the correspondence, every applied commit has the Worker's Computes, written values and consumed values. Every read residual is the local residual plus the recorded arrivals, and the final data are the local ones ([view advancement by own commits](#view-advancement-by-own-commits), clause 1). Locally $(d,i)\to(d',r,z)$; actually $(d,i+y)\to(d',r+y,z)$, where $y=\operatorname{Arr}$ is what other executors wrote. [validity of held views](#validity-of-held-views) does not say that re-running the program on $i+y$ gives the same result. It says that a local execution built from $i$ under the right, $\operatorname{LExec}_n$, is applied soundly to the extended state and keeps $y$ ([realizability under a held right](#realizability-under-a-held-right)). Other executors' commits since the observation never force the Worker to restart or rebuild its result.

[Validity of held views](#validity-of-held-views) follows from the Acquire case, [view preservation by other commits](#view-preservation-by-other-commits) and [view advancement by own commits](#view-advancement-by-own-commits).

## Sufficiency and minimality

| Definition | Needed for | New state or derived? |
|---|---|---|
| Right, holder, identity $x$ | exclusive rights ([exclusive rights](#exclusive-rights)) | Distributed Execution Model state |
| Commit number $n$ | at most once ([at-most-once commit](#at-most-once-commit)) | one number per right |
| Observation position $j$ | the exact recorded arrivals ([the view relation](#view-relation)) | one number per right; not derivable ([distributed state](#distributed-execution-model-state)) |
| Local view $\Lambda$ | the local side of the simulation; local legality ([validity of held views](#validity-of-held-views)) | Distributed Execution Model state, with the right |
| $\operatorname{Arr}$ | what other executors wrote since observation | derived from the journal |
| Local steps, $\operatorname{LExec}$ | what a Worker can compute from $\Lambda$ | the $\mathsf M_5$ premises seen from the executor |
| $\operatorname{Rep}(\Lambda,V)$ | the empty commit's record: the right's view as an Atomic Execution Model context ([preservation of executability](#preserving-executable)) | a relation, not state |
| Closed views, $\operatorname{LExec}_n$ | a $\mathsf{term}$ the Worker can check, committable against concurrent commits ([completeness of closed views](#completeness-of-closed-views)) | derived from the right's number and view |
| $\rho$, $\alpha$, correspondence, $\operatorname{Realize}$, $\operatorname{Upd}$, $\operatorname{TermCond}$ | applying a local execution to the actual state | relations and witnesses, not state |
| Channel identities of known channels | the start of arrivals ([the view relation](#view-relation)) | derived: $\operatorname{CId}_J$ of the current journal ([local view](#local-view)) |
| $\mathrm{Issued}$ | fresh right identities | Distributed Execution Model state |
| $F$, $\mathsf{forget}$ | a Store that does not keep the history of every journal prefix ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)) | Distributed Execution Model state, a set of positions; not derivable: which points stay restorable is a decision over time |
| Summary $\Sigma$, accumulated arrivals $\mathcal A$, the representation | the Store's content without the journal ([exactness of the representation](#exactness-of-the-representation)) | derived: values the Atomic Execution Model and [the view relation](#view-relation) already determine |

The Distributed Execution Model adds no Atomic Execution Model restriction, no executor type, no program and no event log. The accumulated arrivals of a held right are a representation of [the view relation](#view-relation)'s $\operatorname{Arr}$, not a buffer: they hold the same values. It does not interpret data, and it assumes no cancellativity of $C$.

## Lean formalization

| Part | Content |
|---|---|
| <a id="definitions-and-statements"></a>Definitions and statements | Definitions and statements (`lean/Entelia/Distributed/`): views, local steps, `LocalExecution`, `observe`, `arrivals`, `ViewRelated`, the realization walk, `Realize`, `ViewAfterCommit`, `TerminationCondition`, `Closed`, `LocalExecutionAtCount`, Distributed Execution Model state and transitions, `DEMReachable`; [view preservation by other commits](#view-preservation-by-other-commits), [view advancement by own commits](#view-advancement-by-own-commits), [realizability of local executions](#realizability-of-local-executions), [necessity of the termination condition](#necessity-of-the-termination-condition), [completeness of closed views](#completeness-of-closed-views), [realizability under a held right](#realizability-under-a-held-right), [the guarantees of distributed execution](#guarantees) and the [soundness of transitions](#soundness-of-transitions) corollary; agreement of views and [sufficiency of the observation](#sufficiency-of-the-observation). |
| <a id="rights-and-other-commits"></a>Rights and other commits | [soundness of transitions](#soundness-of-transitions), [exclusive rights](#exclusive-rights), [at-most-once commit](#at-most-once-commit), [end of rights at restore](#end-of-rights-at-restore) (`Proofs/Rights`), [view preservation by other commits](#view-preservation-by-other-commits) and the Acquire case (`Proofs/OtherCommits`). |
| <a id="views-and-realization"></a>Views and realization | [view advancement by own commits](#view-advancement-by-own-commits) (`Proofs/OwnCommits`: a walk invariant), [validity of held views](#validity-of-held-views) (`Proofs/Simulation`), [necessity of the termination condition](#necessity-of-the-termination-condition) (`Proofs/TerminationCondition`), [completeness of closed views](#completeness-of-closed-views) (`Proofs/ClosedViews`), [realizability of local executions](#realizability-of-local-executions) and the applicable commit (`Proofs/Transport`), the empty commit and [no lost wakeup](#no-lost-wakeup) (`Proofs/EmptyCommit`), [sufficiency of the observation](#sufficiency-of-the-observation) (`Proofs/Observation`). |
| <a id="concrete-run"></a>Concrete run | A concrete run (`Run`), with $C=(\mathbb N,\max,0)$, which is not cancellative: two executors holding rights at once; several commits under one right; a right acquired at a position $j>0$ that sees $5$, then an arrival of $3$ that leaves the payload at $5+3=5$, so the payload does not show it, and a read of $5$ whose realization leaves the recorded arrival $3$ where the local residual is $0$; a revoked right and its stale proposal rejected; a commit that allocates under a local name that is an actual channel hidden from the executor, so that $\rho$ renames it to a fresh name and the updated view is the renamed one ([validity of held views](#validity-of-held-views) at that state); a retried proposal rejected; a release; an acquire of a spawned executor whose view $\{2^-\}$ is not closed, so ending it is not a local execution under the right (`terminate_refused_open_view`), and a commit that transfers its endpoint to its parent; under the continued right no $\mathsf{term}$ is allowed (`terminate_refused_continued`); after a release, a fresh right with the closed (empty) view, where [completeness of closed views](#completeness-of-closed-views) holds (`closed_exact`), commits $\mathsf{term}$ and ends the right; a self-duplication and a self-transfer across a channel whose two ends are the executor's, with the new peer end and the transferred endpoint kept, in the view and actually (`self_targets`); an acquire of an executable executor, an empty commit $(3,(),\Lambda)$ after which $3$ is not executable, and an acquire of $3$ refused (`not_executable3`, `acquire_refused`); a restore that ends two held rights. |
| <a id="restorable-points"></a>Restorable points | Restorable points and the representation ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)): `Arrivals` (`arrivalsStep`, `RealizeWith`) and `Proofs/Arrivals`; `Proofs/Restorable` ([evolution of restorable points](#evolution-of-restorable-points), [neutrality of forget](#neutrality-of-forget), [full history without forget](#full-history-without-forget)); `Representation` and `Proofs/Representation` ([exactness of the representation](#exactness-of-the-representation): `representation_complete`, `representation_sound`, `representation_sufficient`; `represented_of_reachable`; `saved_only_current`); `Proofs/ViewOrigin` and `Proofs/Locality` ([exactness of the representation](#exactness-of-the-representation) on views: `own_commit_view_origin`, `repStep_agree`, `representationOnViews_complete`, `representationOnViews_sound`, `representationOnViews_sufficient`, `representedOnViews_of_reachable`, `representsOnViews_drop_arrivals`); the run `RestorableRun`: on the run of [concrete run](#concrete-run), the accumulated arrivals of right $0$ in every representation are the $3$ the payload does not show, and its commit is a transition of the representation (`arrivals_represented`, `commit_from_representation`); point $0$ forgotten, a restore to it refused, a second restore to $1$ accepted, opening generation $2$ (`restore_forgotten_refused`, `restored_twice`); with every earlier point forgotten, a representation keeps one saved summary (`one_saved_summary`); while two rights are held, every point up to the current one is forgotten, a restore to the current point is refused, the held right still commits, taking its arrival $3$ from any representation on views, and the new point is the only restorable one (`nothing_restorable`, `restore_current_refused`, `commit_after_forget`, `only_new_point`, `commit_from_view_representation`); `Proofs/Retention` ([the results on the horizon](#restorable-points-and-the-stores-representation)); from the state with both rights held, the horizon moves to the current point $2$ by forgets with the rights unchanged, only $2$ stays restorable, and every representation derives its saved summaries from the base at $2$ with no kept record (`horizon_under_held_rights`); the issued identities $\{1,0\}$ there are the counter $2$ in every representation (`sequential4`, `issued_counter4`); with the horizon at $2$ and both rights held, the held right commits and the restorable points are $2$ and $3$; every representation keeps the base at $2$ and the commit's record, the state at $2$ rebuilt from the base is the run's state there, and the commit's record folded into the base gives the run's current state at $3$; a restore to $1$ is refused, and the restore to $2$ keeps the horizon, returns the run to that state and leaves the base with no kept record (`bounded_history_run`). |
| <a id="commutation"></a>Commutation | Additivity and commutation of commits ([commutation of commits](#additivity-and-commutation-of-commits)): `Proofs/Additivity` ([order, extension and positions of arrivals](#additivity-and-commutation-of-commits)), `Proofs/ShiftedRealization` ([realization under larger arrivals](#realization-under-larger-arrivals)), `Proofs/CommitCommutation` ([commits in either order](#commits-in-either-order)) and the run `CommitCommutationRun`. |
| <a id="distributed-execution-proofs"></a>Distributed execution proofs | Locality of transitions and distributed executions ([locality of transitions and distributed executions](#locality-of-transitions-and-distributed-executions)): `Proofs/Frame` ([the frame theorems](#locality-of-transitions-and-distributed-executions)), `DistributedExecution` (events, `runOn`, `info`, `Compatible`, `CoherentSegment`, `ValidSegment`), `Proofs/EventStep`, `Proofs/Refinement` ([refinement of coherent segments](#refinement-of-coherent-segments), [composition of segments across restores](#composition-of-segments-across-restores)), `Proofs/SegmentRepresentation` ([refinement of segments by representations](#refinement-of-segments-by-representations)) and the run `SegmentRun`. |
| <a id="audit"></a>Audit | Axiom audit (`Checks.lean`: only `propext` and `Quot.sound`), `leanchecker`, README. |

### Lean names

Each statement is a proposition in `Distributed/Statements.lean` and a theorem of the same name in snake case, except the results of [restorable points and the Store's representation](#restorable-points-and-the-stores-representation) ([the results on restorable points](#restorable-points-and-the-stores-representation), [the results on the horizon](#restorable-points-and-the-stores-representation)), which are stated directly as theorems, without a separate proposition:

| Label | Proposition | Theorem |
|---|---|---|
| [Sufficiency of the observation](#sufficiency-of-the-observation) | `ObservationSuffices` | `observation_suffices` |
| [View preservation by other commits](#view-preservation-by-other-commits) | `OtherCommitKeepsRelated` | `other_commit_keeps_related` |
| [View advancement by own commits](#view-advancement-by-own-commits) | `OwnCommitKeepsRelated` | `own_commit_keeps_related` |
| [Realizability of local executions](#realizability-of-local-executions) | `LocalExecutionRealizable` | `local_execution_realizable` |
| [Necessity of the termination condition](#necessity-of-the-termination-condition) | `TerminationConditionNecessary` | `termination_condition_necessary` |
| [Completeness of closed views](#completeness-of-closed-views) | `ClosedObservedViewExact` | `closed_observed_view_exact` |
| [Realizability under a held right](#realizability-under-a-held-right) | `CommitApplicable` | `commit_applicable` |
| Empty commit ([preservation of executability](#preserving-executable)) | `EmptyCommitApplicable` | `empty_commit_applicable` |
| [No lost wakeup](#no-lost-wakeup) | `HeldViewIsContext` | `held_view_is_context` |
| [Soundness of transitions](#soundness-of-transitions) | `EMProjection` | `em_projection` |
| [Soundness of transitions](#soundness-of-transitions), corollary | `ProjectsToEMReachable` | `projects_to_em_reachable` |
| [Exclusive rights](#exclusive-rights) | `ExclusiveRights` | `exclusive_rights` |
| [At-most-once commit](#at-most-once-commit) | `AtMostOnce` | `at_most_once` |
| [Validity of held views](#validity-of-held-views) | `HeldViewsRelated` | `held_views_related` |
| [End of rights at restore](#end-of-rights-at-restore) | `RestoreEndsRights` | `restore_ends_rights` |
| [Evolution of restorable points](#evolution-of-restorable-points) | — | `restorable_init`, `restorable_commit`, `restorable_forget`, `restorable_restore`, `restorable_rights`, `restore_restorable` |
| [Neutrality of forget](#neutrality-of-forget) | — | `forget_keeps`, `forget_keeps_basis` |
| [Exactness of the representation](#exactness-of-the-representation) | — | `representation_complete`, `representation_sound`, `representation_sufficient` |
| [Exactness of the representation](#exactness-of-the-representation) on views | — | `representationOnViews_complete`, `representationOnViews_sound`, `representationOnViews_sufficient`, `own_commit_view_origin` |
| [Full history without forget](#full-history-without-forget) | — | `nothing_forgotten_without_forget` |
| [Persistence of the horizon](#persistence-of-the-horizon) | — | `restorable_horizon`, `horizon_init`, `horizon_step`, `horizon_advance` |
| [Representation under a horizon](#representation-under-a-horizon) | — | `horizon_saved`, `horizon_represents`, `horizon_represents_of_reachable`, `horizon_commit`, `horizon_represents_commit`, `horizon_restore`, `horizon_represents_restore`, `horizon_base_advance`, `horizon_represents_advance`, `horizon_records` |
| [Issued-right counter](#issued-right-counter) | — | `sequentialIssue_init`, `sequentialIssue_fresh`, `sequentialIssue_acquire`, `sequentialIssue_step`, `issued_watermark`; with [exactness of the representation](#exactness-of-the-representation): `horizon_current`, `represents_of_horizon_store`, `horizon_store_sufficient` |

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
| $F$, $R$, $\mathsf{forget}$ | `DEMState.forgotten`, `Restorable`, `Label.forget`, `DEMStep.forget` |
| $\mathcal A$, $\operatorname{Rep}$, the representation's transitions | `arrivalsStep`, `Representation`, `Represents`, `RepStep` |
| representation on views, agreement on views | `RepresentsOnViews`, `Representation.AgreeOnViews` |

## Verification against the purpose

The Distributed Execution Model checked against its purpose: the safe realization of Atomic Execution Model executions under concurrent and distributed computation.

| Check | Result |
|---|---|
| The Lean statements are the specification's | [sufficiency of the observation](#sufficiency-of-the-observation), [soundness of transitions](#soundness-of-transitions) and its corollary, [exclusive rights](#exclusive-rights), [at-most-once commit](#at-most-once-commit), [validity of held views](#validity-of-held-views), [end of rights at restore](#end-of-rights-at-restore), [view preservation by other commits](#view-preservation-by-other-commits), [view advancement by own commits](#view-advancement-by-own-commits), [realizability of local executions](#realizability-of-local-executions), [necessity of the termination condition](#necessity-of-the-termination-condition) and [realizability under a held right](#realizability-under-a-held-right) in `Distributed/Statements.lean` state the results of [the view relation](#view-relation), [realization](#realization) and [the guarantees of distributed execution](#guarantees) with the same hypotheses: $\operatorname{Valid}_E(k)$, $j\le\lvert J\rvert$ and $a=\operatorname{Live}(k,\mathrm{cre})$ where the statement concerns one Atomic Execution Model state, a valid $M_0$ where it concerns reachable states, and infinite $U$ and $E$ for [realizability of local executions](#realizability-of-local-executions) and the applicable commit. [necessity of the termination condition](#necessity-of-the-termination-condition) is stated with fewer hypotheses than [realizability of local executions](#realizability-of-local-executions): it needs neither $j\le\lvert J\rvert$ nor freshness. The [restorable points and the Store's representation](#restorable-points-and-the-stores-representation) results ([the results on restorable points](#restorable-points-and-the-stores-representation), [exactness of the representation](#exactness-of-the-representation) on views, [the results on the horizon](#restorable-points-and-the-stores-representation)) are theorems with their hypotheses in their statements (`Valid4 M0`, reachability, representation), listed in [the Lean formalization of distributed execution](#lean-formalization). |
| The required theorems are proved | All of them (`Distributed/Proofs/`). Axioms: `propext` and `Quot.sound` only; `leanchecker` accepts the library; no `sorry`, `admit` or `axiom`. |
| [Realizability of local executions](#realizability-of-local-executions) gives an applicable commit, not only an Atomic Execution Model execution | [realizability of local executions](#realizability-of-local-executions) builds the realization, the commit and, when the activation continues, the updated view; [realizability under a held right](#realizability-under-a-held-right) turns it into an applicable $\mathsf{commit}$ transition at every reachable state, using [validity of held views](#validity-of-held-views). The renaming $\rho$ and its left inverse are needed only on the channels known along the walk, and are proof witnesses, not state. |
| The guarantees hold under the intended assumptions only | Exclusive rights, at most once and restore need nothing. The simulation needs a valid $M_0$. Transport needs fresh names. $C$ is an arbitrary commutative monoid: the run uses the non-cancellative $(\mathbb N,\max,0)$. |
| The Worker observes only its own part | Its input is $(d,O^\Lambda,h^\Lambda|_{O^\Lambda})$; the total payload function is a representation. [sufficiency of the observation](#sufficiency-of-the-observation) proves that local execution depends on nothing else. No normalization, state or access control is added. |
| No unnecessary definition, state or mode | The view has no channel-identity snapshot, since identities come from $\operatorname{CId}_J$ of the current journal; it is not normalized outside its endpoints, since $h^\Lambda$ is total and meaningful only on $O^\Lambda$, and neither observation nor local computation reads it elsewhere; a commit has no release flag, since commit and release are separate transitions and $\mathsf{term}$ ends the right by itself. Each definition is listed in [sufficiency and minimality of rights and views](#sufficiency-and-minimality) with what needs it. |
| The run exercises the semantics | `Distributed/Run.lean`, as listed in [the Lean formalization of distributed execution](#lean-formalization): two concurrent rights; an arrival that the payload does not show, kept exactly in a non-cancellative monoid; an allocation under a name taken by a hidden actual channel, renamed by $\rho$, with the renamed view kept related ([validity of held views](#validity-of-held-views) at that state); a stale and a retried proposal rejected; a release; a spawned executor acquired and terminated, ending its right; a restore ending two held rights. `Distributed/RestorableRun.lean`: arrivals kept exactly by the representation, a commit realized from them, a restore to a forgotten point refused, a second restore, one saved summary, and commits under a held right after every point, the current one included, is forgotten. |

## Preserving Executable

The Distributed Execution Model preserves $\operatorname{Executable}$ and adds only its existing right:

$$\operatorname{Executable}_{\mathrm{DEM}}(e)=\{a\in\operatorname{Executable}_{\mathrm{EM}}(k_e)\mid \operatorname{Right}_e(a)=\bot\}.$$

- **What can be delegated.** These are the executors to which the Distributed Execution Model can delegate a new activation now. An executor in $\operatorname{Executable}_{\mathrm{EM}}(k_e)$ that holds a right is still to be executed, but it is already delegated, and its Worker continues.
- **No new state.** $\operatorname{Executable}_{\mathrm{EM}}$ is read from the journal, or equally from its summary ([journal summaries](execution.md#summary)), so it survives the loss of the Distributed Execution Model or Worker local state: rights are lost, executability is not.
- **Quiescence.** $\operatorname{Executable}_{\mathrm{DEM}}(e)=\varnothing$ with no right held is the same as $\operatorname{Executable}_{\mathrm{EM}}(k_e)=\varnothing$ with no right held. It is a stop at the level of transitions: no acquire is possible, and no commit is possible without a right. What can follow is a revoke or a forget, which change no Atomic Execution Model state ([neutrality of forget](#neutrality-of-forget)), or a restore to a restorable point ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)). External input reaches the machine only through executors that never declare $()$, so a system with live external boundaries is never stopped.

**Realization on an earlier view.** A Worker computes on a view observed earlier. Changes by others since observation, such as arrivals and endpoints, stay outside the view, and a commit is realized on the later actual state with them kept exactly ([realizability of local executions](#realizability-of-local-executions), [validity of held views](#validity-of-held-views)). Other executors' commits never force a Worker to restart.

$\operatorname{Executable}$ does not change this. A non-empty commit never affects $\operatorname{Executable}$ ([executability](execution.md#executable)), so whether a Distributed Execution Model commit is applicable does not depend on $\operatorname{Executable}$, and no commit can remove an executor from $\operatorname{Executable}$, whatever view it was computed on.

**The empty commit is accepted like any other.** A Worker that finds nothing to do on its view commits $()$ under its right. The record is $(a,(),\Lambda)$: the view $\Lambda$ the right holds, restricted to its endpoints, which is what the Worker processed. It is already in the journal's names: at observation they coincide, and after each commit `NextRight` stores the renamed view $\operatorname{Upd}^\rho(\Lambda',\Lambda'')$. No renaming is applied at the empty commit, and the right has no renaming component. The Distributed Execution Model checks nothing about the actual context. As an Atomic Execution Model context (Definition 5.2), the record is $V$ with $\operatorname{Rep}(\Lambda,V)$: $V$ has the data of $\Lambda$, the endpoints $O^\Lambda$, and $h^\Lambda$ on them. The view observed at acquisition gives exactly the executor's context (`asContext_observe`).

Whatever differs between the actual context and $\Lambda$, arrivals or endpoints from others since observation, residuals left by the monoid ([executability](execution.md#executable)), or endpoints given to $a$ by its own self-targeted $\mathsf{dup}$ or $\mathsf{xfer}$ (below), makes $a$ executable again by the Atomic Execution Model's definition. No information is lost, and no condition the Worker cannot check is placed on its commit. The right already holds $\Lambda$, so the record needs no new state.

**Starting and continuing are separate.** $\operatorname{Executable}$ governs starting; the right governs continuing.

| Transition | Condition |
|---|---|
| acquire (the Distributed Execution Model delegates a new execution) | the premises of [machine transitions](#distributed-execution-model-transitions): no right held, $a$ live, $a\in\operatorname{Executable}_{\mathrm{DEM}}(e)$, a fresh right identity |
| non-empty commit | the right, $\operatorname{LExec}_n$ ([realizability under a held right](#realizability-under-a-held-right)) |
| empty commit | the right; the record carries the right's view $\Lambda$ as an Atomic Execution Model context, $\operatorname{Rep}(\Lambda,V)$ (`empty_commit_applicable`) |
| release, revoke, restore | as in [machine transitions](#distributed-execution-model-transitions) |

A commit under a held right is never checked against $\operatorname{Executable}$. An execution started while $a$ was executable is committed even if others' commits have since made $a$ not executable ([executability](execution.md#executable)). The Distributed Execution Model's projection to Atomic Execution Model commits is unchanged.

**Rationale for the acquire premise.**
- **Why necessary:** without it, $\operatorname{Executable}_{\mathrm{DEM}}=\varnothing$ does not stop delegation, and an executor that declared it had nothing to do is activated again on the same context.
- **Why this model:** acquire, the delegation of a new execution, is a Distributed Execution Model transition. It realizes the Atomic Execution Model's selection contract.
- **Why not derived:** without it, acquire requires only a live executor without a right.
- **What it excludes:** only acquiring an executor that declared $()$ on its unchanged current context. No Distributed Execution Model run without empty commits is excluded: without empty records every live executor is executable.

**Boundaries correspond.** Only an empty commit removes $a$ from $\operatorname{Executable}$. It projects ([soundness of transitions](#soundness-of-transitions)) to the Atomic Execution Model's $(a,(),\bar V)$ with $\bar V=\Lambda$.
- Release and revoke change no Atomic Execution Model state. An activation that ends without $()$ leaves $a$ executable, which is the safe direction.
- An activation with several commits projects to the same the Atomic Execution Model records, one by one.

**The Atomic Execution Model's robustness, preserved.**

| Atomic Execution Model contract ([robustness against the Worker](execution.md#robustness-against-the-worker)) | In the Distributed Execution Model |
|---|---|
| a failure does not change the committed state | a lost Worker's right is revoked; acquire, release and revoke project to no Atomic Execution Model change ([soundness of transitions](#soundness-of-transitions)) |
| an illegal execution is not applied | commit requires the realization of a locally legal execution ([realizability of local executions](#realizability-of-local-executions)) |
| atomic application | a Distributed Execution Model commit projects to one Atomic Execution Model commit ([soundness of transitions](#soundness-of-transitions)) |
| no silent removal from $\operatorname{Executable}$ | release and revoke are not boundaries; an empty commit declares on its view, and any difference from the actual context counts ([no lost wakeup](#no-lost-wakeup)) |
| resumption from the committed state | the committed state is the authority; a new activation observes it, and rights are Distributed Execution Model metadata; the Store's representation determines it without the journal ([exactness of the representation](#exactness-of-the-representation)) |
| at most once (basis $(\eta,\lvert J\rvert)$) | a commit under right $x$ with number $n$ is applied at most once ([at-most-once commit](#at-most-once-commit)); the realized commit is an Atomic Execution Model commit at the current basis |

**Results.**
- <a id="no-lost-wakeup"></a>**No lost wakeup.** In every reachable Distributed Execution Model state, if $a$ is live and not in $\operatorname{Executable}_{\mathrm{EM}}(k_e)$, then $a$'s actual context equals the view, renamed to the journal's names, on which its last empty commit was declared. This is immediate from [executability](execution.md#executable); what is proved (`held_view_is_context`) is that the right's view, restricted to its endpoints, is a context of $a$ in the journal's names, so that the comparison is meaningful (from [validity of held views](#validity-of-held-views)): the same data, endpoints $a$ owns, and their actual payloads up to the recorded arrivals.
- <a id="eventual-later-observation"></a>**Eventual later observation.** Assume two contracts:
  - **Activation fairness:** an executor in $\operatorname{Executable}_{\mathrm{DEM}}$ from some point on is eventually activated.
  - **No right is held forever:** every right is eventually released or revoked. This does not require a program to terminate: a revoke needs no cooperation from the Worker.

  Then for every reachable state $e$ at which $a\in\operatorname{Executable}_{\mathrm{EM}}(k_e)$, with journal $J_e$, eventually one of these holds:
  - $a$ is no longer executable;
  - an activation of $a$ observes a journal of which $J_e$ is a prefix;
  - the journal no longer extends $J_e$, because a restore discarded a record of $J_e$. [eventual later observation](#eventual-later-observation) then applies again from the restored state.

  It observes a context after the change, not every intermediate one: several changes may merge into one observation. [eventual later observation](#eventual-later-observation) is a contract-conditional liveness statement; like [progress of executors](execution.md#progress-of-executors), it has no Lean statement, since Workers and their fairness are not modelled.
- **Commit progress.** [realizability under a held right](#realizability-under-a-held-right) gives an applicable commit for every non-empty $\operatorname{LExec}_n$ under a held right. Whether a commit is proposed is the Worker's choice.

**Core principle.** The principle is: a Worker's computation is checkable from what it observes, and a locally legal execution under a valid right is committable. Others' commits never cause a rejection.

$$\operatorname{ValidRight}\wedge\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\ \Longrightarrow\ \exists\,\text{commit}.$$

It is proved: [realizability under a held right](#realizability-under-a-held-right) for non-empty commits, `empty_commit_applicable` for the empty commit. The paragraphs below give why it needs self-targets in the Foundation and a local condition on $\mathsf{term}$.

- $\operatorname{Executable}$ is the condition for delegation.
- The right is the authority to execute.
- The local view is the basis of checking.
- Realization is the Distributed Execution Model's responsibility.

**Why self-targets and the $\mathsf{term}$ condition.** Legality decided on the actual state can depend on a hidden endpoint: an endpoint that became $a$'s after observation. Without self-targets and the local $\mathsf{term}$ condition, two cases would not be checkable from the view:

- **$\mathsf{term}$ while $a$ actually owns an endpoint.** $\mathsf M_5$ reduces an executor only when it owns no endpoint. A realization would have to drop the endpoint, against linearity.
- **$\mathsf{dup}$ or $\mathsf{xfer}$ along $q$ whose other end $\bar q$ became $a$'s.** The machine resolves the target to the complementary owner of $q$ (Rule 5.6), which is then $a$ itself, not the executor the Worker saw. With self-targets the step means the same in both cases (Remark 5.6a); with $a\ne b$ required, whether it is enabled would depend on whether $\bar q$ is $a$'s.

The cause is in the Foundation, not the Distributed Execution Model. Rule 5.6 is a push: $o'=o[p\mapsto b]$, without $b$'s participation. So an executor's ownership changes by others' steps, and the legality of its own $\mathsf{term}$, and the meaning of its own $\mathsf{dup}$ and $\mathsf{xfer}$, could depend on what it cannot observe. No Distributed Execution Model definition can remove this without breaking $\mathsf M_5$ legality or changing the meaning of a step. The Foundation therefore allows self-transfer and self-duplication (Remark 5.6a) within the same state space, and the Distributed Execution Model puts a local condition on $\mathsf{term}$.

**Self-targets and the local $\mathsf{term}$ condition in detail.** Specified in [local execution](#local-execution), [realization](#realization), [machine transitions](#distributed-execution-model-transitions), and formalized in `Foundation/CapabilityMachine.lean`, `Distributed/LocalExecution.lean` (`applyLocalStep`, `Closed`, `LocalExecutionAtCount`), `Distributed/Realization.lean`, `Distributed/Proofs/ClosedViews.lean` ([completeness of closed views](#completeness-of-closed-views)), `Distributed/Proofs/Transport.lean`.

*Foundation.* Rules 5.5 and 5.6 take the premise $o(q)=a$, not $a\sim_q b$, with $b:=o(\bar q)$ and $b=a$ allowed. Rule 4.12 allows $a=b$, so that 5.5 is an instance of it (Theorem 5.8). Every run of the rules with $a\ne b$ required is also a run. Definition 5.3 ($\sim$, with $a\ne b$) serves Theorem 5.11 and Corollary 5.13, which are stated for $b=a$ too. Co-located channels arise in $\mathsf M_5$ anyway (Rule 5.6 with $p=q$, Rule 4.14), so self-targeted steps add no new kind of state: self-transfer leaves $o$ unchanged, self-duplication adds a channel with both ends at $a$.

*Local steps.* $\mathsf{dup}(q,f,\sigma)$ and $\mathsf{xfer}(p,q)$ need only $q\in O^\Lambda$ (and $p\in O^\Lambda$, $f$ fresh in the view). Their local effect branches on the view:

| Step | $\bar q\in O^\Lambda$ | $\bar q\notin O^\Lambda$ |
|---|---|---|
| $\mathsf{xfer}(p,q)$ | ownership unchanged | $p$ removed |
| $\mathsf{dup}(q,f,\sigma)$ | both ends of $f$ added | $f^\sigma$ added |

Since $O^\Lambda\subseteq O_a$ ([validity of held views](#validity-of-held-views)), $\bar q\in O^\Lambda$ means $\bar q$ is actually $a$'s, so the first column is exact. In the second column the actual result is whatever $o(\bar q)$ is, possibly $a$; the view has a subset, which `ViewRelated` allows. The payload clause concerns only observed endpoints, and a new channel has payload $0$ and no arrivals. So the realization of $\mathsf{dup}$ and $\mathsf{xfer}$ needs no side condition, and `ViewRelated` and `arrivals` need no clause for them. The proof invariant `TransportInvariant` (not machine state) requires exactness only while a $\mathsf{term}$ is still to come: every actual endpoint of $a$ is the image of one in the view. It starts from $\operatorname{TermCond}$, and a $\mathsf{dup}$ or $\mathsf{xfer}$ keeps it, since its target is $a$ exactly when $\bar q$ is in the view.

*Fresh names.* `LocalView.KnowsChannel` and the injectivity of $\rho$ concern only the endpoints in the view.

*$\mathsf{term}$.* Its condition cannot be removed by any change of meaning: reducing an executor that owns an endpoint drops the endpoint. The local condition uses only the right and the view:

$$\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\iff\operatorname{LExec}(\Lambda,\hat w,\Lambda')\wedge\bigl(\mathsf{term}\in\hat w\Rightarrow n=0\wedge\forall p\in O^\Lambda.\ \bar p\in O^\Lambda\bigr).$$

Why it suffices: at $n=0$ the view is the observation at $j$, so $O^\Lambda=O_a(k_j)$. If every channel of $a$ has both ends at $a$, no other executor holds an end of a channel to $a$. Then no step of another executor after $j$ changes $d_a$, $O_a$ or $h(\bar p)$ for $p\in O_a$: a transfer or duplication towards $a$ needs such an end, and a write to $h(\bar p)$ needs $\bar p$. A restore ends the right. So at the commit the actual context of $a$ equals the view, every step is realized exactly, and $O^{\Lambda'}=\varnothing$ gives $O_a=\varnothing$. Channels with both ends at $a$ are allowed, so $(\mathsf{read},\mathsf{read},\mathsf{close},\mathsf{term})$ is allowed. There is no half-closed channel (Rule 4.14 removes both ends), so the condition needs no other case.

*What it excludes.* A $\mathsf{term}$ at $n>0$, or from a view with a channel to another executor, is rejected even when it would be legal on the actual state. This is forced, not a choice of this condition: two the Distributed Execution Model states can give $a$ the same right and view and differ only in whether another executor transferred an endpoint to $a$ after $j$; the $\mathsf{term}$ is legal on the actual state in one and not in the other. So no condition checkable by the Worker accepts every $\mathsf{term}$ that is legal on the actual state. Reachable resource states are preserved; atomic traces are not: a single commit that gives away $a$'s last outside endpoints and terminates is not one commit, it takes two. Nothing becomes unreachable: an execution that gives away $a$'s outside endpoints is committed, the right is released, and a fresh right (Executable, since $a$'s last record is not empty) commits the $\mathsf{term}$ at $n=0$ if the new view is closed. If others keep giving $a$ endpoints, $a$ does not terminate, which is $\mathsf M_5$'s own rule.

**Rationale for the $\mathsf{term}$ condition.**
- **Why necessary.** Under the core principle, legality must be decided from the right and the view; $\mathsf{term}$ is the one step whose $\mathsf M_5$ legality depends on endpoints the view may lack.
- **Why the Distributed Execution Model.** Stale views exist only in the Distributed Execution Model. In the Atomic Execution Model the view is the actual context and $\mathsf{term}$ needs only $O_a=\varnothing$.
- **Why not derived.** $\operatorname{LExec}$ checks $O^{\Lambda'}=\varnothing$, which is not $O_a=\varnothing$ once others may have acted.
- **What it excludes.** The commits described above, and nothing without $\mathsf{term}$.

*Consequence for [Worker semantics](execution.md#worker-semantics).* With self-targets, $a$'s own commit can give $a$ an endpoint its view lacks (the second column above). A position-based $\operatorname{Executable}$ would miss it, and residuals in a non-cancellative monoid give a second counterexample, independent of self-targets ([executability](execution.md#executable)). [executability](execution.md#executable) records the processed context in the empty record, which handles both: the endpoint is in the actual context and not in $\Lambda$, so $a$ stays executable, and a fresh right observes it.

*Why the Foundation.* Inside $\mathsf M_5$ alone, a restriction $a\ne b$ would cause no problem: the view is exact, and the premise is checkable from it. The deficiency appears against the core principle: it would make the meaning of $\mathsf{dup}$ and $\mathsf{xfer}$ depend on whether $\bar q$ is $a$'s, which a stale view cannot show.

## Restorable points and the Store's representation

**Problem.** With $e$ as the Store's content, the Store must keep every record ever committed, empty commits included, because a restore may go to any $i\le\lvert J\rvert$: to apply it, the Store must determine $\operatorname{Replay}(M_0,J_{\le i})$ for every $i$, which in general is all of $J$. So storage grows with the number of commits even when the live state is bounded. Forward transitions do not need $J$: they read it only through its summary ([journal summaries](execution.md#summary)) and [the view relation](#view-relation)'s arrivals.

**Restorable points.** The restorable points of $e$ are $R=\{0,\dots,\lvert J\rvert\}\setminus F$ (Lean `Restorable`). $\mathsf{restore}(i)$ requires $i\in R$; $\mathsf{forget}(i)$ removes $i$ from $R$. Which points to forget is not a model concern, as who may restore is not: a window of recent points, save points, a horizon below which every point is forgotten. The current point $\lvert J\rvert$ is restorable like any other: restoring to it increments $\eta$ and ends every right, and once it is forgotten that restore is refused. The current state itself is always kept: it is the execution state, not a restorable point.

<a id="evolution-of-restorable-points"></a>**Evolution of restorable points.** In every reachable state $F\subseteq\{0,\dots,\lvert J\rvert\}$, and $R$ evolves as follows; so $F$ and $R$ determine each other, and a Store may keep $R$.

| | $R$ after |
|---|---|
| initial | $\{0\}$ |
| commit, empty commit ($N=\lvert J\rvert$ before it) | $R\cup\{N+1\}$ |
| $\mathsf{forget}(i)$ | $R\setminus\{i\}$ |
| $\mathsf{restore}(i)$, enabled only for $i\in R$ | $R\cap\{0,\dots,i\}$ |
| acquire, release, revoke | $R$ |

<a id="neutrality-of-forget"></a>**Neutrality of forget.** $\mathsf{forget}$ leaves $k$, $\mathrm{Right}$ and $\mathrm{Issued}$ unchanged, so it keeps the basis $(\eta,\lvert J\rvert)$. [soundness of transitions](#soundness-of-transitions) holds with it, and so do [the invariant theorems](execution.md#theorems), [the history theorems](execution.md#theorems), [exclusive rights to end of rights at restore](#guarantees), [the view theorems](#guarantees), [realizability of local executions](#realizability-of-local-executions) and [validity of held views](#validity-of-held-views), whose statements are unchanged; the basis results [at most one commit per basis](execution.md#at-most-one-commit-per-basis) and [at-most-once commit](#at-most-once-commit) are about commits and restores, and are unchanged.

**The representation.** $\operatorname{Rep}=(\Sigma,\eta,\mathrm{Saved},\mathrm{Right},\mathrm{Issued},\mathcal A)$ (Lean `Representation`):

- $\Sigma$, the summary of the current journal ([journal summaries](execution.md#summary)), and the generation $\eta$;
- $\mathrm{Saved}(i)$, the summary of $J_{\le i}$ for $i\in R$, and nothing for $i\notin R$;
- the rights and issued identities of $e$;
- $\mathcal A(\mathrm{cre},p)$, the accumulated arrivals of the right held for $\mathrm{cre}$ at $p$: [the view relation](#view-relation)'s $\operatorname{Arr}(J,j,\mathrm{cre},\operatorname{CId}_J,p)$ at every endpoint of a live channel (`Represents`), or only at the endpoints $p\in O^\Lambda$ of the right's view $\Lambda$, with nothing kept for an executor identity that holds no right (`RepresentsOnViews`).

$\operatorname{Rep}$ represents $e$ (Lean `Represents`) when each component is the one $e$ determines. Its transitions (Lean `RepStep`) are those of [machine transitions](#distributed-execution-model-transitions) read on it, with no journal:

| Transition | On the representation |
|---|---|
| acquire | the premises of [machine transitions](#distributed-execution-model-transitions) with $\operatorname{Live}$ and $\operatorname{Executable}$ read from $\Sigma$ ([journal summaries](execution.md#summary)); the right observes $\Sigma$'s state at $\Sigma$'s length; $\mathcal A(\mathrm{cre},\cdot):=0$ |
| commit | the premises of [machine transitions](#distributed-execution-model-transitions) with the realization read from $\mathcal A(\mathrm{cre},\cdot)$ instead of the journal, and the commit from $\Sigma$; the record is appended to $\Sigma$ by one step, $\mathrm{Saved}$ gains the new point, and each held right's $\mathcal A$ is extended by the new record $r$: $\mathcal A(p):=\mathcal A(p)+\operatorname{writesTo}(\bar p,r)$, with nothing added for the right's own record, when $\max(j,\operatorname{alloc}(p))\le\lvert J\rvert$, and $0$ otherwise, that is at a channel $r$ allocates |
| empty commit | as commit, with the empty record |
| release, revoke | the right ends |
| restore$(i)$ | requires $\mathrm{Saved}(i)$; $\Sigma:=\mathrm{Saved}(i)$, $\eta:=\eta+1$, $\mathrm{Saved}$ kept up to $i$, every right ends |
| forget$(i)$ | $\mathrm{Saved}(i):=$ nothing |

The monoid is arbitrary and commutative, possibly not cancellative: $\mathcal A$ is only ever extended by $+$. The realization reads $\mathcal A$ only at the endpoints of the right's view (`realizationWalk_congr`). Forgetting changes no right: a held right commits after any forget, the current point's included ([neutrality of forget](#neutrality-of-forget)), and its new point is restorable ([evolution of restorable points](#evolution-of-restorable-points)).

<a id="exactness-of-the-representation"></a>**Exactness of the representation.** Let $M_0$ be valid, $e$ reachable and $\operatorname{Rep}$ represent $e$.

- *Completeness.* If $e\xrightarrow{l}e'$, then $\operatorname{Rep}\xrightarrow{l/o}\operatorname{Rep}'$ with $\operatorname{Rep}'$ representing $e'$, and, for every label but restore, $J'=J$ followed by $o$: the appended record, with its realized steps.
- *Soundness.* If $\operatorname{Rep}\xrightarrow{l/o}\operatorname{Rep}'$, then $e\xrightarrow{l}e'$ with $\operatorname{Rep}'$ representing $e'$ and the same appended record.
- *Sufficiency.* Two reachable states represented by one $\operatorname{Rep}$ have the same transitions, with the same appended records, to states represented by one $\operatorname{Rep}'$.

Every reachable state is represented (`represented_of_reachable`), from the representation of $e_0$. This is sufficiency, not minimality: $\operatorname{Rep}$ is not claimed to be the smallest representation.

**Exactness of the representation on views (arrival locality).** The three statements hold as well for representations on views (`representationOnViews_complete`, `representationOnViews_sound`, `representationOnViews_sufficient`), and every reachable state has one. So a Store tracks $\sum_{\mathrm{cre}}\lvert O^{\Lambda_{\mathrm{cre}}}\rvert$ arrival coordinates, one per endpoint of each held view, not one per right and channel, and drops a right's arrivals when the right ends (`representsOnViews_drop_arrivals`). The step that makes this possible: after an activation's own commit, every endpoint of the updated view is an endpoint of the view before it, or of a channel the commit allocated, which has no arrivals (`own_commit_view_origin`). Representations that agree on held views take the same transitions to representations that agree on held views (`repStep_agree`).

<a id="full-history-without-forget"></a>**Full history without forget.** Along transitions other than $\mathsf{forget}$, no point is forgotten: the runs without $\mathsf{forget}$ are the Distributed Execution Model's runs with $F=\varnothing$ throughout, where every journal prefix is restorable.

**What the Store keeps (a remark).** $\operatorname{Rep}$ has no component that keeps the journal: its size depends on the current summary, the summaries at restorable points, the rights, the accumulated arrivals at the endpoints of held views, the issued identities and $R$. No component is indexed by records, but the numbers $\eta$ and $\lvert J\rvert$ grow logarithmically in size; this is not stated as a theorem. When every point below the current one is forgotten and the current one is not, $\operatorname{Rep}$ keeps one saved summary (`saved_only_current`); with the current one forgotten too, it keeps none. It does not bound storage for a program whose live state grows without bound, or for a deployment that keeps an unbounded number of restorable points; $\mathrm{Issued}$ is an abstract set, which a sequential realization keeps as a counter ([the issued-right counter](#issued-right-counter)).

<a id="persistence-of-the-horizon"></a>**Persistence of the horizon.** A state has the **horizon** $H$ when $H\le\lvert J\rvert$ and $F=\{f\mid f<H\}$ (Lean `HorizonAt`): a policy within [restorable points and the Store's representation](#restorable-points-and-the-stores-representation), not a state or a transition; [restorable points and the Store's representation](#restorable-points-and-the-stores-representation) itself allows any set of forgets. Under it the restorable points are $\{H,\dots,\lvert J\rvert\}$ (`restorable_horizon`), and $H\le\lvert J\rvert$ keeps the current point restorable. The initial state has the horizon $0$ (`horizon_init`). Every transition other than $\mathsf{forget}$ keeps the horizon (`horizon_step`): a restore is enabled only at $i\notin F$, so $i\ge H$, and then $F\cap\{f<i\}=F$; the horizon never moves back. Moving it from $H$ to $H'\le\lvert J\rvert$ is a path of $\mathsf{forget}$ transitions, which changes neither the Atomic Execution Model state, nor the rights, nor the issued identities (`horizon_advance`).

<a id="representation-under-a-horizon"></a>**Representation under a horizon.** Under a horizon $H$, a Store may keep, in place of the saved summaries, the **base** $\Sigma(M_0,J_{\le H})$ and the **kept records** $\operatorname{drop}H\,J$, beside the other components of $\operatorname{Rep}$ (the current summary, $\eta$, the rights, the issued identities, the accumulated arrivals). The base is a summary ([journal summaries](execution.md#summary)); $\eta$ and $\mathrm{Issued}$ are not part of it, and a restore does not take $\mathrm{Issued}$ back ([machine transitions](#distributed-execution-model-transitions)). The saved summary at $i$ is the fold of the kept records from the base,
$$\operatorname{saved}(i)=\begin{cases}\operatorname{foldl}\ \operatorname{summaryStep}\ \Sigma(M_0,J_{\le H})\ (\operatorname{drop}H\,J)_{<i-H} & H\le i\le\lvert J\rvert\\ \text{none} & \text{otherwise}\end{cases}$$
(Lean `horizonSaved`), by [extension of a summary](execution.md#extension-of-a-summary) (`summarize_append`) on $J_{\le i}=J_{\le H}\cdot(\operatorname{drop}H\,J)_{<i-H}$ (`horizon_saved`). Every representation of a state with a legal journal and the horizon $H$ has exactly these saved summaries (`horizon_represents`, and `horizon_represents_of_reachable` for reachable states), so [exactness of the representation](#exactness-of-the-representation) holds for a Store that keeps the base and the kept records. This is a realization of the horizon policy, of contiguous restorable points, not of [restorable points and the Store's representation](#restorable-points-and-the-stores-representation) under arbitrary forgets.

*Under transitions.* The base and the kept records change only as follows. A commit appends its record to the kept records and leaves the base (`horizon_commit`, `horizon_represents_commit`). A restore to $i$, which is not below $H$, leaves the base and cuts the kept records to their first $i-H$ (`horizon_restore`, `horizon_represents_restore`). Moving the horizon by $d$ folds the first $d$ kept records into the base and keeps the rest (`horizon_base_advance`, `horizon_represents_advance`). Acquire, release and revoke change neither. So a Store that keeps only the base and the kept records follows every transition, and [representation under a horizon](#representation-under-a-horizon) holds after it.

*Records.* [exactness of the representation](#exactness-of-the-representation) is sufficiency for transitions and observations; it does not make records recoverable. Different records can leave the same summary: with $(0,0)\in\ell$, records with the steps $[\mathsf{compute}(a,0)]$ and $[\mathsf{compute}(a,0),\mathsf{compute}(a,0)]$ give the same state, identities, declarations and length. Reading records therefore needs the records themselves: the kept records read from a position $a\ge H$ are the journal's records from $a$ (`horizon_records`).

<a id="issued-right-counter"></a>**Issued-right counter.** With $X=\mathbb N$, a realization that issues $x=\mathrm{next}$ at every acquire keeps $\mathrm{Issued}=\{x\mid x<\mathrm{next}\}$ (Lean `SequentialIssue`): it holds initially with $\mathrm{next}=0$ (`sequentialIssue_init`); $\mathrm{next}$ is fresh (`sequentialIssue_fresh`); an acquire of $\mathrm{next}$ advances it by one (`sequentialIssue_acquire`); every other transition, restore included, keeps it (`sequentialIssue_step`). A representation of such a state keeps $\mathrm{Issued}$ as that counter (`issued_watermark`). The abstract Distributed Execution Model still issues any fresh $x$; this is a statement about that realization.

*With [exactness of the representation](#exactness-of-the-representation).* Under a horizon, the current summary is the fold of all kept records into the base (`horizon_current`). So the base, the kept records and the counter, with $\eta$, the rights and the accumulated arrivals at held views, determine a representation (`represents_of_horizon_store`): two reachable states of a sequential realization with one horizon, one base, the same kept records and the same counter, and the same $\eta$, rights and arrivals, have one representation, and so the same transitions, with the same appended records, to states with one representation (`horizon_store_sufficient`, [exactness of the representation](#exactness-of-the-representation)). The Store needs these components, not every restorable summary or issued identity.

*Storage.* With the horizon representation and sequential identities, the Store's size depends on the current summary, the base summary, the kept records $\operatorname{drop}H\,J$, the held rights with their views and accumulated arrivals, and counters of logarithmic size. The base is the state at $H$, not the current one: it can be larger than the live state, for instance when executors that existed at $H$ have since terminated; moving the horizon replaces it. The size is bounded when these are; [restorable points and the Store's representation](#restorable-points-and-the-stores-representation) states sufficiency, not minimality, and no physical bound is proved.

**Above the Distributed Execution Model.** The Concrete Execution Model's Engine API gains $\mathsf{forget}$ ([the execution and external interfaces](cem.md#interfaces)). The Typed Program Model, Core and SEL state their guarantees over runs and the journal, with restores taken universally; no statement requires a point to stay restorable, so their statements are unchanged and cover runs with $\mathsf{forget}$.


## Additivity and commutation of commits

This section states what the Distributed Execution Model already determines about commits that a realization applies without
a single serial order. It adds no state, transition, label or restriction: every statement is a
theorem about the existing definitions.

**Arrivals are additive.** $\operatorname{Arr}(J,j,\mathrm{cre},\kappa,p)$ is the sum, over the
records of $J$ after $\max(j,\operatorname{alloc}(\kappa(p)))$, of the record's *increment*: what it
writes to $\bar p$, or $0$ for the right's own record.

| ID | Statement |
|---|---|
| <a id="order-independence-of-arrivals"></a>Order independence of arrivals | Arrivals depend on the records counted, not their order: if the records of $J_1$ and $J_2$ after $\max(j,\operatorname{alloc}(\kappa(p)))$ are a permutation of each other (with multiplicity), the arrivals are equal. |
| <a id="additivity-of-recorded-arrivals"></a>Additivity of recorded arrivals | Let $\operatorname{Rep}$ have every held right observed, and every channel allocated, no later than its length ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)'s representation of a reachable state has, `represented_positions`). After appending a record $r$, the arrivals of each held right at $p$ are either the previous arrivals plus the increment of $r$, or $0$, and $0$ only at a channel $r$ allocates, which then has the identity of $r$'s position. A right observed after a channel's allocation is still extended. |
| <a id="positions-under-transitions"></a>Positions under transitions | Without restore, a transition never shortens the history; a $\mathsf{forget}(i)$ enabled on a representation is enabled on every representation at least as long. |

So arrivals are not determined by what a party has received. They are determined by the cut of the
selected history at the right's observation and at the channel's allocation; within that cut, the
contributions of other records add in any order.

**Realization under larger arrivals.** [locality of steps](execution.md#locality) gives the Atomic Execution Model facts: an execution stays legal on a
state whose payloads are larger, once its reads keep the difference as remainder ([shift of payloads](execution.md#shift-of-payloads)), and a
writer commutes with an execution that only reads and writes on their shared channels ([commutation of writes](execution.md#commutation-of-writes)).

| ID | Statement |
|---|---|
| <a id="realization-under-larger-arrivals"></a>Realization under larger arrivals | Under [commutation of writes](execution.md#commutation-of-writes)'s conditions, a realization of a local execution at $M$ from arrivals $\alpha$ is, with its reads shifted by $\varepsilon_1$'s writes, a realization after $\varepsilon_1$ from arrivals $\alpha$ plus what $\varepsilon_1$ writes to each endpoint's dual. |

<a id="commits-in-either-order"></a>**Commits in either order.** Let $e$ be reachable. Let $\mathrm{cre}_A\ne\mathrm{cre}_B$
hold rights whose local executions $\lambda_A,\lambda_B$ are realized at $e$ by $\varepsilon_A$ and
$\varepsilon_B$. Let their footprints lie in $D_1$ and $D_2$, which share no executor and contain the
actors and the channels of the views. Let $\varepsilon_A$ only write, and $\varepsilon_B$ only read
and write, on the channels both name. Then:

1. $e\to_A e_1\to_B e_{12}$, with $B$ committing $\lambda_B$ realized by $\operatorname{shift}_\Delta(\varepsilon_B)$ ($\Delta$: $\varepsilon_A$'s writes, [shift of payloads](execution.md#shift-of-payloads)); and $e\to_B e_2\to_A e_{21}$, with $A$ committing $\lambda_A$ realized by $\varepsilon_A$. The local executions are not recomputed.
2. $e_{12}$ and $e_{21}$ have the same resource state, rights (observation positions included), issued identities, forgotten points and generation.
3. Every held right has the same arrivals at every endpoint in both, each computed from its own journal.
4. Every channel and executor identity is the same in both, or the same allocation occurrence, numbered by its record's position in each journal ($\lvert J\rvert+1$ in one, $\lvert J\rvert+2$ in the other).

The two journals differ, and so do their intermediate states and saved summaries; each is exact
for its own history. [commits in either order](#commits-in-either-order) does not identify the two histories. Its conditions are sufficient, not
necessary.

| Specification | Lean |
|---|---|
| [Order independence of arrivals](#order-independence-of-arrivals), the increment | `arrivals_perm`, `increment` (`Proofs/Additivity`) |
| [Additivity of recorded arrivals](#additivity-of-recorded-arrivals) | `representationAppend_arrivals`, `representationAppend_arrivals_unheld`, `represented_positions` |
| [Positions under transitions](#positions-under-transitions) | `repStep_length_le`, `forget_after` |
| [Realization under larger arrivals](#realization-under-larger-arrivals) | `realizationWalk_shift`, `realizeWith_after_writes` (`Proofs/ShiftedRealization`) |
| [Commits in either order](#commits-in-either-order) | `commits_commute`, `swap_channel`, `swap_executor` (`Proofs/CommitCommutation`) |
| [Commits in either order](#commits-in-either-order) on the run | `commits_commute_on_run`, `shifted_record` (`CommitCommutationRun`) |

On the run of [concrete run](#concrete-run), at the state where both rights are held, right $1$ writes $3$ on $0^-$ and
right $0$ reads $5$ from $0^+$, in $(\mathbb N,\max,0)$. Both orders are reachable, with equal
resources and rights and different journals. The record the run commits for right $0$ (remainder
$3$) is exactly the shift of its realization before the write (remainder $0$).

## Locality of transitions and distributed executions

This section states what a Distributed Execution Model transition depends on, and derives from it that parties acting
on partial information realize one Distributed Execution Model run. It adds no state, transition, label or restriction:
the objects below are notation for statements about the existing transitions, and every result is
a theorem about them.

### Locality of a transition

A transition depends on a part of the state, its **frame**. Two the Distributed Execution Model states $G$ and $I$ are
*framed* on channels $\mathit{Ch}$, executors $Y$, an actor $a_0$, a right $c_0$, rights $R_t$
and issues $X_i$ (Lean `FrameRel`) when $I$'s journal keeps some records of $G$'s (a mask $b$, up
to read remainders) and:

- every right in $R_t$ is the same in both (holder, identity, count, agreeing views), with
  observation positions related by $b$;
- every issue in $X_i$ is issued in both or in neither;
- the raw states are related on $\mathit{Ch}$ and $Y$ (`PairRel`): the same owners and data, the
  actor's endpoints the same, and payloads of $G$ larger by sums $Z$ of what $G$'s extra records
  wrote;
- the channels of $\mathit{Ch}$ and the actor have the same identities, and the right has the
  same last declaration.

| Transition | What it depends on |
|---|---|
| $\mathsf{acquire}(\mathrm{cre},w,x)$ for $a$ | the right $\mathrm{cre}$ (held or not), $a$'s identity, $\operatorname{Executable}(a)$ (its data, the endpoints it owns and their payloads, its last declaration), whether $x$ is issued |
| $\mathsf{release}$ | the right |
| $\mathsf{revoke}$ | nothing |
| a commit under $\mathrm{cre}$ by $a$ | the right (view, count, observation), $a$'s identity, the owners and payloads of the channels its steps name and of $a$'s endpoints, the executors its steps create or end, the identities of those channels and the records after the observation that write to $a$'s endpoints (its arrivals) |
| the empty commit | the right, $a$'s identity, $a$ live |
| $\mathsf{forget}(i)$ | the length of the journal |
| $\mathsf{restore}(i)$ | the whole journal, every right and $F$ |

| ID | Statement |
|---|---|
| <a id="frame-of-a-commit"></a>Frame of a commit | Let $G,I$ be reachable and framed on a commit's channels and executors, its actor's endpoints and its right, where no extra record of $G$ allocates or closes a channel the commit names otherwise than by reading and writing. If the commit is a transition at $I$, its record at $G$ is its record at $I$ with each read keeping $\Delta$ more as remainder, $\Delta$ the extra arrivals; it is a realization from $G$'s arrivals, an execution at $G$, and keeps the frame. |
| <a id="frame-of-a-transition"></a>Frame of a transition | Let $G,I$ be reachable and framed on what an event depends on. If an acquire's extra arrivals are absorbed by the payloads it observes at $I$, an event that is a transition at $I$ is one at $G$, and an acquire observes at $G$ a view agreeing with the one at $I$. |
| <a id="frame-at-one-journal"></a>Frame at one journal | Two reachable states with one journal that agree on what an event depends on decide it alike: a party needs only that part of the state. |

What may differ without affecting the transition: every right, issue, channel and executor outside
the frame, and records the transition's party has not received, as long as their writes at the
frame are pending arrivals the commit's reads keep as remainder. What requires an order: two
events on one right (right exclusivity), on one issue, on one executor, a creation or end of a
channel or executor the other depends on, a read or a close against a write on one channel
([locality of steps](execution.md#locality)), an acquire whose observation does not absorb a write, a commit before the creation of an
executor another event acts for (identities are positions), and a restore, which clears every
right.

### Distributed executions

A distributed execution is a list of **events** in one selected order, with a relation
$\mathrm{knows}(i,j)$: the party of event $j$ has received event $i$. An event is a transition
label with its party's choices: the executor it acts for and, for a commit, the record its party
realized (for its allocation choices) and the view after it. Neither the order nor
$\mathrm{knows}$ is Distributed Execution Model state.

$\operatorname{run}_S(n)$ applies the events at positions $<n$ selected by $S$, from $e_0$: an
acquire observes the run's state, a commit is realized from the run's arrivals with its party's
allocation choices (`runOn`). The **information** of event $j$ is $\operatorname{run}$ of the
events it knows (`info`).

A segment without restore is **coherent** (`CoherentSegment`) when knowledge is transitive and,
for $i<j$ with $\neg\mathrm{knows}(i,j)$:

| Condition | Meaning | Status |
|---|---|---|
| right | $e_i,e_j$ act on different rights | required by this formulation: one right is one sequence of transitions ([soundness of transitions](#soundness-of-transitions)) |
| issue | different issued identities | required by this formulation |
| executors | no executor acted for, created or ended by both | sufficient; two actions under one identity are already excluded by the right |
| channels | on a channel both depend on, both only read and write | from [locality of steps](execution.md#locality): a read or close does not commute with a write |
| neutral | an acquire's observed payloads absorb what $e_i$ writes to them | sufficient for [refinement of coherent segments](#refinement-of-coherent-segments); without it, the acquire's view need not agree with the run (`unabsorbed_disagrees`) |
| identity | every commit before a known creation of $e_j$'s executor is known | required by this formulation: identities are journal positions |

It is **valid** (`ValidSegment`) when, besides, every event is a Distributed Execution Model transition on its
information, for the executor it names.

| ID | Statement |
|---|---|
| <a id="refinement-of-coherent-segments"></a>Refinement of coherent segments | The events of a valid segment from a reachable state, in the selected order, form a Distributed Execution Model run: each is the Distributed Execution Model transition of its label; an acquire's view agrees with the one on its information; a commit's record is realized from the arrivals of the run. Its proof is [frame of a transition](#frame-of-a-transition) applied along the run, to the run of every knowledge-closed set of events. |
| <a id="refinement-of-segments-by-representations"></a>Refinement of segments by representations | A party need not replay its information: the $\operatorname{RepStep}$ of a representation of it on views ([restorable points and the Store's representation](#restorable-points-and-the-stores-representation)), with the event's records, right and identity, is its transition there; a coherent segment of such steps refines. The representation is of the party's whole information; that information split among parties, each holding a part, is not covered. |
| <a id="composition-of-segments-across-restores"></a>Composition of segments across restores | A restore of a segment's run reaches a reachable state with no right held; the next segment starts there. |

The conditions are sufficient, not necessary. "Required by this formulation" means that the
theorems as stated need the condition, given rights as single sequences and identities as journal
positions; it is not a proof that every formulation of distributed executions needs it.

A $\mathsf{forget}(i)$ event legal on its information is legal in the run, whose journal is at
least as long. Its point $i$ is a position of the run's journal: when commits the party has not
received come before position $i$ in the selected order, the prefix $J_{\le i}$ of the run is not
the prefix the party saw. [refinement of coherent segments](#refinement-of-coherent-segments) makes the forget a Distributed Execution Model transition of the run; it does not say that
the forgotten history is the one the party meant.

In the Concrete Execution Model, a segment whose non-empty commits choose
their right's allocation names refines to a Concrete Execution Model run (`spec/cem.md` [the guarantees of the concrete model](cem.md#guarantees)).

| Specification | Lean |
|---|---|
| frame | `FrameRel`, `RightRel`, `PairRel` |
| [Frame of a commit](#frame-of-a-commit) | `commit_frame` (`Proofs/Frame`) |
| [Frame of a transition](#frame-of-a-transition) | `frame_step` |
| [Frame at one journal](#frame-at-one-journal) | `frame_step_same_journal` |
| events, run, information | `Event`, `applyEvent`, `runOn`, `info` (`DistributedExecution`) |
| coherent, valid segment | `Compatible`, `CoherentSegment`, `ValidSegment`, `StepOnInformation` |
| [Refinement of coherent segments](#refinement-of-coherent-segments) | `coherent_segment_refines`, `segment_refines`, `target_step`, `runRel_upto`, `goodRun_closed` (`Proofs/Refinement`) |
| [Refinement of segments by representations](#refinement-of-segments-by-representations) | `stepOnInformation_of_representation`, `segment_refines_of_representations` (`Proofs/SegmentRepresentation`) |
| [Composition of segments across restores](#composition-of-segments-across-restores) | `segment_restore` |

On the run of [concrete run](#concrete-run), as two parties (`SegmentRun`): Worker $1$ acquires right $1$ and writes $5$ on
$0^-$; Worker $0$ acquires right $0$ having received both; Worker $1$ writes $3$ without having
received that acquire; Worker $0$ reads $5$ from $0^+$ without having received that write. Each
event is a transition on its information and the segment is valid (`valid`); in the run, Worker
$0$'s read keeps the remainder $3$, the arrival it never received, where on its information it
keeps $0$ (`refines`, `unknown_arrival`). An acquire that has not received the write of $5$
observes $0$ where the run holds $5$ (`unabsorbed_disagrees`). Two acquires of one right, each a
transition on an information without the other, are not both transitions of the run
(`competing_acquires`). The run restored to position $2$ keeps Worker $1$'s writes and rolls back
Worker $0$'s read: no right is held, a commit under right $0$ is rejected, Worker $1$'s issue is
not reused, and Worker $2$ acquires right $0$ afresh (`restored`).

