# Entelia — Engine

**Mathematical specification draft, rewritten 2026-12-05** · Depends on the Kernel ([`kernel.md`](kernel.md)), used unchanged. Rationale: [`redesign.md`](redesign.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

The earlier Engine, with roles, Start and Done/Fail jobs and attempts, is in the Git history at `4ff51d2`.

## E0. Purpose

**Problem.** How are Kernel executions realized safely when computation is concurrent and distributed?

In the Kernel an execution is computed from, and applied to, one state. In a running system a Worker computes for an executor while other executors commit. The Engine is the model in which these two states differ.

**Inherited unchanged.** The Kernel: its state $k=(M,J,\eta)$, commits, restore, identities, $\operatorname{Valid}_K$ and its theorems. The Engine changes the Kernel state only by Kernel commits and Kernel restores.

**Added.**

- Execution rights: who may propose an executor's executions.
- Activations, each with a local view observed once.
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
| $\mathrm{Right}:\mathit{Cre}\rightharpoonup\mathcal W\times X\times\mathbb N\times\mathit{View}$ | at most one right per executor |
| $\mathrm{Issued}\subseteq X$ | right identities issued so far |

$\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda)$ means:

- Worker $w$ holds the right $x$;
- $n$ commits have been applied under it;
- $\Lambda$ is the activation's current local view.

$\mathcal W$ (Workers) and $X$ (right identities) are sets; $X$ is infinite.

- **Not endpoint ownership.** Ownership (Kernel) says what an executor may access. A right (Engine) says who may propose its executions. A holder can do nothing the executor itself could not.
- **Not Kernel state.** Rights are never journaled or replayed, and no Kernel premise reads them.

## E2. Local view

At Acquire the Engine observes the executor $a$ once. Observing changes nothing.

$$\Lambda=(d,\ O^\Lambda,\ h^\Lambda,\ \kappa)$$

| Component | At Acquire | Meaning |
|---|---|---|
| $d$ | $\Gamma(a)$ | private data |
| $O^\Lambda$ | $O_a$ | the endpoints known to the activation, by channel name |
| $h^\Lambda(p)$, $p\in O^\Lambda$ | $h(\bar p)$ | the incoming payload of $p$ |
| $\kappa$ | $\operatorname{CId}_J$ | the allocation identity of the known channels (review 7.3) |

**Observe.** $\operatorname{Observe}(k,a)$ is the view built from $k$ by the second column.

**Only own changes.** During the activation, $\Lambda$ changes only by the activation's own commits (E5). Data and endpoints that other executors add stay outside $\Lambda$ until a later activation:

$$O_a(k)=O^\Lambda\sqcup O^{\mathrm{hidden}}_a.$$

**Channel names and identity.** A channel name can be reused after a reduction. $\kappa$ ties each known endpoint to its allocation, and $\operatorname{Rel}$ (E4) requires that allocation to be the live one. By K-E1, no other executor removes a channel $a$ owns an end of, so the identity of every known channel stays fixed while it is known.

## E3. Local execution

A Worker computes a local execution: a finite sequence $\hat w=(\hat t_1,\ldots,\hat t_m)$, $m\ge1$, of local steps. Each local step is legal on the local view reached so far.

The premises are exactly those of the $\mathsf M_5$ rules seen from the executor, as in Foundation Definition 5.2 (`localOpEnabled_iff_view`), plus Close. A local step names no other executor and no actual fresh name.

| Local step | Premise on $\Lambda=(d,O,h,\kappa)$ | Effect on $\Lambda$ |
|---|---|---|
| $\mathsf{comp}(d')$ | $\ell(d,d')$ | $d:=d'$ |
| $\mathsf{write}(p,d_0,v)$ | $p\in O$, $d=d_0+v$ | $d:=d_0$; if $\bar p\in O$, $h(\bar p):=h(\bar p)+v$ |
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

$\operatorname{Rel}(\Lambda,k,\mathrm{cre})$, for $\Lambda\ne\bot$, holds when, with $a=\operatorname{Live}(k,\mathrm{cre})$:

1. $a$ exists and $\Gamma_k(a)=d$;
2. every $p\in O^\Lambda$ satisfies $o_k(p)=a$ and $\operatorname{CId}_J(p.\mathrm{chan})=\kappa(p.\mathrm{chan})$;
3. for every $p\in O^\Lambda$, $h_k(\bar p)=h^\Lambda(p)+x_p$ for some $x_p$;
4. if $p,\bar p\in O^\Lambda$, then $h_k(\bar p)=h^\Lambda(p)$.

At Acquire, $\operatorname{Rel}(\operatorname{Observe}(k,a),k,\mathrm{cre})$ holds with every $x_p=0$.

**Why clause 4 holds.** When $a$ owns both ends of a channel, only $a$ can write to it, read from it, move either end or close it. This needs no mechanism.

**E-V1 (external commits).** If $\operatorname{Rel}(\Lambda,k,\mathrm{cre})$ and $k\xrightarrow{c,\varepsilon}_K k'$ with $c\ne\operatorname{Live}(k,\mathrm{cre})$, then $\operatorname{Rel}(\Lambda,k',\mathrm{cre})$. This follows from K-E1 and K-T1.

**Absence carries no guarantee.** A Worker may compute from anything in $\Lambda$, including the absence of a message. Data may have arrived unobserved since. The realized commit leaves every local residual inside the actual one (E5).

## E5. Realization

A local execution names neither residuals of unobserved data, nor the child or the peer, nor actual fresh names. The commit realizes it as a Kernel execution.

**Renaming.** $\theta:E\simeq E$ is a permutation of channel names that fixes every channel of $O^\Lambda$. It maps the local names of new channels to actual ones. $\theta p$ renames the channel of $p$.

**Correspondence.** A local step $\hat t$ corresponds to a concrete step $t$ of actor $a$ under $\theta$:

| $\hat t$ | $t$ |
|---|---|
| $\mathsf{comp}(d')$ | $\mathsf{comp}(a,d')$ |
| $\mathsf{write}(p,d_0,v)$ | $\mathsf{write}(\theta p,d_0,v)$ |
| $\mathsf{read}(p,u,v)$ | $\mathsf{read}(\overline{\theta p},\,u+x,\,v)$ for some $x$ |
| $\mathsf{spawn}(v,e,\sigma)$ | $\mathsf{spawn}(a,c,v,\theta e,\sigma)$ for some $c$ |
| $\mathsf{dup}(q,f,\sigma)$ | $\mathsf{dup}(a,c,\theta q,\theta f,\sigma)$ for some $c$ |
| $\mathsf{xfer}(p,q)$ | $\mathsf{xfer}(\theta p,\theta q,c)$ for some $c$ |
| $\mathsf{close}(e)$ | $\mathsf{redc}(\theta e)$ |
| $\mathsf{term}$ | $\mathsf{rede}(a)$ |

- **Read residual.** A read consumes exactly the value $v$ the Worker consumed locally. Its residual is the local residual $u$ plus some $x$ with actual payload $(u+x)+v$. If $C$ is cancellative, $x$ is unique and equals what arrived unobserved. In a non-cancellative $C$ it is not determined by $M$: with $\max$, a payload $1$ is the same $M$ whether or not a second $1$ arrived. It is determined by the journal, which records every write since the view was taken (defect 3 below).
- **Free choices.** The child $c$ of a Spawn, and the peer $c$ of a Duplicate or Transfer, are fixed by the legality of $t$: a fresh label, or the current owner of $\overline{\theta q}$.

**Realize.** $\operatorname{Realize}(k,a,\Lambda,\hat w,\theta,w)$ holds when:

1. $\theta$ fixes every channel of $O^\Lambda$;
2. $\hat w$ and $w$ correspond step by step under $\theta$;
3. $\operatorname{Exec}(M_k,a,w,M')$ for some $M'$.

**Recipients.** A realized Send or Transfer goes to whoever owns the other end at commit, which may differ from the owner when the view was taken. The Engine guarantees legality and the read residual above, not the same recipient.

**Transport, by operation.** The actual state differs from $\Lambda$ only by unobserved arrivals, hidden endpoints, and peers on channels whose other end is not in $O^\Lambda$.

| Local step | Transports to the actual state? | Reason |
|---|---|---|
| $\mathsf{comp}$, $\mathsf{write}$, $\mathsf{spawn}$ (data) | yes | clause 1: the same private data, so the same $\ell$ and decompositions |
| $\mathsf{read}$ | yes | clause 3: actual payload $(u+v)+x_p=(u+x_p)+v$ |
| $\mathsf{spawn}$, $\mathsf{dup}$ (names) | yes, if $U$ and $E$ are infinite | fresh actual names exist; $\theta$ maps to them |
| $\mathsf{xfer}(p,\cdot)$, the moved endpoint | yes | clause 2; unobserved data on $\bar p$ stay in place for the new owner |
| $\mathsf{close}$ | yes | clause 4: payloads are exactly the local zeros |
| $\mathsf{dup}(q,\cdot)$, $\mathsf{xfer}(\cdot,q)$ | only if $o_k(\bar q)\ne a$ | $\bar q$ may meanwhile have come to $a$ as a hidden endpoint |
| $\mathsf{term}$ | only if $O^{\mathrm{hidden}}_a=\varnothing$ | hidden endpoints make $O_a\ne\varnothing$ |

**E-T (transport).** Let $U$ and $E$ be infinite, and $\ell$ arbitrary. Suppose:

- $\operatorname{Valid}_K(k)$ and $\operatorname{Rel}(\Lambda,k,\mathrm{cre})$, with $a=\operatorname{Live}(k,\mathrm{cre})$;
- $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$;
- the side conditions hold:
  - every $\mathsf{dup}(q,\cdot)$ or $\mathsf{xfer}(\cdot,q)$ of $\hat w$ with $q\in O^\Lambda$ has $o_k(\bar q)\ne a$;
  - if $\hat w$ contains $\mathsf{term}$, then $O_a(k)=O^\Lambda$.

Then $\operatorname{Realize}(k,a,\Lambda,\hat w,\theta,w)$ for some $\theta$ and $w$.

**Defect: E-T as stated is false.** One permutation $\theta$ serves the whole local execution. A channel can leave the view without leaving the actual state: after $\mathsf{xfer}(p,q)$ with $\bar p\notin O^\Lambda$, the local name $p.\mathrm{chan}$ is unknown locally, so a later $\mathsf{spawn}(v,p.\mathrm{chan},\sigma)$ or $\mathsf{dup}(q',p.\mathrm{chan},\sigma)$ is locally legal. The actual channel $\theta(p.\mathrm{chan})$ is still live, so the concrete step is not fresh. This holds whether $p.\mathrm{chan}$ was in $O^\Lambda$, so fixed by $\theta$, or allocated earlier in $\hat w$. The side conditions do not exclude it, and the $\mathsf{spawn}$ and $\mathsf{dup}$ (names) row of the table is wrong for it. The fix belongs to the Engine and is to be decided after the Kernel proofs. The Kernel is not changed for it.

**Defects to fix in the Engine phase, after the Kernel proofs.** Each is a gap between a stated guarantee and the definitions or statements. None needs a Kernel change, and each new definition is reported first (`CLAUDE.md` rule 2).

1. **Allocation correspondence.** The single permutation above. The correspondence should follow each allocation of the local execution, not each name.
2. **Side conditions too strong.** `SideOK` checks the peer of $q$ at the start of the commit. Only a *hidden* endpoint is an obstacle, meaning $o_k(\bar q)=a$ with $\bar q\notin O^\Lambda$. With $\bar q\in O^\Lambda$, the local premise $\bar q\notin O^\Lambda$ at the step means an earlier local step moved it, and the concrete execution moves it too. Example: $\mathsf{xfer}(e^-,q);\mathsf{dup}(e^+,f)$ with $e^\pm\in O^\Lambda$ is realizable but not covered.
3. **Arrivals.** `Rel` and `Realize` keep every local residual inside the actual one, but they do not tie the extra part to what other executors actually wrote. The journal records those writes, so the arrivals since the view was taken are determined by $k$ without new state. The intended result is: locally $(d,i)\to(d',r,z)$; actually $(d,i+y)\to(d',r+y,z)$, with $y$ the recorded arrivals.
4. **Run-level right safety.** E-2 and E-3 are per transition. The guarantees are about runs: a right that has ended is never used again, and a commit of a right at number $n$ applies at most once along a run. They follow from the current definitions: $\mathrm{Issued}$ only grows, numbers increase, and an issued identity is not reissued. They should be stated and proved as such. E-5 is then a corollary.
5. **View scope.** `observe` takes `inc` and `κ` from the whole state. No local step, nor `Rel` or `Realize`, uses them outside $O^\Lambda$. The definition should say that only owned endpoints are observed, so the view is local by construction.

The side conditions are exactly the last two rows of the table. A peer that is a new channel of $\hat w$ is the child or an earlier peer, never $a$, so it needs no condition. The Kernel gets no reservation, lock or mode to remove these two cases: that would restrict the Kernel to solve an Engine problem.

**E-V2 (own commits).** If $\operatorname{Rel}(\Lambda,k,\mathrm{cre})$, $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$ with $\Lambda'\ne\bot$, $\operatorname{Realize}(k,a,\Lambda,\hat w,\theta,w)$ and $k\xrightarrow{a,w}_K k'$, then $\operatorname{Rel}(\operatorname{Upd}_{k'}^{\theta}(\Lambda'),k',\mathrm{cre})$.

Here $\operatorname{Upd}_{k'}^{\theta}(\Lambda')$ renames the channels of $\Lambda'$ by $\theta$ and takes $\kappa$ from $\operatorname{CId}$ of $k'$.

## E6. Engine transitions

| Transition | Premise | Effect |
|---|---|---|
| $\mathsf{acquire}(\mathrm{cre},w,x)$ | $\mathrm{Right}(\mathrm{cre})=\bot$; $\operatorname{Live}(k,\mathrm{cre})=a$; $x\notin\mathrm{Issued}$ | $\mathrm{Right}(\mathrm{cre}):=(w,x,0,\operatorname{Observe}(k,a))$; $x$ is added to $\mathrm{Issued}$ |
| $\mathsf{release}(\mathrm{cre},w,x)$ | $\mathrm{Right}(\mathrm{cre})=(w,x,\cdot,\cdot)$ | $\mathrm{Right}(\mathrm{cre}):=\bot$ |
| $\mathsf{revoke}(\mathrm{cre})$ | — | $\mathrm{Right}(\mathrm{cre}):=\bot$ |
| $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w,\mathit{rel})$ | see below | $k\xrightarrow{a,w}_K k'$; the right advances or ends |
| $\mathsf{restore}(i)$ | $i\le\lvert J\rvert$ | $k\xrightarrow{\mathsf{restore}(i)}_K k'$; every right ends |

**Commit.** The premises are:

1. $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda)$: the holder, the right and the commit number all match;
2. $a=\operatorname{Live}(k,\mathrm{cre})$;
3. $\operatorname{LExec}(\Lambda,\hat w,\Lambda')$, which is local legality (review 7.1);
4. $\operatorname{Realize}(k,a,\Lambda,\hat w,\theta,w)$. The Store chooses $\theta$ and $w$, and the record keeps $w$.

Then $k':=$ the Kernel commit of $w$ by $a$, and

$$\mathrm{Right}(\mathrm{cre}):=\begin{cases}\bot&\text{if }\mathit{rel}\text{ or }\Lambda'=\bot,\\(w,x,n+1,\operatorname{Upd}_{k'}^{\theta}(\Lambda'))&\text{otherwise.}\end{cases}$$

Otherwise nothing changes.

An **activation** is $\mathsf{acquire};\mathsf{commit}_1;\cdots;\mathsf{commit}_n$, ended by a release, a releasing or terminating commit, a revoke or a restore, with $n\ge0$. Workers of different executors compute concurrently. Concurrency lies between commits, never inside one.

$$e_0=(k_0,\ \bot,\ \varnothing),\qquad \operatorname{Reach}_E(e)\iff e_0\to_E^{*}e.$$

## E7. Durability

The Engine state $e$ is the Store's content, and every transition of E6 is one atomic change of it. Nothing else is state:

- the Engine's memory and a Worker's memory are not part of $e$, so losing either changes nothing;
- a Worker that fails keeps its right until it is released or revoked;
- restart continues from $e$.

A concrete Store must make each transition atomic and durable. How it does so is not specified. This is a contract on the Store: the model proves nothing about physical storage or failure recovery beyond it.

## E8. Guarantees

| ID | Statement |
|---|---|
| E-1 Soundness | Every transition leaves $k$ unchanged, or is a Kernel commit or a Kernel restore of it. Hence every reachable Engine state has a $\operatorname{Reach}$-able Kernel state, and K-S and K-D hold for it (K-P). |
| E-2 Exclusive rights | At most one right per executor. After a release, a revoke, a terminating commit or a restore, no commit under that right is applied again: its identity $x$ is never issued again. |
| E-3 At most once | Two applied commits under the same right have different commit numbers. A retried proposal after a lost reply is rejected. |
| E-4 Simulation | In every reachable state, every right's view is related to the Kernel state: $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda)\Rightarrow\operatorname{Rel}(\Lambda,k,\mathrm{cre})$. Every applied commit realizes the Worker's local execution: the same Computes, the same consumed values, the same outputs and the same final data. Locally $(d,i)\to(d',r,z)$; actually $(d,i+y)\to(d',r+y,z)$ for some $y$. |
| E-5 Restore | No commit uses a right or a view from before a restore. |
| E-T Transport | As in E5: a locally legal execution is realizable, except in its two side conditions. |

E-4 follows from the Acquire case, E-V1 and E-V2. E-4 does not say that re-running the program on the newer input $i+y$ gives the same result. It says that the execution built from $i$ is applied soundly to the extended state, so a Worker never restarts or rebuilds its result because other executors acted meanwhile.

## E9. Sufficiency and minimality

| Definition | Needed for | New state or derived? |
|---|---|---|
| Right, holder, identity $x$ | exclusive rights (E-2) | Engine state |
| Commit number $n$ | at most once (E-3) | one number per right |
| Local view $\Lambda$ | the local side of the simulation; local legality (E-4, review 7.1) | Engine state, with the right |
| $\kappa$ | tying known endpoints to allocations (review 7.3) | a snapshot of the Kernel's $\operatorname{CId}$ |
| Local steps, $\operatorname{LExec}$ | what a Worker can compute from $\Lambda$ | the $\mathsf M_5$ premises seen from the executor |
| $\theta$, correspondence, $\operatorname{Realize}$ | applying a local execution to the actual state | relations, not state |
| $\mathrm{Issued}$ | fresh right identities | Engine state |

The Engine adds no Kernel restriction, no executor type and no program. It does not interpret data.

## E10. Lean plan

| Stage | Work |
|---|---|
| E-L1 | Definitions: views, local steps, `LExec`, `Observe`, `Rel`, renaming, correspondence, `Realize`, `Upd`, Engine state and transitions, `Reach_E`; statements of E-V1, E-V2, E-T, E-1–E-5 |
| E-L2 | Per-operation transport lemmas (the table of E5), from $\mathsf M_5$ legality and the Kernel theorems |
| E-L3 | E-V1, E-V2, E-T |
| E-L4 | E-1–E-5 |
| E-L5 | A concrete run: two executors computing concurrently; several commits under one right; an arrival kept unobserved; a revoked right and a stale proposal rejected; a retried proposal rejected; restore ending rights |
| E-L6 | Axiom audit, `leanchecker`, README |

E-L2 onward starts after the Kernel proofs.
