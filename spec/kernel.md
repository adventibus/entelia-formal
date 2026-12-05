# Entelia — Kernel

**Mathematical specification draft, rewritten 2026-12-05** · Depends on the verified Capability Channel Machine $\mathsf M_5$ ([`foundations.md`](foundations.md), `lean/Entelia/Foundation/`). Rationale: [`redesign.md`](redesign.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

The earlier Kernel, with thirteen result kinds, is in the Git history at `4ff51d2`. The Lean definitions of this specification are in `lean/Entelia/Kernel/` (K10).

## K0. Purpose

**Problem.** How is computation executed atomically, traced and restored?

$$\mathsf{Kernel}=\mathsf M_5+\mathsf{AtomicCommit}+\mathsf{History}.$$

**Inherited unchanged.** One $\mathsf M_5$ instance $(U,E,C,\ell)$: occurrence labels, channel names, a commutative monoid of payloads, and one computation relation. Also inherited: its states, its rules and their legality, and its proved properties. The resource state space is the same:

$$D_K=D_5,\qquad {\to_K}\subseteq{\to_5^{*}}.$$

**Added.**

- Executions: finite legal paths of one executor's steps.
- Commit: one execution applied atomically.
- The journal, the restore generation, replay and prefix restore.
- References to allocations.
- Executor and channel identity derived from the journal.

**Not in the Kernel.** Interpretation of executor data, observation, execution rights and durability. Anything else not listed above is not in the Kernel either.

"Robust" here is logical:

- every execution is atomic;
- the journal explains every state;
- any committed prefix can be restored.

Survival of physical failures is the Engine's durability.

## K1. Foundation interface

A state is $M=(L,o,h,\Gamma)$:

| Component | Meaning |
|---|---|
| $A=\operatorname{dom}\Gamma$ | the live executors |
| $P_L=L\times\{+,-\}$ | the endpoints |
| $o:P_L\to A$ | ownership |
| $h:P_L\to C$ | directional payloads |
| $\Gamma:A\to C$ | private data |
| $O_a=o^{-1}(a)$ | the endpoints $a$ owns |
| $\bar p$ | the other end of $p$ |

A channel is notation for two directional resources:

$$e_{ac}[u,v]=e^+[u]+e^-[v],\qquad o(e^+)=a,\ o(e^-)=c.$$

The $+$ between resources is disjoint union; the $+$ inside a resource is the monoid.

Access is Foundation Definition 4.7: $I_a=\{a\}\sqcup\overline{O_a}$ and $W_a=\{a\}\sqcup O_a$. The incoming payload of $p\in O_a$ is $h(\bar p)$.

**Concrete steps.** A step $t$ fixes every choice of one $\mathsf M_5$ rule: names, decompositions and computation results. The steps, $\operatorname{Apply}(M,t)$ and $\operatorname{LegalStep}(M,t)$, are those of `Witness.lean`, and $\operatorname{LegalStep}(M,t)\Rightarrow M\to_5\operatorname{Apply}(M,t)$ is proved (`legalStep_rawStep5`).

**Actor.** Each step has an actor, read from the state before it:

| Step | Rule | Legality (abridged) | Actor $\operatorname{act}(M,t)$ |
|---|---|---|---|
| $\mathsf{comp}(a,d')$ | 4.8 | $a\in A$, $\ell(\Gamma(a),d')$ | $a$ |
| $\mathsf{write}(p,d,v)$ | 4.9 | $\Gamma(o(p))=d+v$ | $o(p)$ |
| $\mathsf{read}(q,u,v)$ | 4.10 | $h(q)=u+v$ | $o(\bar q)$, the reader |
| $\mathsf{spawn}(a,c,v,e,\sigma)$ | 5.4 | $\Gamma(a)=d+v$, $c\notin A$, $e\notin L$ | $a$ |
| $\mathsf{dup}(a,c,q,f,\sigma)$ | 5.5 | $a\sim_q c$, $f\notin L$ | $a$ |
| $\mathsf{xfer}(p,q,c)$ | 5.6 | $o(p)\sim_q c$ | $o(p)$ |
| $\mathsf{redc}(e)$ | 4.14 | $o(e^+)=o(e^-)$, both payloads $0$ | $o(e^+)$ |
| $\mathsf{rede}(a)$ | 4.15 | $a\in A$, $O_a=\varnothing$ | $a$ |

The actor is not new state. It is determined by the step and the state, and on a legal step it is a live executor.

- **Send** writes from $a$'s private resource to an endpoint it owns.
- **Receive** moves data from the incoming resource of an endpoint $a$ owns into $a$'s private resource. It is a transfer of data, not observation; the Kernel has no notion of observation.
- **Recipients.** A Send or a Transfer along $q$ reaches whoever owns $\bar q$ at that step. The Kernel never names a recipient executor.

## K2. Execution

**Definition (execution).** An execution of $a$ from $M$ to $M'$ is a finite sequence $\varepsilon=(t_1,\ldots,t_n)$, $n\ge1$, such that, with $M_0=M$ and $M_i=\operatorname{Apply}(M_{i-1},t_i)$:

1. $\operatorname{LegalStep}(M_{i-1},t_i)$ for every $i$;
2. $\operatorname{act}(M_{i-1},t_i)=a$ for every $i$;
3. $M'=M_n$.

Write $\operatorname{Exec}(M,a,\varepsilon,M')$.

Nothing else is required. $M$ and $M'$ are valid $\mathsf M_5$ states because each step is legal. The states $M_1,\ldots,M_{n-1}$ are not commit boundaries: no other execution starts from them, and the journal never shows them. A step is checked in the state just before it, so the number, kinds and order of steps are free.

### K2.1 What follows without further rules

| Situation | Result | Reason |
|---|---|---|
| Transfer of $p$, then a Send on $p$ | rejected | the write's actor is the new owner |
| Spawn of $c$, then a step of $c$ | rejected | another actor |
| Terminate, then any step | rejected | $a$ is no longer live, so it cannot be an actor |
| A step by another executor | rejected | condition 2 |
| Data for a Spawn | must be in $a$'s private resource at that step (rule 5.4) | preparing it and removing the copy are Computes of the same execution |
| Several structural steps (Spawns, Duplicates, Transfers, Closes) | allowed | each legal in turn |
| Receive of data the same execution sent on a channel it owns at both ends | allowed | legality is checked in the running state |

An execution cannot span two lifecycles of a label. After $\mathsf{rede}(a)$, $a$ is not live, so no later step of the execution can have actor $a$.

### K2.2 One actor

An $\mathsf M_5$ path may interleave actors. The Kernel does not take such a path as one execution, for two reasons:

- **Asynchrony.** A Send changes a resource the receiver can read, but does not run the receiver. Folding the receiver's Receive into the sender's execution would make the two one joint actor.
- **Isolation.** K-T2 below holds because of this rule.

A transaction over several executors would be a separate model. None is defined.

### K2.3 Granularity

$\operatorname{Exec}(M,a,t_1t_2t_3t_4,M')$ committed once, and the same steps committed as $t_1t_2$ then $t_3t_4$, are both legal. They differ in what others can see in between, and in where a restore can stop. Choosing between them belongs to the executor's program, not to the Kernel.

### K2.4 Former kinds as executions

| Pattern | Steps of one executor |
|---|---|
| ordinary step | read*; comp; write* |
| create and connect | read*; comp; spawn; [dup]; xfer*; comp; write* |
| binding by an intermediary $a$ with $a\sim_p c$, $a\sim_q d$ | dup along $p$; xfer of the new endpoint along $q$ |
| close | read both directions; comp; redc |
| leave | xfer of the last endpoint along itself to its peer; rede |

Their atomicity comes from the commit, not from a kind.

## K3. Kernel state and commit

$$k=(M,J,\eta).$$

- $M$ is an $\mathsf M_5$ state.
- $J$ is the journal, a list of records.
- $\eta\in\mathbb N$ is the restore generation.

A record is $j=(\eta_j,\mathrm{cre}_j,\varepsilon_j)$: its generation, its actor's identity (K4) and its concrete steps. Its index is its position in $J$, counted from 1.

**Initial state.** $k_0=(M_0,[\,],0)$ for a valid $\mathsf M_5$ state $M_0$. It is a parameter: any valid state.

**Commit.**

$$\frac{\operatorname{Exec}(M,a,\varepsilon,M')}{(M,J,\eta)\xrightarrow{\ a,\varepsilon\ }_K\bigl(M',\ J\mathbin\|(\eta,\operatorname{Id}_J(a),\varepsilon),\ \eta\bigr)}$$

Rules that follow from this definition:

- **One record per commit.** Every commit appends exactly one record, and every record is one commit. No state change happens without its record.
- **Logical atomicity.** No Kernel state lies between the source and the target of a commit. This is definitional.
- **Failure is not a transition.** A sequence that is not an execution changes nothing.

**Freshness.** Each Spawn or Duplicate picks names absent from the state just before that step. Names may be reused after a reduction. Identity never relies on names (K4).

## K4. References and identity

### K4.1 References

References are positions in the history, with one type for executors and one for channels:

$$\mathit{Cre}::=\mathsf{gen}(a)\mid\mathsf{at}(\eta,i,n),\qquad \mathit{Ref}_E::=\mathsf{gen}(e)\mid\mathsf{at}(\eta,i,n).$$

- **Genesis.** $\mathsf{gen}(a)$ for $a\in A_{M_0}$, and $\mathsf{gen}(e)$ for $e\in L_{M_0}$.
- **Allocation.** $\mathsf{at}(\eta,i,n)$ names what step $n$ of record $i$, of generation $\eta$, allocated:
  - a $\mathsf{spawn}$ allocates an executor reference and a channel reference with the same triple;
  - a $\mathsf{dup}$ allocates a channel reference.

  The two types keep the two allocations of one Spawn apart.

### K4.2 Identity

Replay along the journal computes two partial maps:

$$\operatorname{Id}_J:A\rightharpoonup\mathit{Cre},\qquad \operatorname{CId}_J:L\rightharpoonup\mathit{Ref}_E.$$

| Event | $\operatorname{Id}$ | $\operatorname{CId}$ |
|---|---|---|
| Start, from $M_0$ | $\operatorname{Id}(a)=\mathsf{gen}(a)$ | $\operatorname{CId}(e)=\mathsf{gen}(e)$ |
| Step $n$ of record $i$ is $\mathsf{spawn}(a,c,v,e,\sigma)$ | sets $\operatorname{Id}(c)=\mathsf{at}(\eta_i,i,n)$ | sets $\operatorname{CId}(e)=\mathsf{at}(\eta_i,i,n)$ |
| Step $n$ of record $i$ is $\mathsf{dup}(a,c,q,f,\sigma)$ | — | sets $\operatorname{CId}(f)=\mathsf{at}(\eta_i,i,n)$ |
| $\mathsf{rede}(c)$ | removes $c$ | — |
| $\mathsf{redc}(e)$ | — | removes $e$ |

Other steps change neither map. Nothing is stored in private data.

**Resolution.**

- $\operatorname{Live}(k,\mathrm{cre})=a$ if and only if $\operatorname{Id}_J(a)=\mathrm{cre}$.
- $\operatorname{Chan}(k,r)=e$ if and only if $\operatorname{CId}_J(e)=r$.

A reference therefore never retargets to a later resource that reuses a name.

**Purpose of identity.** Identity serves lifecycle tracking, replay and reference safety. It is not an addressing mechanism. An executor reaches another executor only through endpoints it owns (K-C), never through an identity, so the Kernel has no reason to connect identities to private data.

## K5. Replay and history legality

$$\operatorname{Replay}(M_0,[\,])=M_0,\qquad \operatorname{Replay}(M_0,J\mathbin\|j)=\operatorname{ApplyPath}(\operatorname{Replay}(M_0,J),\varepsilon_j).$$

Replay re-applies the recorded steps. It never re-runs a computation or re-chooses a name or a decomposition.

**Legal history.** $\operatorname{LegalHistory}(J)$ holds when, for every record $j_i$:

1. there is an $a$ with $\operatorname{Exec}(\operatorname{Replay}(M_0,J_{<i}),a,\varepsilon_{j_i},\operatorname{Replay}(M_0,J_{\le i}))$;
2. $\operatorname{Id}_{J_{<i}}(a)=\mathrm{cre}_{j_i}$;
3. generations do not decrease along $J$.

## K6. Restore

$$\frac{i\le|J|}{(M,J,\eta)\xrightarrow{\ \mathsf{restore}(i)\ }_K\bigl(\operatorname{Replay}(M_0,J_{\le i}),\ J_{\le i},\ \eta+1\bigr)}$$

- **What returns.** Restore returns the whole resource state, including private data, both payloads of every channel and ownership, to a committed boundary.
- **Generations.** Records of the prefix keep their generations, and later records get $\eta+1$. The generation never decreases, so references allocated on a discarded branch are distinguished from later ones.
- **Not a forward commit.** Restore is not a forward commit and not an $\mathsf M_5$ path.
- **No authorization in the Kernel.** Who may restore, and when, is not a Kernel concern.

$$\to_K^{\mathrm{all}}={\to_K^{\mathrm{commit}}}\cup{\to_K^{\mathrm{restore}}},\qquad \operatorname{Reach}(k)\iff k_0\to_K^{\mathrm{all}\,*}k.$$

## K7. Invariant

$\operatorname{Valid}_K(M,J,\eta)$ is the conjunction of:

1. $M$ is a valid $\mathsf M_5$ state.
2. $\operatorname{LegalHistory}(J)$ and $\operatorname{Replay}(M_0,J)=M$.
3. $\eta_j\le\eta$ for every record $j$.
4. $\operatorname{Id}_J$ is defined exactly on $A$ and is injective; $\operatorname{CId}_J$ is defined exactly on $L$ and is injective.

## K8. Theorems

Every theorem holds for every $\mathsf M_5$ instance and every valid $M_0$, unless stated otherwise. None mentions observation, proposals, rights or Workers.

The required results answer three questions: is execution legal, is history correct, is restoration safe.

| Required result | Theorems |
|---|---|
| Refinement | K-A2 |
| Initial validity | K-A1 |
| Preservation | K-S1 |
| Inter-commit stability | K-E1 |
| History correctness | K-D1, K-D2 |
| Identity safety | K-T1, K-D3 |

The others are lemmas toward these or corollaries of them: K-T2, K-T3, K-T3 provenance, K-T4, K-C, K-S2 and K-P. K-A3 is a derived property, proved only if it follows from the existing definitions. None of these is a prerequisite for completing the Kernel.

| ID | Statement |
|---|---|
| **A. Model and Foundation** | |
| K-A1 | $\operatorname{Valid}_K(k_0)$ for every valid $M_0$. |
| K-A2 (refinement) | $k\to_K^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$. |
| K-A3 (reverse refinement; derived, optional) | Not a correctness obligation: the Kernel is complete without it, and nothing is added to establish it. If $M\to_5^{*}M'$, then from $(M,J,\eta)$ there are commits reaching $(M',J',\eta)$: each $\mathsf M_5$ step is a one-step execution of its actor. |
| **T. Executions** | Let $\operatorname{Exec}(M,a,\varepsilon,M')$. |
| K-T1 (identity) | Every executor live at both $M$ and $M'$ keeps its $\operatorname{Id}$. Every channel live at both $M$ and $M'$ whose name no step of $\varepsilon$ allocates keeps its $\operatorname{CId}$: within one execution a channel may be closed and its name allocated again, and the name then denotes the new channel. Each executor or channel created by $\varepsilon$ gets the reference of its last allocating step. An executor name is not reused within an execution: only $a$ is removed, and it takes no step after $\mathsf{rede}$. |
| K-T2 (isolation) | For every $c\in A\setminus\{a\}$: $c\in A'$ and $\Gamma'(c)=\Gamma(c)$. |
| K-T3 (creation) | Every executor of $A'\setminus A$ was spawned by a step of $\varepsilon$. Provenance: in every reachable state, every live executor is a genesis executor or was spawned by the step its $\operatorname{Id}$ names. |
| K-T4 (removal) | $A\setminus A'\subseteq\{a\}$, and a channel live at $M$ and not at $M'$ had both ends owned by $a$ at $M$. That $a$ owned no endpoint at its $\mathsf{rede}$ step, and that both payloads were empty when the channel was removed, are the premises of those steps (K2), not part of this theorem. |
| K-C (capability) | That every step uses only endpoints its actor owns at that step is a premise of the step (K2). For $c\ne a$, every endpoint in $O'_c\setminus O_c$ is one of: $c$'s end of a channel that $\varepsilon$ created with $c$ (Spawn of $c$, or Duplicate along a channel joining $a$ and $c$); or an endpoint that $\varepsilon$ transferred along a channel joining $a$ and $c$. |
| **K-E1 (view monotonicity)** | For every $c\in A\setminus\{a\}$: $\Gamma'(c)=\Gamma(c)$; $O_c\subseteq O'_c$; for every $p\in O_c$, $\operatorname{CId}'(p.\mathrm{chan})=\operatorname{CId}(p.\mathrm{chan})$ and $h'(\bar p)=h(\bar p)+w_p$ for some $w_p$. If $c$ owns both ends of a channel at $M$, both payloads are unchanged. |
| **S. Invariant** | |
| K-S1 (preservation) | $\operatorname{Valid}_K$ is preserved by commit and by restore. |
| K-S2 (safety) | $\operatorname{Reach}(k)\Rightarrow\operatorname{Valid}_K(k)$. |
| **D. History and recovery** | |
| K-D1 (replay) | $\operatorname{Reach}(M,J,\eta)\Rightarrow\operatorname{LegalHistory}(J)\land\operatorname{Replay}(M_0,J)=M$. |
| K-D2 (prefix recovery) | A restore yields $\operatorname{Valid}_K$, a legal prefix, and exactly the state committed at that boundary. |
| K-D3 (reference safety) | In every reachable state, a resolved reference $\mathrm{at}(g,i,n)$ denotes what step $n$ of record $i$ created, and record $i$ has generation $g$. Along any run from a reachable state, including restores and name reuse, a record index and a generation determine the record: if $k\to_K^{*}k'$ and both journals have a record at index $i$ of the same generation, it is the same record. Hence a reference resolved in two states of a run denotes the same allocation, and distinct allocations never share a reference. |
| **P. Restriction** | |
| K-P | If a higher layer restricts commits to a subrelation ${\to'}\subseteq{\to_K^{\mathrm{commit}}}$, every state it reaches is $\operatorname{Reach}$-able, so K-S, K-D and every per-execution statement hold for it. Existence results (K-A1, K-A3) do not carry over: the restriction may forbid the execution. |

### Proof notes

- **Per step, then lifted.** K-T2, K-T4, K-C and K-E1 are proved for each step whose actor is $a$, then lifted to executions by induction.
- **K-E1 per step.**
  - Only $\mathsf{comp}$, $\mathsf{write}$ and $\mathsf{read}$ change $\Gamma$, and only the actor's.
  - Only $o(p)$ moves $p$.
  - Only the owner of both ends removes a channel.
  - Only $o(p)=c$ reads $h(\bar p)$.
  - A channel $c$ owns at both ends is written and read only by $c$.
- **K-T1 and K-D3.** They follow from the definition of $\operatorname{Id}$ and $\operatorname{CId}$ by replay, and from freshness in the source state of each allocating step.
- **K-A3.** It needs only $\operatorname{act}$ to be live on a legal step.

## K9. Sufficiency and minimality

Each definition the Kernel adds, and why it is needed:

| Definition | Needed for | New state or derived? |
|---|---|---|
| Actor | single-executor executions | derived from the step and the state |
| Execution | the atomic unit | a predicate on $\mathsf M_5$ paths |
| Commit and record | atomicity; history explains every state | the record is the execution itself |
| Journal $J$ | replay, restore, identity | new state, the purpose of the layer |
| Generation $\eta$ | distinguishing references across restores (K-D3) | new state, one number |
| References and $\operatorname{Id}$, $\operatorname{CId}$ | identity across name reuse; resolution | derived from $J$ |
| Restore | the purpose of the layer | a relation, not a forward commit |

What the Kernel does not do:

- **It restricts nothing.** There is no restriction beyond $\mathsf M_5$ legality and one actor per commit, and K-A3, if proved, shows that no $\mathsf M_5$ behaviour is lost.
- **It adds no restriction for higher layers.** None is placed on data, types, creation, termination, recipients or commit size.
- **Identity is not given to executors.** Interaction goes through owned endpoints, and private data are the executor's own computation data. The three are not linked: no reference substitution, no rule on how commits are split.

## K10. Lean plan

| Stage | Work |
|---|---|
| K-L1 | Replace the earlier Kernel and Engine code: keep `Witness`; the rest stays in Git history at `4ff51d2` |
| K-L2 | Definitions on `Witness`: actor, `Exec`, records, references, $\operatorname{Id}$ and $\operatorname{CId}$ by replay, `Replay`, `LegalHistory`, commit, restore, `Reach`, $\operatorname{Valid}_K$; the statements of K8 as propositions |
| K-L3 | Per-step lemmas and their lifting: K-T1–T4, K-C, K-E1 |
| K-L4 | K-S1, K-S2, K-D1–D3, K-A1, K-A2, K-P; K-A3 only if it follows without additions |
| K-L5 | A concrete run (`Kernel/Run.lean`): genesis; one execution that spawns, duplicates, computes and writes; a read and a transfer in one execution; close and reuse of a channel name; restore; reuse of the name in the next generation; leave. Every state is $\operatorname{Valid}_K$, the name carries three references, and the discarded one never resolves again |
| K-L6 | Axiom audit, `leanchecker`, README |

Each stage ends with the gates of `CLAUDE.md`. K-L1 to K-L5 are done (`lean/Entelia/Kernel/`, proofs in `Kernel/Proofs/`, the run in `Kernel/Run.lean`): every theorem of K8 is proved except the optional K-A3. K-S1 and K-D2 assume a valid $M_0$, as every theorem here does: a restore to the empty prefix returns to $M_0$.

## K11. Review

The final review of the Kernel, against its purpose.

| Check | Result |
|---|---|
| Every primitive step is exactly an $\mathsf M_5$ step | `LegalStep` restates the premises of the eight `RawStep5` rules, and `apply` their effects. `legalStep_rawStep5` proves that each legal concrete step is the corresponding `RawStep5` step. No operation kind is added. |
| Every commit refines a legal $\mathsf M_5$ path | K-A2. |
| The required theorems are proved, under the intended assumptions | K-A1, K-A2, K-S1, K-E1, K-D1, K-D2, K-T1, K-D3, with the lemmas K-T2–T4, K-T3 provenance, K-C, K-S2 and K-P. The only assumption is a valid $M_0$, where the statement needs it (K-A1, K-S1, K-S2, K-D1–D3). Axioms: `propext` and `Quot.sound`. K-A3 is optional and not proved. |
| Replay, restore and allocation identity are correct | K-D1, K-D2, K-T1 and K-D3, and the run. |
| No unnecessary definition or restriction | Each definition is used by a commit, a restore, $\operatorname{Valid}_K$ or a required theorem. Removed in review: the per-executor history projection, and `Live` and `Chan` in Lean, which are notation for $\operatorname{Id}_J(a)=\mathrm{cre}$ and $\operatorname{CId}_J(e)=r$. Nothing restricts $\mathsf M_5$ beyond one actor per commit. `kernelCommits` serves only the optional K-A3 statement. |
| The run exercises the semantics without new requirements | `Kernel/Run.lean` uses only the definitions above, with $\ell$ an increment on $\mathbb N$. |

Statement corrections made while proving: K-T1, where a channel name can be closed and reallocated within one execution; K-S1 and K-D2, which were missing the valid-$M_0$ assumption; K-D3, which now states reuse safety across restores.

The Kernel is complete. Like the Foundation, it changes only for a demonstrated deficiency, never to simplify Engine proofs.

