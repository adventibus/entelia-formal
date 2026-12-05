# Entelia — Atomic Execution Machine (AEM)

**Mathematical specification draft, rewritten 2026-12-05** · Depends on the verified Capability Channel Machine $\mathsf M_5$ ([`foundations.md`](foundations.md), `lean/Entelia/Foundation/`). Rationale: [`redesign.md`](redesign.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

The earlier AEM, with thirteen result kinds, is in the Git history at `4ff51d2`. The Lean definitions of this specification are in `lean/Entelia/Atomic/` (A10).

## A0. Purpose

**Problem.** How does the machine execute? In $\mathsf M_5$ a single operation is the unit of change. The AEM makes the **execution** of an executor the unit: a finite legal sequence of one executor's operations, applied atomically. It is the synchronous reference machine: logically one executor runs at a time, and an execution is computed from and applied to the same state.

$$\mathsf{AEM}=\mathsf M_5+\mathsf{AtomicExecution}+\mathsf{History}.$$

The journal is supporting structure, not the purpose. It records the executions that occur, and it is the basis of replay, restore, allocation identity, and the DEM's exact arrivals.

| Question | State |
|---|---|
| What is one execution? | defined (A2) |
| How is it applied? | defined: atomic commit (A3) |
| How are executions recorded and restored? | defined (A3–A6) |
| When does an executor's execution occur, and how does one execution affect which executors must execute next? | proposed (A12), awaiting decisions |

**Inherited unchanged.** One $\mathsf M_5$ instance $(U,E,C,\ell)$: occurrence labels, channel names, a commutative monoid of payloads, and one computation relation. Also inherited: its states, its rules and their legality, and its proved properties. The resource state space is the same:

$$D_A=D_5,\qquad {\to_A}\subseteq{\to_5^{*}}.$$

**Added.**

- Executions: finite legal paths of one executor's steps.
- Commit: one execution applied atomically.
- The journal, the restore generation, replay and prefix restore.
- References to allocations.
- Executor and channel identity derived from the journal.

**Not in the AEM.** Interpretation of executor data, observation, execution rights and durability. Anything else not listed above is not in the AEM either.

"Robust" here is logical:

- every execution is atomic;
- the journal explains every state;
- any committed prefix can be restored.

Survival of physical failures is the DEM's durability.

## A1. Foundation interface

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
- **Receive** moves data from the incoming resource of an endpoint $a$ owns into $a$'s private resource. It is a transfer of data, not observation; the AEM has no notion of observation.
- **Recipients.** A Send or a Transfer along $q$ reaches whoever owns $\bar q$ at that step. The AEM never names a recipient executor.

## A2. Execution

**Definition (execution).** An execution of $a$ from $M$ to $M'$ is a finite sequence $\varepsilon=(t_1,\ldots,t_n)$, $n\ge1$, such that, with $M_0=M$ and $M_i=\operatorname{Apply}(M_{i-1},t_i)$:

1. $\operatorname{LegalStep}(M_{i-1},t_i)$ for every $i$;
2. $\operatorname{act}(M_{i-1},t_i)=a$ for every $i$;
3. $M'=M_n$.

Write $\operatorname{Exec}(M,a,\varepsilon,M')$.

Nothing else is required. $M$ and $M'$ are valid $\mathsf M_5$ states because each step is legal. The states $M_1,\ldots,M_{n-1}$ are not commit boundaries: no other execution starts from them, and the journal never shows them. A step is checked in the state just before it, so the number, kinds and order of steps are free.

### A2.1 What follows without further rules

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

### A2.2 One actor

An $\mathsf M_5$ path may interleave actors. The AEM does not take such a path as one execution, for two reasons:

- **Asynchrony.** A Send changes a resource the receiver can read, but does not run the receiver. Folding the receiver's Receive into the sender's execution would make the two one joint actor.
- **Isolation.** A-T2 below holds because of this rule.

A transaction over several executors would be a separate model. None is defined.

### A2.3 Granularity

$\operatorname{Exec}(M,a,t_1t_2t_3t_4,M')$ committed once, and the same steps committed as $t_1t_2$ then $t_3t_4$, are both legal. They differ in what others can see in between, and in where a restore can stop. Choosing between them belongs to the executor's program, not to the AEM.

### A2.4 Former kinds as executions

| Pattern | Steps of one executor |
|---|---|
| ordinary step | read*; comp; write* |
| create and connect | read*; comp; spawn; [dup]; xfer*; comp; write* |
| binding by an intermediary $a$ with $a\sim_p c$, $a\sim_q d$ | dup along $p$; xfer of the new endpoint along $q$ |
| close | read both directions; comp; redc |
| leave | xfer of the last endpoint along itself to its peer; rede |

Their atomicity comes from the commit, not from a kind.

## A3. AEM state and commit

$$k=(M,J,\eta).$$

- $M$ is an $\mathsf M_5$ state.
- $J$ is the journal, a list of records.
- $\eta\in\mathbb N$ is the restore generation.

A record is $j=(\eta_j,\mathrm{cre}_j,\varepsilon_j)$: its generation, its actor's identity (A4) and its concrete steps. Its index is its position in $J$, counted from 1.

**Initial state.** $k_0=(M_0,[\,],0)$ for a valid $\mathsf M_5$ state $M_0$. It is a parameter: any valid state.

**Commit.**

$$\frac{\operatorname{Exec}(M,a,\varepsilon,M')}{(M,J,\eta)\xrightarrow{\ a,\varepsilon\ }_A\bigl(M',\ J\mathbin\|(\eta,\operatorname{Id}_J(a),\varepsilon),\ \eta\bigr)}$$

Rules that follow from this definition:

- **One record per commit.** Every commit appends exactly one record, and every record is one commit. No state change happens without its record.
- **Logical atomicity.** No AEM state lies between the source and the target of a commit. This is definitional.
- **Failure is not a transition.** A sequence that is not an execution changes nothing.

**Freshness.** Each Spawn or Duplicate picks names absent from the state just before that step. Names may be reused after a reduction. Identity never relies on names (A4).

## A4. References and identity

### A4.1 References

References are positions in the history, with one type for executors and one for channels:

$$\mathit{Cre}::=\mathsf{gen}(a)\mid\mathsf{at}(\eta,i,n),\qquad \mathit{Ref}_E::=\mathsf{gen}(e)\mid\mathsf{at}(\eta,i,n).$$

- **Genesis.** $\mathsf{gen}(a)$ for $a\in A_{M_0}$, and $\mathsf{gen}(e)$ for $e\in L_{M_0}$.
- **Allocation.** $\mathsf{at}(\eta,i,n)$ names what step $n$ of record $i$, of generation $\eta$, allocated:
  - a $\mathsf{spawn}$ allocates an executor reference and a channel reference with the same triple;
  - a $\mathsf{dup}$ allocates a channel reference.

  The two types keep the two allocations of one Spawn apart.

### A4.2 Identity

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

**Purpose of identity.** Identity serves lifecycle tracking, replay and reference safety. It is not an addressing mechanism. An executor reaches another executor only through endpoints it owns (A-C), never through an identity, so the AEM has no reason to connect identities to private data.

## A5. Replay and history legality

$$\operatorname{Replay}(M_0,[\,])=M_0,\qquad \operatorname{Replay}(M_0,J\mathbin\|j)=\operatorname{ApplyPath}(\operatorname{Replay}(M_0,J),\varepsilon_j).$$

Replay re-applies the recorded steps. It never re-runs a computation or re-chooses a name or a decomposition.

**Legal history.** $\operatorname{LegalHistory}(J)$ holds when, for every record $j_i$:

1. there is an $a$ with $\operatorname{Exec}(\operatorname{Replay}(M_0,J_{<i}),a,\varepsilon_{j_i},\operatorname{Replay}(M_0,J_{\le i}))$;
2. $\operatorname{Id}_{J_{<i}}(a)=\mathrm{cre}_{j_i}$;
3. generations do not decrease along $J$.

## A6. Restore

$$\frac{i\le|J|}{(M,J,\eta)\xrightarrow{\ \mathsf{restore}(i)\ }_A\bigl(\operatorname{Replay}(M_0,J_{\le i}),\ J_{\le i},\ \eta+1\bigr)}$$

- **What returns.** Restore returns the whole resource state, including private data, both payloads of every channel and ownership, to a committed boundary.
- **Generations.** Records of the prefix keep their generations, and later records get $\eta+1$. The generation never decreases, so references allocated on a discarded branch are distinguished from later ones.
- **Not a forward commit.** Restore is not a forward commit and not an $\mathsf M_5$ path.
- **No authorization in the AEM.** Who may restore, and when, is not an AEM concern.

$$\to_A^{\mathrm{all}}={\to_A^{\mathrm{commit}}}\cup{\to_A^{\mathrm{restore}}},\qquad \operatorname{Reach}(k)\iff k_0\to_A^{\mathrm{all}\,*}k.$$

## A7. Invariant

$\operatorname{Valid}_A(M,J,\eta)$ is the conjunction of:

1. $M$ is a valid $\mathsf M_5$ state.
2. $\operatorname{LegalHistory}(J)$ and $\operatorname{Replay}(M_0,J)=M$.
3. $\eta_j\le\eta$ for every record $j$.
4. $\operatorname{Id}_J$ is defined exactly on $A$ and is injective; $\operatorname{CId}_J$ is defined exactly on $L$ and is injective.

## A8. Theorems

Every theorem holds for every $\mathsf M_5$ instance and every valid $M_0$, unless stated otherwise. None mentions observation, proposals, rights or Workers.

The required results answer three questions: is execution legal, is history correct, is restoration safe.

| Required result | Theorems |
|---|---|
| Refinement | A-A2 |
| Initial validity | A-A1 |
| Preservation | A-S1 |
| Inter-commit stability | A-D1 |
| History correctness | A-D1, A-D2 |
| Identity safety | A-T1, A-D3 |

The others are lemmas toward these or corollaries of them: A-T2, A-T3, A-T3 provenance, A-T4, A-C, A-S2 and A-P. A-A3 is a derived property, proved only if it follows from the existing definitions. None of these is a prerequisite for completing the AEM.

| ID | Statement |
|---|---|
| **A. Model and Foundation** | |
| A-A1 | $\operatorname{Valid}_A(k_0)$ for every valid $M_0$. |
| A-A2 (refinement) | $k\to_A^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$. |
| A-A3 (reverse refinement; derived, optional) | Not a correctness obligation: the AEM is complete without it, and nothing is added to establish it. If $M\to_5^{*}M'$, then from $(M,J,\eta)$ there are commits reaching $(M',J',\eta)$: each $\mathsf M_5$ step is a one-step execution of its actor. |
| **T. Executions** | Let $\operatorname{Exec}(M,a,\varepsilon,M')$. |
| A-T1 (identity) | Every executor live at both $M$ and $M'$ keeps its $\operatorname{Id}$. Every channel live at both $M$ and $M'$ whose name no step of $\varepsilon$ allocates keeps its $\operatorname{CId}$: within one execution a channel may be closed and its name allocated again, and the name then denotes the new channel. Each executor or channel created by $\varepsilon$ gets the reference of its last allocating step. An executor name is not reused within an execution: only $a$ is removed, and it takes no step after $\mathsf{rede}$. |
| A-T2 (isolation) | For every $c\in A\setminus\{a\}$: $c\in A'$ and $\Gamma'(c)=\Gamma(c)$. |
| A-T3 (creation) | Every executor of $A'\setminus A$ was spawned by a step of $\varepsilon$. Provenance: in every reachable state, every live executor is a genesis executor or was spawned by the step its $\operatorname{Id}$ names. |
| A-T4 (removal) | $A\setminus A'\subseteq\{a\}$, and a channel live at $M$ and not at $M'$ had both ends owned by $a$ at $M$. That $a$ owned no endpoint at its $\mathsf{rede}$ step, and that both payloads were empty when the channel was removed, are the premises of those steps (A2), not part of this theorem. |
| A-C (capability) | That every step uses only endpoints its actor owns at that step is a premise of the step (A2). For $c\ne a$, every endpoint in $O'_c\setminus O_c$ is one of: $c$'s end of a channel that $\varepsilon$ created with $c$ (Spawn of $c$, or Duplicate along a channel joining $a$ and $c$); or an endpoint that $\varepsilon$ transferred along a channel joining $a$ and $c$. |
| **A-D1 (view monotonicity)** | For every $c\in A\setminus\{a\}$: $\Gamma'(c)=\Gamma(c)$; $O_c\subseteq O'_c$; for every $p\in O_c$, $\operatorname{CId}'(p.\mathrm{chan})=\operatorname{CId}(p.\mathrm{chan})$ and $h'(\bar p)=h(\bar p)+w_p$ for some $w_p$. If $c$ owns both ends of a channel at $M$, both payloads are unchanged. |
| **S. Invariant** | |
| A-S1 (preservation) | $\operatorname{Valid}_A$ is preserved by commit and by restore. |
| A-S2 (safety) | $\operatorname{Reach}(k)\Rightarrow\operatorname{Valid}_A(k)$. |
| **D. History and recovery** | |
| A-D1 (replay) | $\operatorname{Reach}(M,J,\eta)\Rightarrow\operatorname{LegalHistory}(J)\land\operatorname{Replay}(M_0,J)=M$. |
| A-D2 (prefix recovery) | A restore yields $\operatorname{Valid}_A$, a legal prefix, and exactly the state committed at that boundary. |
| A-D3 (reference safety) | In every reachable state, a resolved reference $\mathrm{at}(g,i,n)$ denotes what step $n$ of record $i$ created, and record $i$ has generation $g$. Along any run from a reachable state, including restores and name reuse, a record index and a generation determine the record: if $k\to_A^{*}k'$ and both journals have a record at index $i$ of the same generation, it is the same record. Hence a reference resolved in two states of a run denotes the same allocation, and distinct allocations never share a reference. |
| **P. Restriction** | |
| A-P | If a higher model restricts commits to a subrelation ${\to'}\subseteq{\to_A^{\mathrm{commit}}}$, every state it reaches is $\operatorname{Reach}$-able, so A-S, A-D and every per-execution statement hold for it. Existence results (A-A1, A-A3) do not carry over: the restriction may forbid the execution. |

### Proof notes

- **Per step, then lifted.** A-T2, A-T4, A-C and A-D1 are proved for each step whose actor is $a$, then lifted to executions by induction.
- **A-D1 per step.**
  - Only $\mathsf{comp}$, $\mathsf{write}$ and $\mathsf{read}$ change $\Gamma$, and only the actor's.
  - Only $o(p)$ moves $p$.
  - Only the owner of both ends removes a channel.
  - Only $o(p)=c$ reads $h(\bar p)$.
  - A channel $c$ owns at both ends is written and read only by $c$.
- **A-T1 and A-D3.** They follow from the definition of $\operatorname{Id}$ and $\operatorname{CId}$ by replay, and from freshness in the source state of each allocating step.
- **A-A3.** It needs only $\operatorname{act}$ to be live on a legal step.

## A9. Sufficiency and minimality

Each definition the AEM adds, and why it is needed:

| Definition | Needed for | New state or derived? |
|---|---|---|
| Actor | single-executor executions | derived from the step and the state |
| Execution | the atomic unit | a predicate on $\mathsf M_5$ paths |
| Commit and record | atomicity; history explains every state | the record is the execution itself |
| Journal $J$ | replay, restore, identity | new state, the purpose of the model |
| Generation $\eta$ | distinguishing references across restores (A-D3) | new state, one number |
| References and $\operatorname{Id}$, $\operatorname{CId}$ | identity across name reuse; resolution | derived from $J$ |
| Restore | the purpose of the model | a relation, not a forward commit |

What the AEM does not do:

- **It restricts nothing.** There is no restriction beyond $\mathsf M_5$ legality and one actor per commit, and A-A3, if proved, shows that no $\mathsf M_5$ behaviour is lost.
- **It adds no restriction for higher models.** None is placed on data, types, creation, termination, recipients or commit size.
- **Identity is not given to executors.** Interaction goes through owned endpoints, and private data are the executor's own computation data. The three are not linked: no reference substitution, no rule on how commits are split.

## A10. Lean plan

| Stage | Work |
|---|---|
| A-L1 | Replace the earlier AEM and DEM code: keep `Witness`; the rest stays in Git history at `4ff51d2` |
| A-L2 | Definitions on `Witness`: actor, `Exec`, records, references, $\operatorname{Id}$ and $\operatorname{CId}$ by replay, `Replay`, `LegalHistory`, commit, restore, `Reach`, $\operatorname{Valid}_A$; the statements of A8 as propositions |
| A-L3 | Per-step lemmas and their lifting: A-T1–T4, A-C, A-D1 |
| A-L4 | A-S1, A-S2, A-D1–D3, A-A1, A-A2, A-P; A-A3 only if it follows without additions |
| A-L5 | A concrete run (`Atomic/Run.lean`): genesis; one execution that spawns, duplicates, computes and writes; a read and a transfer in one execution; close and reuse of a channel name; restore; reuse of the name in the next generation; leave. Every state is $\operatorname{Valid}_A$, the name carries three references, and the discarded one never resolves again |
| A-L6 | Axiom audit, `leanchecker`, README |

Each stage ends with the gates of `CLAUDE.md`. A-L1 to A-L5 are done (`lean/Entelia/Atomic/`, proofs in `Atomic/Proofs/`, the run in `Atomic/Run.lean`): every theorem of A8 is proved except the optional A-A3. A-S1 and A-D2 assume a valid $M_0$, as every theorem here does: a restore to the empty prefix returns to $M_0$.

## A11. Review

The final review of the AEM, against its purpose.

| Check | Result |
|---|---|
| Every primitive step is exactly an $\mathsf M_5$ step | `LegalStep` restates the premises of the eight `RawStep5` rules, and `apply` their effects. `legalStep_rawStep5` proves that each legal concrete step is the corresponding `RawStep5` step. No operation kind is added. |
| Every commit refines a legal $\mathsf M_5$ path | A-A2. |
| The required theorems are proved, under the intended assumptions | A-A1, A-A2, A-S1, A-D1, A-D1, A-D2, A-T1, A-D3, with the lemmas A-T2–T4, A-T3 provenance, A-C, A-S2 and A-P. The only assumption is a valid $M_0$, where the statement needs it (A-A1, A-S1, A-S2, A-D1–D3). Axioms: `propext` and `Quot.sound`. A-A3 is optional and not proved. |
| Replay, restore and allocation identity are correct | A-D1, A-D2, A-T1 and A-D3, and the run. |
| No unnecessary definition or restriction | Each definition is used by a commit, a restore, $\operatorname{Valid}_A$ or a required theorem. Removed in review: the per-executor history projection, and `Live` and `Chan` in Lean, which are notation for $\operatorname{Id}_J(a)=\mathrm{cre}$ and $\operatorname{CId}_J(e)=r$. Nothing restricts $\mathsf M_5$ beyond one actor per commit. `atomicCommits` serves only the optional A-A3 statement. |
| The run exercises the semantics without new requirements | `Atomic/Run.lean` uses only the definitions above, with $\ell$ an increment on $\mathbb N$. |

Statement corrections made while proving: A-T1, where a channel name can be closed and reallocated within one execution; A-S1 and A-D2, which were missing the valid-$M_0$ assumption; A-D3, which now states reuse safety across restores.

The AEM is complete. Like the Foundation, it changes only for a demonstrated deficiency, never to simplify DEM proofs.

## A12. When executions occur (proposed, awaiting decisions)

The AEM defines an execution and how it is applied. It does not define when an executor's execution occurs. This section is a proposal: nothing in it is adopted, and the Lean is unchanged (an execution still has $n\ge1$).

Write $V_a=(d_a,O_a,(h(\bar p))_{p\in O_a})$ for $a$'s observable state: what its program depends on (D-O).

**Three notions, kept apart.**

| Notion | Meaning | Read from |
|---|---|---|
| opportunity | $a$ executes on the current state: a record $(a,w)$, possibly with $w=()$ | the journal |
| change | $V_a$ now differs from $V_a$ at the state on which $a$ last settled | the state and the journal |
| settled: the execution for the current state is complete | $a$'s last record since its allocation is empty, and $V_a$ is unchanged since that record | the state and the journal |

An opportunity is not completion: an executor may execute on a state and still have more to do on it, or on the state its execution produced.

**Proposed definitions.**

- **Permission**, unchanged: $\operatorname{Ready}(a)=\operatorname{Live}(a)$. Any live executor may execute any legal execution, settled or not.
- **Empty execution:** an execution may have $n=0$. $(a,())$ is legal for every live $a$; it is applied as $M\to M$ and its record is appended.
- **Settled:** at $k=(M,J,\eta)$, $\operatorname{Settled}(a)$ holds when $a$'s last record in $J$ since its allocation is $(a,())$ at position $i$, and $V_a$ at $M$ equals $V_a$ at $\operatorname{Replay}(M_0,J[{:}i])$.
- **Obligation:** $\operatorname{Pending}(a)\iff\operatorname{Live}(a)\wedge\neg\operatorname{Settled}(a)$.

**Own changes.** Only an empty execution settles. A non-empty execution leaves its executor pending, whether or not it changed its own $V_a$. In $a[s_0]\to a[s_1]\to a[s_2]$, after the first commit $a$ is pending and must be given another opportunity. It is settled when it executes $()$ on a state.

The reason is in the AEM, not the DEM. A program may be nondeterministic. That $a$ ran on $V$ and chose $w$ does not mean it has nothing more to do on $V$, or on the result. The program says that only by the empty execution. This is intended, and it is stronger than settling by an unchanged $V_a$: under that alternative a non-empty execution that leaves $V_a$ unchanged would settle $a$ although its program may still have more to do on $V_a$.

**Others' changes, by values.** For $b\ne a$, an execution of $a$ adds no record of $b$, so it affects $\operatorname{Settled}(b)$ only through $V_b$: $b$ is settled after it exactly when $b$'s last record is $(b,())$ at some $i$ and $V_b$ equals its value at $i$. $V_b$ changes only by a write toward $b$, an endpoint transferred or duplicated to $b$, or $b$'s creation (A-E1, A-C).
- A write that leaves $V_b$ unchanged does not unsettle $b$: in a non-cancellative $C$, $y+x=y$ with $x\ne0$ is possible.
- A change and a change back, $V_0\to V_1\to V_0$, leave $b$ settled again at $V_0$. The intermediate value need not be executed on: by D-O the program depends only on $V_b$.

**Restore.** $\operatorname{Pending}$ is a function of $(M,J)$, so after a restore it is computed from the kept prefix, with no special rule. An executor whose settling record was discarded is pending, unless an earlier record in the prefix settles it.

**External triggers are outside.** An executor that reacts to the external world is not made pending by any model state.
- External input is nondeterminism of its program (SEM S6). Reacting to it is the boundary Worker's responsibility.
- Being permitted ($\operatorname{Ready}=\operatorname{Live}$), such an executor may execute at any time.

**One record kind.** The empty execution is recorded like every other execution. $(a,())$ is the $n=0$ case of a legal sequence of one actor's steps, told apart by $w=()$, not by a kind (rule 6). The alternatives:
- **No record.** "$a$ settled on this state" would leave no trace, so $\operatorname{Pending}$ would not be derivable from the journal. A restarted implementation would need other persisted state for it.
- **A separate "decline" kind.** A new kind for what the empty sequence already expresses.

**Rule 2, the empty execution.**
- **Why necessary:** without it, "the execution for this state is complete" cannot be stated. The obligation would then never end, and it would not be derivable from the journal.
- **Why this model:** it concerns the unit of execution, independent of distribution.
- **Why not derived:** the journal records only non-empty executions, and settling changes no state.
- **What it excludes:** nothing. It adds records that allocate nothing and that replay and identities ignore. The definition of execution changes from $n\ge1$ to $n\ge0$, so the AEM proofs are re-checked. A-A2 holds with the empty path.

**Rule 2, $\operatorname{Settled}$ and $\operatorname{Pending}$.**
- **Why necessary:** when executions occur is part of the AEM's purpose. Without an obligation, an executor whose state changed may never execute again, and the DEM has no execution semantics to preserve.
- **Why this model:** they are defined from the AEM state and journal alone.
- **Why not derived:** no existing definition relates an executor to the states it has executed on.
- **What it excludes:** no state and no execution. They are predicates, and permission is unchanged.

**Proposed theorems,** from the definitions, A-E1 and A-C:
- **A-O1 (non-empty commit).** After $(a,w)$ with $w\ne()$, $a$ is pending if it is live. For $b\ne a$, $b$'s last record is unchanged, and $b$ is settled after the commit iff that record is $(b,())$ at some $i$ and $V_b$ after the commit equals $V_b$ at $i$. In particular a settled $b$ whose $V_b$ is unchanged stays settled, and a commit that returns $V_b$ to its value at $i$ settles $b$ again.
- **A-O2 (empty commit).** After $(a,())$, $a$ is settled, and no other executor's $\operatorname{Settled}$ changes, since $M$ is unchanged.

**Fairness is a contract.** That every pending executor is eventually given an opportunity is assumed, not proved: as a theorem it would restate its assumption. In a run, an executor that is pending and live from some point on executes at some later point. Whether it then settles is its program's choice: a program that never settles runs forever, and that is its semantics.

**Decisions needed.**
1. The obligation as AEM semantics, with the three notions. $\operatorname{Pending}=\operatorname{Live}\wedge\neg\operatorname{Settled}$, only an empty execution settles, and an executor's own non-empty execution leaves it pending.
2. The empty execution as a commit of the one record kind ($n\ge0$).
3. Activation fairness as an explicit contract.
