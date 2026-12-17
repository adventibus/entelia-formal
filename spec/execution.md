# Entelia — Execution Machine (EM)

**Mathematical specification** · Depends on the verified Capability Channel Machine $\mathsf M_5$ ([`foundations.md`](foundations.md), `lean/Entelia/Foundation/`). Rationale: [`../reports/2026-12-05-redesign-rationale.md`](../reports/2026-12-05-redesign-rationale.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

The Lean definitions of this specification are in `lean/Entelia/Execution/` ([the Lean formalization](#lean-formalization)).

## Purpose

**Problem.** How is the computation of a logical executor realized by a physical Worker? $\mathsf M_0$–$\mathsf M_5$ define which transitions of executors are possible. They do not say who computes a transition, when, or what happens when that computation fails. The Atomic Execution Model is the first model with a Worker. It defines how admissible computations of executors are realized by a Worker and applied to the machine, robustly against the Worker's behaviour and failure.

| | Executor | Worker |
|---|---|---|
| Exists in | the logical machine | the physical execution environment, abstracted |
| Role | the subject of computation | the realization of that computation |
| State | private data, endpoints, ownership | the temporary state of a running computation, not part of the machine |
| Lifetime | Spawn to termination | started, fails, is replaced |
| Identity | a logical identity derived from the journal | an interchangeable resource, with no identity in the model |

An executor exists without a Worker, and its committed state survives every Worker failure. A Worker is not modelled as a CPU or a process: it is a computing resource that may fail and be replaced.

The Atomic Execution Model is the synchronous reference machine: logically one Worker, and an execution is computed from and applied to the same committed state. Its unit is the **execution** of an executor: a finite legal sequence of one executor's operations, applied atomically.

$$\mathsf{EM}=\mathsf M_5+\mathsf{AtomicExecution}+\mathsf{History}+\mathsf{WorkerSemantics}.$$

The first three are defined and proved ([the interface to the Foundations](#foundation-interface) to [verification against the purpose](#verification-against-the-purpose)). The journal is supporting structure: it records the executions that occur, and it is the basis of replay, restore, allocation identity, and the Distributed Execution Model's exact arrivals. $\mathsf{WorkerSemantics}$ (execution opportunities, the outcomes of a Worker's computation, robustness, conditional progress) is specified in [Worker semantics](#worker-semantics) and formalized ([Worker semantics in Lean](#lean)). It changes no operation and no existing execution.

| Question | State |
|---|---|
| What is one execution? | defined ([executions](#execution)) |
| How is it applied? | defined: atomic commit ([state and commit](#atomic-execution-model-state-and-commit)) |
| How are executions recorded and restored? | defined ([state and commit](#atomic-execution-model-state-and-commit) to [restore](#restore)) |
| How does a Worker realize executions, robustly, and which executors must be given an opportunity? | defined and proved ([Worker semantics](#worker-semantics)) |

**Inherited unchanged.** One $\mathsf M_5$ instance $(U,E,C,\ell)$: executor names, channel names, a commutative monoid of payloads, and one computation relation. Also inherited: its states, its rules and their legality, and its proved properties. The resource state space is the same:

$$D_E=D_5,\qquad {\to_E}\subseteq{\to_5^{*}}.$$

**Added.**

- Executions: finite legal paths of one executor's steps.
- Commit: one execution applied atomically.
- The journal, the restore generation, replay and prefix restore.
- Executor and channel identities: allocations named by their position in the journal, and derived from it by replay.

**Not in the Atomic Execution Model.** Interpretation of executor data, observation, execution rights and durability. Anything else not listed above is not in the Atomic Execution Model either.

"Robust" here is logical:

- every execution is atomic;
- the journal explains every state;
- any committed prefix can be restored.

Survival of physical failures is the Distributed Execution Model's durability.

## Foundation interface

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

**Global steps.** A step $t$ fixes every choice of one $\mathsf M_5$ rule: names, decompositions and computation results. The steps, $\operatorname{Apply}(M,t)$ and $\operatorname{LegalStep}(M,t)$, are those of `GlobalStep.lean`, and $\operatorname{LegalStep}(M,t)\Rightarrow M\to_5\operatorname{Apply}(M,t)$ is proved (`legalStep_rawStep5`).

**Actor.** Each step has an actor, read from the state before it:

| Step | Rule | Legality (abridged) | Actor $\operatorname{act}(M,t)$ |
|---|---|---|---|
| $\mathsf{comp}(a,d')$ | 4.8 | $a\in A$, $\ell(\Gamma(a),d')$ | $a$ |
| $\mathsf{write}(p,d,v)$ | 4.9 | $\Gamma(o(p))=d+v$ | $o(p)$ |
| $\mathsf{read}(q,u,v)$ | 4.10 | $h(q)=u+v$ | $o(\bar q)$, the reader |
| $\mathsf{spawn}(a,c,v,e,\sigma)$ | 5.4 | $\Gamma(a)=d+v$, $c\notin A$, $e\notin L$ | $a$ |
| $\mathsf{dup}(a,c,q,f,\sigma)$ | 5.5 | $o(q)=a$, $o(\bar q)=c$ (possibly $c=a$), $f\notin L$ | $a$ |
| $\mathsf{xfer}(p,q,c)$ | 5.6 | $o(q)=o(p)$, $o(\bar q)=c$ (possibly $c=o(p)$) | $o(p)$ |
| $\mathsf{redc}(e)$ | 4.14 | $o(e^+)=o(e^-)$, both payloads $0$ | $o(e^+)$ |
| $\mathsf{rede}(a)$ | 4.15 | $a\in A$, $O_a=\varnothing$ | $a$ |

The actor is not new state. It is determined by the step and the state, and on a legal step it is a live executor.

- **Send** writes from $a$'s private resource to an endpoint it owns.
- **Receive** moves data from the incoming resource of an endpoint $a$ owns into $a$'s private resource. It is a transfer of data, not observation; the Atomic Execution Model has no notion of observation.
- **Recipients.** A Send or a Transfer along $q$ reaches whoever owns $\bar q$ at that step. The Atomic Execution Model never names a recipient executor.

## Execution

**Definition (execution).** An execution of $a$ from $M$ to $M'$ is a finite sequence $\varepsilon=(t_1,\ldots,t_n)$, $n\ge1$, such that, with $M_0=M$ and $M_i=\operatorname{Apply}(M_{i-1},t_i)$:

1. $\operatorname{LegalStep}(M_{i-1},t_i)$ for every $i$;
2. $\operatorname{act}(M_{i-1},t_i)=a$ for every $i$;
3. $M'=M_n$.

Write $\operatorname{Exec}(M,a,\varepsilon,M')$.

Nothing else is required. $M$ and $M'$ are valid $\mathsf M_5$ states because each step is legal. The states $M_1,\ldots,M_{n-1}$ are not commit boundaries: no other execution starts from them, and the journal never shows them. A step is checked in the state just before it, so the number, kinds and order of steps are free.

### What follows without further rules

| Situation | Result | Reason |
|---|---|---|
| Transfer of $p$, then a Send on $p$ | rejected | the write's actor is the new owner |
| Spawn of $c$, then a step of $c$ | rejected | another actor |
| Terminate, then any step | rejected | $a$ is no longer live, so it cannot be an actor |
| A step by another executor | rejected | condition 2 |
| Data for a Spawn | must be in $a$'s private resource at that step (rule 5.4) | preparing it and removing the copy are Computes of the same execution |
| Several structural steps (Spawns, Duplicates, Transfers, Closes) | allowed | each legal in turn |
| Receive of data the same execution sent on a channel it owns at both ends | allowed | legality is checked in the running state |

An execution cannot span two lifecycles of an executor name. After $\mathsf{rede}(a)$, $a$ is not live, so no later step of the execution can have actor $a$.

### One actor

An $\mathsf M_5$ path may interleave actors. The Atomic Execution Model does not take such a path as one execution, for two reasons:

- **Asynchrony.** A Send changes a resource the receiver can read, but does not run the receiver. Folding the receiver's Receive into the sender's execution would make the two one joint actor.
- **Isolation.** [isolation of executions](#isolation-of-executions) below holds because of this rule.

A transaction over several executors would be a separate model. None is defined.

### Granularity

$\operatorname{Exec}(M,a,t_1t_2t_3t_4,M')$ committed once, and the same steps committed as $t_1t_2$ then $t_3t_4$, are both legal. They differ in what others can see in between, and in where a restore can stop. Choosing between them belongs to the executor's program, not to the Atomic Execution Model.

### Common patterns as executions

| Pattern | Steps of one executor |
|---|---|
| ordinary step | read*; comp; write* |
| create and connect | read*; comp; spawn; [dup]; xfer*; comp; write* |
| binding by an intermediary $a$ with $a\sim_p c$, $a\sim_q d$ | dup along $p$; xfer of the new endpoint along $q$ |
| close | read both directions; comp; redc |
| leave | xfer of the last endpoint along itself to its peer; rede |

Their atomicity comes from the commit, not from a kind.

## Atomic Execution Model state and commit

$$k=(M,J,\eta).$$

- $M$ is an $\mathsf M_5$ state.
- $J$ is the journal, a list of records.
- $\eta\in\mathbb N$ is the restore generation.

A record is $j=(\eta_j,\mathrm{cre}_j,\varepsilon_j)$: its generation, its actor's identity ([identities](#identities)) and its global steps. An empty record also names the context it declares, $\bar V_j$ ([executability](#executable)). Its index is its position in $J$, counted from 1.

**Initial state.** $k_0=(M_0,[\,],0)$ for a valid $\mathsf M_5$ state $M_0$. It is a parameter: any valid state.

**Commit.**

$$\frac{\operatorname{Exec}(M,a,\varepsilon,M')}{(M,J,\eta)\xrightarrow{\ a,\varepsilon\ }_E\bigl(M',\ J\mathbin\|(\eta,\operatorname{Id}_J(a),\varepsilon),\ \eta\bigr)}$$

Rules that follow from this definition:

- **One record per commit.** Every commit appends exactly one record, and every record is one commit. No state change happens without its record.
- **Logical atomicity.** No Atomic Execution Model state lies between the source and the target of a commit. This is definitional.
- **Failure is not a transition.** A sequence that is not an execution changes nothing.

**Freshness.** Each Spawn or Duplicate picks names absent from the state just before that step. Names may be reused after a reduction. Identity never relies on names ([identities](#identities)).

## Identities

### Allocation identities

Identities are positions in the history, with one type for executors and one for channels:

$$\mathit{Cre}::=\mathsf{gen}(a)\mid\mathsf{at}(\eta,i,n),\qquad \mathit{Cre}_E::=\mathsf{gen}(e)\mid\mathsf{at}(\eta,i,n).$$

- **Genesis.** $\mathsf{gen}(a)$ for $a\in A_{M_0}$, and $\mathsf{gen}(e)$ for $e\in L_{M_0}$.
- **Allocation.** $\mathsf{at}(\eta,i,n)$ names what step $n$ of record $i$, of generation $\eta$, allocated:
  - a $\mathsf{spawn}$ allocates an executor identity and a channel identity with the same triple;
  - a $\mathsf{dup}$ allocates a channel identity.

  The two types keep the two allocations of one Spawn apart.

### Identity

Replay along the journal computes two partial maps:

$$\operatorname{Id}_J:A\rightharpoonup\mathit{Cre},\qquad \operatorname{CId}_J:L\rightharpoonup\mathit{Cre}_E.$$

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

An identity therefore never retargets to a later resource that reuses a name.

**Purpose of identity.** Identity serves lifecycle tracking, replay and identity safety. It is not an addressing mechanism. An executor reaches another executor only through endpoints it owns ([capability gain](#capability-gain)), never through an identity, so the Atomic Execution Model has no reason to connect identities to private data.

## Replay and history legality

$$\operatorname{Replay}(M_0,[\,])=M_0,\qquad \operatorname{Replay}(M_0,J\mathbin\|j)=\operatorname{ApplyPath}(\operatorname{Replay}(M_0,J),\varepsilon_j).$$

Replay re-applies the recorded steps. It never re-runs a computation or re-chooses a name or a decomposition.

**Legal history.** $\operatorname{LegalHistory}(J)$ holds when, for every record $j_i$:

1. there is an $a$ with $\operatorname{Exec}(\operatorname{Replay}(M_0,J_{<i}),a,\varepsilon_{j_i},\operatorname{Replay}(M_0,J_{\le i}))$;
2. $\operatorname{Id}_{J_{<i}}(a)=\mathrm{cre}_{j_i}$;
3. generations do not decrease along $J$.

## Restore

$$\frac{i\le|J|}{(M,J,\eta)\xrightarrow{\ \mathsf{restore}(i)\ }_E\bigl(\operatorname{Replay}(M_0,J_{\le i}),\ J_{\le i},\ \eta+1\bigr)}$$

- **What returns.** Restore returns the whole resource state, including private data, both payloads of every channel and ownership, to a committed boundary.
- **Generations.** Records of the prefix keep their generations, and later records get $\eta+1$. The generation never decreases, so identities allocated on a discarded branch are distinguished from later ones.
- **Not a forward commit.** Restore is not a forward commit and not an $\mathsf M_5$ path.
- **No authorization in the Atomic Execution Model.** Who may restore, and when, is not an Atomic Execution Model concern.

$$\to_E^{\mathrm{all}}={\to_E^{\mathrm{commit}}}\cup{\to_E^{\mathrm{restore}}},\qquad \operatorname{Reach}(k)\iff k_0\to_E^{\mathrm{all}\,*}k.$$

## Invariant

$\operatorname{Valid}_E(M,J,\eta)$ is the conjunction of:

1. $M$ is a valid $\mathsf M_5$ state.
2. $\operatorname{LegalHistory}(J)$ and $\operatorname{Replay}(M_0,J)=M$.
3. $\eta_j\le\eta$ for every record $j$.
4. $\operatorname{Id}_J$ is defined exactly on $A$ and is injective; $\operatorname{CId}_J$ is defined exactly on $L$ and is injective.

## Theorems

Every theorem holds for every $\mathsf M_5$ instance and every valid $M_0$, unless stated otherwise. None mentions observation, proposals, rights or Workers.

The required results answer three questions: is execution legal, is history correct, is restoration safe.

| Required result | Theorems |
|---|---|
| Refinement | [refinement of commits](#refinement-of-commits) |
| Initial validity | [initial validity](#initial-validity) |
| Preservation | [preservation of validity](#preservation-of-validity) |
| Inter-commit stability | [context monotonicity](#context-monotonicity) |
| History correctness | [replay correctness](#replay-correctness), [restore correctness](#restore-correctness) |
| Identity safety | [identity across a commit](#identity-across-a-commit), [identity safety](#identity-safety) |

The others are lemmas toward these or corollaries of them: [isolation of executions](#isolation-of-executions), [creation by spawn](#creation-by-spawn), provenance of executors, [removal by the actor](#removal-by-the-actor), [capability gain](#capability-gain), [validity of reachable states](#validity-of-reachable-states) and [inheritance by restriction](#inheritance-by-restriction). [reverse refinement](#reverse-refinement) is a derived property, proved only if it follows from the existing definitions. None of these is a prerequisite for completing the Atomic Execution Model.

| ID | Statement |
|---|---|
| **A. Model and Foundation** | |
| <a id="initial-validity"></a>Initial validity | $\operatorname{Valid}_E(k_0)$ for every valid $M_0$. |
| <a id="refinement-of-commits"></a>Refinement of commits | $k\to_E^{\mathrm{commit}}k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$. |
| [Reverse refinement](#reverse-refinement) | Not a correctness obligation: The Atomic Execution Model is complete without it, and nothing is added to establish it. If $M\to_5^{*}M'$, then from $(M,J,\eta)$ there are commits reaching $(M',J',\eta)$: each $\mathsf M_5$ step is a one-step execution of its actor. |
| **T. Executions** | Let $\operatorname{Exec}(M,a,\varepsilon,M')$. |
| <a id="identity-across-a-commit"></a>Identity across a commit | Every executor live at both $M$ and $M'$ keeps its $\operatorname{Id}$. Every channel live at both $M$ and $M'$ whose name no step of $\varepsilon$ allocates keeps its $\operatorname{CId}$: within one execution a channel may be closed and its name allocated again, and the name then denotes the new channel. Each executor or channel created by $\varepsilon$ gets the identity of its last allocating step. An executor name is not reused within an execution: only $a$ is removed, and it takes no step after $\mathsf{rede}$. |
| <a id="isolation-of-executions"></a>Isolation of executions | For every $c\in A\setminus\{a\}$: $c\in A'$ and $\Gamma'(c)=\Gamma(c)$. |
| <a id="creation-by-spawn"></a>Creation by spawn | Every executor of $A'\setminus A$ was spawned by a step of $\varepsilon$. Provenance: in every reachable state, every live executor is a genesis executor or was spawned by the step its $\operatorname{Id}$ names. |
| <a id="removal-by-the-actor"></a>Removal by the actor | $A\setminus A'\subseteq\{a\}$, and a channel live at $M$ and not at $M'$ had both ends owned by $a$ at $M$. That $a$ owned no endpoint at its $\mathsf{rede}$ step, and that both payloads were empty when the channel was removed, are the premises of those steps ([executions](#execution)), not part of this theorem. |
| <a id="capability-gain"></a>Capability gain | That every step uses only endpoints its actor owns at that step is a premise of the step ([executions](#execution)). For $c\ne a$, every endpoint in $O'_c\setminus O_c$ is one of: $c$'s end of a channel that $\varepsilon$ created with $c$ (Spawn of $c$, or Duplicate along a channel joining $a$ and $c$); or an endpoint that $\varepsilon$ transferred along a channel joining $a$ and $c$. |
| <a id="context-monotonicity"></a>**Context monotonicity** | For every $c\in A\setminus\{a\}$: $\Gamma'(c)=\Gamma(c)$; $O_c\subseteq O'_c$; for every $p\in O_c$, $\operatorname{CId}'(p.\mathrm{chan})=\operatorname{CId}(p.\mathrm{chan})$ and $h'(\bar p)=h(\bar p)+w_p$ for some $w_p$. If $c$ owns both ends of a channel at $M$, both payloads are unchanged. |
| **S. Invariant** | |
| <a id="preservation-of-validity"></a>Preservation of validity | $\operatorname{Valid}_E$ is preserved by commit and by restore. |
| <a id="validity-of-reachable-states"></a>Validity of reachable states | $\operatorname{Reach}(k)\Rightarrow\operatorname{Valid}_E(k)$. |
| **D. History and restore** | |
| <a id="replay-correctness"></a>Replay correctness | $\operatorname{Reach}(M,J,\eta)\Rightarrow\operatorname{LegalHistory}(J)\land\operatorname{Replay}(M_0,J)=M$. |
| <a id="restore-correctness"></a>Restore correctness | A restore yields $\operatorname{Valid}_E$, a legal prefix, and exactly the state committed at that boundary. |
| <a id="identity-safety"></a>Identity safety | In every reachable state, a resolved identity $\mathrm{at}(g,i,n)$ denotes what step $n$ of record $i$ created, and record $i$ has generation $g$. Along any run from a reachable state, including restores and name reuse, a record index and a generation determine the record: if $k\to_E^{*}k'$ and both journals have a record at index $i$ of the same generation, it is the same record. Hence an identity resolved in two states of a run denotes the same allocation, and distinct allocations never share an identity. |
| **P. Restriction** | |
| <a id="inheritance-by-restriction"></a>Inheritance by restriction | If a higher model restricts commits to a subrelation ${\to'}\subseteq{\to_E^{\mathrm{commit}}}$, every state it reaches is $\operatorname{Reach}$-able, so [the invariant theorems](#theorems), [the history theorems](#theorems) and every per-execution statement hold for it. Existence results ([initial validity](#initial-validity), [reverse refinement](#reverse-refinement)) do not carry over: the restriction may forbid the execution. |

### Proof notes

- **Per step, then lifted.** [isolation of executions](#isolation-of-executions), [removal by the actor](#removal-by-the-actor), [capability gain](#capability-gain) and [context monotonicity](#context-monotonicity) are proved for each step whose actor is $a$, then lifted to executions by induction.
- **Context monotonicity per step.**
  - Only $\mathsf{comp}$, $\mathsf{write}$ and $\mathsf{read}$ change $\Gamma$, and only the actor's.
  - Only $o(p)$ moves $p$.
  - Only the owner of both ends removes a channel.
  - Only $o(p)=c$ reads $h(\bar p)$.
  - A channel $c$ owns at both ends is written and read only by $c$.
- **Identity across a commit and [identity safety](#identity-safety).** They follow from the definition of $\operatorname{Id}$ and $\operatorname{CId}$ by replay, and from freshness in the source state of each allocating step.
- <a id="reverse-refinement"></a>**Reverse refinement.** It needs only $\operatorname{act}$ to be live on a legal step.

### Lean names

Each statement is a proposition in `Execution/Statements.lean` and a theorem of the same name in snake case:

| Label | Proposition | Theorem |
|---|---|---|
| [Initial validity](#initial-validity) | `InitialValidity` | `initial_validity` |
| [Refinement of commits](#refinement-of-commits) | `CommitRefinesM5` | `commit_refines_m5` |
| [Reverse refinement](#reverse-refinement) | `ReverseRefinement` | stated only (optional) |
| [Identity across a commit](#identity-across-a-commit) | `CommitIdentities` | `commit_identities` |
| [Isolation of executions](#isolation-of-executions) | `ExecutionIsolation` | `execution_isolation` |
| [Creation by spawn](#creation-by-spawn) | `CreationBySpawn`; provenance `ExecutorProvenance` | `creation_by_spawn`, `executor_provenance` |
| [Removal by the actor](#removal-by-the-actor) | `RemovalByActor` | `removal_by_actor` |
| [Capability gain](#capability-gain) | `CapabilityGain` | `capability_gain` |
| [Context monotonicity](#context-monotonicity) | `ContextMonotonicity` | `context_monotonicity` |
| [Preservation of validity](#preservation-of-validity) | `ValidityPreserved` | `validity_preserved` |
| [Validity of reachable states](#validity-of-reachable-states) | `ReachableValid` | `reachable_valid` |
| [Replay correctness](#replay-correctness) | `ReplayCorrect` | `replay_correct` |
| [Restore correctness](#restore-correctness) | `RestoreCorrect` | `restore_correct` |
| [Identity safety](#identity-safety) | `IdentitySafety` | `identity_safety`; third part `record_determined_by_generation` |
| [Inheritance by restriction](#inheritance-by-restriction) | `RestrictionReachable` | `restriction_reachable` |

The [Worker semantics](#worker-semantics) statements are in [Worker semantics in Lean](#lean).

## Sufficiency and minimality

Each definition the Atomic Execution Model adds, and why it is needed:

| Definition | Needed for | New state or derived? |
|---|---|---|
| Actor | single-executor executions | derived from the step and the state |
| Execution | the atomic unit | a predicate on $\mathsf M_5$ paths |
| Commit and record | atomicity; history explains every state | the record is the execution itself |
| Journal $J$ | replay, restore, identity | new state, the purpose of the model |
| Generation $\eta$ | distinguishing identities across restores ([identity safety](#identity-safety)) | new state, one number |
| Identities and $\operatorname{Id}$, $\operatorname{CId}$ | identity across name reuse; resolution | derived from $J$ |
| Restore | the purpose of the model | a relation, not a forward commit |

What the Atomic Execution Model does not do:

- **It restricts nothing.** There is no restriction beyond $\mathsf M_5$ legality and one actor per commit, and [reverse refinement](#reverse-refinement), if proved, shows that no $\mathsf M_5$ behaviour is lost.
- **It adds no restriction for higher models.** None is placed on data, types, creation, termination, recipients or commit size.
- **Identity is not given to executors.** Interaction goes through owned endpoints, and private data are the executor's own computation data. The three are not linked: no identity substitution, no rule on how commits are split.

## Lean formalization

| Part | Content |
|---|---|
| <a id="definitions"></a>Definitions | Definitions on `GlobalStep`: actor, `Execution`, records, identities, $\operatorname{Id}$ and $\operatorname{CId}$ by replay, `Replay`, `LegalHistory`, commit, restore, `EMReachable`, $\operatorname{Valid}_E$; the statements of [the theorems on atomic execution](#theorems) as propositions |
| <a id="step-lemmas"></a>Step lemmas | Per-step lemmas and their lifting: [the theorems on identity, isolation, creation and removal](#theorems), [capability gain](#capability-gain), [context monotonicity](#context-monotonicity) |
| <a id="theorem-proofs"></a>Theorem proofs | [preservation of validity](#preservation-of-validity), [validity of reachable states](#validity-of-reachable-states), [the history theorems](#theorems), [initial validity](#initial-validity), [refinement of commits](#refinement-of-commits), [inheritance by restriction](#inheritance-by-restriction) |
| <a id="concrete-run"></a>Concrete run | A concrete run (`Execution/Run.lean`): genesis; one execution that spawns, duplicates, computes and writes; a read and a transfer in one execution; close and reuse of a channel name; restore; reuse of the name in the next generation; leave. Every state is $\operatorname{Valid}_E$, the name carries three identities, and the discarded one never resolves again |
| <a id="audit"></a>Audit | Axiom audit, `leanchecker`, README |

The definitions are in `lean/Entelia/Execution/`, the proofs in `Execution/Proofs/`, the run in `Execution/Run.lean`, and the gates of `CLAUDE.md` pass. Every theorem of [the theorems on atomic execution](#theorems) is proved except the optional [reverse refinement](#reverse-refinement). [preservation of validity](#preservation-of-validity) and [restore correctness](#restore-correctness) assume a valid $M_0$, as every theorem here does: a restore to the empty prefix returns to $M_0$.

## Verification against the purpose

The Atomic Execution Model checked against its purpose.

| Check | Result |
|---|---|
| Every primitive step is exactly an $\mathsf M_5$ step | `LegalStep` restates the premises of the eight `RawStep5` rules, and `apply` their effects. `legalStep_rawStep5` proves that each legal global step is the corresponding `RawStep5` step. No operation kind is added. |
| Every commit refines a legal $\mathsf M_5$ path | [refinement of commits](#refinement-of-commits). |
| The required theorems are proved, under the intended assumptions | [initial validity](#initial-validity), [refinement of commits](#refinement-of-commits), [preservation of validity](#preservation-of-validity), [context monotonicity](#context-monotonicity), [replay correctness](#replay-correctness), [restore correctness](#restore-correctness), [identity across a commit](#identity-across-a-commit), [identity safety](#identity-safety), with the lemmas [isolation, creation and removal](#theorems), provenance of executors, [capability gain](#capability-gain), [validity of reachable states](#validity-of-reachable-states) and [inheritance by restriction](#inheritance-by-restriction). The only assumption is a valid $M_0$, where the statement needs it ([initial validity](#initial-validity), [preservation of validity](#preservation-of-validity), [validity of reachable states](#validity-of-reachable-states), [the history theorems](#theorems)). Axioms: `propext` and `Quot.sound`. [reverse refinement](#reverse-refinement) is optional and not proved. |
| Replay, restore and allocation identity are correct | [replay correctness](#replay-correctness), [restore correctness](#restore-correctness), [identity across a commit](#identity-across-a-commit) and [identity safety](#identity-safety), and the run. |
| No unnecessary definition or restriction | Each definition is used by a commit, a restore, $\operatorname{Valid}_E$ or a required theorem. There is no per-executor history projection, and no `Live` or `Chan` in Lean: they would be notation for $\operatorname{Id}_J(a)=\mathrm{cre}$ and $\operatorname{CId}_J(e)=r$. Nothing restricts $\mathsf M_5$ beyond one actor per commit. `emCommits` serves only the optional [reverse refinement](#reverse-refinement) statement. |
| The run exercises the semantics without new requirements | `Execution/Run.lean` uses only the definitions above, with $\ell$ an increment on $\mathbb N$. |

## Worker semantics

The Atomic Execution Model defines how a given legal execution is applied. It does not define the relation between the machine and the Worker that produces executions: which executors must be executed, what each outcome of a Worker's computation means, and what survives a Worker's failure. This section is formalized in Lean ([Worker semantics in Lean](#lean)).

**Preserved exactly.** No operation, resource rule, execution path, commit, replay or restore is changed by Worker semantics. Every existing non-empty execution keeps its meaning, and this is stated as a theorem ([semantic preservation](#semantic-preservation)).

**One new concept.** Worker semantics adds one definition, $\operatorname{Executable}$. Everything else reuses what exists:

| Concept | Meaning | Source |
|---|---|---|
| Executor | the logical subject of computation | $\mathsf M_1$–$\mathsf M_5$ |
| Worker | the physical subject of computation; not a definition ([the Worker is not a definition](#the-worker-is-not-a-definition)) | [the purpose of the model](#purpose) |
| Execution | a finite legal sequence of one executor's operations | [executions](#execution) |
| Commit | the atomic application of an execution | [state and commit](#atomic-execution-model-state-and-commit) |
| Context | $V_a(k)=(d_a,O_a,(h(\bar p))_{p\in O_a})$, what is observable of $a$ at $k$; $\sim$ is equality of contexts | [sufficiency of the observation](distributed.md#sufficiency-of-the-observation) |
| **Executable** | the executors to be executed: live, and not declared done on their current context | new ([executability](#executable)) |

There is no separate permission, obligation, completion, opportunity or activity concept.
- **Permission** to commit is the existing commit rule: any legal execution of a live executor. $\operatorname{Executable}$ governs only which executions are started ([executability](#executable)).
- **Opportunity** appears only as a physical word in the fairness contract.
- **Activity** is the Distributed Execution Model's existing right.

### The Worker is not a definition

A Worker observes an executor's committed context and produces an execution, or nothing, or fails.
- **One computation, one execution.** The execution may have many operations, all with the same actor ([executions](#execution)), committed atomically.
- **One actor, many affected executors.** The execution may compute, write to several channels, spawn executors and transfer endpoints, and so change other executors' contexts, always under the actor's own endpoints ([capability gain](#capability-gain)). This is the existing the Atomic Execution Model.
- **Not modelled.** How a Worker computes is not modelled. Its computation is arbitrary: it may be wrong, never terminate, or fail at any point. The program an executor is meant to run is the Typed Program Model's.

So the Atomic Execution Model adds no Worker relation, registry or state. Its guarantees are quantified over every Worker behaviour: every sequence of proposals, empty or not, legal or not, and every failure.

### The lifecycle is the existing commit

The lifecycle is select, observe, compute, commit.
- **Select, observe and compute** happen in the Worker. They are not machine transitions: selecting changes nothing, observing reads the committed state, and computing changes only the Worker's temporary state.
- **Commit** is the existing transition. The Atomic Execution Model's transitions stay commit and restore.

| Outcome of the Worker's computation | Meaning in the machine |
|---|---|
| a legal execution $w\ne()$ | applied by commit, atomically |
| nothing to do on this context | the empty execution $()$, committed ([executability](#executable)) |
| an illegal execution | not applied: the commit premise fails, and the state is unchanged |
| failure, or no result | no transition: the state is unchanged, and the executor stays executable |

**Offered and recorded.**
- **Offered:** an executor is handed to a Worker that observes its committed context. This is a physical event of the execution contract, not a machine transition, and it leaves no trace when the Worker fails.
- **Recorded:** an execution is committed as a record in the journal, the only trace in the logical machine.

The fairness contract ([results on Worker semantics](#results)) is about offers. $\operatorname{Executable}$ reads records only.

### Executable

**The empty execution declares on the context it processed.** A Worker that finds nothing to do declares it for the context it computed on, not for whatever the context is when the declaration is applied. So the empty record carries that context: $(a,(),\bar V)$, where $\bar V$ is a context of $a$ in the form of Definition 5.2, $(d,O,(i_p)_{p\in O})$, with the endpoints named as in the journal.
- **In the Atomic Execution Model's own runs,** the Worker computes on the current state, so $\bar V=V_a(k)$.
- **In the Distributed Execution Model,** $\bar V$ is the local view the right holds when the empty commit is made, restricted to its endpoints ([sufficiency of the observation](distributed.md#sufficiency-of-the-observation)). That view is already in the journal's names: at observation they coincide, and after each commit the right stores the renamed view $\operatorname{Upd}^\rho$ ([preservation of executability](distributed.md#preserving-executable)).
- **The proposal itself** obeys the basis condition like every proposal, so it is applied at most once. $\bar V$ is content, not its basis.

**Executable.** Let $\bar V_a(k)$ be the context in $a$'s last record since its allocation if that record is empty, and $\bot$ otherwise (no record, or a non-empty last record).

$$\operatorname{Executable}_{\mathrm{EM}}(k)=\{a\in\operatorname{Live}(k)\mid \bar V_a(k)=\bot\ \lor\ V_a(k)\ne\bar V_a(k)\}.$$

This is computed from $k$ alone, so it adds no new state. After a restore it is that of the kept prefix, with no special rule. A new executor has no record, so it is executable from its creation. The comparison is exact: $a$ is not executable exactly when its current context is the one it declared done on. By [sufficiency of the observation](distributed.md#sufficiency-of-the-observation) the program depends only on that context, so nothing is lost and nothing is started without cause.

**Why the record carries the context, not a position.** A position $d$ with "no record after $d$ changes $V_a$" is not enough, and nothing derived from the journal is. Take $(C,+,0)=(\mathbb N,\max,0)$, $d_a=5$ and incoming payload $5$ at $a$'s endpoint $p$. After $a$'s observation, another executor writes $5$ toward $p$: $\max(5,5)=5$, no actual change. $a$ then reads $5$ with local residual $u=0$ (A) or $u=5$ (B), both legal since $5=\max(0,5)=\max(5,5)$. The realized record carries the actual residual $u+\operatorname{Arr}=5$ in both ([realization](distributed.md#realization)), so A and B have the same journal, with the same actual contexts throughout. Then $a$ commits $()$. In A the Worker's view has residual $0$ while the actual one is $5$, so $a$ must stay executable; in B the view is exact, so it must not. Only the declared context distinguishes them.

**Candidates and commits are independent.**
- A non-empty execution never removes its executor from $\operatorname{Executable}$, whatever it changed and whatever it was computed from.
- Only the empty execution, the outcome "nothing to do", does.

So defining $\operatorname{Executable}$ changes nothing about which non-empty executions can be committed, in the Atomic Execution Model or in the Distributed Execution Model ([preservation of executability](distributed.md#preserving-executable)).

**The two tests.**
- **T1, own change.** $a[s_0]\to a[s_1]\to a[s_2]$. After the first commit, $a$'s last record is non-empty, so $a$ is executable on $s_1$.
- **T2, a change and a change back.** $a$ computes on $V$, consumes $x$ and reaches $V'$. Then $b$ writes $x$ again. $a$'s last record is non-empty, so $a$ is executable, and the new $x$ is not lost.

**Others' executions.** A record of $c\ne a$ changes $V_a$ only by a write toward $a$, an endpoint transferred or duplicated to $a$, or $a$'s creation ([context monotonicity](#context-monotonicity), [capability gain](#capability-gain)). A write that leaves $V_a$ unchanged does not make $a$ executable: in a non-cancellative $C$, $y+x=y$ with $x\ne0$ is possible, and by [sufficiency of the observation](distributed.md#sufficiency-of-the-observation) the program depends only on $V_a$. A change and a change back before the next start leave $a$ not executable, correctly: its context is again the one it declared done on.

**The empty execution.** $(a,(),\bar V)$ is legal for every live $a$ and every context $\bar V$, applied as $M\to M$ with its record appended. It is the $n=0$ case of a legal sequence of one actor's steps, told apart by $w=()$, not by a kind (rule 6). It means: on this context, $a$ has nothing to do until the context changes.

An executor that does not declare it stays executable. A program that must run again without any change to its context does not declare $()$. Examples are an executor that waits on external input, or one whose work continues. A program whose context does not record what it has done can never truthfully declare $()$, and it keeps running: that is its semantics.

**What an empty execution claims.** The Atomic Execution Model accepts $()$ from any Worker. It cannot judge whether $a$'s program really had nothing to do.
- **Safety:** structural safety holds regardless ([semantic preservation](#semantic-preservation)).
- **What is lost:** only the program's progress, until $V_a$ next changes.
- **Whose obligation:** that a submitted execution, empty or not, is what the program would do is the Worker's conformance obligation, stated in the Typed Program Model.

**Executable starts executions; it does not guard commits.** $\operatorname{Executable}$ is the set of executors for which a new execution may be started.
- **Selection contract.** A Worker starts a new execution only for an executor in $\operatorname{Executable}$. Starting (select, observe, compute) is not a transition ([the Worker's lifecycle](#the-lifecycle-is-the-existing-commit)), so this is a contract on the Worker's selection, like opportunity fairness. It is not a premise of commit.
- **The commit relation is unchanged.** [semantic preservation](#semantic-preservation) holds exactly, and the Distributed Execution Model's projection to Atomic Execution Model commits is untouched.
- **Why not a commit guard.** In the Distributed Execution Model, an execution started when $a$ was executable may be committed after others' commits made $a$ not executable. For example, $a$ declares $()$ at $V_0$; its context becomes $V_1$ and it is activated; others return its context to $V_0$; its Worker then submits a legal non-empty execution. A commit guard would reject that commit, against the existing realization guarantee. Starting is checked when the execution starts; an execution already started proceeds under the Distributed Execution Model's right ([preservation of executability](distributed.md#preserving-executable)).
- **External input.** An executor that waits on external input never declares $()$, so it stays executable, and executions for it may always be started.

**Why not compare with the actual context at the declaration.** Without $\bar V$, the declaration would be about the actual context when it is applied, and in the Distributed Execution Model that may contain changes the Worker never saw. Preventing that would need a condition on the empty commit that the Worker cannot check. $\bar V$ makes the declaration exactly what the Worker knows, so the commit needs no condition.

**Why not a position $d$ in the empty record.** Naming the context by the right's observation position, and counting others' later records that change $V_a$, is not exact. The counterexample above defeats it, and so does a self-transfer ([preservation of executability](distributed.md#preserving-executable): an endpoint the view lacks, given by $a$'s own commit).

**Why not the fixpoint definition.** In it, any execution that left its context unchanged would remove its executor from $\operatorname{Executable}$. In the Distributed Execution Model, a non-empty execution computed on a stale view would then remove its executor from $\operatorname{Executable}$ on a context it never saw. Preventing that requires rejecting existing legal non-empty commits, which is an exception to [realizability of local executions](distributed.md#realizability-of-local-executions)'s no-restart property. Candidate management must not restrict existing commits.

### Robustness against the Worker

| Contract | In the Atomic Execution Model |
|---|---|
| A Worker failing during computation does not change the committed state | A failure is no transition. That an applied commit is entirely present or entirely absent, and survives, is the implementation's contract (atomic, durable storage). The model's commit is one transition. |
| An illegal execution is not applied | The commit premise requires a legal execution of one live actor ([executions](#execution), [state and commit](#atomic-execution-model-state-and-commit)); existing. |
| An applied execution is atomic | One transition, a finite legal $\mathsf M_5$ path whose intermediate states are not the Atomic Execution Model states ([refinement of commits](#refinement-of-commits)); existing. |
| A failure does not silently remove an executor from $\operatorname{Executable}$ | Only a commit or a restore changes $(M,J)$ ([no silent removal](#no-silent-removal)). |
| A replacement Worker resumes from the committed state | Legality, $\operatorname{Executable}$ and the basis are functions of $k$ alone, and no Worker state is part of $k$. |
| An execution is not applied twice in recovery | The basis condition below. |

**The basis condition.** The basis of $k=(M,J,\eta)$ is $\operatorname{Basis}(k)=(\eta,\lvert J\rvert)$, the restore generation ([state and commit](#atomic-execution-model-state-and-commit)) and the journal length. A proposal names the basis on which it was computed, $(a,w,(g,i))$, and it is applied only if $(g,i)=\operatorname{Basis}(k)$.

The position alone is not enough: after $\lvert J\rvert=5\xrightarrow{\text{commit}}6\xrightarrow{\mathsf{restore}(5)}5$, a proposal computed at position $5$ would be accepted again. A commit keeps $\eta$ and extends $J$, and a restore sets $\eta+1$ ([restore](#restore)). So the basis strictly increases, lexicographically, along every run, and no new state or identity is needed. Rationale:
- **Why necessary:** after a Worker fails between commit and acknowledgement, a resubmission of the same $w$ is in general legal on the new state: a write applied twice doubles its effect. The commit rule alone admits this.
- **Why this model:** it concerns the Worker and the committed state, with one logical Worker. No distribution is involved.
- **Why not derived:** nothing in the commit rule relates an execution to the state it was computed from.
- **What it excludes:** only proposals computed on another basis. As a relation on states, commit is unchanged: it is the commit at the current basis. A Worker may propose the same steps again, computed on a new basis.

**Rationale for $\operatorname{Executable}$.**
- **Why necessary:** without it, an executor whose context changed may never be executed, and the Distributed Execution Model has no execution semantics to preserve.
- **Why this model:** it is defined from the Atomic Execution Model state and journal alone.
- **Why not derived:** no existing definition relates an executor to the contexts it has executed on.
- **What it excludes:** nothing. It is a set computed from $k$, and the commit rule is unchanged.

**Rationale for the empty execution.**
- **Why necessary:** without it, "nothing to do on this context" cannot be stated. Every executor would stay executable forever, and $\operatorname{Executable}=\varnothing$ could never hold.
- **Why this model:** it is an outcome of the Worker's computation, independent of distribution.
- **Why not derived:** the journal records only non-empty executions, and "nothing to do" changes no state.
- **What it excludes:** nothing, by [semantic preservation](#semantic-preservation).

**Rationale for the context $\bar V$ in the empty record.**
- **Why necessary:** a declaration is about the context the Worker processed. Without it, the declaration would be read against the actual context, which in the Distributed Execution Model may contain changes the Worker never saw, and no journal-derived substitute is exact (the counterexample in [executability](#executable)).
- **Why this model:** the empty record is the Atomic Execution Model's.
- **Why not derived:** realized records carry actual values, not what the Worker saw.
- **What it excludes:** nothing. In the Atomic Execution Model's own runs $\bar V=V_a(k)$. $\bar V$ carries information only in the Distributed Execution Model. It is part of the empty record, which [Worker semantics](#worker-semantics) introduces, and it changes no existing record. Whether a concrete system stores the whole context or an equivalent is an implementation matter.

**Rationale for the selection contract.**
- **Why necessary:** without it, an executor that declared it had nothing to do may be started again on the same context, and $\operatorname{Executable}=\varnothing$ would not mean that no new execution starts.
- **Why this model:** it concerns which executions the one logical Worker starts, independent of distribution.
- **Why not derived:** nothing relates the start of an execution to the journal.
- **What it excludes:** only starting an execution for an executor that declared $()$ on its unchanged current context. It is a contract, not a transition premise, so no run of the commit relation is excluded.

### Results

**Unconditional structural safety**, for every Worker behaviour:
- <a id="semantic-preservation"></a>**Semantic preservation.**
  1. For $w\ne()$, a commit of $(a,w,\operatorname{Basis}(k))$ from $k$ to $k'$ exists exactly when the current commit of $(a,w)$ from $k$ to $k'$ exists. The commit relation is not guarded by $\operatorname{Executable}$, so the runs without empty commits are exactly the existing runs.
  2. An empty commit changes only $J$, appending $(a,(),\bar V)$: $M$ and $\eta$ are unchanged, and so are replay, identities and $\operatorname{Valid}_E$.
  3. **Resource states are preserved:** the resource states of reachable states are the same as before.
  4. **Journal traces are not.** Positions, restore positions and the index component of identities $\mathsf{at}(\eta,i,n)$ count empty records. The correspondence drops empty records, mapping $\mathsf{restore}(i)$ to the restore at the number of non-empty records in $J_{\le i}$. It preserves the resource state, the generation, the sequence of non-empty records, and which identities resolve to what, up to that renumbering.
  5. Every theorem of [the theorems on atomic execution](#theorems) holds, with positions in the extended journal.

  The proofs are re-checked for $n\ge0$.
- <a id="executability-after-a-commit"></a>**Executability after a commit.**
  - After a non-empty commit of $a$, $a\in\operatorname{Executable}$ if it is live.
  - After $(a,(),\bar V)$, $a\notin\operatorname{Executable}$ iff $V_a=\bar V$.
  - For $b\ne a$, after a commit of $a$, $b\in\operatorname{Executable}$ iff $\bar V_b=\bot$ or $V_b\ne\bar V_b$ in the new state.
- <a id="no-silent-removal"></a>**No silent removal.** If $a\in\operatorname{Executable}(k)$ and $a\notin\operatorname{Executable}(k')$ after one transition, then one of these holds:
  - the transition is an empty commit of $a$;
  - $a$ is not live at $k'$;
  - it is a restore that discarded records;
  - it is a commit of another executor that returns $V_a$ to the context $a$ last declared done on: $V_a(k')=\bar V_a(k')$. For example $V_0\to V_1\to V_0$ with $\bar V_a=V_0$: not executable, executable, not executable. That is the intended semantics.

  Failures are not transitions, so they remove nothing.
- <a id="at-most-one-commit-per-basis"></a>**At most one commit per basis.** Under the basis condition, along any run at most one commit is applied at a given basis, including across restores. A resubmitted proposal is rejected once anything has been committed or restored.

**Conditional progress.** These are statements under explicit contracts. No contract asks that a computation terminate or be correct.
- **Opportunity fairness (contract):** an executor that is executable from some point on is eventually offered to a Worker. An offer whose Worker fails records nothing, and the executor stays executable, so it is offered again.
- <a id="progress-of-executors"></a>**Progress of executors.** Assume opportunity fairness, and that the Worker's computations for $a$ eventually end without failure, with a legal proposal on the current basis. Then an executor that stays executable eventually has a commit. A program that never declares $()$ keeps being executed: that is its semantics.
- **Quiescence.** Under the selection contract, $\operatorname{Executable}(k)=\varnothing$ means that no new execution starts. Without external input or a restore, the machine stays at $k$. In the Distributed Execution Model this is a transition-level stop ([preservation of executability](distributed.md#preserving-executable)).

**Summary of the design.**
1. Worker semantics as above, with $\operatorname{Executable}$ the only new concept.
2. Only the empty execution removes an executor from $\operatorname{Executable}$. Its record carries the context the Worker processed, and the executor is executable again exactly when its current context differs from it.
3. $\operatorname{Executable}$ governs the start of executions (the selection contract), never commit.
4. The empty execution, committed as the one record kind ($n\ge0$), with [semantic preservation](#semantic-preservation).
5. The basis condition $(\eta,\lvert J\rvert)$.
6. Opportunity fairness as an explicit contract.

### Lean

Definitions in `lean/Entelia/Execution/` (`History`, `Commit`, `Worker`); proofs in `Proofs/Worker.lean`; all gates pass.

| Specification | Lean |
|---|---|
| the empty record $(a,(),\bar V)$ | `Record.declaredContext`: `some V̄` on a record with no steps, `none` on a non-empty record |
| one record kind, $n\ge0$ (summary item 4) | `LegalFrom`: each record is a legal sequence of $n\ge0$ steps of one actor, live if $n=0$, and carries a declared context exactly when it is empty (`declaredContext.isSome = steps.isEmpty`); so every valid, hence every reachable, journal has this form |
| the empty commit | `EmptyCommit`; `EMStep` is commit, empty commit or restore; `EMStepNonEmpty`/`emNonEmpty` is the Atomic Execution Model without empty commits |
| $V_a(k)$, $\bar V_a(k)$, $\operatorname{Executable}$ | `context`, `lastDeclaredContext` (by the identity `actorIdentity`, so "since its allocation"), `Executable` |
| $\operatorname{Basis}$, the basis condition | `Basis`, `BasisLt` (lexicographic); `CommitAt`, `EmptyCommitAt`: a proposal of basis $b$ applied only at a state of basis $b$, otherwise the existing commit |
| [Semantic preservation](#semantic-preservation) 1, 2, 3 | `existing_steps_preserved`, `emptyCommit_journal_only`, `resource_states_preserved` (resource state, generation, and the generations and steps of the non-empty records) |
| [Semantic preservation](#semantic-preservation) 5 | the theorems of [the theorems on atomic execution](#theorems) are proved for the extended `EMStep` and `LegalFrom` |
| [Executability after a commit](#executability-after-a-commit) | `executable_after_commit`, `executable_after_empty_commit`, `other_declaration_kept` |
| [No silent removal](#no-silent-removal) | `no_silent_removal`, stated positively: if none of the four causes occurs, the executor stays executable. This is the constructive form of the list above; context equality is not decidable. |
| [At most one commit per basis](#at-most-one-commit-per-basis) | `basis_increases` (every transition increases the basis), `transition_bases_distinct` (two transitions of a run start from different bases), `applied_at_most_once` (proposals of one basis are applied at most once in total, along any run with restores) |
| concrete run | `Run`: steps 7 and 8 extend the run with an empty commit of `3` and a write by `0` to `3`; `3` is executable, then not (`not_executable7`), then executable again (`executable8`) |

Not formalized: the selection contract, opportunity fairness, [progress of executors](#progress-of-executors) and quiescence are contracts on Workers, which are not modelled ([the Worker is not a definition](#the-worker-is-not-a-definition)); stating [progress of executors](#progress-of-executors) as a theorem would need assumptions on abstract runs, not a Worker model. [semantic preservation](#semantic-preservation) 4 (identities renumbered) is a remark, not a proved theorem; [semantic preservation](#semantic-preservation) 3 proves the resource-state part.

## Summary

The forward transitions read the journal only through folds over it. The summary names what they read. It is auxiliary: it adds no state, transition or restriction, and the Atomic Execution Model's semantics is unchanged.

$$\Sigma(M_0,J)=\bigl(\operatorname{Replay}(M_0,J),\ (\operatorname{Id}_J,\operatorname{CId}_J),\ \bar V_J,\ \lvert J\rvert\bigr),$$

where $\bar V_J(a)$ is the last context declared under $a$'s current identity ([executability](#executable)), and nothing if $a$ is not live. One record $r$ extends it by one step, $\Sigma\cdot r$, which reads only $\Sigma$ and $r$: the steps of $r$ are applied, the identities are extended at index $\lvert J\rvert+1$, the declaration of $r$'s actor becomes $r$'s, and an executor whose identity changes loses its declaration.

| ID | Statement |
|---|---|
| <a id="extension-of-a-summary"></a>Extension of a summary | For a legal $J_1J_2$, $\Sigma(M_0,J_1J_2)$ is $\Sigma(M_0,J_1)$ extended by the records of $J_2$ in order. |
| <a id="basis-from-a-summary"></a>Basis from a summary | If $\operatorname{Replay}(M_0,J)=M$: a commit of $(M,J,\eta)$ by $a$ with path $w$ exists exactly when $\operatorname{Exec}(M,a,w,\cdot)$ and $a$ is live in $\Sigma$, with the record $(\eta,\operatorname{Id}_J(a),w,\bot)$; the same for the empty commit; $\operatorname{Executable}$ is read from $\Sigma$; the basis is $(\eta,\lvert J\rvert)$; and the summary after a commit is $\Sigma\cdot r$. |
| <a id="restore-from-a-summary"></a>Restore from a summary | The summary after $\mathsf{restore}(i)$ is $\Sigma(M_0,J_{\le i})$, with generation $\eta+1$. |

So two the Atomic Execution Model states with the same summary and generation have the same commits, with the same records, to states with the same summary. The Distributed Execution Model uses this to keep its Store without the journal ([restorable points and the Store's representation](distributed.md#restorable-points-and-the-stores-representation)).

| Specification | Lean (`Execution/Summary.lean`, `Execution/Proofs/Summary.lean`) |
|---|---|
| $\Sigma(M_0,J)$, $\Sigma\cdot r$ | `Summary`, `summarize`, `summaryStep` |
| commit, empty commit, $\operatorname{Executable}$ on $\Sigma$ | `SummaryCommit`, `SummaryEmptyCommit`, `SummaryExecutable` |
| [Extension of a summary](#extension-of-a-summary) | `summarize_append_single`, `summarize_append` |
| [Basis from a summary](#basis-from-a-summary) | `commit_iff_summary`, `emptyCommit_iff_summary`, `executable_iff_summary`, `basis_summary`, `summarize_after_commit` |
| [Restore from a summary](#restore-from-a-summary) | `restore_iff_summary` |


## Locality

A step reads and changes a small part of the resource state. This section states which part, so
that a party holding only that part can check and apply it. It adds no state, transition or
restriction.

**Domains and agreement.** A domain $D=(D_L,D_A)$ is a set of channel names and a set of executor
names; it may contain names that are not live. Two states agree on $D$, $M\approx_D M'$, when every
endpoint of a channel of $D_L$ has the same owner and the same payload in both (so the channel is
live in both or in neither), and every executor of $D_A$ has the same private data in both (or is
live in neither). A part of the resource state is a state up to agreement on its domain. Absence
is information: a Spawn reads that its names are free.

**Footprint and changes.** Each step $t$ has a footprint $\phi(M,t)$, the names its legality,
actor and effect read, and changes $\delta(M,t)\subseteq\phi(M,t)$, the names it may change. Both
are read from the state before the step:

| Step | $\phi_L$ | $\phi_A$ | $\delta_L$ | $\delta_A$ |
|---|---|---|---|---|
| $\mathsf{comp}(a,d')$ | — | $a$ | — | $a$ |
| $\mathsf{write}(p,d,v)$ | $p$'s channel | $o(p)$ | $p$'s channel | $o(p)$ |
| $\mathsf{read}(q,u,v)$ | $q$'s channel | $o(\bar q)$ | $q$'s channel | $o(\bar q)$ |
| $\mathsf{spawn}(a,c,v,e,\sigma)$ | $e$ | $a,c$ | $e$ | $c$ |
| $\mathsf{dup}(a,c,q,f,\sigma)$ | $q$'s channel, $f$ | — | $f$ | — |
| $\mathsf{xfer}(p,q,c)$ | $p$'s and $q$'s channels | — | $p$'s channel | — |
| $\mathsf{redc}(e)$ | $e$ | — | $e$ | — |
| $\mathsf{rede}(a)$ | every channel | $a$ | — | $a$ |

$\mathsf{rede}(a)$ reads $O_a=\varnothing$, a statement about every channel. A realization may
keep $O_a$ with $a$: that is information held in two places, not a change of the step.

| ID | Statement |
|---|---|
| <a id="locality-of-a-step"></a>Locality of a step | If $M\approx_D M'$ and $\phi(M,t)\subseteq D$: $\phi(M',t)=\phi(M,t)$; $\operatorname{LegalStep}(M,t)\Leftrightarrow\operatorname{LegalStep}(M',t)$; $\operatorname{act}(M,t)=\operatorname{act}(M',t)$; and if legal, $\operatorname{Apply}(M,t)\approx_D\operatorname{Apply}(M',t)$. |
| <a id="frame-of-a-step"></a>Frame of a step | A legal step changes nothing outside its changes: $\operatorname{Apply}(M,t)\approx_D M$ for every $D$ disjoint from $\delta(M,t)$. |
| <a id="frame-of-an-execution"></a>Frame of an execution | Let $\operatorname{ExecPath}(M,a,\varepsilon)$ with every step's footprint in $D$. For every $M'\approx_D M$, $\operatorname{ExecPath}(M',a,\varepsilon)$ and $\operatorname{ApplyPath}(M,\varepsilon)\approx_D\operatorname{ApplyPath}(M',\varepsilon)$. If every step's changes are disjoint from $D'$, then $\operatorname{ApplyPath}(M,\varepsilon)\approx_{D'}M$. |
| <a id="composition-of-state-parts"></a>Composition of state parts | Let $M\approx_{D_1}M_1$ and $M\approx_{D_2}M_2$ ($M$ composes the parts), and let $\varepsilon$ be an execution of $a$ from $M_1$ with every step's footprint in $D_1$ and changes disjoint from $D_2$. Then $\varepsilon$ is an execution of $a$ from $M$, and its result agrees with $\operatorname{ApplyPath}(M_1,\varepsilon)$ on $D_1$ and with $M_2$ on $D_2$. |

[Composition of state parts](#composition-of-state-parts) is the composition of parts: the part holding $D_1$ checks and applies $\varepsilon$ alone, and
any part that $\varepsilon$ does not change is unaffected, whatever else is shared. Two parts are
composed by any state that agrees with both; no operation merging states is needed, and parts
may overlap (they then agree on the overlap). Where an execution changes what another part holds,
composing them needs that part updated to agree.

| Theorem | Statement |
|---|---|
| <a id="commutation-of-disjoint-executions"></a>Commutation of disjoint executions | Let $\varepsilon_1$, $\varepsilon_2$ be executions of $a_1$, $a_2$ from $M$, each with every step's footprint in $D_1$, $D_2$ respectively, $D_1$ and $D_2$ disjoint. Then $\varepsilon_2$ is an execution of $a_2$ from $\operatorname{ApplyPath}(M,\varepsilon_1)$, $\varepsilon_1$ is an execution of $a_1$ from $\operatorname{ApplyPath}(M,\varepsilon_2)$, and both orders reach the same state. |

Disjoint footprints are sufficient, not necessary, for commutation. Overlapping footprints need
not commute: on one channel $e$ with $C=\mathbb{N}$ under addition, let $0$ own $e^+$ and $1$ own
$e^-$, with $h(e^+)=5$ and $d_0=5$. The write $\mathrm{write}(e^+,2,3)$ of $0$ and the read
$\mathrm{read}(e^+,0,5)$ of $1$, which records the remainder $0$ and the value $5$, are each
legal in $M$, and the read then the write is legal; after the write $h(e^+)=8\neq 0+5$, so the
recorded read is no longer legal. The order of steps on a shared payload is part of their
meaning, and [commutation of disjoint executions](#commutation-of-disjoint-executions) gives no order to such steps.

**Shared payloads.** $\operatorname{writes}(p,\varepsilon)$ is the sum of what the steps of
$\varepsilon$ write to $p$. $\operatorname{shift}_\Delta(\varepsilon)$ is $\varepsilon$ with each
$\mathsf{read}(q,u,v)$ replaced by $\mathsf{read}(q,u+\Delta(q),v)$. A step *keeps* $\Delta$ unless it
spawns, duplicates or closes a channel with an endpoint where $\Delta\neq0$. $M'$ is $M$ *shifted by*
$\Delta$ on $D$ when they have the same owners and private data on $D$ and every payload of $M'$ at
an endpoint of $D$ is that of $M$ plus $\Delta$.

| Theorem | Statement |
|---|---|
| <a id="shift-of-payloads"></a>Shift of payloads | Let $\operatorname{ExecPath}(M,a,\varepsilon)$ with every step's footprint in $D$ and every step keeping $\Delta$, and $M'$ shifted by $\Delta$ on $D$. Then $\operatorname{ExecPath}(M',a,\operatorname{shift}_\Delta(\varepsilon))$, and the results are again shifted by $\Delta$ on $D$. |
| [Shift of payloads](#shift-of-payloads) at the endpoints read | [shift of payloads](#shift-of-payloads) holds with payloads related only at a set $R$ of endpoints, when every read of $\varepsilon$ is at $R$ and every close is of a channel with both endpoints in $R$; payloads elsewhere, which $\varepsilon$ only writes, may be unrelated. [shift of payloads](#shift-of-payloads) is the case where $R$ is every endpoint. |
| <a id="commutation-of-writes"></a>Commutation of writes | Let $\varepsilon_1,\varepsilon_2$ be executions of $a_1,a_2$ from $M$ with footprints in $D_1,D_2$, which share no executor; on the channels both name, $\varepsilon_1$ only writes and $\varepsilon_2$ only reads and writes. With $\Delta(p)=\operatorname{writes}(p,\varepsilon_1)$: $\operatorname{shift}_\Delta(\varepsilon_2)$ is an execution of $a_2$ from $\operatorname{ApplyPath}(M,\varepsilon_1)$, $\varepsilon_1$ is an execution of $a_1$ from $\operatorname{ApplyPath}(M,\varepsilon_2)$, and both orders reach the same state. |

[Commutation of writes](#commutation-of-writes) extends [commutation of disjoint executions](#commutation-of-disjoint-executions) to shared channels: the read keeps more as remainder after the write. In the
counterexample above, the read recorded after the write is the shifted one,
$\mathsf{read}(e^+,0+3,5)$, which is legal; the recorded $\mathsf{read}(e^+,0,5)$ is not. The steps that do
not tolerate a shift need a payload to be zero or create one. The identities a record assigns
depend on its position only through its allocation occurrences (`identitiesPath_channel_reindex`,
`identitiesPath_executor_reindex`).

| Specification | Lean (`Execution/Locality.lean`, `Execution/Proofs/Locality.lean`, `Execution/Proofs/Commutation.lean`) |
|---|---|
| $D$, $\approx_D$, $\phi$, $\delta$ | `Domain`, `AgreeOn`, `footprint`, `changes` |
| [Locality of a step](#locality-of-a-step) | `footprint_agree`, `legalStep_local`, `actor_local`, `apply_local` |
| [Frame of a step](#frame-of-a-step) | `apply_frame` |
| [Frame of an execution](#frame-of-an-execution) | `executionPath_local`, `applyPath_frame` |
| [Composition of state parts](#composition-of-state-parts) | `execution_parts` |
| [Commutation of disjoint executions](#commutation-of-disjoint-executions) | `executions_commute` |
| the counterexample | `Commutation.read_write_order` |
| writes, shift, keeps, shifted on $D$ | `writesTo`, `shiftReads`, `KeepsShift`, `ShiftedOn` (`Execution/Shift.lean`) |
| [Shift of payloads](#shift-of-payloads) | `shift_path`, `shift_path_at`, `ShiftedAt`, `ReadsAt` (`Execution/Proofs/Shift.lean`) |
| [Commutation of writes](#commutation-of-writes) | `Touches`, `IsWrite`, `ReadsOrWrites`, `writes_commute` (`Execution/Proofs/WriteCommutation.lean`) |
| identities by occurrence | `identitiesPath_channel_reindex`, `identitiesPath_executor_reindex`, `identitiesPath_channel_untouched`, `identitiesPath_executor_untouched` (`Execution/Proofs/IdentityOccurrence.lean`) |
