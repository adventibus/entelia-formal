# Entelia — Specialized Executor Machine (SEM)

**Pure specialization and conformance ([scope summary](#scope-summary)); authority, requests and the system's programs are the Concrete Execution Model's ([`cem.md`](cem.md)) and Entelia-Core's ([`core.md`](core.md)).** · Depends on the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

A definition the Typed Program Model adds carries the four answers of the design rules (why necessary, why this model, why not derived, what it excludes).

## Purpose and scope

**Problem.** How does each executor run a program that a developer defines? Entelia's purpose is to let developers define arbitrary programs and run them in a safe distributed execution environment. The Typed Program Model gives developer-defined programs their execution semantics. It is the last general model: like the models below it, it assumes nothing about how a particular Entelia system is built. The Concrete Execution Model ([`cem.md`](cem.md)) is an instantiation of the SEM, not a further machine; Entelia-Core ([`core.md`](core.md)) composes the actual system from programs on it.

**Completion criteria.** The Typed Program Model is complete when it has:

- **Expressiveness.** A developer can define any program's execution relation using the operations of the common machine.
- **Composability.** Executors running different programs are created and interact in the same machine.
- **Safety preservation.** No choice or combination of programs breaks the guarantees of the models below. These need no conformance: The Distributed Execution Model checks legality on every commit ([what the execution models already decide](#what-the-lower-models-already-decide)). Only the guarantees the Typed Program Model adds ([the guarantees of typed programs](#guarantees-of-the-common-model)) depend on conformance, for the executors they name: $\operatorname{Conforms}_A\Rightarrow\operatorname{Guarantees}_A$.

The Typed Program Model holds whatever the programs are for. Root, authority, authentication, requests, Provider, Auth and the concrete behaviour of Workers are not Typed Program Model concepts. The Concrete Execution Model, an instance of the Typed Program Model, fixes the data, the execution contract and the interfaces ([`cem.md`](cem.md) K0, K11); Entelia-Core fixes the initial configuration and treats Root and Provider as ordinary executors and roles ([`core.md`](core.md) [the purpose of system composition](core.md#purpose-and-scope), [bootstrap](core.md#bootstrap-the-actual-systems-initial-configuration)); both leave authentication to programs. Agent and Tool are standard executors of Entelia-SEL, built on Core.

The Distributed Execution Model answers how a given local execution is applied safely while other executors commit. It leaves open what an executor is for. Typed Program Model's question: **for which executor does which program run, which local executions does it produce, and how is that realized by the Distributed Execution Model?**

**The Typed Program Model in one sentence.** the Typed Program Model defines type-indexed specialized executor machines over a common executor machine, by dispatching each executor's execution semantics according to its type.

| Model | Semantic extension |
|---|---|
| Mathematical Foundations | the structure of the common executor machine |
| Atomic Execution Model | its unit executions, applied atomically |
| Distributed Execution Model | their asynchronous, distributed realization |
| Typed Program Model | its specialization by type: developer-defined programs |

Every model below uses one common relation for all executors: $\chi$ in $\mathsf M_1$ and $\mathsf M_2$, and $\ell$ from $\mathsf M_3$ to the Distributed Execution Model ("common relations, not per-executor programs", Foundation Definition 2.2). The Typed Program Model keeps this. Its program relation $\mathcal B$ ([program dispatch](#program-dispatch)) is again one relation for all executors. It selects a type's program from the executor's own data, and assigns no executor a program of its own.

**Scope.** the Typed Program Model is a specification of interfaces and their semantics, not of concrete programs.

| | Contains |
|---|---|
| Model (this document) | interfaces, their semantics, their realization through the Distributed Execution Model, and the guarantees that follow |
| Concrete Execution Model ([`cem.md`](cem.md)) and Entelia-Core ([`core.md`](core.md)) | one instance $\mathcal I_{\mathrm{CEM}}$: its data, its types and programs, its initial state, its Worker contract, and the system invariants proved for it |
| SDK | programming interfaces corresponding to the model |
| Implementation | concrete realizations: credential formats, authentication mechanisms, policy languages, agent algorithms, program loading, processes |

The Typed Program Model proves the properties needed to establish the interface semantics and their realization, for every instance.

**Inherited unchanged.** Foundation M0–M5, the Atomic Execution Model and the Distributed Execution Model with all their theorems. The Typed Program Model adds no transition, no operation and no Distributed Execution Model state.

## What the lower models already decide

| Fact | Source | Consequence for Typed Program Model |
|---|---|---|
| Endpoint ownership is linear: an endpoint is never copied and is moved only by its owner, to a neighbour | M5, Theorems 5.9, 5.11 | Endpoint ownership is the unforgeable resource capability Foundation guarantees. Holding an endpoint to a service is structural access to it. |
| Endpoints are transferable | M5, Rule 5.6 | Holding an endpoint does not establish who first received it. |
| Data are copyable: Spawn gives the child a copy of a summand of the parent's data, and $\ell$ may copy | M5, Rule 5.4 | A value carried in a message can be copied and resent by anyone who received it; private data are still isolated (Theorem 5.10). |
| An executor's private data change only by its own steps | M5, Theorem 5.10 | Its committed state depends only on its own commits. Its later behaviour still depends on what arrives and on endpoints transferred to it. |
| Connected components never merge | M5, Theorem 5.12 | Executors that must ever interact are in one component, from $M_0$ or by creation inside it. A user arrives as input at an executor already in the system. |
| A transfer $\mathsf{xfer}(p,q)$ or a duplication along $q$ reaches the owner of $\bar q$ at the commit, possibly the actor itself | M5, Rules 5.5, 5.6 (self-targets); Distributed Execution Model realization | A reply over $q$ reaches the current peer, which need not be the executor that wrote what was read. |
| The Distributed Execution Model checks Foundation legality and $\ell$ on every commit, whoever proposes it, and nothing else about which execution is chosen | [machine transitions](distributed.md#distributed-execution-model-transitions) | Which execution a program chooses is not enforced by the Distributed Execution Model. Program properties hold only for conforming commits ([conformance](#conformance)). |
| The Worker observes exactly $(d,O^\Lambda,h^\Lambda\vert_{O^\Lambda})$ | [local view](distributed.md#local-view), [sufficiency of the observation](distributed.md#sufficiency-of-the-observation) | A program is a function of that input. |
| Every local execution under a held right, $\operatorname{LExec}_n$, is committed in every reachable state, whatever others committed since observation; its spawned data and final private data are the local ones | [realizability under a held right](distributed.md#realizability-under-a-held-right), [completeness of closed views](distributed.md#completeness-of-closed-views), [view advancement by own commits](distributed.md#view-advancement-by-own-commits) | Properties of a conforming local execution transfer to the actual Atomic Execution Model state, and a conforming Worker is never forced to restart by others' commits. |
| An executor declares that it has nothing to do by the empty commit $(a,(),\Lambda)$; it is not executable while its context is the one declared, and no new execution of it is delegated | [Worker semantics](execution.md#worker-semantics), [preservation of executability](distributed.md#preserving-executable) | Declaring $()$ is a program's decision ([executability](execution.md#executable)): a program that waits on external input never declares it ([external input and boundaries](#external-input-and-boundaries)). See [the empty execution of a program](#empty-execution-of-a-program). |
| Restore replays a prefix of the journal | Atomic Execution Model | the Typed Program Model keeps its state in executor data and channels, so restore needs nothing new. External effects are not undone ([durability](distributed.md#durability), principles §9). |

## Typed executors

<a id="typed-instance"></a>**Typed instance.**

$$\mathcal I=(C,\ \ell,\ \mathcal T,\ \operatorname{dec}),\qquad \operatorname{dec}:C\rightharpoonup\textstyle\sum_{\tau\in\mathcal T}S_\tau .$$

The Typed Program Model fixes the parameters that the lower models leave open. The Atomic Execution Model and the Distributed Execution Model are instantiated with this $C$ and $\ell$, without change. $\operatorname{dec}(d)=(\tau,s)$ reads private data as a type and a state. Data that do not decode are untyped. They are allowed, and no Typed Program Model guarantee speaks about them.

<a id="executor-type"></a>**Executor type.**

$$\tau=(S_\tau,\ \operatorname{Init}_\tau,\ \mathcal B_\tau),\qquad \mathcal B_\tau\subseteq\mathit{View}\times\mathit{LocalExecution}.$$

$\mathit{View}$ is the set of Distributed Execution Model local views ([local view](distributed.md#local-view)). $\mathcal B_\tau$ is the type's program: from the observed view, which local executions it may commit. It is a relation, so nondeterminism and external input ([external input and boundaries](#external-input-and-boundaries)) are part of it. It must satisfy four clauses:

1. **Observable input only.** If $\Lambda_1\sim\Lambda_2$ ([local view](distributed.md#local-view)), then $(\Lambda_1,\hat w)\in\mathcal B_\tau\iff(\Lambda_2,\hat w)\in\mathcal B_\tau$.
2. **Locally legal.** $(\Lambda,\hat w)\in\mathcal B_\tau\Rightarrow\exists\Lambda'.\ \operatorname{LExec}(\Lambda,\hat w,\Lambda')$. The Distributed Execution Model's commit additionally requires $\operatorname{LExec}_n$: a $\mathsf{term}$ only at $n=0$ from a closed view ([local execution](distributed.md#local-execution)). The Worker checks it from its right and view. The executions committable for a program under a right $(w,x,n,\Lambda,j)$ are the intersection $\{\hat w\mid(\Lambda,\hat w)\in\mathcal B_\tau\land\exists\Lambda'.\ \operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\}$, and the Typed Program Model assumes no progress beyond it. If the intersection is empty, no conforming non-empty commit exists under that right; nothing guarantees that the program splits its execution, or that a later activation offers a committable $\mathsf{term}$.
3. **Type kept at commit boundaries.** Unless $\hat w$ ends with $\mathsf{term}$, the private data at the end of $\hat w$ decode with type $\tau$. Data in the middle of an execution are unrestricted: reads, computes and writes may pass through untyped temporary data.
4. **Children typed.** Every $\mathsf{spawn}(v,\cdot,\cdot)$ in $\hat w$ has $\operatorname{dec}(v)=(\tau',s_0)$ with $s_0\in\operatorname{Init}_{\tau'}$.

The empty execution is in [the empty execution of a program](#empty-execution-of-a-program).

Type stability concerns the committed states of one executor, identified by its Atomic Execution Model allocation identity $\mathrm{cre}$, not by its name: names are reused, identities are not.

<a id="program-dispatch"></a>**Program dispatch.** Write $\operatorname{type}(d)=\tau$ when $\operatorname{dec}(d)=(\tau,\cdot)$. Typed Program Model's common program relation is

$$\mathcal B(\Lambda,\hat w)\iff\exists\tau\in\mathcal T.\ \operatorname{type}(d^\Lambda)=\tau\ \land\ \mathcal B_\tau(\Lambda,\hat w).$$

$\tau$ is unique, because $\operatorname{dec}$ is a function. An untyped executor has no program, so it has no conforming execution. In an implementation this is a `match` on the executor's type that runs the type's program. Every branch yields an ordinary Distributed Execution Model local execution.

The types partition the typed data:

$$C_\tau=\{d\in C\mid\operatorname{type}(d)=\tau\},\qquad C_{\mathrm{typed}}=\bigsqcup_{\tau\in\mathcal T}C_\tau .$$

What is partitioned is the logical execution semantics, not the Atomic Execution Model state or the physical execution. Executors of different types share channels and interact through them. With this notation, clause 3 and [type stability](#type-stability) say that a conforming commit by an executor that continues keeps it in its part: $d\in C_\tau$ and $a[d]\to a[d']$ by a conforming commit imply $d'\in C_\tau$.

**No $\operatorname{Supports}(w,\tau)$, no Worker registry, no scheduling semantics.** Which Worker runs which type is how an implementation meets the conformance contract ([conformance](#conformance)), not part of it.

<a id="empty-execution-of-a-program"></a>**Empty execution of a program.** [Worker semantics](execution.md#worker-semantics) makes declaring $()$ the program's decision: a program that must run again without a change to its context does not declare it ([executability](execution.md#executable), [external input and boundaries](#external-input-and-boundaries)). Over non-empty local executions alone, conformance ([conformance](#conformance)) would say nothing about the empty commit. So $\mathcal B_\tau\subseteq\mathit{View}\times(\mathit{LocalExecution}\cup\{()\})$, and the empty commit $(a,(),\Lambda)$ under $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ conforms when $(\Lambda,())\in\mathcal B_\tau$. Clauses 2–4 hold for $()$ trivially; clause 1 applies.

- **Why necessary.** [conforming run](#conforming-run) requires every commit of $A$ to conform; for the empty commit that is undefined. And a Worker that declares $()$ for a conforming executor against its program makes it not executable on that context ([executability](execution.md#executable)): the program's "I must run again" is lost.
- **Why the Typed Program Model.** When to declare $()$ is program semantics; the Atomic Execution Model and the Distributed Execution Model only record it.
- **Why not derived.** No existing clause speaks about the empty commit.
- **What it excludes.** Nothing in the lower models. For executors of $A$, an empty commit the program does not allow. No safety guarantee ([the guarantees of typed programs](#guarantees-of-the-common-model)) depends on it: the empty commit changes no data. It matters for liveness under [Worker semantics](execution.md#worker-semantics)'s contracts.

## Conformance

<a id="conforming-commit"></a>**Conforming commit.** A commit $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ in a state where $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ **conforms** when $\mathcal B(\Lambda,\hat w)$, that is, $(\Lambda,\hat w)\in\mathcal B_\tau$ for $\tau=\operatorname{type}(d^\Lambda)$. The Distributed Execution Model applies a commit only with $\operatorname{LExec}_n$, so an applied conforming commit lies in the intersection of clause 2. For the empty commit ($\hat w=()$), see [the empty execution of a program](#empty-execution-of-a-program).

<a id="conforming-run"></a>**Conforming run.** A run conforms for a set $A$ of executor identities when every commit of every executor of $A$ conforms, and every executor of $A$ starts typed: it is in $M_0$ with a typed initial state, or it was spawned by a conforming commit.

<a id="workers-conformance-contract"></a>**Worker's conformance contract.** Conformance is a hypothesis on the Workers that hold rights of the executors of $A$, not something the Distributed Execution Model checks:

| Model | Requirement on a Worker |
|---|---|
| the Atomic Execution Model, Distributed Execution Model | start an execution only for an executable executor (selection contract, [Worker semantics](execution.md#worker-semantics); acquire premise, [preservation of executability](distributed.md#preserving-executable)); hold a valid right and propose an execution with $\operatorname{LExec}_n$ (checked) |
| Typed Program Model | propose an execution of the executor's program, $(\Lambda,\hat w)\in\mathcal B_\tau$ (assumed, for the executors named) |
| Concrete Execution Model | the Concrete Execution Model Worker's behaviour and failure semantics, for the instance $\mathcal I_{\mathrm{CEM}}$ ([`cem.md`](cem.md)) |
| Implementation | select and run the right program correctly |

Every Typed Program Model theorem names the set $A$ whose Workers it assumes conform. Nothing is assumed of executors outside $A$. **A Worker that does not conform, holding a right of an executor in $A$, voids every guarantee that depends on that executor.** Supporting such Workers is not a requirement, so the Distributed Execution Model's commit rule is unchanged.

## Guarantees of the common model

| ID | Statement | Status |
|---|---|---|
| <a id="type-stability"></a>Type stability | In a run that conforms for $\{a\}$, every committed state in which $a$ exists decodes with the type of its creation. | proved (`type_stability`) |
| <a id="typed-creation"></a>Typed creation | A child spawned by a conforming commit starts, in the actual Atomic Execution Model state, with the data its creator's local execution gave it: a typed initial state of its decoded type. | proved (`typed_creation`) |
| [Preservation of other executors](#preservation-of-other-executors) | [type stability](#type-stability) and [typed creation](#typed-creation) for $a$ are not affected by the commits of other executors. | proved (`other_executors_preserved`), with the scope below |

**Scope of [preservation of other executors](#preservation-of-other-executors).** [preservation of other executors](#preservation-of-other-executors) covers only [type stability](#type-stability) and [typed creation](#typed-creation). It does not say that a program's behaviour is independent of other executors: incoming data and endpoints transferred to $a$ change its later observations and behaviour. The proof accounts for each kind of step:

- **creation:** $a$ is typed at creation by [conforming run](#conforming-run);
- **own commits:** clause 3 and [view advancement by own commits](distributed.md#view-advancement-by-own-commits) (the actual private data are the local final data);
- **other executors' commits:** they never change $a$'s private data (Theorem 5.10);
- **termination:** $a$ no longer exists, so nothing is claimed;
- **restore:** the restored state is the replay of a journal prefix. Every executor in it is in a state that the run committed, under the same identity, so [type stability](#type-stability) holds there. An executor created after the prefix does not exist in the restored state.

"the Typed Program Model runs are the Distributed Execution Model runs" holds by construction (Typed Program Model adds no transition), so it is not stated as a result.

## Programs of a particular system

The Typed Program Model specifies no particular type. The Concrete Execution Model fixes no type either: its types are open, and its registry and provider programs are witnesses ([concrete programs](cem.md#concrete-programs)). User, Root and the Generic Provider are Entelia-Core's ([`core.md`](core.md)); Session, Agent, Tool and the other standard executors are in Entelia-SEL. All are on the instance $\mathcal I_{\mathrm{CEM}}$ ([`cem.md`](cem.md)). Every Typed Program Model result holds for that instance.

## External input and boundaries

External input is nondeterminism of a program: $\mathcal B_\tau$ allows several local executions for one view, and the Worker's choice among them is the input. Its data enter by Compute, so the instance's $\ell$ must allow those Compute steps for the boundary types. Every guarantee that depends on the external world (an input came from the party it claims; an external effect happened once) is a stated hypothesis on the boundary executor's Worker, never a consequence of the model.

## Not in the Typed Program Model

- **In the Concrete Execution Model** ([`cem.md`](cem.md)): the data representation, the execution contract and the concrete behaviour of Workers, the interfaces, and composition (registration, discovery, provisioning) by ordinary programs, shown by witnesses.
- **In Entelia-Core** ([`core.md`](core.md)): the initial configuration with Root, and the system programs User, Root and Generic Provider. Identity, authority, authentication and authorization are left to programs.
- **In Entelia-SEL** ([`sel.md`](sel.md), [`overview.md`](overview.md) §1.2): Session, Agent, Tool, Workspace, Model, MCP, Sandbox, human interaction.
- **In no model:** Atomic Execution Model-level or Distributed Execution Model-level authorization, a Worker registry, a global scheduler, and concrete credentials, tokens or policy languages (implementation).

## Lean formalization

| Part | Content |
|---|---|
| <a id="definitions-and-statements"></a>Definitions and statements | Typed Program Model instance, types, dispatch, the empty execution, conformance ([typed executors](#typed-executors), [conformance](#conformance)); statements [the guarantees of typed programs](#guarantees-of-the-common-model): `Specialized/Instance.lean`, `Specialized/Statements.lean` |
| <a id="proofs"></a>Proofs | Proofs of [the guarantees of typed programs](#guarantees-of-the-common-model) from the Distributed Execution Model and Atomic Execution Model theorems, including restore: `Specialized/Proofs/` |
| <a id="concrete-run"></a>Concrete run | A concrete run: two types, a typed spawn, an empty commit, a non-conforming executor outside $A$ that cannot break $A$'s guarantees, a restore: `Specialized/Run.lean` |
| <a id="audit"></a>Audit | Axiom audit and `leanchecker`: only `propext` and `Quot.sound`; `leanchecker` exits 0; no `sorry`, `admit` or `axiom` |

<a id="how-the-lean-reads-the-specification"></a>**How the Lean reads the specification.** The Lean adds no definition beyond the specification. Four readings fix what the text leaves informal:

- **Instance.** `Instance` holds $\ell$, $\mathcal T$, $S_\tau$, $\operatorname{dec}$, $\operatorname{Init}_\tau$ and $\mathcal B_\tau$; the empty execution $()$ is the empty list, which no non-empty local execution is ([the empty execution of a program](#empty-execution-of-a-program)). `Instance.WellFormed` is clauses 1–4.
- **Conforming run ([conforming run](#conforming-run)).** `ConformingStep` is a Distributed Execution Model step in which every commit of an executor of $A$, and every commit that creates an executor of $A$ (`Creates`: a live executor gets an identity allocated by the appended record), conforms (`ConformingCommit`). "Spawned by a conforming commit" is the second part; nothing is required of other commits. `InitiallyTyped` is the condition on $M_0$.
- **"The type of its creation" ([type stability](#type-stability)).** `creationData` reads an executor's creation data from the current journal: its data in $M_0$ for $\mathrm{gen}(a)$, the data of the spawn step that allocated $\mathrm{at}(\eta,i,n)$ otherwise. [type stability](#type-stability) states that this is a typed initial state of a type $\tau$ and that the current data have type $\tau$, in every state of a conforming run, including after restores. The proof keeps the statement for the replay of every journal prefix (`TypeStablePrefixes`), so a restore, which replays a prefix, keeps it.
- <a id="preservation-of-other-executors"></a>**Preservation of other executors.** Stated as the fact behind it: a commit of one executor, empty or not, conforming or not, leaves every other live executor live with the same identity and data. It needs neither conformance nor reachability.

The concrete run reads the Distributed Execution Model run (`Distributed/Run.lean`) under a parity instance: data $d\neq0$ have type even or odd, $0$ is untyped, initial states are $\le 9$, and each program allows $()$ and every execution that keeps its type and spawns typed initial states. $A=\{1,3,2\}$. Executor $0$ is outside $A$ and does not conform: its read and compute turn $5$ (odd) into $6$ (even) (`executor0_not_conforming`, `executor0_type_changed`). Its commit that creates the child conforms. The run conforms for $A$ through the empty commit of $3$ and the restore (`run_conforming`). [type stability](#type-stability) holds after the restore (`type_stable_after_restore`) and for the live child (`child_typed`); the child is created typed (`child_created`, [typed creation](#typed-creation)); and $0$'s non-conforming commit leaves $1$ unchanged (`others_kept`, [preservation of other executors](#preservation-of-other-executors)).

<a id="lean-names-of-typed-programs"></a>**Lean names of typed programs.**

| Specification | Lean |
|---|---|
| [Type stability](#type-stability) | `TypeStability`, `type_stability` |
| [Typed creation](#typed-creation) | `TypedCreation`, `typed_creation` |
| [Preservation of other executors](#preservation-of-other-executors) | `OtherExecutorsPreserved`, `other_executors_preserved` |
| the instance $(C,\ell,\mathcal T,\operatorname{dec})$ with $S_\tau$, $\operatorname{Init}_\tau$, $\mathcal B_\tau$ | `Instance` (fields `ℓ`, `T`, `S`, `dec`, `Init`, `program`) |
| $\operatorname{type}(d)$; a typed initial state | `typeOf`; `TypedInitialData` |
| clauses 1–4 | `Instance.WellFormed` (fields `observable`, `legal`, `typeKept`, `childrenTyped`) |
| the common program relation $\mathcal B$ ([program dispatch](#program-dispatch)) | `DispatchedProgram` |
| conforming commit ([conforming commit](#conforming-commit)) | `ConformingCommit` |
| conforming run for $A$ ([conforming run](#conforming-run)) | `ConformingStep`, `Creates`, `sem`, `ConformingReachable` |
| the condition on $M_0$ | `InitiallyTyped` |
| the type of its creation | `creationData` |

## Notes

- **Conformance is realistic for nondeterministic programs.** Clauses 2–4 are structural. An SDK can enforce them whatever a program's choices, so an LLM-driven program can still conform.
- **The empty commit and conformance.** See [the empty execution of a program](#empty-execution-of-a-program).

## Scope summary

1. **The Typed Program Model is pure specialization and conformance.** It contains the instance $(C,\ell,\mathcal T,\operatorname{dec})$, types $(S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau)$, dispatch, type stability, typed creation, conformance, the empty execution, and the realization through the Distributed Execution Model. Authority, requests and the system's programs are Entelia-Core questions.
2. **The empty execution ([the empty execution of a program](#empty-execution-of-a-program)).** $\mathcal B_\tau$ decides when a program declares $()$; conformance covers the empty commit.
