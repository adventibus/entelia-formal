# Entelia — Specialized Executor Machine (SEM)

**Released in v0.1.0 (2026-12-07).** **Specification, started 2026-12-05, revised 2026-12-06 for E12, D12 and option 3 · approved 2026-12-06 · reduced 2026-12-06 to pure specialization and conformance (S10); authority, requests and the system's programs moved to Entelia-Core (since 2026-12-07 split into the CEM, [`cem.md`](cem.md), and Entelia-Core, [`core.md`](core.md))** · Depends on the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Approved items are marked **(approved)**. Items still proposed carry the four answers of the design rules (why necessary, why this model, why not derived, what it excludes) and are marked **(proposed)**. The earlier SEM draft (standard Providers on a Root and EM-level authorization) is in the Git history at `4ff51d2`. It depends on concepts that no longer exist and is not restored.

## S0. Purpose and scope

**Problem.** How does each executor run a program that a developer defines? Entelia's purpose is to let developers define arbitrary programs and run them in a safe distributed execution environment. The SEM gives developer-defined programs their execution semantics. It is the last general model: like the models below it, it assumes nothing about how a particular Entelia system is built. The CEM ([`cem.md`](cem.md)) is an instantiation of the SEM, not a further machine; Entelia-Core ([`core.md`](core.md)) composes the actual system from programs on it.

**Completion criteria.** The SEM is complete when it has:

- **Expressiveness.** A developer can define any program's execution relation using the operations of the common machine.
- **Composability.** Executors running different programs are created and interact in the same machine.
- **Safety preservation.** No choice or combination of programs breaks the guarantees of the models below. These need no conformance: the DEM checks legality on every commit (S1). Only the guarantees the SEM adds (S-1–S-3) depend on conformance, for the executors they name: $\operatorname{Conforms}_A\Rightarrow\operatorname{Guarantees}_A$.

The SEM holds whatever the programs are for. Root, authority, authentication, requests, Provider, Auth and the concrete behaviour of Workers are not SEM concepts. The CEM, an instance of the SEM, fixes the data, the execution contract and the interfaces ([`cem.md`](cem.md) K0, K11); Entelia-Core fixes the initial configuration and treats Root and Provider as ordinary executors and roles ([`core.md`](core.md) C0, C7); both leave authentication to programs. Agent and Tool are standard executors of Entelia-SEL, built on Core.

The DEM answers how a given local execution is applied safely while other executors commit. It leaves open what an executor is for. SEM's question: **for which executor does which program run, which local executions does it produce, and how is that realized by the DEM?**

**SEM in one sentence.** SEM defines type-indexed specialized executor machines over a common executor machine, by dispatching each executor's execution semantics according to its type.

| Model | Semantic extension |
|---|---|
| Mathematical Foundations | the structure of the common executor machine |
| EM | its unit executions, applied atomically |
| DEM | their asynchronous, distributed realization |
| SEM | its specialization by type: developer-defined programs |

Every model below uses one common relation for all executors: $\chi$ in $\mathsf M_1$ and $\mathsf M_2$, and $\ell$ from $\mathsf M_3$ to the DEM ("common relations, not per-executor programs", Foundation Definition 2.2). SEM keeps this. Its program relation $\mathcal B$ (S2.3) is again one relation for all executors. It selects a type's program from the executor's own data, and assigns no executor a program of its own.

**Scope.** SEM is a specification of interfaces and their semantics, not of concrete programs.

| | Contains |
|---|---|
| Model (this document) | interfaces, their semantics, their realization through the DEM, and the guarantees that follow |
| CEM ([`cem.md`](cem.md)) and Entelia-Core ([`core.md`](core.md)) | one instance $\mathcal I_{\mathrm{CEM}}$: its data, its types and programs, its initial state, its Worker contract, and the system invariants proved for it |
| SDK | programming interfaces corresponding to the model |
| Implementation | concrete realizations: credential formats, authentication mechanisms, policy languages, agent algorithms, program loading, processes |

SEM proves the properties needed to establish the interface semantics and their realization, for every instance.

**Inherited unchanged.** Foundation M0–M5, the EM and the DEM with all their theorems. SEM adds no transition, no operation and no DEM state.

## S1. What the lower models already decide

| Fact | Source | Consequence for SEM |
|---|---|---|
| Endpoint ownership is linear: an endpoint is never copied and is moved only by its owner, to a neighbour | M5, Theorems 5.9, 5.11 | Endpoint ownership is the unforgeable resource capability Foundation guarantees. Holding an endpoint to a service is structural access to it. |
| Endpoints are transferable | M5, Rule 5.6 | Holding an endpoint does not establish who first received it. |
| Data are copyable: Spawn gives the child a copy of a summand of the parent's data, and $\ell$ may copy | M5, Rule 5.4 | A value carried in a message can be copied and resent by anyone who received it; private data are still isolated (Theorem 5.10). |
| An executor's private data change only by its own steps | M5, Theorem 5.10 | Its committed state depends only on its own commits. Its later behaviour still depends on what arrives and on endpoints transferred to it. |
| Connected components never merge | M5, Theorem 5.12 | Executors that must ever interact are in one component, from $M_0$ or by creation inside it. A user arrives as input at an executor already in the system. |
| A transfer $\mathsf{xfer}(p,q)$ or a duplication along $q$ reaches the owner of $\bar q$ at the commit, possibly the actor itself | M5, Rules 5.5, 5.6 (self-targets); DEM realization | A reply over $q$ reaches the current peer, which need not be the executor that wrote what was read. |
| The DEM checks Foundation legality and $\ell$ on every commit, whoever proposes it, and nothing else about which execution is chosen | DEM D6 | Which execution a program chooses is not enforced by the DEM. Program properties hold only for conforming commits (S3). |
| The Worker observes exactly $(d,O^\Lambda,h^\Lambda\vert_{O^\Lambda})$ | DEM D2, D-O | A program is a function of that input. |
| Every local execution under a held right, $\operatorname{LExec}_n$, is committed in every reachable state, whatever others committed since observation; its spawned data and final private data are the local ones | DEM D-T at the DEM, D-I, D-V2 | Properties of a conforming local execution transfer to the actual EM state, and a conforming Worker is never forced to restart by others' commits. |
| An executor declares that it has nothing to do by the empty commit $(a,(),\Lambda)$; it is not executable while its context is the one declared, and no new execution of it is delegated | EM E12, DEM D12 | Declaring $()$ is a program's decision (E12.3): a program that waits on external input never declares it (S6). See S2.4. |
| Restore replays a prefix of the journal | EM | SEM keeps its state in executor data and channels, so restore needs nothing new. External effects are not undone (DEM D7, principles §9). |

## S2. Typed executors

**S2.1 SEM instance (approved).**

$$\mathcal I=(C,\ \ell,\ \mathcal T,\ \operatorname{dec}),\qquad \operatorname{dec}:C\rightharpoonup\textstyle\sum_{\tau\in\mathcal T}S_\tau .$$

SEM fixes the parameters that the lower models leave open. The EM and the DEM are instantiated with this $C$ and $\ell$, without change. $\operatorname{dec}(d)=(\tau,s)$ reads private data as a type and a state. Data that do not decode are untyped. They are allowed, and no SEM guarantee speaks about them.

**S2.2 Executor type (approved).**

$$\tau=(S_\tau,\ \operatorname{Init}_\tau,\ \mathcal B_\tau),\qquad \mathcal B_\tau\subseteq\mathit{View}\times\mathit{LocalExecution}.$$

$\mathit{View}$ is the set of DEM local views (D2). $\mathcal B_\tau$ is the type's program: from the observed view, which local executions it may commit. It is a relation, so nondeterminism and external input (S6) are part of it. It must satisfy four clauses:

1. **Observable input only.** If $\Lambda_1\sim\Lambda_2$ (DEM D2), then $(\Lambda_1,\hat w)\in\mathcal B_\tau\iff(\Lambda_2,\hat w)\in\mathcal B_\tau$.
2. **Locally legal.** $(\Lambda,\hat w)\in\mathcal B_\tau\Rightarrow\exists\Lambda'.\ \operatorname{LExec}(\Lambda,\hat w,\Lambda')$. The DEM's commit additionally requires $\operatorname{LExec}_n$: a $\mathsf{term}$ only at $n=0$ from a closed view (DEM D3). The Worker checks it from its right and view. The executions committable for a program under a right $(w,x,n,\Lambda,j)$ are the intersection $\{\hat w\mid(\Lambda,\hat w)\in\mathcal B_\tau\land\exists\Lambda'.\ \operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\}$, and the SEM assumes no progress beyond it. If the intersection is empty, no conforming non-empty commit exists under that right; nothing guarantees that the program splits its execution, or that a later activation offers a committable $\mathsf{term}$.
3. **Type kept at commit boundaries.** Unless $\hat w$ ends with $\mathsf{term}$, the private data at the end of $\hat w$ decode with type $\tau$. Data in the middle of an execution are unrestricted: reads, computes and writes may pass through untyped temporary data.
4. **Children typed.** Every $\mathsf{spawn}(v,\cdot,\cdot)$ in $\hat w$ has $\operatorname{dec}(v)=(\tau',s_0)$ with $s_0\in\operatorname{Init}_{\tau'}$.

The empty execution is in S2.4.

Type stability concerns the committed states of one executor, identified by its EM allocation identity $\mathrm{cre}$, not by its name: names are reused, identities are not.

**S2.3 Dispatch (approved as the reading of S2.1–S2.2).** Write $\operatorname{type}(d)=\tau$ when $\operatorname{dec}(d)=(\tau,\cdot)$. SEM's common program relation is

$$\mathcal B(\Lambda,\hat w)\iff\exists\tau\in\mathcal T.\ \operatorname{type}(d^\Lambda)=\tau\ \land\ \mathcal B_\tau(\Lambda,\hat w).$$

$\tau$ is unique, because $\operatorname{dec}$ is a function. An untyped executor has no program, so it has no conforming execution. In an implementation this is a `match` on the executor's type that runs the type's program. Every branch yields an ordinary DEM local execution.

The types partition the typed data:

$$C_\tau=\{d\in C\mid\operatorname{type}(d)=\tau\},\qquad C_{\mathrm{typed}}=\bigsqcup_{\tau\in\mathcal T}C_\tau .$$

What is partitioned is the logical execution semantics, not the EM state or the physical execution. Executors of different types share channels and interact through them. With this notation, clause 3 and S-1 say that a conforming commit by an executor that continues keeps it in its part: $d\in C_\tau$ and $a[d]\to a[d']$ by a conforming commit imply $d'\in C_\tau$.

**No $\operatorname{Supports}(w,\tau)$, no Worker registry, no scheduling semantics (approved).** Which Worker runs which type is how an implementation meets the conformance contract (S3), not part of it.

**S2.4 The empty execution (approved).** E12 makes declaring $()$ the program's decision: a program that must run again without a change to its context does not declare it (E12.3, S6). $\mathcal B_\tau$ ranges only over non-empty local executions, so conformance (S3) says nothing about the empty commit. $\mathcal B_\tau\subseteq\mathit{View}\times(\mathit{LocalExecution}\cup\{()\})$, and the empty commit $(a,(),\Lambda)$ under $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ conforms when $(\Lambda,())\in\mathcal B_\tau$. Clauses 2–4 hold for $()$ trivially; clause 1 applies.

- **Why necessary.** S3.2 requires every commit of $A$ to conform; for the empty commit that is undefined. And a Worker that declares $()$ for a conforming executor against its program makes it not executable on that context (E12.3): the program's "I must run again" is lost.
- **Why SEM.** When to declare $()$ is program semantics; the EM and DEM only record it.
- **Why not derived.** No existing clause speaks about the empty commit.
- **What it excludes.** Nothing in the lower models. For executors of $A$, an empty commit the program does not allow. No safety guarantee (S-1–S-3) depends on it: the empty commit changes no data. It matters for liveness under E12's contracts.

## S3. Conformance (approved)

**S3.1 Conforming commit.** A commit $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ in a state where $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ **conforms** when $\mathcal B(\Lambda,\hat w)$, that is, $(\Lambda,\hat w)\in\mathcal B_\tau$ for $\tau=\operatorname{type}(d^\Lambda)$. The DEM applies a commit only with $\operatorname{LExec}_n$, so an applied conforming commit lies in the intersection of clause 2. For the empty commit ($\hat w=()$), see S2.4.

**S3.2 Conforming run for $A$.** A run conforms for a set $A$ of executor identities when every commit of every executor of $A$ conforms, and every executor of $A$ starts typed: it is in $M_0$ with a typed initial state, or it was spawned by a conforming commit.

**S3.3 Worker contract.** Conformance is a hypothesis on the Workers that hold rights of the executors of $A$, not something the DEM checks:

| Model | Requirement on a Worker |
|---|---|
| EM, DEM | start an execution only for an executable executor (selection contract, E12; acquire premise, D12); hold a valid right and propose an execution with $\operatorname{LExec}_n$ (checked) |
| SEM | propose an execution of the executor's program, $(\Lambda,\hat w)\in\mathcal B_\tau$ (assumed, for the executors named) |
| CEM | the CEM Worker's behaviour and failure semantics, for the instance $\mathcal I_{\mathrm{CEM}}$ ([`cem.md`](cem.md)) |
| Implementation | select and run the right program correctly |

Every SEM theorem names the set $A$ whose Workers it assumes conform. Nothing is assumed of executors outside $A$. **A Worker that does not conform, holding a right of an executor in $A$, voids every guarantee that depends on that executor.** Supporting such Workers is not a requirement, so the DEM's commit rule is unchanged.

## S4. Guarantees of the common model

| ID | Statement | Status |
|---|---|---|
| S-1 Type stability | In a run that conforms for $\{a\}$, every committed state in which $a$ exists decodes with the type of its creation. | proved (`type_stability`) |
| S-2 Typed creation | A child spawned by a conforming commit starts, in the actual EM state, with the data its creator's local execution gave it: a typed initial state of its decoded type. | proved (`typed_creation`) |
| S-3 Preservation | S-1 and S-2 for $a$ are not affected by the commits of other executors. | proved (`other_executors_preserved`), with the scope below |

**Scope of S-3.** S-3 covers only S-1 and S-2. It does not say that a program's behaviour is independent of other executors: incoming data and endpoints transferred to $a$ change its later observations and behaviour. The proof accounts for each kind of step:

- **creation:** $a$ is typed at creation by S3.2;
- **own commits:** clause 3 and D-V2 (the actual private data are the local final data);
- **other executors' commits:** they never change $a$'s private data (Theorem 5.10);
- **termination:** $a$ no longer exists, so nothing is claimed;
- **restore:** the restored state is the replay of a journal prefix. Every executor in it is in a state that the run committed, under the same identity, so S-1 holds there. An executor created after the prefix does not exist in the restored state.

"SEM runs are DEM runs" holds by construction (SEM adds no transition), so it is not stated as a result.

## S5. Programs of a particular system

The SEM specifies no particular type. The CEM fixes no type either: its types are open, and its registry and provider programs are witnesses (`cem.md` K9). User, Root and the Generic Provider are Entelia-Core's ([`core.md`](core.md)); Session, Agent, Tool and the other standard executors are in Entelia-SEL. All are on the instance $\mathcal I_{\mathrm{CEM}}$ ([`cem.md`](cem.md)). Every SEM result holds for that instance.

## S6. External input and boundaries

External input is nondeterminism of a program: $\mathcal B_\tau$ allows several local executions for one view, and the Worker's choice among them is the input. Its data enter by Compute, so the instance's $\ell$ must allow those Compute steps for the boundary types. Every guarantee that depends on the external world (an input came from the party it claims; an external effect happened once) is a stated hypothesis on the boundary executor's Worker, never a consequence of the model.

## S7. Not in SEM

- **In the CEM** ([`cem.md`](cem.md)): the data representation, the execution contract and the concrete behaviour of Workers, the interfaces, and composition (registration, discovery, provisioning) by ordinary programs, shown by witnesses.
- **In Entelia-Core** ([`core.md`](core.md)): the initial configuration with Root, and the system programs User, Root and Generic Provider. Identity, authority, authentication and authorization are left to programs.
- **In Entelia-SEL** ([`sel.md`](sel.md), [`overview.md`](overview.md) §1.2): Session, Agent, Tool, Workspace, Model, MCP, Sandbox, human interaction.
- **In no model:** EM-level or DEM-level authorization, a Worker registry, a global scheduler, and concrete credentials, tokens or policy languages (implementation).

## S8. Lean plan

| Stage | Work |
|---|---|
| S-L1 | SEM instance, types, dispatch, the empty execution, conformance (S2, S3); statements S-1–S-3. Done: `Specialized/Instance.lean`, `Specialized/Statements.lean` |
| S-L2 | Proofs of S-1–S-3 from the DEM and EM theorems, including restore. Done: `Specialized/Proofs/` |
| S-L3 | A concrete run: two types, a typed spawn, an empty commit, a non-conforming executor outside $A$ that cannot break $A$'s guarantees, a restore. Done: `Specialized/Run.lean` |
| S-L4 | Axiom audit, `leanchecker`, review. Done 2026-12-06: only `propext` and `Quot.sound`; `leanchecker` exits 0; no `sorry`, `admit` or `axiom` |

**S8.1 How the Lean reads the specification.** No definition beyond the specification was needed. Four readings fix what the text leaves informal:

- **Instance.** `Instance` holds $\ell$, $\mathcal T$, $S_\tau$, $\operatorname{dec}$, $\operatorname{Init}_\tau$ and $\mathcal B_\tau$; the empty execution $()$ is the empty list, which no non-empty local execution is (S2.4). `Instance.WellFormed` is clauses 1–4.
- **Conforming run (S3.2).** `ConformingStep` is a DEM step in which every commit of an executor of $A$, and every commit that creates an executor of $A$ (`Creates`: a live executor gets an identity allocated by the appended record), conforms (`ConformingCommit`). "Spawned by a conforming commit" is the second part; nothing is required of other commits. `InitiallyTyped` is the condition on $M_0$.
- **"The type of its creation" (S-1).** `creationData` reads an executor's creation data from the current journal: its data in $M_0$ for $\mathrm{gen}(a)$, the data of the spawn step that allocated $\mathrm{at}(\eta,i,n)$ otherwise. S-1 states that this is a typed initial state of a type $\tau$ and that the current data have type $\tau$, in every state of a conforming run, including after restores. The proof keeps the statement for the replay of every journal prefix (`TypeStablePrefixes`), so a restore, which replays a prefix, keeps it.
- **S-3.** Stated as the fact behind it: a commit of one executor, empty or not, conforming or not, leaves every other live executor live with the same identity and data. It needs neither conformance nor reachability.

The concrete run reads the DEM run (`Distributed/Run.lean`) under a parity instance: data $d\neq0$ have type even or odd, $0$ is untyped, initial states are $\le 9$, and each program allows $()$ and every execution that keeps its type and spawns typed initial states. $A=\{1,3,2\}$. Executor $0$ is outside $A$ and does not conform: its read and compute turn $5$ (odd) into $6$ (even) (`executor0_not_conforming`, `executor0_type_changed`). Its commit that creates the child conforms. The run conforms for $A$ through the empty commit of $3$ and the restore (`run_conforming`). S-1 holds after the restore (`type_stable_after_restore`) and for the live child (`child_typed`); the child is created typed (`child_created`, S-2); and $0$'s non-conforming commit leaves $1$ unchanged (`others_kept`, S-3).

**S8.2 Lean names.**

| Specification | Lean |
|---|---|
| S-1 | `TypeStability`, `type_stability` |
| S-2 | `TypedCreation`, `typed_creation` |
| S-3 | `OtherExecutorsPreserved`, `other_executors_preserved` |
| the instance $(C,\ell,\mathcal T,\operatorname{dec})$ with $S_\tau$, $\operatorname{Init}_\tau$, $\mathcal B_\tau$ | `Instance` (fields `ℓ`, `T`, `S`, `dec`, `Init`, `program`) |
| $\operatorname{type}(d)$; a typed initial state | `typeOf`; `TypedInitialData` |
| clauses 1–4 | `Instance.WellFormed` (fields `observable`, `legal`, `typeKept`, `childrenTyped`) |
| the common program relation $\mathcal B$ (S2.3) | `DispatchedProgram` |
| conforming commit (S3.1) | `ConformingCommit` |
| conforming run for $A$ (S3.2) | `ConformingStep`, `Creates`, `sem`, `ConformingReachable` |
| the condition on $M_0$ | `InitiallyTyped` |
| the type of its creation | `creationData` |

## S9. Review notes

- **Conformance is realistic for nondeterministic programs.** Clauses 2–4 are structural. An SDK can enforce them whatever a program's choices, so an LLM-driven program can still conform.
- **The empty commit and conformance.** See S2.4.
- **Review corrections (2026-12-06).** Clause 2 no longer says that a program ends its executor under a fresh right: committable executions are the intersection of $\mathcal B_\tau$ with $\operatorname{LExec}_n$, with no progress assumed beyond it. The safety-preservation criterion (S0) separates the unconditional structural safety of the models below from the SEM's guarantees, which alone depend on conformance.
- **Moved to Entelia-Core.** The authority component and its clause (formerly S2.4), the request convention (formerly S2.5), the interfaces of Provider, Auth, Agent, Tool and users (formerly S5), and the S-4 counterexample. They were input to the Core specification, not decisions; the Core rewrite of 2026-12-06 left authority, authentication and requests to programs (now [`cem.md`](cem.md) K11).

## S10. Decisions (2026-12-06)

1. **The SEM is pure specialization and conformance.** It keeps the instance $(C,\ell,\mathcal T,\operatorname{dec})$, types $(S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau)$, dispatch, type stability, typed creation, conformance, the empty execution, and the realization through the DEM. Authority, requests and the system's programs move to Entelia-Core. This supersedes the earlier decisions on authority (clause 5, adopted) and on requests (an SDK convention): both are now Core questions.
2. **The empty execution (S2.4): adopted.** $\mathcal B_\tau$ decides when a program declares $()$; conformance covers the empty commit.

Earlier approvals: the SEM instance, executor types, dispatch, no Worker registry (S2.1–S2.3), conformance (S3), S-1–S-3.
