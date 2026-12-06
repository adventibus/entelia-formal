# Entelia — Specialized Executor Machine (SEM)

**Specification draft, started 2026-12-05, revised 2026-12-06 for E12, D12 and option 3 · partly approved (S10)** · Depends on the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Approved items are marked **(approved)**. Items still proposed carry the four answers of the design rules (why necessary, why this model, why not derived, what it excludes) and are marked **(proposed)**. The earlier SEM draft (standard Providers on a Root and EM-level authorization) is in the Git history at `4ff51d2`. It depends on concepts that no longer exist and is not restored.

## S0. Purpose and scope

**Problem.** How does each executor run a program that a developer defines? Entelia's purpose is to let developers define arbitrary programs and run them in a safe distributed execution environment. The SEM gives developer-defined programs their execution semantics. It is the end point of the modelling: no further machine follows it.

**Completion criteria.** The SEM is complete when it has:

- **Expressiveness.** A developer can define any program's execution relation using the operations of the common machine.
- **Composability.** Executors running different programs are created and interact in the same machine.
- **Safety preservation.** No choice or combination of programs breaks the guarantees of the models below: $\forall\mathcal B_\tau.\ \operatorname{Conforms}(\mathcal B_\tau)\Rightarrow\operatorname{Safe}(\mathsf M_{\mathcal B_\tau})$.

Provider, Auth, Agent and Tool are programs defined with these properties, not machines.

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
| SDK | programming interfaces corresponding to the model |
| Implementation | concrete realizations: credential formats, authentication mechanisms, policy languages, agent algorithms, program loading, processes |

SEM proves the properties needed to establish the interface semantics and their realization. It does not prove the security of an authentication mechanism or the quality of an agent's results.

**Inherited unchanged.** Foundation M0–M5, the EM and the DEM with all their theorems. SEM adds no transition, no operation and no DEM state.

## S1. What the lower models already decide

| Fact | Source | Consequence for SEM |
|---|---|---|
| Endpoint ownership is linear: an endpoint is never copied and is moved only by its owner, to a neighbour | M5, Theorems 5.9, 5.11 | Endpoint ownership is the unforgeable resource capability Foundation guarantees. Holding an endpoint to a service is structural access to it. |
| Endpoints are transferable | M5, Rule 5.6 | Holding an endpoint does not establish who first received it. |
| Data are copyable: Spawn gives the child a copy of a summand of the parent's data, and $\ell$ may copy | M5, Rule 5.4 | A value carried in a message can be copied and resent by anyone who received it. Data-based authentication is not thereby impossible: private data are isolated (Theorem 5.10), so a value an executor never writes stays its own. |
| An executor's private data change only by its own steps | M5, Theorem 5.10 | Its committed state depends only on its own commits. Its later behaviour still depends on what arrives and on endpoints transferred to it. |
| Connected components never merge | M5, Theorem 5.12 | Executors that must ever interact are in one component, from $M_0$ or by creation inside it. A user arrives as input at an executor already in the system. |
| A transfer $\mathsf{xfer}(p,q)$ or a duplication along $q$ reaches the owner of $\bar q$ at the commit, possibly the actor itself | M5, Rules 5.5, 5.6 (self-targets); DEM realization | A Provider that answers a request over $q$ reaches the current peer, which need not be the executor that wrote the request. |
| The DEM checks Foundation legality and $\ell$ on every commit, whoever proposes it, and nothing else about which execution is chosen | DEM D6 | Which execution a program chooses is not enforced by the DEM. Program properties hold only for conforming commits (S3). |
| The Worker observes exactly $(d,O^\Lambda,h^\Lambda\vert_{O^\Lambda})$ | DEM D2, D-O | A program is a function of that input. |
| Every local execution under a held right, $\operatorname{LExec}_n$, is committed in every reachable state, whatever others committed since observation; its spawned data and final private data are the local ones | DEM D-T at the DEM, D-I, D-V2 | Properties of a conforming local execution transfer to the actual EM state, and a conforming Worker is never forced to restart by others' commits. |
| An executor declares that it has nothing to do by the empty commit $(a,(),\Lambda)$; it is not executable while its context is the one declared, and no new execution of it is delegated | EM E12, DEM D12 | Declaring $()$ is a program's decision (E12.3): a program that waits on external input never declares it (S6). See S2.6. |
| Restore replays a prefix of the journal | EM | SEM keeps its state in executor data and channels, so restore needs nothing new. External effects are not undone (DEM D7, principles §9). |

## S2. Typed executors

**S2.1 SEM instance (approved).**

$$\mathcal I=(C,\ \ell,\ \mathcal T,\ X,\ \operatorname{dec}),\qquad \operatorname{dec}:C\rightharpoonup\textstyle\sum_{\tau\in\mathcal T}X\times S_\tau .$$

SEM fixes the parameters that the lower models leave open. The EM and the DEM are instantiated with this $C$ and $\ell$, without change. $\operatorname{dec}(d)=(\tau,x,s)$ reads private data as a type, an authority (S2.4) and a state. Data that do not decode are untyped. They are allowed, and no SEM guarantee speaks about them.

**S2.2 Executor type (approved).**

$$\tau=(S_\tau,\ \operatorname{Init}_\tau,\ \mathcal B_\tau),\qquad \mathcal B_\tau\subseteq\mathit{View}\times\mathit{LocalExecution}.$$

$\mathcal B_\tau$ is the type's program: from the observed view, which local executions it may commit. It is a relation, so nondeterminism and external input (S6) are part of it. It must satisfy four clauses:

1. **Observable input only.** If $\Lambda_1\sim\Lambda_2$ (DEM D2), then $(\Lambda_1,\hat w)\in\mathcal B_\tau\iff(\Lambda_2,\hat w)\in\mathcal B_\tau$.
2. **Locally legal.** $(\Lambda,\hat w)\in\mathcal B_\tau\Rightarrow\exists\Lambda'.\ \operatorname{LExec}(\Lambda,\hat w,\Lambda')$. The DEM's commit additionally requires $\operatorname{LExec}_n$: a $\mathsf{term}$ only at $n=0$ from a closed view (DEM D3). The Worker checks it from its right and view; a $\mathsf{term}$ that fails it is not committed under this right, and the program ends the executor under a fresh right instead.
3. **Type kept at commit boundaries.** Unless $\hat w$ ends with $\mathsf{term}$, the private data at the end of $\hat w$ decode with type $\tau$. Data in the middle of an execution are unrestricted: reads, computes and writes may pass through untyped temporary data.
4. **Children typed.** Every $\mathsf{spawn}(v,\cdot,\cdot)$ in $\hat w$ has $\operatorname{dec}(v)=(\tau',x',s_0)$ with $s_0\in\operatorname{Init}_{\tau'}$.

Type stability concerns the committed states of one executor, identified by its EM allocation identity $\mathrm{cre}$, not by its name: names are reused, identities are not.

**S2.3 Dispatch (approved as the reading of S2.1–S2.2).** Write $\operatorname{type}(d)=\tau$ when $\operatorname{dec}(d)=(\tau,\cdot,\cdot)$. SEM's common program relation is

$$\mathcal B(\Lambda,\hat w)\iff\exists\tau\in\mathcal T.\ \operatorname{type}(d^\Lambda)=\tau\ \land\ \mathcal B_\tau(\Lambda,\hat w).$$

$\tau$ is unique, because $\operatorname{dec}$ is a function. An untyped executor has no program, so it has no conforming execution. In an implementation this is a `match` on the executor's type that runs the type's program. Every branch yields an ordinary DEM local execution.

The types partition the typed data:

$$C_\tau=\{d\in C\mid\operatorname{type}(d)=\tau\},\qquad C_{\mathrm{typed}}=\bigsqcup_{\tau\in\mathcal T}C_\tau .$$

What is partitioned is the logical execution semantics, not the EM state or the physical execution. Executors of different types share channels and interact through them. With this notation, clause 3 and S-1 say that a conforming commit by an executor that continues keeps it in its part: $d\in C_\tau$ and $a[d]\to a[d']$ by a conforming commit imply $d'\in C_\tau$.

**No $\operatorname{Supports}(w,\tau)$, no Worker registry, no scheduling semantics (approved).** Which Worker runs which type is how an implementation meets the conformance contract (S3), not part of it.

**S2.4 Authority (proposed).** $X$ is an abstract authority space. $x$ in $\operatorname{dec}(d)=(\tau,x,s)$ is the executor's authority: data a peer may use to verify and judge the executor's requests. SEM prescribes no representation, credential format, verification algorithm, or issuance or delegation policy.

Proposed clause for $\mathcal B_\tau$, extending clause 3: **authority kept.** The authority at the end of $\hat w$ is the authority at its start. An executor's authority is then fixed at its creation, by its creator (S5.1) or by $M_0$.

- **Why necessary.** It gives every executor, of every type, an authority that peers and Providers handle in the same way, and that means one thing for the executor's whole life: the authority it was created with.
- **Why SEM.** Authority is the meaning of data. The lower models give data no meaning.
- **Why not derived.** Without a common component, an authority would sit inside each type's own state $S_\tau$, and no statement independent of the type could be made about it (S-1, S-2, S-4).
- **What it excludes.** Changing an executor's authority in place. That loses nothing: a party that gains authority (after authentication, for example) is given a new executor created with it (S5.1, S5.2). Data a program uses to change its behaviour can still live in $s$.
- **Not implied.** Authority data do not establish authenticated identity (S1: copyable data). What a request's authority does establish is S-4, under its hypothesis.

**S2.5 Request (proposed).** The SEM instance also reads payload data as requests:

$$\operatorname{req}:C\rightharpoonup X\times Q,\qquad \operatorname{req}(m)=(x,q).$$

Proposed clause for $\mathcal B_\tau$: **own authority.** Every summand that $\hat w$ writes and that $\operatorname{req}$ reads as a request carries the writer's own authority $x$. Whether to accept a request is the receiver's program, $\operatorname{Accept}_\tau(s,x,q)$ inside $\mathcal B_\tau$. There is no global verification function.

- **Why necessary.** Without it, a request's authority is a bearer value: anyone who received it can copy and resend it, and nothing can be said about who wrote it. With it, S-4 holds.
- **Why SEM.** Same as S2.4.
- **Why not derived.** No existing clause constrains what a program writes.
- **What it excludes.** A conforming program cannot write a request in another executor's name: forwarding someone else's authority is not a request. Such data can still be sent inside $q$.

**S2.6 The empty execution (proposed).** E12 makes declaring $()$ the program's decision: a program that must run again without a change to its context does not declare it (E12.3, S6). $\mathcal B_\tau$ ranges only over non-empty local executions, so conformance (S3) says nothing about the empty commit. Proposed: $\mathcal B_\tau\subseteq\mathit{View}\times(\mathit{LocalExecution}\cup\{()\})$, and the empty commit $(a,(),\Lambda)$ under $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ conforms when $(\Lambda,())\in\mathcal B_\tau$. Clauses 2–4 hold for $()$ trivially; clause 1 applies.

- **Why necessary.** S3.2 requires every commit of $A$ to conform; for the empty commit that is undefined. And a Worker that declares $()$ for a conforming executor against its program makes it not executable on that context (E12.3): the program's "I must run again" is lost.
- **Why SEM.** When to declare $()$ is program semantics; the EM and DEM only record it.
- **Why not derived.** No existing clause speaks about the empty commit.
- **What it excludes.** Nothing in the lower models. For executors of $A$, an empty commit the program does not allow. No safety guarantee (S-1–S-4) depends on it: the empty commit changes no data. It matters for liveness under E12's contracts.

## S3. Conformance (approved)

**S3.1 Conforming commit.** A commit $\mathsf{commit}(\mathrm{cre},w,x,n,\hat w)$ in a state where $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ **conforms** when $\mathcal B(\Lambda,\hat w)$, that is, $(\Lambda,\hat w)\in\mathcal B_\tau$ for $\tau=\operatorname{type}(d^\Lambda)$. For the empty commit ($\hat w=()$), see S2.6.

**S3.2 Conforming run for $A$.** A run conforms for a set $A$ of executor identities when every commit of every executor of $A$ conforms, and every executor of $A$ starts typed: it is in $M_0$ with a typed initial state, or it was spawned by a conforming commit.

**S3.3 Worker contract.** Conformance is a hypothesis on the Workers that hold rights of the executors of $A$, not something the DEM checks:

| Model | Requirement on a Worker |
|---|---|
| EM, DEM | start an execution only for an executable executor (selection contract, E12; acquire premise, D12); hold a valid right and propose an execution with $\operatorname{LExec}_n$ (checked) |
| SEM | propose an execution of the executor's program, $(\Lambda,\hat w)\in\mathcal B_\tau$ (assumed, for the executors named) |
| Implementation | select and run the right program correctly |

Every SEM theorem names the set $A$ whose Workers it assumes conform. Nothing is assumed of executors outside $A$. **A Worker that does not conform, holding a right of an executor in $A$, voids every guarantee that depends on that executor.** For example, an untrusted Worker holding Auth's right voids Auth's guarantees. Supporting such Workers is not a requirement, so the DEM's commit rule is unchanged.

## S4. Guarantees of the common model

| ID | Statement | Status |
|---|---|---|
| S-1 Type stability | In a run that conforms for $\{a\}$, every committed state in which $a$ exists decodes with the type of its creation (and, with S2.4, the authority of its creation). | approved |
| S-2 Typed creation | A child spawned by a conforming commit starts, in the actual EM state, with the data its creator's local execution gave it: a typed initial state of its decoded type. | approved |
| S-3 Preservation | S-1 and S-2 for $a$ are not affected by the commits of other executors. | approved, with the scope below |
| S-4 Request authority | For an endpoint $p$: if every executor that owns $\bar p$ while it writes to $h(\bar p)$ conforms, then every request that the owner of $p$ reads from $h(\bar p)$ carries the authority of the executor that owned $\bar p$ when the request was written. | proposed, with S2.5; **false for a general payload monoid** (S9), needs a decision |

**Scope of S-3.** S-3 covers only S-1 and S-2. It does not say that a program's behaviour is independent of other executors: incoming data and endpoints transferred to $a$ change its later observations and behaviour. The proof accounts for each kind of step:

- **creation:** $a$ is typed at creation by S3.2;
- **own commits:** clause 3 and D-V2 (the actual private data are the local final data);
- **other executors' commits:** they never change $a$'s private data (Theorem 5.10);
- **termination:** $a$ no longer exists, so nothing is claimed;
- **restore:** the restored state is the replay of a journal prefix. Every executor in it is in a state that the run committed, under the same identity, so S-1 holds there. An executor created after the prefix does not exist in the restored state.

**Scope of S-4.** The authority identifies the writer only through the hypothesis on the owners of $\bar p$. Endpoint possession alone identifies nobody: $\bar p$ may have been transferred, and the current owner of $\bar p$ need not be the executor that first received it.

"SEM runs are DEM runs" holds by construction (SEM adds no transition), so it is not stated as a result.

## S5. Interfaces of particular types

Each is an ordinary type of S2, specified by an abstract relation that is a parameter. Its implementation is outside the model. Its guarantees hold for runs that conform for it, and say how its relation is realized by DEM executions.

**S5.1 Provider.** Parameter: a provision relation

$$\operatorname{Prov}\subseteq S_{\mathrm{Prov}}\times X\times Q\times\textstyle\sum_{\tau'}X\times\operatorname{Init}_{\tau'} .$$

From its state, the requester's authority and the request, the Provider determines the child's complete initial data $(\tau',x',s_0')$, including its authority. Realization, in one conforming commit:

1. read the request $(x,q)$ from $p$;
2. compute $v=\operatorname{enc}(\tau',x',s_0')$ with $\operatorname{Prov}(s,x,q,(\tau',x',s_0'))$;
3. spawn the child with $v$ (Rule 5.4);
4. transfer the Provider's endpoint of the new channel over $p$.

Guarantee to prove: after the commit, the child exists in the actual state with exactly $(\tau',x',s_0')$ (S-2), and the endpoint to it is held by the **current** owner of $\bar p$. With S-4, the authority $x$ of the request is that of the owner of $\bar p$ when it was written. If $\bar p$ moved between the write and the commit, the endpoint reaches the new owner. Whether a Provider must reach only the original requester is decided with Provider's and Auth's actual requirements. No mechanism is added for it now.

How a Provider chooses $x'$ is its own policy. No universal issuance or delegation policy is imposed, and no Provider is central.

**S5.2 Auth.** Parameter: an abstract authentication or authorization relation

$$\mathcal A\subseteq S_{\mathrm{Auth}}\times X\times Q\times R .$$

Auth's program answers a request $(x,q)$ only with an $r$ such that $\mathcal A(s,x,q,r)$. Approving may mean providing an executor with a new authority (S5.1). Guarantee to prove: in a run conforming for Auth, every answer Auth writes satisfies $\mathcal A$ for the request it read and Auth's committed state.

| Concept | Question | Where |
|---|---|---|
| Endpoint ownership | what can an executor access? | Foundation |
| Execution right | who may propose an executor's executions? | DEM |
| Authority | what may a peer use to judge an executor's requests? | SEM, S2.4 |
| Authentication, authorization | does $\mathcal A$ hold for this request? | SEM: an Auth type's relation |

- **Initial trust** comes from $M_0$: its executors, their types, authorities and endpoints, and the conformance hypothesis of the theorem at hand.
- **External truth.** That a request really came from the external party it claims is a hypothesis on the boundary executor's Worker (S6), not a theorem.
- **Policy and staleness.** A policy kept in the policy holder's private data cannot become stale through another executor's commit: only the holder's own commits change it. A revocation request that has arrived but not yet been observed is not yet reflected in that policy. This is the DEM's observation semantics, not a defect.
- **Revoking access.** Nobody can take an endpoint from its holder. Access is withdrawn by the service refusing requests, or by the holder's own program giving the endpoint up.
- Auth is not a mandatory intermediary. It takes no part in traffic after a connection is made, and no central authority registry exists.

**S5.3 Agent.** Parameter: the relation between an Agent's inputs, state and outputs, as nondeterminism of $\mathcal B_{\mathrm{Agent}}$. An Agent uses the existing operations: input is Read, reasoning is Compute, results are Write, other executors come from Providers, and services are used over channels. LLMs, planning, memory and prompts are implementation. An Agent has no authority beyond its endpoints and its $x$. No task success, termination or quality is proved.

**S5.4 Tool.** Parameter: the relation between a request, the external execution and its result. The boundary:

- the external effect is performed by the Worker outside the model; it is not an EM transition;
- its result enters the model only through the Tool's commits, as data its program produces;
- restore does not undo it, and the DEM infers nothing about it from a failure;
- whether an effect happened, retries and compensation belong to the Tool type's program and state.

**S5.5 Users and Session.** A user is outside the model and takes part through an executor already in the system, whose Worker is the external adapter. A Session type is not introduced until the user–Agent interaction model establishes that it is needed.

**Order (approved).** The common model (S2–S4) first, then Provider and Auth, then Agent and Tool.

## S6. External input and boundaries

External input is nondeterminism of a program: $\mathcal B_\tau$ allows several local executions for one view, and the Worker's choice among them is the input. Its data enter by Compute, so the instance's $\ell$ must allow those Compute steps for the boundary types. Every guarantee that depends on the external world (a credential came from its owner; a tool call happened once) is a stated hypothesis on the boundary executor's Worker, never a consequence of the model.

## S7. Not in SEM

With no established requirement: a Root executor, a central registry or authority registry, a mandatory Auth intermediary, a mandatory control channel, a global scheduler, a request queue, EM-level or DEM-level authorization, a Worker registry, concrete credentials, tokens or policy languages, and a Session type before the interaction model is fixed.

## S8. Lean plan (after the remaining approvals)

| Stage | Work |
|---|---|
| S-L1 | SEM instance, types, authority, requests, conformance (S2, S3); statements S-1–S-4 |
| S-L2 | Proofs of S-1–S-4 from the DEM and EM theorems, including restore |
| S-L3 | Provider and Auth with abstract relations; their realization guarantees |
| S-L4 | A concrete run: a Provider creating and connecting a typed executor with an authority; an approval and a denial by an instance of $\mathcal A$; an endpoint moved between a request and its answer; a non-conforming executor outside $A$ that cannot break $A$'s guarantees |
| S-L5 | Axiom audit, `leanchecker`, review |

## S9. Review notes on the authority proposal

- **A common authority means one thing only if it is fixed.** If $x$ could change in place, it would be a field like any other in $s$, and the common component would add no type-independent statement. Fixed at creation, it is "the authority this executor was created with", set by its creator: a statement about provenance, through EM identities.
- **A request's authority is a bearer value without S2.5.** By S1 any recipient can copy and resend it. The own-authority clause and S-4 give it a meaning: under conformance of the writing ends, it is the writer's. This is also how the endpoint/identity distinction becomes exact. The authority says which authority wrote, given conforming writers. The endpoint says only who can write now.
- **Conformance is realistic for nondeterministic programs.** Clauses 2–4 and the own-authority clause are structural. An SDK can enforce them whatever an Agent's model chooses, so an LLM-driven Agent can still conform.

- **S-4 is false for a general payload monoid.** A read takes any decomposition $h(p)=u+v$ (Rule 4.10), so the value $v$ read need not be a value anyone wrote, and $\operatorname{req}(v)$ is unconstrained.
  - In $(\mathbb N,\max,0)$: a conforming executor writes $m=5$ with $\operatorname{req}(5)=(x_w,q)$. Then $h(p)=5=\max(5,3)$, so the reader may read $v=3$ with $u=5$, although $3$ was never written; $\operatorname{req}(3)$ may carry any authority.
  - In $(\mathbb N,+,0)$: writes $2$ and $3$ give $h(p)=5$, and $v=1$ with $u=4$ may be read.

  S2.5 constrains only what is written. So S-4 needs a property of how payloads combine, which the approved S2.1 leaves open ($C$ arbitrary). The candidate: payloads are finite multisets of messages, $C=\mathbb N^{(\mathcal M)}$ with multiset union, and $\operatorname{req}$ reads one message. Then every decomposition of a sum of written messages is a sub-multiset, so every message read was written by someone or was already in $h$ at $M_0$, and S-4 holds for each message read that was written; the messages of $M_0$ need a hypothesis on $M_0$, like initial trust (S5.2). This is a hypothesis of S-4 only, not of the SEM: other instances keep their monoid, and S-4 says nothing for them. It is reported here, not adopted (rule 7).
- **The empty commit and conformance.** See S2.6.

## S10. Decisions needed

1. **Authority kept (S2.4):** fix an executor's authority at its creation, like its type.
2. **Requests (S2.5) and S-4:** adopt the own-authority clause and S-4. Without them, keep Request as an SDK convention with no model guarantee.
3. **The hypothesis of S-4 (S9):** S-4 as drafted is false for a general $C$. If S-4 is adopted, state it for instances whose payloads are multisets of messages, with $\operatorname{req}$ on one message; or drop S-4.
4. **The empty execution (S2.6):** let $\mathcal B_\tau$ decide when a program declares $()$, so that conformance covers the empty commit.
