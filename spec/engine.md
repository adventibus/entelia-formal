# Entelia — Engine

**Specification draft** · Depends on [`kernel.md`](kernel.md).

This document replaces the earlier Engine specification (a distributed machine model, a concrete Store representation, an Indexer and attempt records outside the Kernel). That design and its Lean proofs remain in the Git history, at commit `c5d5521`; they are not part of the active specification or the Lean project.

## E1. Model

### E1.1 (Role)

The Kernel defines which operations are legal and how they change the state: executing, creating and removing executors and channels, moving endpoints, granting and revoking authority, restoring. It does not define who physically performs them. The Engine defines exactly that: who performs each Kernel operation, under which protocol and which contracts.

$$\mathsf{Engine}=\mathsf{Kernel}+\mathsf{ExecutionRoles}+\mathsf{EffectContracts}+\mathsf{Recoverability}.$$

The Engine adds no Kernel primitive: no new kind, tag, reduction or restore rule. It uses the Kernel as defined: `CommitOf`, `Restore`, the journal, authority, and the invariants of K-A1. Every logical change it makes is a Kernel execution or a Kernel restore,
$$\mathcal R_E\subseteq\mathcal R_K,$$
so the Kernel's safety theorems apply to every state the Engine reaches. The Engine's own proofs cover only what the separation of roles adds (E7).

### E1.2 (Parties)

| Party | Responsibility |
|---|---|
| Engine | Holds no authoritative state. Starts jobs, checks results, applies every logical change to the Store, recovers after a crash |
| Worker | Performs a job's computation as an external effect and returns a result or a failure. May fail or never answer |
| Store | Holds the logical state durably and applies conditional changes atomically |
| User | Reaches the system only through the boundary executor $\omega$ (E6) |

The Engine is a recoverable execution manager; a Worker is an external computation that may fail. This asymmetry is the core of the model.

### E1.3 (Execution and job)

A Kernel execution is one legal transition $(b,V)\leadsto_s(b',W,\kappa)$. What it means (the start of some work, a step, its end) is decided by the specification, not by the Kernel. A **job** is a unit of meaning the Engine puts on top: two Kernel executions of the executor itself, with an external effect between them.

$$\mathsf{Idle}(b)\xrightarrow{\ \mathsf{Start}(x,c)\ }_K\mathsf{Running}(b,x,c)\qquad (c,z)\xRightarrow{\ W\ }(r,z')\qquad \mathsf{Running}(b,x,c)\xrightarrow{\ \mathsf{Done}(x,r)\ }_K\mathsf{Idle}(b')\ \text{ or }\ \xrightarrow{\ \mathsf{Fail}(x)\ }_K\mathsf{Idle}(b).$$

- $\mathsf{Running}$ is no Kernel primitive. It is ordinary private data of the executor, to which the Engine gives a meaning.
- The logical subject of $\mathsf{Start}$, $\mathsf{Done}$ and $\mathsf{Fail}$ is the executor itself, whoever performs them physically. No other executor reads its private data.
- $\mathsf{Start}$ observes and consumes nothing: it records the observation $c$. Inputs are consumed only by $\mathsf{Done}$, at the state where it commits, under the selected-input rule (K1.3).
- The Worker's computation is an external effect, not a Kernel transition. Kernel executions stay atomic and one at a time. Concurrency comes from the external effects: many Workers compute at once while other executions run.

### E1.4 (The Engine's Kernel instance)

The Engine runs on a Kernel instance $K$ (K-A1) whose data type encodes the execution status. Every specification $s$ of a Worker-run executor is wrapped into $s^E$, with private data
$$B^E=\mathsf{Idle}(b)\ \sqcup\ \mathsf{Running}(b,x,c).$$

| From | $s^E$ admits | Condition |
|---|---|---|
| $\mathsf{Idle}(b)$ | $\mathsf{Start}$: to $\mathsf{Running}(b,x,c)$, with $V=W=[]$ and kind `.ord none` | None beyond $s$'s invariant on $b$ |
| $\mathsf{Running}(b,x,c)$ | $\mathsf{Done}$: to $\mathsf{Idle}(b')$ with $V$, $W$, $\kappa$ | $(b,V)\leadsto_s(b',W,\kappa)$ |
| $\mathsf{Running}(b,x,c)$ | $\mathsf{Fail}$: to $\mathsf{Idle}(b)$, with $V=W=[]$ and kind `.ord none` | None |
| either | Root's absorption step (K5.4), keeping the status | $s$ admits it on $b$ |

Nothing else is admitted. $B^E$ and $I^E$ hold exactly when $s$'s hold on $b$ (and $I^E$ only on $\mathsf{Idle}$), roles are $s$'s, and Root's registry is read from $b$. The boundary $\omega$ is not Worker-run, and its specification is not wrapped: a User's commit is one execution of $\omega$ (E6).

The encoding of $\mathsf{Idle}$, $\mathsf{Running}$, job identifiers and observations into the data type is a parameter of the instance and must be injective. The Engine's instance uses multisets of atoms ($\mathsf{Bag}=\mathit{Atom}\to\mathbb N$, `Data`) with the injective envelope encoding `enc`.

### E1.5 (What is not modeled)

- **No packet network or machine model.** The environment is abstract (E4.3): messages may be lost, duplicated and reordered, and machines may crash. Network fault safety of a concrete protocol is not claimed.
- **No Store data structure.** The Store is a contract (E4.1). B-trees, SQL, tries, caches, codecs, objects and reference counts belong to a Store implementation, verified later against that contract.
- **No cost model.** Bounds on the work of a check or a transaction belong to an implementation.
- **No fairness or eventual progress.** Recovery is stated as a possibility (E5).

## E2. Execution

### E2.1 (Job identity)

A job is named by the position and generation of its $\mathsf{Start}$ record:
$$x=(\eta,\ |J|+1)\quad\text{for the state }(M,J,\eta)\text{ at which }\mathsf{Start}\text{ commits}.$$
This is an Engine-level pair taken from the existing journal. It needs no new Kernel tag. It never repeats:
- in one journal, positions are distinct;
- after a restore to a prefix of length $i$ the generation is at least $\eta+1$, so a new $\mathsf{Start}$ at a discarded position gets a new identifier.

An executor is $\mathsf{Running}(\cdot,x,\cdot)$ only if its journal holds the $\mathsf{Start}$ record at $x$ (an invariant, E7). So a result for a job whose $\mathsf{Start}$ is not in the current history matches no running job and is refused.

### E2.2 (Start)

$\mathsf{Start}(a,x,c)$ is the Kernel result of executor $a$ with kind `.ord none`, no inputs, no outputs, and private data $\mathsf{Running}(b,x,c)$. The Kernel requires what it requires of every ordinary execution: $a$ live with a decodable envelope and authorized to operate (K2.5). The Engine adds:
- only the Engine performs it;
- $a$ is $\mathsf{Idle}(b)$ and is not $\omega$;
- $x$ is the identifier of E2.1 for the state it commits at;
- $c$ is an observation of $a$ at that state (E3.2).

### E2.3 (Done)

A Worker returns a proposal $\hat r=(b',V,W,\kappa)$ for job $x$. $\mathsf{Done}(x,\hat r)$ is the Kernel result $\hat r$ of the executor running $x$, with private data $\mathsf{Idle}(b')$. Its Kernel legality is the commit rule as defined, for whatever kind $\kappa$ is: through $s^E$, the specification premise is $(b,V)\leadsto_s(b',W,\kappa)$ on the current $b$. The Engine adds the conditions that link the result to the observation (`Covers`):
- $x$ is running, and the result comes from the job's Worker (E3.5);
- every endpoint the proposal names, its kind's included, is an endpoint $(p,\chi)$ of $c$ that $a$ still owns, and whose channel still has its allocating reference: $\operatorname{ChanAlloc}(J,\chi,p.\mathrm{chan})$. A channel name reused by a later allocation is not the channel the Worker observed;
- every selected input is within $c$'s window;
- the current private data is the observed $b$.

### E2.4 (Fail)

$\mathsf{Fail}(x)$ is the Kernel result of the executor running $x$ with kind `.ord none`, no inputs, no outputs, and private data $\mathsf{Idle}(b)$. It is performed by the Engine, or by the job's Worker through a $\mathsf{Fail}$ message, and applied by the Engine. It ends the job logically; it does not stop a physical Worker. A later result for $x$ is refused, because $x$ no longer runs.

**Authority.** $\mathsf{Fail}$ is an ordinary execution of $a$, so it needs $a$'s authority to operate, like every execution of $a$, and the Engine does not bypass this. If that authority is revoked while $x$ runs, no execution of $a$ is possible: neither $\mathsf{Fail}$ nor $\mathsf{Done}$. $\mathsf{Running}$ is then as inert as $\mathsf{Idle}$, and no result of the job can be applied. If authority is granted again, $\mathsf{Fail}$ is possible again. So Worker recoverability (E5.2) is stated for executors authorized to operate. An instance may also choose a policy in which operate grants of Worker-run executors are not revocable; the model does not require it.

### E2.5 (Other operations)

A job's result may be of any Kernel kind the instance admits (a request, a provision, a move, a close, a termination, …). Its legality is the Kernel's, and the Engine only adds `Covers`. Commits of $\omega$ are single executions (E6). A restore is the Kernel restore (E5.3).

### E2.6 (What may change while a job runs)

While $x$ runs, the executor's only possible executions are $\mathsf{Done}(x)$ and $\mathsf{Fail}(x)$: this is structural, from $s^E$. Other executors' executions may still affect it:
- payloads it reads grow when others write to it;
- it may gain endpoints, by a binding, a provision for which it is the requester, or a transfer to it;
- for Root, the termination of a child removes Root's end of the child's control link and changes Root's private data (K5.4);
- its authority may be revoked.

What is proved about this:
- an ordinary execution of another executor is an input extension for every other executor: private data unchanged, owned endpoints kept, incoming payloads grown (`ord_inputExt`); and an ordinary result the Kernel admits stays admitted after it (`ord_stable`);
- for every other kind, nothing more is claimed. $\mathsf{Done}$ is checked again at the state where it commits, so safety holds for every kind. Acceptance is claimed only where `ord_stable` gives it.

No mechanism locks a running executor's resources.

## E3. Worker

### E3.1 (Effect)

A Worker is any program. Its computation is a relation
$$(c,z)\xRightarrow{\ W\ }(r,z')\quad\text{or}\quad(c,z)\xRightarrow{\ W\ }\mathsf{fail},$$
where $z$ is its internal state and its external environment. It may also never answer. It may be nondeterministic, keep state, call external services and cause external effects; $z$ may change by anything outside the Kernel. No step of it is a Kernel transition, and it changes no Store key.

### E3.2 (Observation)

The observation $c$ that $\mathsf{Start}$ records holds:
- $a$'s envelope $(s,\alpha,\mathrm{cre}_a)$ and private data $b$;
- endpoints $(p,\chi_p)$ that $a$ owns, each with the allocating reference of its channel;
- a window: values present in those endpoints' incoming payloads;
- the Worker $w$ the job is assigned to (E3.5).

**Observation safety.** $c$ is committed data of $a$ at the state $\mathsf{Start}$ commits at: the envelope is $a$'s, each endpoint is owned with $\operatorname{ChanAlloc}(J,\chi_p,p.\mathrm{chan})$, and each window value is present. This is an Engine contract (`StartSound`), not a Kernel premise: the Kernel's step relation consumes what it selects and cannot express an observation without consumption.

### E3.3 (Worker contract)

A Worker sends $\mathsf{Result}(x,\hat r,\mathit{ev})$ or $\mathsf{Fail}(x)$ only to the Engine and never writes the Store. Only the Engine applies changes, so the rows below marked enforced hold for every program.

| Property | Required | How |
|---|---|---|
| No change to the Store | Yes | Enforced: only the Engine writes |
| A result is attributed to its job | Yes | Enforced: the job's Worker is recorded in $c$ |
| No logical output before $\mathsf{Done}$ | Yes | Enforced: outputs are written only by $\mathsf{Done}$ |
| A result satisfies the specification | Yes | Checked by the Engine, or trusted (E3.4) |
| Repeated $\mathsf{Execute}(x)$ is one execution | For retry classes $\mathsf{keyed}$, $\mathsf{never}$ | Worker contract (E3.5) |
| Purity, determinism, termination | No | — |

**Legality for the observation.** In the trusted mode, the contract is that a result is legal for its observation: $(b,V)\leadsto_s(b',W,\kappa)$ with $V$ within $c$'s window and every endpoint named in $c$. This links the external computation to the frame property: a result legal for $c$ at $\mathsf{Start}$ stays legal at $\mathsf{Done}$ after ordinary executions of others (`ord_stable`),
$$\frac{(\mathsf{Running}(b,x,c),\,Q)\xrightarrow{\ \mathsf{Done}(r)\ }(\mathsf{Idle}(b'),\,Q')}{(\mathsf{Running}(b,x,c),\,Q+F)\xrightarrow{\ \mathsf{Done}(r)\ }(\mathsf{Idle}(b'),\,Q'+F)}.$$
The frame property is the Kernel's (K1.3). The Worker contract is the separate premise that the result is legal for what the Worker observed.

### E3.4 (Checking modes)

The Kernel assumes no decidability of $\leadsto_s$. Each specification version declares a mode: a **checker** that decides the specification premise, **evidence** checked with the result, or **trusted** (E3.3). In Lean the mode is an admission relation $\mathit{adm}$ on observation, proposal and evidence. The Engine's check $\operatorname{chk}$ for $\mathsf{Done}$ has two contracts:
- `ChkSound`: if $\operatorname{chk}(k,x,\hat r,\mathit{ev})=k'$ and the mode admits the result, then $k\to_K k'$ is the $\mathsf{Done}(x,\hat r)$ commit and `Covers` holds;
- `ChkComplete`: if the Kernel admits the $\mathsf{Done}(x,\hat r)$ commit at $k$, `Covers` holds, the mode admits it and the evidence is acceptable, then $\operatorname{chk}$ gives it.

Structural, authority, lifecycle and selected-input premises are checked in every mode. Completeness is relative to the mode: no general decision procedure for Kernel commits is needed or claimed.

### E3.5 (Assignment and retry)

A job has one Worker, recorded in its observation. The Engine may send $\mathsf{Execute}(x,c)$ to that Worker again (a lost message), and the network may duplicate it. To use another Worker, the Engine ends the job by $\mathsf{Fail}(x)$ and starts a new one. There are no dispatch records. Each specification version declares a **retry class** for repeated $\mathsf{Execute}(x)$ and for a new job after $\mathsf{Fail}$:

| Class | Worker obligation | Engine may resend $\mathsf{Execute}(x)$ or start anew after $\mathsf{Fail}$ |
|---|---|---|
| $\mathsf{free}$ | None (no external effect, or a read-only one) | Always |
| $\mathsf{keyed}$ | External effects idempotent under key $x$; repeated $\mathsf{Execute}(x)$ is one execution | Yes |
| $\mathsf{never}$ | Repeated $\mathsf{Execute}(x)$ is one execution | Only after the outcome is resolved by its Core protocol |

## E4. Store and system

### E4.1 (Store)

The Store holds $S=(k,A)$: the Kernel state $k=(M,J,\eta)$, running jobs included, and the User associations $A$ (E6). It offers:
- $\operatorname{read}(S)=(k,A)$;
- $\operatorname{apply}(\tau,\Delta)$: if the token of the current state is $\tau$, replace it by $\Delta$'s result, atomically; otherwise change nothing and report failure.

The token is $\tau(k)=(|J|,\eta)$. It never repeats along a run: a commit raises $|J|$ at the same $\eta$, and a restore raises $\eta$. So a successful $\operatorname{apply}(\tau,\cdot)$ applies to exactly the state that was read. Faults never change $S$, and only the Engine applies changes. How the Store is implemented is not part of the model.

### E4.2 (Engine)

The Engine's local state $z$ is volatile: snapshots it has read, results being checked, messages being handled. Each Engine step either reads the Store or applies one change computed from a snapshot $k$ it read:

| Change | Condition (beyond the token) | Effect on $k$ |
|---|---|---|
| $\mathsf{Start}(a)$ | $a$ live, $\mathsf{Idle}$, not $\omega$; $\operatorname{start}(k,a)=(x,c,k')$ | $k'$ |
| $\mathsf{Done}(x,\hat r)$ | $\operatorname{chk}(k,x,\hat r,\mathit{ev})=k'$, from a $\mathsf{Result}$ of the job's Worker | $k'$ |
| $\mathsf{Fail}(x)$ | $x$ runs; by the Engine's choice or a $\mathsf{Fail}$ of the job's Worker | $\operatorname{fail}(k,x)$ |
| $\omega$ commit, association change, restore | E6, E5.3 | As there |

After a successful $\mathsf{Start}$ the Engine sends $\mathsf{Execute}(x,c)$. If an apply fails because the token changed, the Engine reads again and checks again; the Worker's computation is not repeated. A race between $\mathsf{Done}(x)$ and $\mathsf{Fail}(x)$ is decided by the Store: both need $x$ running and both end it, so at most one applies.

### E4.3 (System)

The system state is $(S,z,(w_i)_i,N)$: the Store, the Engine's local state ($\bot$ when crashed), the Workers' states, and the set $N$ of messages sent. Receiving a message does not remove it from $N$, so messages may be received twice, in any order, or never. The transitions are:
- an Engine step (E4.2), or the Engine receiving a message from $N$;
- a Worker step: receiving $\mathsf{Execute}$, computing (E3.1), sending $\mathsf{Result}$ or $\mathsf{Fail}$;
- a User sending a message (E6);
- $\mathsf{Crash}$: $(S,z)\to(S,\bot)$; $\mathsf{Restart}$: $(S,\bot)\to(S,\operatorname{init}(S))$, with $\operatorname{init}(S)$ empty;
- a Worker crash: its state is lost.

## E5. Recovery and restore

### E5.1 (Engine recoverability)

Every authoritative datum is in $S$: the Kernel state with its running jobs, each with its observation and its Worker, and the associations. $z$ holds nothing that cannot be lost. After $\mathsf{Restart}$ the Engine reads $S$ and may, for each running job, resend $\mathsf{Execute}(x,c)$ to its Worker, check a result that arrives, or end the job by $\mathsf{Fail}$. A change the crashed Engine had already sent applies only if its token is still current.

### E5.2 (Worker failure)

A Worker's survival is not assumed. For a running job $x$ whose executor is authorized to operate, $\mathsf{Fail}(x)$ is always admissible (E2.4), so the Engine can end it and start a new job, on any Worker, under the retry class. If authority to operate is revoked, the executor is frozen, $\mathsf{Idle}$ or $\mathsf{Running}$ alike (E2.4).

### E5.3 (Restore)

On a restore request from an operator association (E6), the Engine applies the Kernel restore to the prefix of the requested length $i\le|J|$, when $\operatorname{RecoveryAuthorized}(J,i)$ holds (K7.2): `RestoreSound` and `RestoreComplete`. $\mathsf{Running}$ is data, so the restore also restores which jobs run. No rule is added. Afterwards:
- a running job whose Worker answers ends by $\mathsf{Done}$ when $\operatorname{chk}$ accepts at the restored state;
- otherwise the Engine resends $\mathsf{Execute}$ or ends the job by $\mathsf{Fail}$;
- a result whose $\mathsf{Start}$ is not in the restored history is refused (E2.1).

The physical Worker is not restored, and external effects are not undone. If a retry may repeat an external action, the retry class and its Core protocol decide; no theorem asserts exactly-once execution.

## E6. Boundary

**Users and associations.** A User is any program. On an opening request with credential $\mathit{cred}$ from User $l$, the policy parameter $\operatorname{admit}(l,\mathit{cred})$ gives an endpoint $p$ of $\omega$, its allocating reference $\chi_p$, and whether the connection may carry operator decisions. The Engine records $A(\kappa)=(l,p,\chi_p,\mathit{operator})$ for a fresh $\kappa$; closing writes a tombstone, and keys are never deleted. Messages on $\kappa$ are accepted only from $l$.

**The boundary executor.** $\omega$ is an ordinary executor whose computations the Engine performs itself. Each User message becomes one commit of $\omega$, checked by the Kernel's rules:
- **input**: an ordinary commit of $\omega$ writing the message to $p$;
- **operator decisions**: issuance, revocation and requests, only on operator associations;
- **output**: a commit of $\omega$ moves values from associated endpoints to an outbox in $\omega$'s data; delivery sends outbox entries, at least once; an acknowledgement commit removes an entry.

**Contracts.**
- `BoundarySafe`: every proposal of $\omega$ for an association is *for* it (`ForAssoc`): its endpoints and channels are the association's; a non-operator association's proposals are `.ord none`; $\omega$ has no job.
- `AllocSound`: the Engine's test that $\chi_p$ is still the allocation of $p$'s channel is sound against `ChanAlloc`; it is asked before every commit and delivery for an association.
- `OutSound`: delivered entries are entries of the association's endpoint in the outbox.

All external input and output is a sequence of $\omega$ commits, so it follows the Kernel's rules for data, authority and history. A User receives no Kernel data except what is delivered from its own associations.

## E7. Properties

The Kernel's safety theorems are not proved again: the model satisfies their premises (every change is `CommitOf` or `Restore` from a valid state, K-A1), so every reachable Kernel state is valid. The Engine's own obligations:

| Property | Statement | Assumptions |
|---|---|---|
| Kernel compatibility | Every Store change is one Kernel commit or one Kernel restore ($\mathcal R_E\subseteq\mathcal R_K$); every reachable Kernel state is valid | Store atomicity; `StartSound`, `ChkSound`, `RestoreSound`, `BoundarySafe`; admission; K-A1 |
| Role safety | Only the Engine starts jobs; a $\mathsf{Done}(x)$ record carries a proposal the job's Worker sent for $x$; a $\mathsf{Fail}(x)$ comes from the Engine or that Worker; Users act only through their associations | Only the Engine applies changes; `ChkSound`, `BoundarySafe` |
| Observation safety | Every running job's observation was committed data of its executor at its $\mathsf{Start}$ | `StartSound` |
| Effect independence | A Worker's step changes only that Worker's state and the message set, and commutes with every step of another party | The system model only |
| Frame stability | $\mathsf{Done}$ removes exactly its selection, and data that arrived while the job ran stay; an ordinary result stays admitted after ordinary executions of others | None beyond the Kernel (`commit_read`, `ord_stable`) |
| Job safety | An executor has at most one running job; in every journal each $x$ ends at most once; a running job's $\mathsf{Start}$ is in the journal, so stale results are refused | $s^E$; job identity (E2.1) |
| Store atomicity | Each change applies atomically to exactly the state read | The Store contract |
| Recoverability | After a crash the Engine resumes from $S$ alone; a running job of an authorized executor can always be ended; if an executor is $\mathsf{Idle}$ and a Worker would answer admissibly, some run commits its $\mathsf{Start}$ and $\mathsf{Done}$ | `StartComplete`, `ChkComplete` |
| Restore compatibility | A restore is one Kernel restore; afterwards a running job ends by $\mathsf{Done}$ exactly when $\operatorname{chk}$ accepts at the restored state, or by $\mathsf{Fail}$ | `RestoreSound`, `ChkSound`, `ChkComplete` |
| User isolation | A User's messages act only on its own associations, and it is delivered only its own associations' outputs | `BoundarySafe`, `AllocSound`, `OutSound` |

Contracts that are functions of the configuration: `StartSound` and `StartComplete` (E2.2, E3.2), `ChkSound` and `ChkComplete` (E3.4), `RestoreSound` and `RestoreComplete` (E5.3), `BoundarySafe`, `AllocSound` and `OutSound` (E6). $\operatorname{fail}$ is defined, not assumed.

## E8. Witness

A minimal, nontrivial instance shows that the contracts can hold together and that the Engine realizes the asynchronous execution it is made for.

- **Instance.** The genesis instance (K-A1, $\omega$ and $\rho$) with wrapped specifications and one application specification whose step is a Boolean function.
- **Checker.** $\operatorname{chk}$ decides plain ordinary results (`.ord none`) by their premises and answers the explicit state after the plain witness; $\mathsf{Start}$, $\mathsf{Fail}$ and a plain $\mathsf{Done}$ are all of that kind. Soundness and completeness hold for every state. Decidability is stated separately on finite representations: a finite bag is a list of atoms with counts, `toBag` maps it to a $\mathsf{Bag}$, and on represented states and results the premises equal a Boolean function of the representations.
- **Bootstrap.** Genesis has only $\omega$ and $\rho$, and executors are created only by provision. $\rho$'s jobs propose a provide request and then the provision; one operator association issues the grant through $\omega$, the only trusted issuer at genesis. For these kinds $\operatorname{chk}$ answers a commit exactly when one exists, and the Kernel's realizability theorems give one at valid states. Two provisions give application executors $a$ and $b$.
- **Runs**, in this order:
  1. $\rho$ writes $u+v$ to $a$; $a$'s job starts with $v$ in its window; while its Worker computes, $b$'s job ends by $\mathsf{Done}$ and $\rho$ writes $w$ to $a$; then $a$'s result applies by $\mathsf{Done}$ without recomputation, leaving $u+w$;
  2. a stale result: after a restore to before $\mathsf{Start}(x)$ and a new $\mathsf{Start}$, the old result for $x$ is refused;
  3. a lost Worker: the Engine ends the job by $\mathsf{Fail}$ and a new job applies;
  4. an Engine crash and restart during a job, then $\mathsf{Done}$;
  5. a duplicate result: the second copy is refused;
  6. a $\mathsf{Done}$/$\mathsf{Fail}$ race: one applies;
  7. a restore to between $\mathsf{Start}$ and $\mathsf{Done}$, then the result is accepted or refused exactly as $\operatorname{chk}$ decides at the restored state.

## E9. Lean plan

**Principles.** Foundation and Kernel semantics are not changed. The old Engine is removed from the Lean project, not kept beside the new one; Git history keeps it (`c5d5521`). New files are added only for new mathematical notions. Every stage ends with `lake build` passing, `#print axioms` showing only `propext` and `Quot.sound`, `lake env leanchecker Entelia` exiting 0, no `sorry`, `admit` or user axiom, and one commit on this branch.

**Kept and moved into `Kernel/`** (generic Kernel facts, with no Engine dependency):
- from `Engine/Semantics/Stable`: `Inc`, `InputExt`, `inc_of_mem`, `present_ext`, `reads_inc`, `writes_inc`, `readSum`, `reads_val`, `plain_inputExt`, `ord_plain`, `ord_inputExt`, `getElem?_app`, `authorized_app`, `plain_alloc`, `ord_stable`, `ord_effect`, `ord_envSame`. `arrival_commit_ord` depends on the old contracts and is proved again for $\mathsf{Done}$ (frame stability, L5);
- from `Engine/Input`: `mem_step_back`, `mem_path_back`, `commit_payload`, `commit_read`, without the dependency on `Refine`, and stated for any Kernel model where the proof allows (they are now stated for the `Bag` instance).

**Kept in `Engine/`:** the logical part of `Data` (`Atom`, `Bag`, `enc`, `enc_injective`, registry, protocol messages); the genesis instance of `Genesis` (`k_A1`, `e_T1_model`), moved into `Model`.

**Removed:** `Engine/Index/` (`Know`, `Trie`, `Cache`, `Lookup`, `Write`, `Codec`); the physical part of `Data` (`PAtom`, `PVal`, node identifiers); `Machine`, `Store`, `Representation`, `Runtime`, `Worker`, `Obligations`, `Protocol`, `Origin`, `Record`, `Prov`, `Fresh`, `Agree`, `Frame`, `Valid`, `Bounds`, `Refine`, `NoDup`, `Safety`, `Live`, `Trusted`, `UserOut`, `Proofs`, `Main`, `Witness`; all of `Engine/Semantics/` after the extraction. Concepts that disappear: attempts and their status, stamps (`StampAt`, `ChangesAt`, `EnvSame`), drafts, `chkOf`/`ctxOf`, `DecSound`/`DecComplete`, cost contracts, pending request maps, objects, reference counts, versions, cache roots, the Indexer.

**New structure:**

| File | Content |
|---|---|
| `Kernel/Stable.lean` | Input extension and input preservation (moved, above) |
| `Engine/Data.lean` | Logical data (trimmed) |
| `Engine/Basic.lean` | Job identifiers, status and its encoding, observations, the wrapped specification $s^E$, `Running` on Kernel states |
| `Engine/Execution.lean` | $\mathsf{Start}$, $\mathsf{Done}$, $\mathsf{Fail}$ as Kernel results; their commits (`CommitOf`) under their premises; `Covers`; $\operatorname{fail}$ |
| `Engine/Worker.lean` | Worker effects, the Worker contract, checking modes, `ChkSound`/`ChkComplete`, `StartSound`/`StartComplete` |
| `Engine/Store.lean` | The Store contract, the Engine's changes, the system transitions (E4) |
| `Engine/Boundary.lean` | Associations, $\omega$ commits, `BoundarySafe`, `AllocSound`, `OutSound` |
| `Engine/Safety.lean` | Kernel compatibility, role safety, observation safety, effect independence, frame stability, job safety, Store atomicity, User isolation |
| `Engine/Recovery.lean` | Engine and Worker recoverability, restore compatibility |
| `Engine/Model.lean` | The minimal instance, its checker, the bootstrap and the runs (E8) |

**Stages.**

| Stage | Content |
|---|---|
| L1 | Extract `Kernel/Stable.lean` from `Semantics/Stable` and `Input`; trim `Data` to its logical part. Build with the old Engine still present |
| L2 | Remove the old Engine (`Index/`, the concrete modules, `Semantics/`); `Engine.lean` and `Checks.lean` keep only what remains. Build green on Foundation, Kernel and the kept files |
| L3 | `Basic` and `Execution`: the wrapped specification, job identity, the three executions and their Kernel commits; Start uniqueness and termination exclusivity on journals |
| L4 | `Worker` and `Store`: effects, contracts, the Store contract and the system transitions |
| L5 | `Boundary` and `Safety`: the boundary contracts and the properties of E7 except recovery |
| L6 | `Recovery`: Engine recoverability, Worker failure, restore compatibility |
| L7 | `Model`: the instance, checker, bootstrap and runs of E8 |
| L8 | Final audit; `overview.md`, `README.md` and `Checks.lean` updated |
