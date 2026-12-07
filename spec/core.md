# Entelia-Core

**Released in v0.1.0 (2026-12-07).** **Reordered 2026-12-07 (approved with the contracts): Part I System Model (C0–C8), Part II Programming Model (C9), Part III Interfaces (C10), Part IV Witnesses, formalization and records (C11, C12); map at the end.** **Restructured 2026-12-07 (approved): the system composition model, formerly SEL0–SEL3 and SEL5–SEL7 of [`sel.md`](sel.md), the general part of SEL4, and the actual system's initial configuration from the former Core (now CEM, [`cem.md`](cem.md)). Every definition, theorem, hypothesis and approval is unchanged; only labels and references change (map at the end). C9 (Standard Program Model) approved and closed 2026-12-06 (formalized: C-L1–C-L3). C7 (bootstrap) approved 2026-12-06. C11.1 and C11.2 approved 2026-12-07 with the register correction. C2–C8 and C4–C6 approved 2026-12-07; C3.7 approved as a form; final completion scope approved 2026-12-07; **Core closed 2026-12-07 after its closing review (C12.3); closure approved at `d904c95`: definitions, contracts and theorem statements fixed unless a genuine mathematical deficiency is established** · Programs over CEM ([`cem.md`](cem.md)), used unchanged, and through it over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(derived)** add no definition: they say how CEM semantics are used. Items marked **(proposed)** add a definition, a program contract or an assumption. Each carries the four answers of the design rules (why necessary, why this model, why not derived, what it excludes) and waits for approval. C12.1 lists open points and the features removed under design rule 0.

# Part I. System Model

## C0. Purpose and scope

The Foundations, the EM, the DEM and the SEM are general mathematical models; CEM is their concrete instance, on which any program runs. **Entelia-Core defines the common semantic contracts that make arbitrary CEM executors interoperable and composable into a coherent execution system** (purpose approved 2026-12-07, C2.1). The CEM guarantees that executors can run and exchange messages; Core gives the common meanings by which arbitrary programs discover their execution environments, request and receive new executors, interact directly, construct new environments, and take compositions apart again, all by ordinary program execution under the CEM's execution contract. Executors and execution environments alike are built by programs.

**Completion criterion (revised and approved 2026-12-07).** Core is complete when it provides three things:
- **Definitions:** the minimal contracts and standard programs by which independently developed executors interact and compose (C3–C7, C9, C11).
- **Theorems:** the general safety and composition properties for every program satisfying those contracts, each under its stated hypotheses (C8).
- **Realizability:** programs satisfying the contracts exist, and concretely constructed systems meet the hypotheses of the general theorems. Representative runs show contract conformance, system composition, external provisioning and independent decomposition (C12.3).

Completeness of Core is not completeness of a production system, and not exhaustive functionality of its witnesses. What the specification permits (registration, sharing, framing, reconfiguration, return, cleanup and ending, registries acting as requesters, and so on) is kept as general semantics. Developers build it with existing semantics, and SEL or a concrete system builds it where needed. A property that follows directly from the general theorems or the lower models is recorded with its derivation and hypotheses, and needs no run of its own. None of this needs Session, Agent, Tool, an LLM or user authentication: Core is useful and complete without SEL.

| In Core | Not in Core |
|---|---|
| program execution contracts (C9, C3) | agent algorithms |
| bootstrap and User (C7, C11.1) | user authentication, roles |
| Generic Registry, Generic Provider (C4–C6) | Session policies (SEL) |
| initial environment assignment and delivery (C6.1) | tool protocols, sandbox implementations |
| dynamic construction of environments, composition, recovery | an exactly-once guarantee for external effects |
| local name resolution in each registry | a global namespace |
| conditional ownership and access guarantees | enforced isolation of all programs |

It contains

- the **Standard Program Model** (C9): a general, optional way of writing an executor program, translated into an SEM program; not an executor type;
- **standard interaction contracts** and the general form of **external implementation contracts** (C3), used by every program of Core and SEL;
- the **bootstrap** (C7): the actual system's initial configuration, $M_0=\{u,r\}$ with one channel;
- the **system programs**: the User (C11.1), Root, the initial registry (C11.2), and the Generic Provider (C11.3).

Any executor, of Core, of SEL or of a developer, may be written with the Standard Program Model or directly as an SEM program. The SEM says what a program is, CEM where it runs, and the Standard Program Model how to write one systematically.

Core adds no machine state, operation, transition or right. Every Core executor is an ordinary CEM executor, and a developer could write the same program with the SDK ([`overview.md`](overview.md) §1.2). Root is not a privileged executor type or a different operational mechanism. CEM's guarantees G1–G6 hold for every set of types (`cem.md` K2.3).

Standard functionality built on Core (Session, Agent, Tool, Workspace, Sandbox, Model) is Entelia-SEL ([`sel.md`](sel.md)). Core does not depend on SEL: general external input, computation and effect contracts are Core's (C3.7); Agent- and Tool-specific contracts are SEL's.

| Level | Programs | Model |
|---|---|---|
| System | User, Root, Generic Provider | Core: administration, registration, discovery, creation |
| User | Session Provider, Session | SEL: per-user environments from external authorization |
| Task | Agent, Tool; Workspace, Sandbox, Model where needed | SEL: work and external effects |

## C1. What CEM already decides

Core can use these facts; it cannot change them.

| Fact | Source | Consequence for Core |
|---|---|---|
| Payloads are finite multisets; every message occurrence read was written to that endpoint by its owner at the time | `cem.md` K2.1, G5 | Request and answer are messages. There is no FIFO order (C3.2). Who can have written a message is structural. |
| Allocation names $(x,n,i)$; $\operatorname{CanonicalNames}$ keeps them | `cem.md` K3.1, `cem.md` K3.2, G4 | A program can name a channel it allocates in the same commit (C3.3). |
| Create, connect, register, discover and give access are compositions | `cem.md` K6 | Root and provider protocols are compositions, not operation kinds. |
| Registration consistency, discovery, provisioning and access | `cem.md` K8, `registry_program_entries_owned`, `lookup_connects_requester`, `provision_connects_child`, `provisioned_child_reaches_registry`, `owner_kept_along_segment` | C11.2 and C11.3 instantiate them. |
| An executor ends only by itself, in a fresh activation, owning no endpoint | `cem.md` K7 | No Core or SEL executor, the superuser's included, can end another. |
| External ingress, egress and acknowledgement; effects may repeat; restore does not undo them | `cem.md` K4, DEM D7 | Effect assumptions are $H_{\mathcal F}$ (C3.7; for tools, `sel.md` SEL5). |
| To observe new arrivals, a Worker releases its right and acquires a new one | `cem.md` K4, DEM D-V2 | Continuous interaction is a sequence of activations. |
| An executor waiting for external input does not declare $()$ | `cem.md` K4, E12.3 | User, Session and Agent stay executable while they wait. |
| Registry and provider are roles; the composition theorems mention no type | `cem.md` K9 | Root and the Generic Provider are Core types playing those roles. |

## C2. Method and principles (approved 2026-12-07)

### C2.1 Method

**Purpose** (C0). Core defines the common semantic contracts that make arbitrary CEM executors interoperable and composable.
- Core programs are the CEM programs satisfying its contracts.
- Core adds no state, transition or primitive.

**Top-level principles** (approved 2026-12-07, C12.6). Every Core definition and theorem is judged by them.

1. **Independent development.**
   - An executor can be written knowing only the shared contracts, never another executor's representation, algorithm or implementation.
   - Theorems are parametric: they hold for every program satisfying the relevant contracts. So replacing a registry by a completely different program that satisfies the same contract, under the same composition conditions, keeps every guarantee derived from that contract.
   - Restrictions are allowed where a guarantee needs them. Core does not allow every implementation, only every implementation of the contracts.
2. **Distributed execution.**
   - A program decides its executions from its own observation.
   - A locally legal execution under a valid right stays committable (DEM D12).
   - Core adds no commit-time check against hidden or global state, no synchronization requirement and no cross-executor dependency.
3. **Atomic boundary.**
   - A commit is the legal steps of one executor: Spawn + Write, Dup + Transfer + Write, Read + Compute + Write, and dropping data + Close are each one commit.
   - A logical interaction among several executors, such as a request and the processing of its answer, or spawning a child and the child's first execution, is a composition of commits of different executors, never a new atomic operation.
4. **Three levels, kept apart.**
   - Structural legality: DEM, $\operatorname{LExec}_n$.
   - Program conformance: SEM, $\mathcal B_	au$.
   - Core contract conformance.

   Core contracts restrict which executions a program chooses. They never change which executions the DEM accepts. A failed Core contract or composition hypothesis does not make a legal CEM execution illegal: the corresponding theorem simply does not apply.
5. **Limits of local observation**, inherited and stated, not removed:
   - a counterpart's ownership may change between observation and commit, so a write through $p$ reaches the owner of $\bar p$ at the commit, which may not be the observed one;
   - endpoints and messages may arrive after the observation, and not appear in the view;
   - the view is a subset of the actual state, not equal to it.
6. **Conditions where they belong.** When a stronger guarantee needs counterpart retention, stable bindings, message association or cooperation, the need is stated either as a local program contract (satisfiable from the program's own observation) or as an explicit composition hypothesis of that theorem. It is never assumed silently, and never enforced by the machine.
   - Example: R-5 connects to the actual counterpart at the commit. R-5′, with the hypothesis that the peer keeps its end (R-6), connects to the intended service. No lookup commit is refused because the peer changed.
7. **Operation scope.** A semantic contract may restrict the behaviour of a particular protocol operation: its effect steps and its answer. It must not restrict the executor's other legal computations in the same or other commits, its role composition, independent development or distributed execution. The property of one logical operation is never extended to the whole commit, and a sufficient implementation strategy is never made a necessary condition.
8. **No theorem first.** Core does not state an impossible or overly strong theorem and then narrow definitions or legal executions to prove it.
9. **Developer-facing limits.** The limits of 5 and 6 are part of the executor programming contract and the interfaces. The Standard Program Model preserves them: its handlers and transitions are relations on the view (C9), and its translation is an SEM program relation.

**Review criteria** for every definition and theorem:
- **Atomicity:** one executor's legal steps.
- **Observability:** only observed information.
- **Realizability:** DEM realizability preserved.
- **Independence:** no dependence on another program's internals.
- **Composability:** roles and operations compose freely.
- **Minimality:** each restriction needed by a requirement.
- **Non-vacuity:** no conclusion inside a definition.

**Properties Core preserves**, as fixed criteria. A contract that would weaken one of them is wrong:

| Property | Meaning in Core |
|---|---|
| Local observability | a program uses only what it observes, $(d,O^\Lambda,h^\Lambda\vert_{O^\Lambda})$ |
| Private isolation | no program reads or changes another's private data |
| Ownership linearity | the ownership and transfer semantics of the Foundations are unchanged |
| Local execution realizability | a legal local execution under a held right is committable, whatever others did (D12: $\operatorname{ValidRight}\wedge\operatorname{LExec}_n\Rightarrow$ commit) |
| Program generality | no representation, data structure or algorithm is required |
| Role composability | one executor may play several roles, and act as an ordinary requester too |
| Lifecycle independence | creation never becomes a termination dependency |
| Recovery | restore by journal replay is unchanged |

**Minimality.** A concept that can be expressed by composing existing semantics is derived, not defined. Administration, administrability, a superuser, relaying, a common ending state machine and an authorization model are all derived or left to programs.

**Kinds of condition.**
- *Executor contracts* are conditions on what one executor commits: each commit's view and local execution, or, where stated, its own committed history in the replayed journal. They are stated for one role's operations, never for every commit of an executor merely because it plays a role.
- *Composition conditions* are on a run: which executors conform, policies, H1–H3, retention of ends, and initial and creating-commit conditions.
- **Theorems** have the form CEM run ∧ conformance of $A$ ∧ composition conditions ⟹ system property. No liveness is claimed.
- No contract contains its theorem. Inherited results keep their exact hypotheses:
  - G5 needs $h=0$ in $M_0$ and speaks of occurrences in the replayed history;
  - G4 needs CanonicalNames;
  - G3 is about allocated names and allocation occurrences;
  - D-I, D-T, S-1 and restore are as stated.

**Interpretations, not representations.** A contract may need an interpretation of program data: the entries $\operatorname{ent}$, the reserved endpoints $\mathrm{Res}$, the environment reference $\operatorname{env}$ (C6.1).
- Only these are required, and only of the programs claiming the role.
- Accepted work, results and ending flags are proof auxiliaries of particular witnesses, never required data. A program that reads and executes a request in one commit has no accepted-work state.

**Witnesses.** The Standard Programs (C11.1, C11.2, C4–C6) and the concrete runs show that the contracts can be satisfied together, including role composition. They are one implementation each, never the only permitted one.

### C2.2 Findings of the whole-system review

| # | Finding | Status | Resolution |
|---|---|---|---|
| 1 | Common stop | Established: a stop request has no common meaning (K7) | X2: a message class only |
| 2 | Request–result association | Established. Counterexamples: two lookups through one channel; an answer naming an endpoint produced for another request | X1 |
| 3 | Cleanup in service | Established: C4–C6's R-2 and V-0 forbid every close | R-2 and V-0 are no longer contracts (C3–C6) |
| 4 | Returned registrations | Structural correctness already holds (R-5). Excluding self-connections is a service policy, not a common contract: a registry may legitimately register a self-channel | cleanup allowed (R-4); policy left to programs |
| 5 | Environment dissolution | The four statements need exact hypotheses. No new contract: the proposed use condition cannot tell a raced delivery from legitimate framing through a self-channel | X4, derived |
| 6 | Administration | Not a Core requirement | derived (C6.5) |
| 7 | Authorization | Acceptance is each program's policy | no model |
| 8 | Reconfiguration | No deficiency | derived |
| 9 | Draft errors | the old L-5; shared retention (counterexample: a registry acting as a requester returns its end of a finished channel to $B$); `transfer e e` as the definition of ending; self-channel exclusion; `Usable` named as validity; decoders required of every program | all removed |

### C2.3 Review against the top-level principles

**Labels.** R1–R3 are the clauses of contract R (C5.2: consistency, additions, lookup), and R-1–R-6 are theorems (C8). P is the provider contract (C4.2), $\mathsf P$ a Standard Program, and P-1–P-7 the theorems of the Standard Program Model (C9). E0–E3 are the cases of the environment clause (C6.1), not theorems.

| Item | Locally satisfiable from own observation (2) | Within one executor's commit (3) | Parametric, no peer internals (1) | Role composition kept | Failure only disables a theorem (4) |
|---|---|---|---|---|---|
| X1 policy conformance | yes: own reads, own steps, own data | yes | yes; $\operatorname{Ans}$ is a shared message relation | yes: scoped to the role's own requests and answers | yes |
| X2 Stop | no obligation | — | yes | yes | yes |
| R1 consistency | yes: $\operatorname{ent}$, $\mathrm{Res}$ and $O^\Lambda$ are observed | yes | yes | yes; other endpoints free | yes |
| R2 additions | yes: $f\in O^\Lambda$, own table, own policy | yes | yes | yes | yes |
| R3 lookup result | yes: dup across an observed owned entry; no check of who owns $\bar q$ | yes | yes | yes; self-channels and own client use allowed | yes |
| P exact capabilities | yes: only the commit's own steps toward its own spawn end | yes; the child's first execution is a later commit of the child | yes | yes; helper spawns free | yes |
| R-5, R-5′, R-6 | — | — | yes | — | yes: PeerRetained is a hypothesis, never a commit condition |
| X4.1–X4.4 | — | delivery and acceptance are separate commits | yes | framing kept | yes: the actual-state conditions are hypotheses; non-observation proves nothing |
| Inheritance, reconfiguration, dismantling | — | compositions of commits | yes | yes | yes |

No contract refers to a counterpart's ownership, data or program. Every condition on another executor is a hypothesis of a theorem.

## C3. Common executor contracts (C3.1–C3.3 derived; C3.4–C3.6 approved 2026-12-07; C3.7 approved 2026-12-07 as a form)

**C3.1 Request and answer.** A request is a message written by the owner of $p$ to $h(p)$; an answer is written back over the same channel. The answer goes to whoever owns $\bar p$ when it is committed, which need not be the executor that wrote the request (Rule 5.6).

**C3.2 No order.** $h(p)$ is a multiset and a read takes any sub-multiset (Rule 4.10, `cem.md` K2.1): no FIFO order, no implicit pairing. A program that needs either encodes it itself: its own keys, or one channel per outstanding request, obtained by $\mathsf{dup}$.

**C3.3 Endpoint handover.** Writing a channel's name into a message transfers nothing. An endpoint changes holder only by $\mathsf{xfer}$ (Rule 5.6), committed by its owner. A program that hands over an endpoint and names it in a message does both in one commit. If the endpoint is allocated in that commit, the name is actual under $\operatorname{CanonicalNames}$ (`cem.md` K3.2, G4).

**Orientation and provenance (used in C3.4–C3.6 and C4–C6).** The requester holds $c$; the executor that answers holds $\bar c$. An *end* is an endpoint in a given role: the spawn end, the handover end, the child's end.
- A write through $c$ is read through $\bar c$, and a write through $\bar c$ is read through $c$.
- $\mathsf{xfer}\ e\ \bar c$ gives $e$ to $o(c)$.
- **Provenance (G5, with $h=0$ in $M_0$):** an occurrence read through $\bar c$ was written through $c$ by the owner of $c$ at the time of writing, in the replayed history, and symmetrically.


### C3.4 X1 Policy-conforming answers (narrowed 2026-12-07)

- **Requirement.** Standard request-driven operations (lookup, provisioning, Create, Register) respect the role's policy: an operation a role performs *as the answer to a request* was requested and accepted by its policy. In the R-4 form: executes the request $\Rightarrow$ accepted the request. Nothing else: no request–answer tracking, no message origin, no authentication.
- **Policy is not authorization.** $\operatorname{Allow}$, $\operatorname{Accepts}$ and $\operatorname{Prov}$ are arbitrary developer-defined semantic policies (resources, names, anything the program decides on its view). Authentication, user identity, credentials and specific access control are SEL's.
- **Definition.**
  - **Shared answer relation.** The protocol fixes a partial function from answer messages to request messages and outcomes, $\operatorname{ans}(v)=(m,\mathit{out})$, with $\mathit{out}=\mathsf{ok}(N)$ or $\mathsf{refused}$. Its encoding is the protocol's, not Core's.
  - **Effects.** The role fixes $\operatorname{ResultOf}(m,c,N,S)$: steps $S$ of one commit that execute request $m$ received through $\bar c$ and produce $N$ (R and P below).
  - **Occurrences** are message occurrences, as in G5: a payload is a multiset, and one read or write may carry several messages (`MessageOccurrence`).
  - **Scope of the guarantee.** Declaring an ok-answer implies an accepted request and its effects. Effects the role performs without writing an ok-answer are not claimed to rest on any policy.
- **Executor contract** (`AnswersGrounded`), on the role's retained history, for the requests of the role's own class only: every ok-answer $\operatorname{ans}(v)=(m,\mathsf{ok}(N))$ it writes through $\bar c$ has a read occurrence of $m$ through $\bar c$, in the same commit or an earlier one, accepted by the role's policy on the view at that read, and some commit between them (inclusive) contains $S$ with $\operatorname{ResultOf}(m,c,N,S)$. A refusal needs nothing.
- **Operation scope.** The ok-answer is the role's own declaration, in its own history, that it executed a request; it is what tells a request-driven operation apart from the same steps done for the role's own purposes. Internal spawns and channel operations, self-directed work and externally initiated provisioning write no ok-answer and are unconstrained. Roles with disjoint request classes compose in one executor without constraining each other.
- **What is not required.** No assignment of distinct answers to distinct requests, no exclusive effect steps (one table update may ground two identical $\mathsf{register}$ answers), no tracking of who wrote the request or who reads the answer. The order is by commit index only; inside a commit the steps are in any legal order, so the correspondence is semantic, in the committed history, not causal.
- **Theorem (R-4 shape, `answer_accepted`).** On a history satisfying the contract, an ok-answer to a request of the role's class comes from a read of that request through the same end, no later, accepted by the policy at its read.
- **Removed (2026-12-07).** Theorem X-1 (`RequestResultAssociation`, `ResultHandover`), the injective answer assignment and disjoint channel operations. X-1 claimed request provenance, result correspondence for the requester and capability handover from what the requester observes: that is message origin and counterpart attribution, which Core does not need. Handover is a fact of the role's effect steps (R-5, V-2′); composition uses the role theorems directly (C6.4). The general provenance result (`Contract/Proofs/Origin.lean`) stays as a consequence of the CEM; Core does not depend on it.
- **Witness.** Accepted-work and result fields in the Standard Programs. This is one sufficient strategy.

### C3.5 X2 Stop

- **Requirement.** One message meaning, shared by all interoperating programs, for asking an executor to end itself.
- **Definition.**
  - The protocol fixes one class $\mathsf{Stop}\subseteq C$, the same for every program that claims X2. Its meaning, shared by all of them, is: "the writer asks the receiver to end itself".
  - The encoding is fixed once by the protocol, not by each program.
  - Whether, when and how the receiver acts on it (acceptance, timing, cleanup) is the receiver's policy, a special case of its ordinary acceptance of requests.
  - There is no program obligation and no required ending state. Voluntary ending, cancellation and refusing every $\mathsf{Stop}$ are allowed.
- **Restriction.** No program may give a $\mathsf{Stop}$ message a different meaning, for example treat it as some other request. That is the whole of interoperability for stop.
- **Theorems.**
  - Holding a channel to $X$ is the capability to *send* $\mathsf{Stop}$. G5 identifies the writer.
  - No executor is ended by $\mathsf{Stop}$, or by anything but its own $\mathsf{term}$ owning nothing (K7, `terminate_refused_open_view`, `ClosedObservedViewExact`).

### C3.6 X3 Resources (derived; no common contract)

- Return, cleanup and close are CEM semantics:
  - $\mathsf{xfer}\ e\ e$ gives $e$ to $o(\bar e)$ (Rule 5.6);
  - a channel held at both ends with empty payloads can be closed (Rule 4.14);
  - a counterpart observes a return only in a view obtained by an acquisition after the returning commit, if one happens (DEM D-V2, `cem.md` K4).
- **Release lemma (derived, about the step).** The step $\mathsf{xfer}\ e\ e$ moves $e$ to the executor that owns $\bar e$, which already holds the other end of that channel. That step gives no executor a channel to anyone it was not already connected to.
  - It says nothing about the other steps of the same commit, which may legitimately create connections (spawn, dup and transfer of new ends).
  - It is a witness strategy, not a definition of ending.
- **Data consistency is role-specific** (clause R1 of contract R, C5.2). No program is required to keep any endpoint, except what its role's interpretations designate.

### C3.7 External implementation contracts

**C3.7 External implementation contracts (moved from SEL4 2026-12-07, general part; approved 2026-12-07 as a form for external implementation contracts only, with no theorem of its own).** A program that uses external functionality is an SEM program relation with a parameter $\mathcal F$: the contract of the external functionality it uses.

$$\mathcal B_\tau[\mathcal F],\qquad \text{guarantees of the form}\quad \underbrace{H_{\mathcal F}}_{\text{external assumptions}}\ \wedge\ \underbrace{\operatorname{Conforms}_A}_{\text{programs}}\ \Longrightarrow\ G.$$

- **How $\mathcal F$ enters.** External functionality enters a local execution only as Compute and as the program's nondeterminism (SEM S6, `cem.md` K4). Ingress chooses among the local executions $\mathcal B_\tau[\mathcal F]$ allows; egress is an external effect or committed data.
- **Where its correctness lives.** That a Worker's results lie in $\mathcal F$ is part of conformance to $\mathcal B_\tau[\mathcal F]$, so it is a hypothesis on that Worker, never a consequence of the model. Assumptions about effects outside the state (an effect happened, happened once, is idempotent) are $H_{\mathcal F}$.
- **What "external" means.** Not defined by Entelia. It need not be a separate process or server: a library the Worker runs is external in this sense.

SEL specifies each of its programs in this form under five headings (`sel.md` SEL2.1): internal semantics, external semantics, interface contract, guarantees, limits.

- **Why necessary.** Agents, tools, identity providers, storage and models change independently of Entelia. Guarantees must hold for any implementation meeting a contract, and must say which assumptions are the implementation's.
- **Why Core.** Core is the first model that gives particular programs (C11.1–C11.3); the general form is independent of SEL, which uses it for Agent- and Tool-specific contracts.
- **Why not derived.** The SEM gives program relations but no convention for separating external functionality from them.
- **What it excludes.**
  - Core or SEL definitions of reasoning, planning, tool algorithms, authentication protocols, role models or storage;
  - any Core or SEL guarantee about external functionality itself (correct answers, goal achievement, exactly-once effects).

Every program of C11.1–C11.3 and of SEL (`sel.md` SEL3–SEL5), and a Standard Program $\mathsf P[\mathcal F]$, uses this form. Effect assumptions specific to tools are in `sel.md` SEL5.

## C4. Provider

The approved Generic Provider (C4.1) and the semantic Provider contract P (C4.2), of which the Generic Provider is the standard witness.

### C4.1 Generic Provider (approved 2026-12-07)

**Policy.** As in C11.3, with $G\subseteq O^\Lambda$ the provider's own endpoints that it gives access to:
$$\operatorname{Prov}(\Lambda,x,\rho,\mathit{req},s',\langle\tau,s_0\rangle,G),\qquad \rho\in O^\Lambda\sqcup\{\mathsf{ext}\},$$
together with the environment clause of C6.1. The provider's own environment, and the registry through which it was discovered, appear nowhere in its parameters.

**Provisioning commit.** One commit, with canonical names:
1. Take the request in, compute, and spawn the child with $s_0$. The provider keeps the spawn end $q$.
2. For each $k\in G$: dup across $k$, then xfer of the provider's new end over $q$.
3. For a channel request only, hand the child to the requester: dup across $q$, then xfer of the provider's new end over $\rho$. The child holds the other end, $h$.

**Transfers.** As for a registry, every xfer in a provisioning or refusal commit of this program moves an endpoint allocated earlier in the same commit. So such a commit never hands over the provider's service, request or environment endpoints, and the provider keeps every endpoint it owned before it (V-0). V-0 is a property of this program, which neither returns nor closes. It is not a consequence of contract P, which lets a provider return, close or transfer its endpoints. A provider program extended with returns or ending (SEL, a concrete system) has V-0 only for its other commits.

**Refusal.** A request the policy refuses, or whose conditions fail at the transition, is dropped by a commit that reads, computes and writes but transfers nothing.
- No ownership changes. Nothing is returned, because the requester delegated nothing to the provider (C6.1).
- A request not yet handled is work in the provider's state.
- A restore follows the journal.
- No liveness is claimed.

**Guarantees** (for a conforming provider; proved or recorded, C12.3 closing review).
- **V-0 Retention:** as R-2: a property of this program, recorded with its derivation (C12.3, final scope), not a consequence of contract P.
- **V-1 Provisioning:** `provision_connects_child` and S-2, generalized to a finite $G$ and to $\rho$. The child $b$ is new, $\Gamma'(b)=\{\langle\tau,s_0\rangle\}$, and $s_0\in\operatorname{Init}_\tau$.
- **V-2 Initial capabilities.** With $e$ the spawn channel, $h$ the child's end of the handover channel and $f_k$ the child's end of the access channel for $k\in G$:
  $$O'_b=\{\bar e\}\cup\{h:\rho\neq\mathsf{ext}\}\cup\{f_k:k\in G\}.$$
  The far ends are owned, at the end of the commit, as follows:
  - of $\bar e$: the provider;
  - of $h$: $o(\bar\rho)$ at the start of the commit. This is the provider itself if it owns $\bar\rho$ (a self-request; Rule 5.6 allows the self-target).
  - of $f_k$: $o(\bar k)$ at the start of the commit, possibly the provider.

  These owners do not change within the commit. The only endpoints transferred are new ones, and $\bar\rho$ and $\bar k$ existed before the commit, so neither is new. The child takes no step in the commit. The structural half, which endpoints a commit can give a new executor, needs no conformance (C11.3.1). This extends C11.3.1 from one access endpoint to $G$ and states the self-target cases; C11.3.1's $a$ is $o(\bar\rho)$.

### C4.2 Provider contract P (approved 2026-12-07)

- **Requirement.**
  - Children created by policy, with exactly the policy's initial capabilities.
  - Handover to the requester.
  - A refused request produces nothing.
- **Definition.** $\operatorname{ResultOf}(\mathit{req},\rho,\{g\},S)$ holds when $S$ consists of:
  - the spawn of a child $b$ with $\langle\tau,s_0\rangle$ allowed by $\operatorname{Prov}$ for $(\mathit{req},\rho)$, with the environment clause, the provider holding the spawn end $q$;
  - for the $G$ that $\operatorname{Prov}$ chose, a dup across each $k\in G$ with the transfer of its new end over $q$;
  - if $\rho\neq\mathsf{ext}$, a dup across $q$ whose new end $g$ is transferred over $\rho$.

  And, in the commit containing $S$, the endpoints given to $b$ are exactly those of $S$: $\bar e$, $h$ and the $f_k$. "Given to $b$" is read semantically, whatever steps do it (approved 2026-12-07): $b$ holds $\bar e$ from the spawn, and a step gives it one more endpoint exactly when it transfers over, or dups across, an endpoint whose dual $b$ already holds (Rules 5.5, 5.6); $b$ takes no step in that commit and loses nothing. This set is computed from the commit's steps (`Provider.childHeld`), with no list of permitted paths. The earlier parenthetical "transferred over $q$ or allocated across $q$" missed $g$ before its transfer and far access ends the provider holds itself. V-2 is proved from it through the correspondence of `Provider.childHeld` with the actual ownership after the commit, under legality and CanonicalNames.

  Spawns that are not provisioning effects, for example a provider's own helpers, are unconstrained.
- **Restriction and why.** "Exactly" is needed for V-2's equality: without it a provider could give a child capabilities its policy did not choose. It excludes only other transfers to that child in its creating commit.
- **Theorems.** Three statements, kept apart because nothing obliges the provider to keep its ends:
  - **V-1:** $b$ is new, $\Gamma'(b)=\{\langle\tau,s_0\rangle\}$, $s_0\in\operatorname{Init}_\tau$ (`provision_connects_child`, S-2). Two facts kept apart: $\operatorname{Prov}$ allowed $\langle\tau,s_0\rangle$ (contract P), and $s_0\in\operatorname{Init}_\tau$, from the provider's commit conforming with a type whose children are typed (SEM clause 4, `typed_creation_in`), not from P.
  - **V-2, the exact initial set:** at the end of the creating commit, $O_b=\{\bar e\}\cup\{h:\rho\neq\mathsf{ext}\}\cup\{f_k:k\in G\}$. This follows from the contract and Rules 5.5 and 5.6: a new executor receives endpoints only over or across its spawn channel, in its creating commit, and it takes no step there.
  - **V-2′, the counterparts at the end of that commit:**
    - of $\bar e$, the owner of $q$;
    - of $h$, the owner of $g$;
    - of $f_k$, the owner of the dup's other new end.

    These are the provider, $o(\bar\rho)$ at the transfer, and $o(\bar k)$ at the dup, respectively, **if** the provider does not move $q$, $g$ or those ends later in the same commit. That condition holds for the witness. In general it is a hypothesis, since the provider's other steps are free. For $g$, "later" means every later step of the commit, effect steps included (`NoMoveAfter` after the transfer): in a self-request the provider receives $g$, and an access step with $k=q$ may transfer it on to the child, so a condition only on steps outside $S$ is not enough (Lean statement corrected 2026-12-07, in line with this text). For $q$ and the access ends the condition outside $S$ suffices: the steps of $S$ move only endpoints allocated in the commit, which canonical names and liveness keep apart from them.
  - **Retention after the commit:** a composition hypothesis on the provider, the requester and the child.
  - **Refusal:** an answer $\mathsf{refused}$ has no effect steps assigned, so the refused request produces no child and no endpoint for the requester. Other steps of the same commit (other requests, returns) are unaffected and unconstrained.
- **Ending.** A provider ends like any executor (K7). The release lemma is a witness strategy, and Core does not require a provider to stop provisioning before ending.

## C5. Registry

The approved Generic Registry (C5.1) and the semantic Registry contract R (C5.2), of which the Generic Registry is the standard witness.

### C5.1 Generic Registry (approved 2026-12-07)

$\mathsf{Registry}[\operatorname{Allow},\operatorname{Prov},\mathrm{Res}]$, a Standard Program (C9).

**State.**
- The entries $D$: a list with distinct names, of endpoints the registry owns.
- The accepted work not yet done (C9 P-3, deferred work).
- Its RegistryRef.
- The state of its provider part (C4.1).

**Protocol.** Requests are read through any $p\in O^\Lambda$:
- $\mathsf{create}(n,k)$: provisioning by the registry's own provider part, with $\operatorname{Prov}$ (C4.1, steps 1–2). Instead of handing the child to the requester, the registry keeps the spawn end $q$ and records $D(n)=q$. The child's environment is E0 or E1 (C6.1).
- $\mathsf{register}(n,f)$: record $D(n)=f$.
- $\mathsf{unregister}(n)$: remove the entry. The endpoint stays owned (`cem.md` K7).
- $\mathsf{lookup}(n)$, which is discover and bind in one: if $D(n)=q$, connect the owner of $\bar p$ to the current owner of $\bar q$ (`cem.md` K6). This is a dup across $q$, then an xfer of the registry's new end over $p$.

**Registry and provider roles together.** A registry may also accept ordinary provisioning requests for its provider part. The three kinds of creation differ only in what is done with the child:

| Request | Read | The child afterwards |
|---|---|---|
| registry Create | through $p$, accepted by $\operatorname{Allow}$ | registered: the registry keeps the spawn end and records $D(n)=q$ |
| ordinary provisioning | through $p$ (C4.1, $\rho=p$) | handed over to the owner of $\bar\rho$; not registered |
| external provisioning | as external input (C4.1, $\rho=\mathsf{ext}$) | reached through the External API if the deployment exposes it; not registered unless the policy also records it |

A registry need not register what it creates. The Session Provider (SEL3) uses external provisioning with no new mechanism.

**Initialization.** An initial state $x_0$ of a registry type satisfies $\operatorname{RInit}$:
- the names of $D_0$ are distinct, and $\operatorname{ran}(D_0)\cap\mathrm{Res}(x_0)=\varnothing$ (local, on $x_0$);
- every endpoint of $D_0$ is owned by the registry once it exists: in $M_0$, $\operatorname{ran}(D_0)\subseteq O_r$; for a registry created at run time, $\operatorname{ran}(D_0)\subseteq O'_b$, the endpoints the creating commit gives it (V-2). Names of channels allocated in that commit are actual only under CanonicalNames.

The empty table is the special case. A Session (SEL3) is a registry created with a non-empty table of its access ends.

**Parameters.**
- $\operatorname{Allow}(\Lambda,x,p,\mathit{req})$: which requests the registry accepts, through which endpoint, on its view and state.
- $\operatorname{Prov}$: the creation policy of its provider part.
- $\mathrm{Res}(x)$: endpoints never registered. These are its configuration endpoints and its environment endpoint. $\mathrm{Res}$ may depend on the state. Every edge that changes it keeps $\operatorname{ran}(D)\cap\mathrm{Res}(x)=\varnothing$: an edge that adds an endpoint to $\mathrm{Res}$ requires that it is not an entry (for example, accepting an environment $d\notin\operatorname{ran}D$, C6.1).

**When conditions are evaluated.**
- $\operatorname{Allow}$ is evaluated once, when the handler takes the request in. The accepted request is recorded as work.
- The conditions an effect needs are evaluated when the transition executes it, on the transition's view:
  - Create: $n\notin\operatorname{dom}D$.
  - Register: $f\in O^\Lambda$, $f\notin\mathrm{Res}(x)$, $n\notin\operatorname{dom}D$.
  - Lookup: $D(n)=q$ with $q\in O^\Lambda$, and $p\in O^\Lambda$.
- Work whose conditions fail is dropped, and the state is otherwise unchanged.
- A registry may re-check $\operatorname{Allow}$ at the transition; Core does not require it.

**Transfers.** Every xfer in a registry's commit moves an endpoint allocated earlier in the same commit: the new end of a lookup or provisioning dup. This holds because of the protocol above. It is a property of the program, not an extra rule.

**Root** is $\mathsf{Registry}[\operatorname{Allow}_r,\operatorname{Prov}_r,\{e_0^-\}]$ with RegistryRef $=\mathsf{Self}$:
- $\operatorname{Allow}_r$ is C11.2.1.
- $\operatorname{Prov}_r(\mathsf{create}(n,k))=\langle\tau_k,\operatorname{init}(k)\rangle$, with no access endpoints.
- $\mathrm{Res}=\{e_0^-\}$ is the register correction.
- C11.2.2 is exactly this instance. In Root, Register is done by the handler, so its conditions are evaluated at intake, which is also when it executes.
- **Legacy and revised.** The approved C11.2 does not ask $\operatorname{init}(k)$ to record a RegistryRef. Its theorems and the concrete run `BootstrapRun` keep their statements and stay valid as they are. The *revised* Root instance adds the C6.1 clause for E1: when $\tau_k$ uses a registry, $\operatorname{init}(k)$ records $\mathsf{Endpoint}$ of the child's spawn end. No theorem about the old `rootProgram` is read as establishing this clause.

**Guarantees** (proved or recorded, C12.3 closing review), for a registry executor $r$ that conforms in a CEM run with canonical names, from the commit that creates it or from $M_0$. Restores are included.
- **R-1 Ownership consistency, also for registries created at run time:** $\operatorname{ran}(D_r)\subseteq O_r$. **Hypotheses:** $r$'s initial state satisfies $\operatorname{RInit}$, and the creating commit establishes it, that is, every initial entry is among the endpoints that commit gives $r$ (for $M_0$: owned in $M_0$). The registry's own conformance afterwards does not give this; it is a hypothesis on the creating commit (a conforming creator).
  - Before $r$ exists, it holds vacuously.
  - At creation, it holds by $\operatorname{RInit}$: every initial entry is among the endpoints the creating commit gives the registry.
  - It is kept by $r$'s commits, and by others' commits, which cannot take $r$'s endpoints (Theorem 5.10).
  - A restore to a prefix before the creation removes $r$.
  - This extends CEM's `registry_entries_owned` (stated for an executor of $M_0$) through the creation identities.
- **R-2 Retention:** $r$ owns, after each of its commits, every endpoint it owned before that commit. It follows from the transfer property and Theorem 5.10. It is a property of this program, recorded with its derivation (C12.3, final scope), not a consequence of contract R, which lets a registry return, close or transfer any non-designated endpoint.
  - **Scope.** R-2 is a property of commits that conform to the Generic Registry contract. A program that extends the contract, for example with an ending path that gives endpoints away (a Session's lifecycle, SEL3), has R-2 only for the commits outside that extension. Such an extension is not part of Core.
  - In particular, $r$ keeps $\mathrm{Res}$, its entries and the far ends of all its client channels, and no endpoint of $\mathrm{Res}$ is ever an entry.
  - For Root this is `root_configuration_endpoint`.
  - A consequence: a registry running this program never ends while it owns an endpoint (`cem.md` K7). Ending, return and cleanup are permitted by contract R (removals are free; non-designated endpoints may be returned or closed) and are built by programs that extend this one (SEL, a concrete system). Core's standard program does not implement them.
- **R-3 Local invariant:** the names of $D_r$ are distinct, and $\operatorname{ran}(D_r)\cap\mathrm{Res}(x_r)=\varnothing$. Both hold by $\operatorname{RInit}$ and are kept by every edge (C9 P-6). Ownership consistency (R-1), exclusion of reserved endpoints (here) and retention (R-2) are three separate statements. This generalizes `root_names_unique`. Different registries are separate tables, so the same name in two registries is unrelated (local names).
- **R-4 Accepted only** (review finding 2): over $r$'s history, every change of $D_r$ is made by an edge for a request that a handler took in through some $p$, with $\operatorname{Allow}$ true at that point. This is a property of the chain of edges (C9 P-2), not of one edge.
  - For Root, with $p=e_0^-$ and C11.1's provenance (`request_provenance`), it gives admin-only configuration.
- **R-5 Discovery, tied to the lookup transition** (review finding 4): suppose a commit of $r$ executes the lookup transition for work $(n,p)$ with $D_r(n)=q$. Then after the commit, the owner of $\bar p$ at the commit holds an endpoint whose dual is owned by the owner of $\bar q$ at the commit.
  - If either owner is $r$ itself, the statement still holds as written: a self-target is allowed (Rules 5.5, 5.6).
- **R-6 Binding retention, conditional** (review finding 3): suppose $b$ owns $\bar f$ when $D_r(n)=f$ is recorded, and $b$'s program never transfers $\bar f$. Then $\bar f$ stays $b$'s for as long as the entry stays (`owner_kept_along_segment`).
  - That $b$ is the service the administrator meant is outside the model ($H_{admin}$).
  - The unconditional "service binding" of C11.2 is withdrawn.

### C5.2 Registry contract R (approved 2026-12-07)

- **Requirement.**
  - Entries are endpoints the registry owns.
  - Names are local and unique.
  - Additions come only from accepted requests.
  - A lookup gives the requester a fresh, independent channel to the entry's actual counterpart.
  - Children are created by policy.
- **Definition.** Interpretations $\operatorname{ent}$ and $\mathrm{Res}$, and the registry's policies $\operatorname{Allow}$ and $\operatorname{Prov}$:
  1. **Consistency**, in every commit: if $\operatorname{ran}(\operatorname{ent})\cup\mathrm{Res}\subseteq O^\Lambda$, then $\operatorname{ran}(\operatorname{ent})\cup\mathrm{Res}\subseteq O^{\Lambda'}$, on the local view and its local names. Distinct names and $\operatorname{ran}(\operatorname{ent})\cap\mathrm{Res}=\varnothing$ are kept. $\operatorname{RInit}$ holds of the initial state.
  2. **Additions**, on the registry's history and its *committed* tables (the data at commit boundaries, which is what other executors observe; data inside a commit is free). An entry added by a commit is assigned, injectively, an accepted request, read with $\operatorname{Allow}$ true at that read (a Registry contract item, kept by decision 2026-12-07: an accepted registration request is a request for one operation, not a permanent authorization, so re-registering after an unregister needs another accepted request; Register may still introduce aliases, and several requests may share a computation):
     - $\mathsf{create}(n,k)$: a spawn with an initial state allowed by $\operatorname{Prov}$ (E0 or E1), and the entry is its spawn end; different Creates share no channel operation (kept 2026-12-07: distinct Creates establish distinct creations; one executor under several names is Register's job);
     - $\mathsf{register}(n,f)$: at the end of the adding commit, $f\in O^{\Lambda'}$ and $f\notin\mathrm{Res}$.

     $n\notin\operatorname{dom}$ is a condition of the Generic Registry witness (C5.1), not of the contract: $\operatorname{ent}$ is a function, so names stay distinct, and one commit may unregister and register a name together.

     Removals are free: unregister, cleanup or ending, as the registry's policy decides.

     **Ok-answers are executed requests** (approved in meaning 2026-12-07), on the committed table of the effect commit: $\mathsf{ok}$ to $\mathsf{create}(n,k)$ means its provisioning steps and that the commit adds $(n,q)$, $q$ the spawn end; to $\mathsf{register}(n,f)$, that the commit adds $(n,f)$ with $f$ owned and not reserved at its end; to $\mathsf{unregister}(n)$, that $n$ has no entry at its end. Register and Unregister have no effect steps of their own, so one computation may apply several and they may be answered together. Accepted work whose conditions fail is refused or not answered.
  3. **Lookup is fresh binding.** $\operatorname{ResultOf}(\mathsf{lookup}(n),c,\{g\},S)$ holds when $S$ consists of a dup across $q$, with $(n,q)$ an entry of a committed table of that commit (at its start or at its end), and the transfer of its new end $g$ over $\bar c$. An entry that exists only inside a commit is not registry state. If one commit changes $D(n)$ from $q_1$ to $q_2$, a lookup of $n$ in that commit may bind to either; which one is the program's choice, and Core claims no ordering between a lookup and a change in the same commit (approved 2026-12-07). A connection through an entry that exists only inside a commit is legal CEM, but it is not this contract's lookup.
     - **Why fresh binding is part of the contract.** Discovery alone could be provided otherwise, for example by handing over an existing endpoint. Core's lookup is defined as fresh binding for two reasons:
       - the registration stays usable for any number of binds, since the entry is never handed away;
       - each requester's channel is independent of every other requester's, so one client transferring or closing its channel affects no other.
     - A program may offer other access protocols. They are not Core's lookup.
     - No condition is put on whether $\bar q$ is the registry's own, or on other dups across entries: the registry may use its services as a client.
- **Restrictions and why.**
  - (1) R-1 is false without it: a dangling entry.
  - (2) R-4 is false without it: unrequested entries.
  - (3) is the fresh-binding contract above.
  - What they exclude: dangling active entries, unrequested entries, and lookup answers that are not fresh bindings across the entry. The registry may return, close or transfer any non-designated endpoint at any time.
- **Theorems.**
  - **R-1 over the whole lifecycle**, for registries created at run time. From RInit established by the creating commit, (1), and Theorem 5.10, with **CanonicalNames for the registry's commits** as a hypothesis. Without it the realization may rename the commit's allocations, and names in the registry's data need not be actual (`cem.md` K3.2, `rpath_id_of_canonical`). Core does not make CanonicalNames a conformance condition.
  - **R-3.**
  - **R-4 (additions only):** every entry added was requested through some $p$ and accepted by $\operatorname{Allow}$ at its read.
    - Removals are free, so admin-only *configuration* in general, removals included, is not derived from this contract.
    - It remains a property of the Root witness: `root_admin_only_configuration` and `request_provenance`, with C11.1's provenance.
  - **R-5:** a lookup connects the owner of $c$ at the commit to the owner of $\bar q$ at the dup (`lookup_connects_requester`), by a channel allocated in that commit. If that owner is the registry (a deliberate self-channel, or a returned service end), the statement is the same.
  - **R-5′ (conditional):** if the service $P$ owns $\bar q$ from the registration through the lookup's dup (PeerRetained, a hypothesis on $P$, given for example by R-6), the requester is connected to $P$. When it fails, the lookup is still legal and R-5 describes it.
  - **R-6:** unchanged.
  - **Retention, derived:** the registry keeps its entries and $\mathrm{Res}$ while they are designated. Other endpoints it may return, close or transfer. Persistent access for its clients is a hypothesis on it (X4.2).
- **Witness.** The C5.1 program, with answers and cleanup of returned entries. Root is an instance; its commits never give anything away, so the old R-2 holds for it.

## C6. Environments, composition and decomposition

### C6.0 Roles, environments and four independent relations (derived)

**Roles.**
- **Registry:** a program that keeps a table of entries $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, endpoints it owns. It connects requesters to them (C5.1).
- **Provider:** a program that creates executors and hands them to their requesters (C4.1).
  - A registry's Create is provisioning, so a registry also plays the provider role, for the executors it creates.
  - A registry may also register providers it obtained elsewhere, through the register path.
- **Leaf:** any other program. Core gives it no contract beyond its initial environment (C6.1).

**Environment of a program.** The registry it uses, recorded in its own private data:
$$\mathrm{RegistryRef}=\mathsf{Self}\ \mid\ \mathsf{Endpoint}(e)\ \mid\ \mathsf{Pending}(h).$$
This is a representation in program data (part of $S$, C9), not a machine relation.
- $\mathsf{Endpoint}(e)$: "send lookups through my endpoint $e$".
- $\mathsf{Self}$, for a registry only: "look up in my own table". No channel to itself is needed, and no lookup message is sent.
- $\mathsf{Pending}(h)$: "my environment is the endpoint my requester delivers over my endpoint $h$" (C6.1).

**Notation only.** $\mathsf{reg}(a)$ is the registry that $a$'s RegistryRef designates. It is used below to explain, and is not a definition, an invariant or an Engine relation.
- A registry with $\mathsf{reg}(r)=r$ is **independent**, and any registry may be independent.
- Root is the independent registry of the initial configuration (C7).

**Four independent relations.** Each can be chosen without the others:

| Relation | Question | Set by |
|---|---|---|
| creation | who spawned $b$ | the provider's commit |
| registration | in which registries $b$ is reachable by name | entries of registries |
| provisioning | who received a channel to $b$ | the handover (C4.1 step 3) |
| environment | which registry $b$ uses | $b$'s RegistryRef (C6.1) |

An optional upstream registry for delegated lookup is a fifth, and is not included now (C12.5).

### C6.1 Initial environment: the standard provisioning contract (approved 2026-12-07)

**Environment clause.** Standard provisioning, whether by a provider or by a registry's Create, assigns the child a valid RegistryRef in $s_0$, one of the following:

| Case | RegistryRef in $s_0$ | Environment endpoint | Available |
|---|---|---|---|
| E0 | $\mathsf{Self}$ | none | at creation; only if $\tau$ is a registry program |
| E1, registry Create | $\mathsf{Endpoint}(\bar e)$, the child's spawn end | the creating registry holds $e$ and registers it | at creation |

Registry Create chooses, by its policy and the child's type, E0 (an independent registry) or E1 (a child that uses the creating registry).
| E2, provider access | $\mathsf{Endpoint}(f_k)$ for some $k\in G$ | the dup across $k$; its far end is $o(\bar k)$ | at creation |
| E3, requester's choice | $\mathsf{Pending}(h)$, $h$ the child's handover end | the endpoint the requester delivers over $h$ | after the requester's delivery commit; channel requests only |

- If the type uses no registry, the clause is void for it.
- An external request has no requester to deliver an environment, so it uses E0, E1 or E2, as the provider's policy decides.
- Names of channels allocated in the creating commit ($\bar e$, $h$, $f_k$) are actual in $s_0$ only under CanonicalNames (`cem.md` K3.2, G4).

**E3 delivery.** One commit of the requester $A$, which holds the handover end $g=\bar h$. $A$ chooses which registry $B$ will use and gives $B$ an endpoint into it. Delivery is the requester's choice, so the provider has no part in it.

| Choice | When | Steps of $A$'s commit | $\mathsf{reg}(B)$ |
|---|---|---|---|
| **inheritance** (the default of the standard requester protocol) | $A$ has $\mathsf{Endpoint}(r_A)$ | dup across $r_A$, which sends the second new end to $o(\bar r_A)$ (Rule 5.5); xfer of $A$'s new end $d$ over $g$; write $\mathsf{env}(d)$ on $g$ | $\mathsf{reg}(A)$ |
| **inheritance from a Self registry** | $A$ has $\mathsf{Self}$ | dup across $g$, which gives $B$ the new end $d$ directly; write $\mathsf{env}(d)$ on $g$ | $A=\mathsf{reg}(A)$ |
| **framing** | $A$ is a registry, whatever its own RegistryRef | as in the previous row: dup across $g$, write $\mathsf{env}(d)$ | $A$, a new local environment even if $\mathsf{reg}(A)\neq A$ |
| **substitution** | $A$ holds an endpoint $r'$ into another registry $R'$ | as inheritance, with $r'$ in place of $r_A$ | $R'$ |

- All four use only dup, xfer and write.
- The name $d$ in the message is actual under CanonicalNames.
- A conforming requester writes exactly one $\mathsf{env}$ message on $g$. This matters because payloads are unordered multisets (C3.2): with two messages pending, the child could read either.

**The child's side: Pending, delivery and readiness.** This is a clause of every type that uses a registry and may be created with $\mathsf{Pending}$.
- **Acceptance**, judged on each commit's committed result (review correction 2026-12-07). A commit that starts in $\mathsf{Pending}(h)$ ends in $\mathsf{Pending}(h)$, or in $\mathsf{Endpoint}(d)$ where it read an occurrence of $\mathsf{env}(d)$ through $h$ and, at its end, $d\in O^{\Lambda'}$ and $d$ is not an entry; if the type is a registry, $d\in\mathrm{Res}$ at its end. A commit that starts in $\mathsf{Endpoint}(d)$ and reads an $\mathsf{env}$ message ends in $\mathsf{Endpoint}(d)$. Data inside a commit is free (SEM keeps the type only at commit boundaries).
- **Pending is committed program state**, and nothing more: a pending program may take any legal step (approved 2026-12-07; the earlier list of permitted edges is removed). Keeping the environment after acceptance is a composition hypothesis (C6.2), not a contract.
- **Rest.** A pending program waits for a channel message, so it may rest (E12.3): the delivery changes its context. A program that also waits for external input keeps the rule that it does not rest while doing so (`cem.md` K4).
- **No liveness.** Nothing guarantees that a requester delivers, or that a child accepts. A child may stay pending forever.

Four facts hold at four different commits:

| Fact | Holds from |
|---|---|
| $B$ exists | the provider's spawn commit |
| $A$ has access to $B$ | the same commit (handover, V-2) |
| $B$ owns its environment endpoint $d$ | $A$'s delivery commit |
| $B$ is ready: RegistryRef $=\mathsf{Endpoint}(d)$ | the commit of $B$ whose expansion contains the acceptance handler |

A restore to a journal prefix gives exactly the fact that prefix contains: no $B$, $B$ pending, $B$ pending and owning $d$, or $B$ ready. Each of the three later states is a committed state of $B$'s program (C9 P-7).

**EnvironmentAccess.** Three statements, each with its own hypotheses.
1. **Structural access.**
   - For E1 and E2, the child owns its environment endpoint after the creating commit (V-2).
   - For E3, it owns $d$ after the delivery commit: by Rule 5.6, or by Rule 5.5 in the Self and framing rows.
   - Only the conformance of the committing executor is needed.
2. **Initialization and provenance.**
   - For E0, E1 and E2, $s_0$ records RegistryRef (the environment clause of $\operatorname{Prov}$).
   - For E3, when $B$ accepts $\mathsf{env}(d)$, that message occurrence was written at $g$ by $g$'s owner at the time of writing (G5).
   - G5 alone does not make that writer the original requester, nor make $d$ the right endpoint. Hypotheses:
     - (H1) $A$ holds $g$ from the handover commit until its delivery commit, and does not transfer $g$ before delivering;
     - (H2) $A$'s delivery commit is a conforming E3 execution, and its $\mathsf{env}$ message is the only $\mathsf{env}$ occurrence written at $g$ from the allocation of the handover channel until $B$'s acceptance: none in the provisioning commit, and none in $A$'s other commits up to the acceptance, in $A$'s history retained at the acceptance. Uniqueness only until delivery would not do: a later $\mathsf{env}$ written before acceptance could be read first, since payloads are unordered;
     - (H3) $B$ conforms to the acceptance clause and keeps $h$ until acceptance.

     Under H1–H3, the message $B$ accepts is $A$'s delivery message, and $B$'s environment is the endpoint $A$ delivered.
3. **Environment correctness.**
   - **At delivery (a historical fact).** Under H1–H3, suppose that at $A$'s delivery commit $o(\bar r_A)=R$ for inheritance (or $o(\bar r')=R'$ for substitution; $A$ itself for framing and Self). Then right after that commit, $o(\bar d)$ is that registry: the far end is created as its end (Rule 5.5).
   - **Historical delivery and persistent access are different statements.** The fact at delivery is about one commit. *Persistent access* in a state means all of:
     - $B$'s RegistryRef is $\mathsf{Endpoint}(d)$;
     - $d\in O_B$;
     - $o(\bar d)=R$.
   - **Afterwards.** Persistent access holds from $B$'s acceptance as long as:
     - $B$ keeps $d$ and its RegistryRef: a program contract of normal operation, with ending as the exception;
     - $R$ keeps $\bar d$: by R-2 within its scope, since others cannot take its endpoints (Theorem 5.10).
   - **Under restore.** Restores are judged on the retained journal prefix: persistent access holds after a restore exactly when the three conditions hold in the state that prefix replays. A prefix containing the acceptance and the retention gives it back. A prefix before delivery gives $B$ pending again, or no $B$.
   - **Inheritance along provisioning.** If $A$'s environment is correct and H1–H3 hold, $B$'s is correct; by induction this extends to every executor in a chain of standard provisioning. The base cases are:
     - independent registries (E0);
     - E1: the creating registry keeps $e$ (R-2);
     - E2: $o(\bar k)$ is a conforming registry.

**Composition guarantees** (named in C8.2). Each holds under the hypotheses above.
- **Environment inheritance.** A standard request with the default delivery gives $\mathsf{reg}(B)=\mathsf{reg}(A)$ once $B$ is ready.
- **Environment construction (framing).** Creating a registry creates a new environment, by E0 or by any registry's Create. That registry's children get it by the framing row. A registry may frame its children in itself even while it uses another registry. Framing fixes which names a program resolves and which capabilities it is offered. It does not, by itself, isolate programs or make lifecycles depend on each other.
- **Provider independence** (for E3 only). In E0–E2 the creation policy decides the environment: the provider's policy for E0 and E2, the creating registry for E1. For requester-chosen delivery (E3), no provisioning commit writes or transfers anything that determines $B$'s environment: $s_0$ says only $\mathsf{Pending}(h)$, and the delivery is $A$'s. This is a statement about roles, not identities: if the requester and the provider are the same executor (a self-request), the delivery is still the requester's step, a separate commit from the provisioning. So $\mathsf{reg}(B)$ does not depend on the provider's environment or on where the provider is registered. The same provider serves children in different environments.

### C6.2 X4 Environment statements (derived; exact hypotheses)

1. **Historical delivery correctness** (C6.1 EnvironmentAccess 3). Under H1–H3, if at $A$'s delivery commit, in the actual state, $o(\bar r_A)=R$ (or $o(\bar r')=R'$; $A$ for framing), then right after that commit $o(\bar d)$ is that registry.
2. **Persistent access.** $\operatorname{env}_B=\mathsf{Endpoint}(d)$, $d\in O_B$ and $o(\bar d)=R$ in the actual state.
   - It holds at a state after $B$'s acceptance provided, **from the delivery commit to that state**:
     - $R$ keeps $\bar d$;
     - $B$ holds $d$ from the delivery on (it receives $d$ at delivery, over $h$, which it keeps until acceptance by H3);
     - after acceptance, $B$ keeps $d$ and its RegistryRef $\mathsf{Endpoint}(d)$.
   - These are hypotheses, not contracts. If $R$ returns $\bar d$ between delivery and acceptance, $B$ accepts an environment that is already dissolved, and persistent access fails from that return on.
3. **Observed return.** If $\bar d\in O^\Lambda$ for a view of $B$ under a held right, then $\bar d\in O_B$, so persistent access to any other registry fails.
   - The converse does not hold: $\bar d\notin O^\Lambda$ does not imply $\bar d\notin O_B$, since $O^\Lambda$ is only part of what $B$ owns at commit time. Non-observation never establishes access.
   - $B$ observes a return only if an acquisition by $B$ happens after the returning commit. No observation is implied otherwise.
4. **After an observed return.** $B$ is not ended, and what it does is its own policy.
   - A raced delivery leaves $\bar d$ with the requester. Legitimate framing through a self-channel can produce the same ownership. Ownership alone cannot tell them apart, so no repair is required.
   - No detection or cleanup is claimed.

**Inheritance theorem.** Its hypotheses are, at every delivery in the chain, statement 1's state condition, and for every link, statement 2's retention from that link's delivery on.

### C6.3 Fixed point: a registry using itself (derived)

A registry $R$ with RegistryRef $=\mathsf{Self}$ obtains $B$ from a provider $P$ with environment $R$:
1. Lookup at itself is a read of its own table: no message.
2. $R$ requests $B$ from $P$ over its channel $p$, with $o(\bar p)=P$; $P$ provisions with $\mathsf{Pending}(h)$ and hands $B$ to $R$.
3. $R$ dups across its handover end $g$, so $B$ receives a channel to $R$ directly, and $R$ writes $\mathsf{env}(d)$.

There is no channel from $R$ to itself and no new primitive.
- When $R$ creates $B$ itself (Create, E1), the spawn channel already connects them.
- A registry created at run time may be independent ($\mathsf{reg}(r)=r$) or use another registry.
- It may be registered in any registry, or in none, in any combination. Not being registered anywhere does not by itself make it unreachable: reachability is who holds channels to it.

### C6.4 The composition unit (derived)

An executor $A$ with environment $R$ obtains $B$ in environment $R$:

| Step | Executor | What happens | Basis |
|---|---|---|---|
| 1. discover and bind | $A\to R$ | lookup of a provider's name; $R$ connects $A$ to $P$ | R-5 |
| 2. provision | $A\to P\to B$ | request; $P$ spawns $B$ with $\mathsf{Pending}(h)$ | V-1, V-2 |
| 3. handover | $P\to A$ | $A$ receives $g$, with $o(\bar g)=B$ | V-2 |
| 4. deliver | $A\to B$ | $A$ gives $B$ an endpoint into $R$ (inheritance), or into itself if $A$ is a registry (framing) | C6.1 E3 |
| 5. accept | $B$ | $B$ records its environment: ready | C6.1, the child's side |
| 6. execute | $B\leftrightarrow R$, $A\leftrightarrow B$ | $B$ looks up through $d$; $A$ and $B$ interact | EnvironmentAccess, `cem.md` K7 |

Each step is a commit of one executor. The steps of different executors are separated by release and acquire (`cem.md` K4). $B$ may itself be a registry or a provider, so the unit applies recursively.

### C6.5 Derived system properties

- **Reconfiguration.** Unregistering $n$ and registering $q_2$:
  - changes no existing connection (K7);
  - later lookups of $n$ connect to $o(\bar q_2)$ (R-5);
  - the old service runs or ends independently.
  - The two services are distinct executors with distinct creation identities. The registry name identifies neither.
  - No atomic replacement is claimed.
- **Creation independence** (unconditional, K7). **Environment retention** (conditional, X4.2). If the ending executor is $\operatorname{reg}(B)$, $B$'s access ends (the old L-5 counterexample).
- **Graceful dismantling.** Suppose every counterpart returns its end, the registry does not give the returned ends away, and an acquisition by the registry happens after the last return. Then that view contains every channel at both ends. It may drain and close them once the payloads are empty, and then commit $\mathsf{term}$ from a closed view in a fresh activation (K7, D-I). Nothing guarantees that the acquisition happens, or any eventual observation or cleanup. This is safety only.
- **Administration.** It is ordinary interaction: an executor holding a channel to $X$ sends requests or $\mathsf{Stop}$, and $X$'s policies decide. Administrability is a property of a particular composition, provable for it. The User–Root configuration (C11.1, C11.2) is a witness with its proofs.

### C6.6 Decision record: why delegation is after handover, not through the provider (approved 2026-12-07)

The first C4–C6 draft had the requester transfer an environment endpoint $d$ to the provider with the request, and the provider pass it on ($G_{\mathrm{xfer}}$).

**Its defect.** A provider cannot observe which endpoints arrived with which message. "Named in the request, owned, not reserved" is only an eligible endpoint, not delegation provenance. A non-conforming requester could therefore name an endpoint of the provider's other clients, for example the new end of a lookup connection not yet read, and have it handed to a child. That is a safety problem for third parties, and conditional guarantees cannot remove it.

**Its costs.** The draft needed:
- a definition of $\operatorname{Deleg}$;
- the residual case;
- disposition of unused delegated endpoints on success;
- returning endpoints on refusal, with its self-target conditions.

**Delivery after handover** removes all of these:
- The provider transfers only endpoints it allocates in the same commit (V-0). It cannot be made to give away anything.
- A requester can only give away its own endpoints.
- The provider is structurally irrelevant to the environment.

**The price.** For a requester-chosen environment (E3), the environment is available one delivery commit after creation, not at creation, and nothing guarantees that the requester delivers it (no liveness). A child pending its environment rests. E1 and E2 still give an environment at creation.

The provider-mediated form remains expressible as an ordinary program, but it is not the standard contract.

## C7. Bootstrap: the actual system's initial configuration (approved 2026-12-06)

Moved unchanged from the former Core C7 and C11.1 (now `cem.md` K4, K5) on 2026-12-07. The conditions every CEM initial configuration meets are `cem.md` K5; this is the actual system's choice among them.

**Configuration.** Two ordinary executors, the user executor $u$ and Root $r$, connected by one initially empty channel $e_0$:

$$A_0=\{u,r\},\qquad L_0=\{e_0\},\qquad o_0(e_0^+)=u,\ o_0(e_0^-)=r,\qquad h_0(e_0^\pm)=0,$$
$$\Gamma_0(u)=\{\langle\tau_u,s_u\rangle\},\ s_u\in\operatorname{Init}_{\tau_u};\qquad \Gamma_0(r)=\{\langle\tau_r,s_r\rangle\},\ s_r\in\operatorname{Init}_{\tau_r}.$$

The types and programs of $u$ and $r$ are parameters. The External API initially exposes only $u$ (`cem.md` K4). The DEM state is $\operatorname{dinit}(M_0)$: no right is issued, and the first acquire of $u$ by the User Worker is an ordinary acquire. System initialization is therefore not a transition: it is the choice of the SEM's initial state. Root is special only in being there at the start and reachable from $u$; C11.1 gives the User's program, and Root's is the Generic Registry of C5.1, of which Root is the initial instance (C11.2 is kept as the approved legacy program; `cem.md` K9 gave witness programs).

- **Why necessary.** The outside world owns no endpoint (`cem.md` K4), so something must be exposed. Exposing $u$ rather than Root keeps the user-facing boundary hypotheses (S6) off Root and every program that does not itself interact with the outside world.
- **Why Core.** The initial state of the actual system is Core's decision.
- **Why not derived.** The SEM takes $M_0$ as given.
- **What it excludes.** A Root that handles external input itself, in the actual system's configuration. The general conditions of `cem.md` K5 still allow other configurations, and G1–G6 hold for all of them.

**Root is not the Engine (derived; a clarification, not a definition).** Root is not an abstraction, representation, proxy or logical interface of the Engine. It is an ordinary executor, executed by an ordinary Worker under exactly the same Engine–Worker contract as every other executor: acquire, observe, commit, release, revoke, restore.

- **Everything Root does is program execution.** Creation, registration, discovery, connection and the interactions that lead to termination are local executions built from existing steps (spawn, dup, xfer, read, write, compute) and channels (`cem.md` K6). The Engine does not distinguish Root's commits from any other executor's.
- **The Engine does not depend on Root.** It is independent of Root's existence, identity, type, program and lifecycle. Root's Worker can fail while the Engine runs on, be replaced by another Worker, and have its right revoked. Root can end under the ordinary conditions (`cem.md` K7), and its ending ends neither the Engine nor any other executor.
- **Placement has no semantic significance.** An implementation may run Root's Worker in the Engine's process or elsewhere. Colocation may make physical failures coincide. It grants no privilege, and the semantics are the same either way.
- **Planes.** Root belongs to the logical interaction plane, not to the Engine's execution control plane.
- **Nothing is added for Root.** No special execution right, direct state access, management operation or privileged Engine interface.

Root's only distinction is that, in the initial configuration, it is connected to $u$ (C7).

**$u$ is the entry point, not the only boundary.** Two things are kept apart:
- *the system's initial external entry point:* the user executor $u$, the only executor the External API exposes at the start (C7);
- *external interaction of any executor:* any executor's program may take external input or perform external effects, such as a Model executor calling an LLM API or a Tool executor calling an external service. Each does so under its own SEM S6 contract, with the hypotheses on its own Worker, under the ingress, egress, acknowledgement and restore rules of `cem.md` K4.

$u$ does not monopolize external interaction. A guarantee about a program that interacts with the outside world states that program's S6 hypotheses; a guarantee about a program that does not (such as the registry of `cem.md` K9) needs none.

**The user executor.** The actual system represents the outside world inside the model by an ordinary executor $u$ (C7). Its Worker serves the External API: it turns external input into $u$'s local executions, commits them, and writes requests to channels. Every interaction after that commit is SEM: other executors see only channel messages from $u$. So the user-facing boundary hypotheses (S6) concern only $u$'s Worker, and Root's guarantees do not depend on the outside world. $u$'s right is an ordinary right: acquired, released, revoked and lost on restore like any other, and acquired again by the ordinary DEM acquire. While held, no other Worker can execute $u$ (exclusive execution), and no other executor can change $u$'s private data (Theorem 5.10).

## C8. Guarantees

### C8.1 Guarantees C-1–C-7 (C8 before the reorder; extended by C8.2 and C8.3)

**Extended by C8.2** for the completed Core.

Formerly SEL12 rows SEL-1–SEL-5, SEL-10, SEL-11 (relabeled C-1–C-7); the rows on Session, protected services, Agent and Tool are `sel.md` SEL7.

| | Guarantee | Assumptions | Basis |
|---|---|---|---|
| C-1 | Bootstrap: $M_0$ valid; $u$, $r$ executable | — | `cem.md` K8 |
| C-2 | Admin-only configuration | $H_{\mathrm{admin}}$; $u$, $r$ conform | C11.1, G5 |
| C-3 | Root ownership consistency, partial function; discovery (unconditional service binding withdrawn: R-6 is conditional) | Root conforms; services keep their ends | C11.2 |
| C-4 | Provisioning: typed child, handed to the requester | provider conforms | C11.3, `provision_connects_child`, S-2 |
| C-5 | Initial capabilities $O'_b$; creation endpoints with no conformance | provider conforms | C11.3.1 |
| C-6 | Lifecycle: independent, ended only by itself | — | `cem.md` K7 |
| C-7 | Recovery: invariants kept by restore | as above | `cem.md` K8, S-1 |

### C8.2 Guarantees of the completed Core (approved 2026-12-07)

| Guarantee | Meaning | Theorem | Hypotheses |
|---|---|---|---|
| Program correctness | transitions and invariants of a program | P-1–P-7 (C9), closed | conformance; `InitAgree` |
| Bootstrap validity | valid, executable initial system | C-1 (`cem.md` K8) | — |
| Registry consistency | entries are the registry's endpoints | R-1 | $\operatorname{RInit}$ established by the creating commit; the registry conforms; canonical names |
| Retention | the standard registry and provider programs keep what they own | R-2, V-0: properties of these programs, recorded (C12.3) | the executor runs the standard program; not a consequence of contracts R and P |
| Local registry invariant | one entry per name, per registry; no reserved endpoint is an entry | R-3 | $\operatorname{RInit}$; conformance |
| Policy conformance | additions only from accepted requests | R-4; admin-only configuration is proved for the User–Root composition (C11.1, C11.2: `root_admin_only_configuration`, `request_provenance`); for the revised Root, R-4 with $\operatorname{Allow}_r$ gives additions only through $e_0^-$, and nothing more is claimed | conformance; for the User–Root proof, $H_{admin}$ |
| Discovery correctness | bind connects to the entry's actual far end | R-5 | conformance |
| Binding retention | an entry keeps leading to its service | R-6 | the service keeps its end |
| Typed provisioning | the child has the policy's type and initial state | V-1, S-2 | provider conforms |
| Initial capabilities | the child's endpoints are exactly the contract's | V-2 | provider conforms (the structural half: none) |
| Handover | the requester holds a channel to the child | V-2 | provider conforms |
| Environment correctness | the child uses the intended registry: the historical fact at delivery, then persistent access while child and registry retain their ends, and under restore as the retained prefix decides | EnvironmentAccess 1–3 | H1–H3; the child retains $d$ and RegistryRef; the registry conforms; CanonicalNames |
| Environment inheritance | default delivery gives $\mathsf{reg}(B)=\mathsf{reg}(A)$ | `composition_unit`, applied link by link (derivation recorded in C12.3) | each link's hypotheses, as above |
| Environment construction | a new registry is a new environment; a registry may frame its children in itself | E0, E1, the framing row; R-1 from creation | as above |
| Provider independence (E3) | in requester-chosen delivery, the provisioning does not decide the child's environment | read off `composition_unit`/`system_composition` (C12.3) | provider conforms; the hypotheses of those theorems |
| Lifecycle independence | creators do not end children | `cem.md` K7 | — |
| Recovery | the above are kept by restore | the R and V theorems include restore; S-1 | as above |
| Recursive composition | a child may be a registry or a provider | V-1 with $\tau$ a registry or provider type; R-1 from creation (Run B: a registry child) | as above |

No guarantee holds merely because programs run: each states its conformance, retention and naming hypotheses.

### C8.3 Guarantee map of the contracts

| Guarantee | From | Hypotheses | Lower results |
|---|---|---|---|
| Core runs on CEM; open extensibility | definitions | — | CEM, `programs_of_wellFormed` |
| Policy conformance of answers (`answer_accepted`) | X1 | role conforms | — |
| Stop: send capability only; termination safety | X2 | — | G5, K7, D-I |
| Release lemma (about the step $\mathsf{xfer}\ e\ e$) | — | — | Rule 5.6 |
| R-1 over the lifecycle, run-time registries | R1 | RInit established by the creating commit; CanonicalNames for the registry's commits | Theorem 5.10, creation identities, restore over prefixes |
| R-3, R-4 (additions only; admin-only removal remains a Root-witness property) | R1, R2 | conformance | G5 for provenance |
| R-5 (fresh binding to the actual counterpart), R-5′ | R3 | conformance; CanonicalNames; for R-5′ PeerRetained | `lookup_connects_requester` |
| R-6 | — | the service keeps its end | `owner_kept_along_segment` |
| V-1, V-2 (exact set), refusal (no effects for the refused request) | P | provider conforms | `provision_connects_child`, S-2, Rules 5.5, 5.6 |
| V-2′ counterparts at the end of the creating commit; handover | P | the provider does not move $q$, $g$ or the access ends later in that commit | Rules 5.5, 5.6 |
| EnvironmentAccess 1–3, inheritance, framing, provider independence (E3) | C6.1, X4 | H1–H3; the delivery-state condition; retention of every link | G5, Rule 5.5 |
| Observed return | X4.3 | a held right | D simulation ($O^\Lambda\subseteq O_B$) |
| Reconfiguration; creation independence; environment retention | derived | as stated | K7, G3, R-5 |
| Recovery | all | as above | restore over prefixes, S-1 |

### C8.4 Theorem structure (2026-12-07)

These are the theorem groups Core proves, in the user's order, mapped to the labels above. Each holds for **every** program satisfying the named contracts (T3), under the stated composition conditions. None changes the execution semantics.

| Group | Theorem | Label | Note |
|---|---|---|---|
| Foundation | T1 CEM compatibility | C12.3 step 1 | a conforming run is a CEM run, by definition; CEM safety holds even where Core contracts fail |
| | T2 realizability preserved | D-T, `commit_applicable` | inherited: a legal $\operatorname{LExec}_n$ under a valid right is committable whatever the contracts say |
| | T3 implementation-independent composition | the form of every theorem below | parametric over conforming programs |
| Interaction | policy conformance of request-driven operations | X1 (C3.4), `answer_accepted` | R-4 shape; no provenance or answer tracking |
| | Stop: shared meaning; self-termination safety | C3.5; K7 | |
| Registry | registration consistency | R-1 | initial, run-time, after register, unregister, return, close, restore |
| | local naming | R-3 | part of the interpretation $\operatorname{ent}$ (distinct names), so not a headline theorem |
| | registration policy (additions) | R-4 | |
| | discovery correctness | R-5 | ownership at the dup |
| | conditional binding stability | R-5′, R-6 | PeerRetained |
| Provider | typed provisioning | V-1 | |
| | exact initial capabilities | V-2 | |
| | handover | V-2′ | under the no-later-move condition |
| | provisioning independence | provider independence (E3), C6.1 | |
| Environment | establishment; inheritance; framing; persistence; dissolution | C6.1 EnvironmentAccess, C6.2 X4.1–X4.4 | these statements are not the cases E0–E3 of the environment clause (C6.1) |
| System | composition theorem (the representative theorem) | C6.4 as one theorem | B correctly initialized, $A$ has access to $B$, $B$ has environment access to $R$ |
| | recursive composition | inheritance by induction | |
| | shared provider composition | C6.1 provider independence, C6.3 | |
| | open extensibility | T3 | a new program that violates a theorem's composition condition makes only that theorem inapplicable |
| Decomposition and recovery | reconfiguration; registry cleanup; creation independence; conditional dismantling; lifecycle consistency; recovery | C6.5, R-1 over the lifecycle, restore over prefixes | no eventual cleanup or termination |
| Existence | bootstrap validity | C8.1 C-1 | |
| | non-vacuous realization | the realization runs A–E, C12.3 step 5 | contract conformance, system composition, external provisioning, independent decomposition |

The Standard Program Model's P-1–P-7 stay independent of these. That a Standard Program witness satisfies a contract is a separate witness-correctness theorem.

# Part II. Programming Model

## C9. Standard Program Model (approved and closed 2026-12-06)

A general way of writing an executor program as the developer's intended state machine, extended with asynchronous event handlers, so that the intended semantics survive asynchronous input. Writing $\mathcal B_\tau$ directly, as a relation on local executions, is low-level. The model gives a structured program $\mathsf P$ and a translation into an SEM program:

$$\mathsf P=(S,D,\operatorname{Init},T,H)\ \xrightarrow{\ \text{translation}\ }\ (S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau).$$

It is not an executor type, not a new execution model and not mandatory. It carries forward the method of the earlier Entelia agent model (`entelia` branch `0.0.2-dev`, `formal/lean/Entelia/Model/Agent.lean`: `Program`, `Commit`, `Handle`, `state_follows_graph`, `Phi_restores`), but not that model's execution machinery (C9.6).

*C9.1 Requirement.* A developer specifies a business state machine. Messages arrive asynchronously, from other executors or from outside through the Worker: requests, results, interrupts, additional input. The developer needs these guarantees, and CEM alone does not state them for a program:
- graph conformance: every committed change of the business state follows the intended graph or an explicitly permitted handler edge;
- refinement, where wanted: through a projection, every run, expanded into its handler and transition steps, is a run of the intended base machine up to stuttering;
- invariants: a state invariant preserved by every transition and handler holds in every committed state;
- atomic intake: an event's consumption and its handler's state change are committed together or not at all; each channel-message occurrence is taken in at most once in the history the journal replays;
- deferral: a channel event not admitted now, or admitted with its work postponed, is not lost.

*C9.2 Specification.* A program $\mathsf P=(S,D,\operatorname{Init},T,H)$, optionally $\mathsf P[\mathcal F]$ when its transitions or handlers use external functionality (C3.7), consists of:
- $X=S\times D$: control state $S$, durable data $D$, initial states $\operatorname{Init}\subseteq X$. The executor's private data between commits is exactly $\{\langle\tau,\operatorname{enc}(x)\rangle\}$, and $x$ is decoded from it.
- **Input events** (`InputEvent`), from two sources:
  - a *channel event* $(p,m)$: a message $m$ read from an observed endpoint $p$, by $\mathsf{read}$;
  - an *external event* $\iota$: input that enters by Compute, as the program's nondeterminism (SEM S6, `cem.md` K4).
- $\operatorname{Admit}(\Lambda,x,e)$: whether the program takes event $e$ in now.
- **Handlers** $H\subseteq\mathrm{LocalView}\times X\times\mathrm{InputEvent}\times X$, with $R_h\subseteq S\times S$:
  - each handler step has $s'=s$ (state-preserving) or $R_h(s,s')$ (state-changing);
  - handlers perform no channel operation other than the read of a channel event. Effects belong to $T$, as in the earlier model.
- **Normal transitions** $T\subseteq\mathrm{LocalView}\times X\times\mathrm{LocalStep}^*\times X$, with the intended graph $R_t\subseteq S\times S$:
  - $(\Lambda,x,\hat o,x')\in T$ gives the next state $x'$ and the fragment $\hat o$ of the commit's channel operations: Compute, write, spawn, dup, xfer, close, possibly ending with $\mathsf{term}$;
  - each step has $s'=s$ or $R_t(s,s')$;
  - $\hat o$ contains no $\mathsf{read}$: input is taken in by handlers.
  
  The fragment prepares in private data what its writes consume and its spawns copy (Rules 5.4, 4.9: a write takes its payload out of private data; a spawn's data is part of it). It must be legal from the view reached.
- **Rest policy** $\operatorname{Rest}\subseteq\mathrm{LocalView}\times X$: when the program may declare the empty execution.
- Optional: an invariant $\operatorname{Inv}\subseteq X$, and a projection $\pi:X\to X_{\mathrm{base}}$ to a base machine $(X_{\mathrm{base}},R_{\mathrm{base}})$.

*C9.3 Translation into an SEM program (no new primitive).* $\mathcal B_\tau[\mathsf P](\Lambda_0,\hat w)$, with $x_0$ decoded from $\Lambda_0$'s private data, holds iff one of these holds:

**(rest)** $\hat w=[]$ and $\operatorname{Rest}(\Lambda_0,x_0)$.

**(step)** $\hat w=\hat w_1\cdots\hat w_k\cdot\hat o\cdot\hat f$ is a legal local execution ($\operatorname{LExec}$), with at least one handler step ($k\ge1$) or a transition chosen (a transition may keep the state). A commit that does neither is not a step: the only way to commit nothing is a rest. Where:
1. **intake**, for $i=1..k$ ($k\ge0$), from the view $\Lambda_{i-1}$ reached so far:
   - for a channel event, $\hat w_i=[\mathsf{read}\ p_i\ u_i\ m_i,\ \mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x_i)\rangle\}]$;
   - for an external event, $\hat w_i=[\mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x_i)\rangle\}]$;
   
   in both cases with $\operatorname{Admit}(\Lambda_{i-1},x_{i-1},e_i)$ and $(\Lambda_{i-1},x_{i-1},e_i,x_i)\in H$. Each handler sees the view after the previous reads: the events already consumed are gone from it. No message that arrived after the right was acquired is in it (DEM D-V2).
2. **transition:** $(\Lambda_k,x_k,\hat o,x')\in T$; or none, with $\hat o=[]$ and $x'=x_k$;
3. **final state:** $\hat f=[\mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x')\rangle\}]$, unless $\hat o$ ends with $\mathsf{term}$; then $\hat f=[]$.

So the private data of a live executor after every commit is exactly the typed state, whatever $\hat o$ did in between. Reads, handler state changes and the transition form one commit. The order of intake, and whether a commit takes events in or advances $T$, is the program's scheduling, a parameter.

**Clauses** (P-1). $\mathcal B_\tau[\mathsf P]$ is an SEM program when:
- $H$, $T$, $\operatorname{Admit}$ and $\operatorname{Rest}$ are invariant under view agreement: $\Lambda_1\sim\Lambda_2$ (DEM D-O, `LocalView.Agree`) gives the same answers for the same arguments (clause 1). $\operatorname{LExec}$ and the step function are already invariant (DEM D-O), and $x_0$ is decoded from the private data, which agreeing views share;
- legality is required in (step) (clause 2);
- clause 3 holds by the final Compute, given that $\operatorname{enc}$ encodes a state of type $\tau$;
- every spawn in $\hat o$ copies a typed initial state, of any type (clause 4).

*C9.4 Guarantees (proved, C12.1 step 1; for an executor $a$ conforming to $\mathcal B_\tau[\mathsf P]$ in a CEM run, over the history the current journal replays).* The **expansion** of a commit (step) is its path $x_0\xrightarrow{H,e_1}x_1\cdots\xrightarrow{H,e_k}x_k\xrightarrow{T}x'$ (no $T$-edge when there is no transition). The expansion of $a$'s history is the concatenation of the expansions of its commits, in journal order, from its initial state.

| | Guarantee | Statement | Source (closing review) |
|---|---|---|---|
| P-1 | Semantic refinement | $\mathcal B_\tau[\mathsf P]$ is an SEM program (clauses above), so every execution of $\mathsf P$ is a CEM execution, with CEM's and the SEM's guarantees | Lean: `programs_of_wellFormed`, `keptFor_of_wellFormed` (`translation_agree_iff`, `translation_legal`, `translation_keeps_type`, `translation_spawns_typed`). Hypothesis: the clauses (`WellFormed`) |
| P-2 | State transition integrity | the expansion of $a$'s history is a path in which each edge has $s'=s$, $R_h(s,s')$ (handler) or $R_t(s,s')$ (transition): `state_follows_graph`, per edge. With a projection $\pi$ such that every $H$- and $T$-edge has $\pi(x')=\pi(x)$ or $R_{\mathrm{base}}(\pi(x),\pi(x'))$, the $\pi$-image of the expansion is a run of $(X_{\mathrm{base}},R_{\mathrm{base}})$ up to stuttering. Committed states alone are related only by the reflexive–transitive closure, since a commit may contain several edges | Lean: per commit `commit_expansion` with `expansion_follows_graph`, `expansion_refines`; over a run `history_follows_graph`, `history_refines` (from `history_expansion`, `history_expansion_cem`), restores included. Hypotheses: `WellFormed`, `FollowsGraph` or the projection's edge conditions, `InitAgree`, typed initial states, a run conforming for $a$'s set |
| P-3 | Event handling | input is taken in only by handlers, only when admitted. Two kinds of deferral, with no new event state: *deferred admission*, where the channel event is not read and stays in $h(p)$; and *deferred work*, where the event is admitted and read, and a handler keeps it in $D$ for a later transition. An external event not taken in is outside the model (`cem.md` K4). Deferral keeps an event; it does not ensure it is ever handled | Structural, Lean: `translation_read_handled` (every read of a commit is an admitted, handled channel event). Deferred admission, derived: an occurrence not read stays in $h(p)$ by G5's accounting identity (`message_provenance`). Deferred work: the program's contract (kept in $D$), no theorem. Eventual handling: not claimed |
| P-4 | State preservation | a state-preserving handler leaves $S$ unchanged (`Phi_restores`); what it may change in $D$ is the developer's contract, through P-6 | By definition: `FollowsGraph.h_graph` classifies each handler step as $s'=s$ or $R_h(s,s')$; over a run, `history_follows_graph`. No separate theorem |
| P-5 | Atomic event consumption | each **channel** event taken in is a message occurrence written to $p$ by its owner, read once, in the same commit as its handler's state change. For external events, duplicates are excluded only by an external contract (C3.7) | Derived, no separate theorem: the read and its handler's Compute are in one local execution (the translation), committed as one journal record (DEM commit atomicity, D5); the read takes the occurrence out of the view (`applyLocalStep`); across the history, occurrences of $m$ read from $p$ are at most those written there, by the owner at the time (G5: `read_occurrences_written`, `message_provenance`) |
| P-6 | Invariant preservation | if $\operatorname{Inv}$ holds initially and every $H$- and $T$-edge preserves it, it holds at every state of the expansion, committed states included | Lean: per commit `expansion_preserves_invariant`; over a run `history_preserves_invariant`, restores included. Hypotheses as P-2 |
| P-7 | Recovery | after a Worker failure, revoke or restore, $a$ can resume from a committed state of $\mathsf P$. Uncommitted intake and transition work is lost; external effects follow C3.7. That a Worker actually resumes it is E12's progress, not claimed | Lean: `history_expansion`: in every state of a conforming run, revokes and restores included, $a$'s data decodes to a state of $\mathsf P$ reached from $\operatorname{Init}$ by the expansion, from which $\mathcal B_\tau[\mathsf P]$ applies in a new right (acquire requires $\operatorname{Executable}$, E12/D12). Lost work, derived: an uncommitted local execution has no journal record (DEM D7). Progress: not claimed |

*Closing review (2026-12-06).* P-1, P-2 and P-6 are Lean theorems, for every program and over every conforming run, restores included. P-3 is a Lean theorem for its structural part; deferral and P-5 are derived from the translation, DEM commit atomicity and G5, with no new execution semantics. P-4 holds by definition (`FollowsGraph`). P-7 is `history_expansion` read as recovery; progress after recovery is E12's, not claimed. The concrete run (`lean/Entelia/Core/Runs/ProgramRun.lean`) exercises P-1, P-2, P-3 and P-6 on two acquires and two commits; it contains no restore, rest, Worker change or deferred event, which rest on the general theorems.

*Rest and waiting.* A rest is E12's empty execution: it declares the program done on its current context, which becomes executable again when the context changes, for example when a message arrives (E12.3). $\operatorname{Rest}$ is the program's policy. A natural choice is that no admitted channel event is observable and no transition is enabled. A program waiting for **external** input must not rest (`cem.md` K4); for User, Session and Agent, $\operatorname{Rest}$ excludes states that wait for external input.

*C9.5 Uses.* Any program may use it: User, Root, Providers, Session, Agent, Tool, and developer programs. The examples are illustrations, not definitions:
- an Agent: $\mathsf{Idle}\to\mathsf{Reason}\to\mathsf{Invoke}\to\mathsf{Wait}\to\mathsf{Reason}$, with handlers for user messages (state-preserving, appended to pending input), tool results, and interrupt (state-changing, to a drain state); the reasoning itself is $\mathcal F_A$ (`sel.md` SEL4);
- a Tool: $\mathsf{Idle}\to\mathsf{Execute}\to\mathsf{Respond}\to\mathsf{Idle}$, with handlers for cancel and progress. A simple Tool needs no state machine: one local execution reads the request and writes the result.

An interrupt does not stop a running computation in place. A handler records it, and a later normal transition acts on it, as in the earlier model.

*C9.6 Not carried over from the earlier model.* CEM supplies execution, isolation, atomicity and recovery. So these are dropped:
- engine handling ($\Phi_e$, $t_H$, the measure $\mu$) and engine defaults (drop, forward to parent, resolve Failed);
- request validation by the engine (`applyReq`): replaced by LExec and the DEM commit;
- revisions against stale proposals: replaced by DEM rights;
- agent lifecycle states (Active, Stopped, Ending) as machine state: replaced by `cem.md` K7, with a program's own control states if it wants them;
- kernel commands and privileged operations.

- **Why necessary.** P-1–P-7 are what a developer needs to keep a business state machine's meaning under asynchronous input. CEM gives atomicity and provenance but no statement about a program's intended graph.
- **Why Core.** It is a reusable way of constructing program relations, above CEM and below no particular executor.
- **Why not derived.** The SEM's $\mathcal B_\tau$ is arbitrary. The model, its translation and P-2, P-4, P-6 are new; P-3, P-5 and P-7 are derived from CEM.
- **What it excludes.**
  - a mandatory executor type or an Agent-specific machine;
  - handlers with effects;
  - engine-level event handling, defaults or scheduling;
  - preemption of a running computation.

# Part III. Interfaces

## C10. Interfaces

The contracts an implementation must keep; the software architecture is decided at implementation.

- **CEM Engine API and SDK** (`cem.md` K4): rights, commits, the primitive steps, CanonicalNames as an SDK convention.
- **Core protocols** as shared message relations: the answer function $\operatorname{ans}$ (C3.4), the class $\mathsf{Stop}$ (C3.5), the registry and provider requests (C4, C5), $\mathsf{env}$ delivery (C6.1).
- **A programming SDK** whose mathematical basis is the Standard Program Model (C9). A convenience such as `provision()` is a composition of existing steps (request, handover, delivery, acceptance) and adds no primitive.
- **Developer-facing limits** (C2.1 principle 9) are part of these interfaces: counterparts may change, arrivals may be unobserved, the view is a subset of the state, and retention needs contracts or hypotheses.

# Part IV. Witnesses, formalization and records

## C11. Witness programs

Concrete programs that satisfy the contracts, kept with their approvals and proofs. They are one implementation each (C2.1).

### C11.1 User (approved 2026-12-07): a program for the bootstrap's external entry executor $u$

**Purpose.** The system's initial external entry point (C7; `cem.md` K4), used by the system's administrator. Individual users act through Sessions (`sel.md` SEL3).

- **Internal semantics** (a Standard Program, C9; approved 2026-12-07).
  - State: the administrative items accepted and not yet sent, a list. An item is a configuration request $\mathsf{send}(r)$ for Root, or $\mathsf{regVia}(n,p)$: register under name $n$ the service reached through $u$'s endpoint $p$.
  - Initial state: $\Gamma_0(u)=\{\langle\mathrm{User},[\,]\rangle\}$, $o_0(e_0^+)=u$.
  - External events: a list of items, appended to the state (the only way an item enters it). Channel events: read and kept in the state unchanged (an answer is reported externally after its commit, `cem.md` K4).
  - Transitions: write the requests of a non-empty prefix of $\mathsf{send}$ items on $e_0^+$, one write each, and drop them; or, for a first item $\mathsf{regVia}(n,p)$, the register path of C11.2.2: dup across $p$ (a new channel $g$, the service gets one end), transfer the other end $\langle g,\sigma\rangle$ to Root over $e_0^+$, write $\mathsf{register}(n,\langle g,\sigma\rangle)$ on $e_0^+$, and drop the item.
  - Rest: never. The User waits for external input (`cem.md` K4, C9.4).
- **External semantics.** Administrator authentication is external.
- **Interface contract.**
  - $H_{\mathrm{admin}}$: only the authorized administrator reaches $u$'s External API. This is a hypothesis on the deployment and on $u$'s Worker (S6), not a CEM mechanism, and it stays explicit in every guarantee that uses it.
  - **Retention:** $\mathcal B_{\mathrm{User}}$ never transfers $e_0^+$. The administrative endpoint is never handed to a Session or any other executor.
- **Guarantees.**
  - *Retention:* $u$ owns $e_0^+$ in every state of a run in which $u$ conforms, restores included.
  - *Request provenance*, in two parts, neither of them an audit trail from each input to each request:
    - *structural:* every message occurrence read from $e_0^-$ was written at $e_0^+$ by $u$, in a commit of $u$ that is a step of $\mathcal B_{\mathrm{User}}$. From retention and G5 (every occurrence read was written by the owner of the endpoint at the time);
    - *program-level:* in a step of $\mathcal B_{\mathrm{User}}$, every write on $e_0^+$ is the request of an item of the state the commit reached by its intake; items enter that state only by external events, and channel events leave it unchanged.
    
    With $H_{\mathrm{admin}}$, the external events of $u$ are the administrator's inputs. No event log, identifier or other state is added to the User for this.
- **Limits.** The superuser is a logical administrator, not a privileged executor. $u$ has an ordinary right, and no access to other executors' private data. It has no operation that takes endpoints and cannot end other executors. It is distinct from the Engine's physical control plane (`cem.md` K4).

- **Why necessary.** $u$ is exposed. Without $H_{\mathrm{admin}}$ and retention, anyone reaching the External API, or any executor $u$ handed $e_0^+$ to, could configure Root.
- **Why Core.** It is the User program's contract.
- **Why not derived.** CEM fixes $u$'s position, not its program or its users.
- **What it excludes.** Configuration by ordinary users through $u$; delegation of the administrative channel; configuration requests caused by channel input to $u$.

### C11.2 Root (approved 2026-12-07; the legacy instance; revised Root is an instance of C5.1)

**Superseded 2026-12-07 by C5.1**, of which Root is the initial instance. The text below is the approved legacy contract: its theorems and `BootstrapRun` keep their statements.

**Purpose.** The system's service registry: creation, registration, connection and discovery. It plays the registry role of `cem.md` K9.

- **Internal semantics** (a Standard Program, C9; approved 2026-12-07).
  - State: $D_r:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, endpoints Root owns, kept as a list of entries with distinct names, and the accepted work not yet done (C9 P-3, deferred work).
  - Initial state: $D_r^0=\varnothing$, no work.
  - Protocol: Create, Register, Unregister, Lookup. Handlers change only the state; the effects of Create and Lookup are a transition (C9.2).
- **External semantics.** The deployment's configuration decisions, made by the administrator through $u$. Root has no external interaction.
- **Program.** It plays CEM's registry role (`cem.md` K9) with its own steps; CEM's `RegistryProgram` program is not reused, since it registers the endpoint a request is read through and allows duplicate names. The registry is Root's data, not the Engine's list of executors.

**C11.2.1 Configuration through the User channel (approved).**

$$\operatorname{Allow}_r(p,\mathsf{lookup}(n))\ \text{for every } p\in O_r;\qquad \operatorname{Allow}_r(p,\mathsf{req})\iff p=e_0^-\ \text{ for } \mathsf{req}\in\{\mathsf{create},\mathsf{register},\mathsf{unregister}\}.$$

Root keeps no per-user state, roles or policies. A channel to Root is itself a capability: discovery of the whole registry. It is not access to any particular service. A request Root does not accept is read and dropped, leaving the state unchanged; Root may also drop a request it would accept (no progress is claimed).

**C11.2.2 Execution paths (approved 2026-12-07, with the register correction).**
- **Create** $\mathsf{create}(n,k)$, read through $e_0^-$: a handler records the work. A transition spawns the child with the initial data $\operatorname{init}(k)$ (a typed initial state, `cem.md` K9 create), keeps the spawn end $q$, and records $D_r(n)=q$, if $n\notin\operatorname{dom}D_r$; otherwise the work is dropped.
- **Register** $\mathsf{register}(n,f)$, read through $e_0^-$, naming an endpoint $f$. The User first holds an endpoint to the service; its register path (C11.1) gives the service a new end and Root the other, $f$, with the request. Root records $D_r(n)=f$ exactly when
  $$\operatorname{RegisterAllowed}(\Lambda,n,f)\iff f\in O^\Lambda\ \wedge\ f\neq e_0^-\ \wedge\ n\notin\operatorname{dom}D_r.$$
  *Correction (2026-12-07).* The earlier text said the registered endpoint is never $e_0^-$ because the request names an endpoint. That is false: $e_0^-\in O^\Lambda$, so $\mathsf{register}(n,e_0^-)$ passed the check, and $\mathsf{lookup}(n)$ would then connect any requester to the owner of $e_0^+$, the User. The condition $f\neq e_0^-$ is a restriction of Root's program only.
- **Unregister** $\mathsf{unregister}(n)$, read through $e_0^-$: remove the entry. The endpoint stays owned (`cem.md` K7).
- **Lookup** $\mathsf{lookup}(n)$, read through any $p$: a handler records the work with $p$. A transition, if $D_r(n)=q$, connects the owner of $\bar p$ to the current owner of $\bar q$ (`cem.md` K6): dup across $q$, transfer the new end over $p$.
- **Names.** A create or register of a name already in $\operatorname{dom}D_r$ is not recorded, so $D_r$ stays a partial function.

**Guarantees** (for a run in which $u$ and Root conform with canonical names; restores included).
- *Ownership consistency:* $\operatorname{ran}(D_r)\subseteq O_r$ (CEM's `registry_entries_owned`, with Root's own steps).
- *Configuration endpoint:* Root keeps $e_0^-$, and $e_0^-\notin\operatorname{ran}(D_r)$. **Scope:** this says only that the administrative configuration endpoint itself is never registered. It does not exclude other channels to the User (for instance one the User registers itself); no requirement asks for that.
- *Name uniqueness:* the names of $D_r$ are distinct.
- *Admin-only configuration:* every change of $D_r$ by create, register or unregister comes from a request read through $e_0^-$; with C11.1's provenance, from a request $u$ wrote by its program, on items that entered it only by external events, which are the administrator's under $H_{\mathrm{admin}}$.
- *Discovery:* a lookup transition connects the requester to the current owner of $\bar q$ (as `lookup_connects_requester`).
- *Service binding:* $D_r(n)$ connects to the service the administrator registered. It holds at registration under $H_{\mathrm{admin}}$, and afterwards as long as that service keeps its end. A conforming service program keeps its end of every channel a registry holds to it, as part of its contract.

- **Why necessary.** Configuration must be the administrator's alone (C11.1). Register needs an execution path that names a real endpoint, which is not the configuration endpoint. Lookup by name needs one entry per name.
- **Why Core.** These are conditions and steps of one program.
- **Why not derived.** CEM's `RegistryProgram` registers the endpoint a request is read through, and allows duplicate names. Its policies take only the name.
- **What it excludes.**
  - configuration by any executor other than $u$;
  - authority claimed in message content (`role=admin` grants nothing);
  - registering $e_0^-$;
  - discovery restricted per name or per user at Root. If needed, a deployment runs separate ordinary registries, which is a composition.

### C11.3 Generic Provider of 2026-12-06 (superseded by C4.1)

**Superseded 2026-12-07 by C4.1 and C6.1.**

**Purpose.** Create executors of any type, with an initial environment, as a policy decides.

- **Internal semantics.** State $S_P$. A request comes from one of two sources: read through a channel $p\in O^\Lambda$, or taken in as external input by Compute (SEM S6) when the provider is exposed through the External API (`cem.md` K4). One commit with canonical names:
  1. take the request in, compute, spawn the child;
  2. give access for each $k\in G$: dup across $k$, then xfer of the provider's new end to the child;
  3. for a channel request only, hand the child to the requester: dup across the kept spawn end, then xfer over $p$.
  
  An external requester owns no endpoint (`cem.md` K4), so nothing is handed over. The child is reached from outside through the External API, if the deployment exposes it: a configuration of the interface, not a step of the model. The provider may write messages naming the new channels (C3.3).
- **External semantics.** The creation policy, a parameter:

  $$\operatorname{Prov}(\Lambda,\rho,q,s',\langle\tau,s_0\rangle,G),\qquad \rho\in O^\Lambda\sqcup\{\mathsf{ext}\},\ s_0\in\operatorname{Init}_\tau,\ G\subseteq O^\Lambda,$$

  decided on the provider's local view. It may consult external systems (an IdP, a quota service) through Compute.
- **Interface contract.** The provider handles every request it reads under its program, provisioning or not. Later requests that arrive through channels it gave a child, such as the spawn channel, are decided by the same policy. A channel to the provider carries no authority beyond what the policy grants on it.

**Guarantee (provisioning;** from `provision_connects_child` and SEM S-2, for a conforming provider). For a channel request through $p$, let $a$ be the owner of $\bar p$ at the commit. Then:

$$b\in A',\qquad \Gamma'(b)=\{\langle\tau,s_0\rangle\},\qquad s_0\in\operatorname{Init}_\tau.$$

For a channel request, the requester $a$ holds an endpoint whose dual $b$ owns; $a$ is the holder of the request channel at commit time, not necessarily the executor that wrote the request. For an external request, the first two hold and nothing is handed over.

- **Independent lifecycle.** The child's lifecycle is independent of the provider (`cem.md` K7). Access channels go directly to their targets (`cem.md` K6, `owner_kept_along_segment`).

**C11.3.1 Initial capabilities (superseded with C11.3 by C4.1/C4.2; its structural half is `Provider.childHeld_owner`, its exact set V-2, `provisioning_correctness`).**

*Creation endpoints (structural, to prove; no conformance).* After the commit that creates $b$, $b$ owns exactly the endpoints the commit gave it, minus those it no longer owns at the end of the commit:
1. its end of the spawn channel;
2. the new end of each $\mathsf{dup}$ across an endpoint whose dual $b$ owns at that step;
3. each endpoint transferred to it over a channel whose dual it owns at that step.

This follows from Rules 5.4–5.6 and Theorem 5.10.

*For the provisioning program (conforming provider).* With $e$ the spawn channel, $g_0$ the requester channel and $f_k$ the access channel for $k\in G$:

$$O'_b=\underbrace{\{\langle e,\bar\sigma\rangle\}}_{O_{\mathrm{spawn}}}\cup\underbrace{\{\langle g_0,\bar\sigma_0\rangle\}}_{O_{\mathrm{requester}}}\cup\underbrace{\{\langle f_k,\bar\sigma_k\rangle:k\in G\}}_{O_{\mathrm{access}}},$$

and the far ends are owned as follows:
- of $e$: the provider;
- of $g_0$: $a$;
- of $f_k$: $o(\bar k)$, the owner of the dual of $k$ at the commit.

For an external request, $O_{\mathrm{requester}}=\varnothing$. This generalizes `provision_connects_child` from one access endpoint to a finite set $G$.

- **Why necessary.** A Session's environment is what it holds at creation (`sel.md` SEL3). Sessions with different access come from one program with different $G$.
- **Why Core.** It is the Generic Provider's contract.
- **Why not derived.** CEM's provider gives access through one fixed endpoint. The exact $O'_b$ is a new theorem; its creation-endpoints half is derived.
- **What it excludes.**
  - handing the child the provider's own endpoint at creation; access is by a new channel;
  - access through an endpoint not in the provider's view.

## C12. Formalization and records

### C12.1 Formalization (steps 1–2 done; steps 3–6 replaced by C12.2 and C12.3)

**Steps 3–6 replaced by C12.2.**

Formerly SEL13 Phase I steps 1–6; the Lean modules of C-L1–C-L7 (formerly SEL-L1–SEL-L7) are listed as they stand. Steps 7–9 (Session, the concrete Session run, Agent and Tool) are `sel.md` SEL8.

| Order | Work |
|---|---|
| 1 | Standard Program Model (C9): $\mathsf P$, the translation $\mathcal B_\tau[\mathsf P]$ and its clauses, P-1–P-7, a concrete program with a state-preserving and a state-changing handler in a CEM run. The executors below may use it, but need not.  **C-L1 done** (`lean/Entelia/Core/`): `StandardProgram`, `Intake`, the translation `StandardProgram.Translation`, `WellFormed`, `FollowsGraph`; P-1 (`translation_agree_iff`, `translation_legal`, `translation_keeps_type`, `translation_spawns_typed`, `programs_of_wellFormed`, `keptFor_of_wellFormed`); the expansion of a commit (`commit_expansion`); P-2 and P-6 on expansions (`expansion_follows_graph`, `expansion_refines`, `expansion_preserves_invariant`). **C-L2 done** (`StandardProgram/Proofs/History.lean`): P-2 and P-6 over a run's history: every live executor of type $\tau$ in a conforming run (DEM `ConformingDEMStep` or CEM `ConformingCEMStep`) holds a state reached from an initial state by a chain of handler and transition edges, and keeps type $\tau$ (`history_expansion`, `history_expansion_cem`), hence graph conformance (`history_follows_graph`), refinement (`history_refines`) and invariant preservation (`history_preserves_invariant`); hypothesis: initial states of type $\tau$ decode to $\operatorname{Init}$ states (`InitAgree`). **C-L3 done** (`Runs/ProgramRun.lean`): a CEM run of two Standard Programs from $M_0=\{u,r\}$: `user` handles an external input and writes it on $e_0^+$ by a transition; `sm`, a two-state machine, reads `tick` and `ping` in one commit, each handled on the view after the earlier read (`tick` changes the control state, `ping` keeps it and counts to a bound). Both types are SEM types by P-1 (`programs`); S-1 (`typed_run`); `r`'s history (`r_history`), graph conformance (`r_graph`) and invariant (`r_inv`) on the run. The instance's programs are the translations, through `reindex_translation` (a translation depends on the instance only through $\ell$). Closing review: `translation_read_handled` (P-3, structural), applied on the run (`r_reads`); the sources of P-1–P-7 in C9.4. Step 1 complete; C9 closed. |
| 2 | User as a Standard Program: retention, program-level provenance (C11.1). **C-L4 done** (`Core/Bootstrap.lean`, `Bootstrap/Proofs/User.lean`): `userProgram`, `user_wellFormed` (P-1), `user_channel_event`, `user_external_event`, `user_intake_items`, `user_write_request`, `user_provenance` (program-level provenance), `user_keeps_e0`, `user_retention` (from `registry_entries_owned` with the constant entry $e_0^+$, restores included) |
| 3 | Root as a Standard Program: configuration through $e_0^-$, the register path with $\operatorname{RegisterAllowed}$, the name rule; ownership consistency, the configuration endpoint, discovery (C11.2). Then the User–Root composition (admin-only configuration, request provenance, recovery) and a concrete run with Create, Register and Lookup, including a configuration request through a non-administrative endpoint and $\mathsf{register}(n,e_0^-)$, both refused. **C-L5 done** (`Bootstrap/Proofs/Root.lean`, `Bootstrap/Proofs/RootRun.lean`): `rootProgram` with `RegisterAllowed`, `UserRootParams.root_wellFormed` (P-1), `root_admin_only_configuration` and `root_transition_entries` (admin-only configuration, program level), `root_keeps_held`, `root_ownership_consistency` (ownership consistency and Root keeps $e_0^-$, from `registry_entries_owned` with the entry relation `RootHolds`), `root_handler_names_nodup`, `root_transition_names_nodup`, `root_discovery` (CEM's `lookup_connects_requester` with an intake in front). **C-L6 done** (`Bootstrap/Proofs/UserRoot.lean`): the composition, for a CEM run in which User and Root conform with canonical names (`UserRootStep`), restores included: the User never ends and owns $e_0^+$ (`user_no_term`, `user_live_retains_e0`); Root's entries are endpoints it owns, Root keeps $e_0^-$, and $e_0^-$ is never an entry (`root_configuration_endpoint`: the administrative configuration endpoint itself is never registered; on the create path by freshness, on the register path by $f\neq e_0^-$); every write at $e_0^+$ in the history is by a User commit that is a step of $\mathcal B_{User}$, realized by that record from a view whose data is the User's data just before it in the history (`e0_writes_by_user`; review fix 2026-12-07: the view is tied to the right the commit used, through the DEM simulation invariant); request provenance (`request_provenance`): in the free payload monoid, every message occurrence read from $e_0^+$'s payload in a prefix of the history was written at $e_0^+$ in that prefix by such a commit, as the request of an item in the User's state or of an external event of the commit (structural: retention and G5; program level: `user_provenance`; $H_{admin}$ external); name uniqueness over a run (`root_names_unique`, P-6). **C-L7 done** (`Core/Runs/BootstrapRun.lean`): a concrete CEM run of User, Root and a service Root creates (three Standard Programs, SEM types by P-1), 13 steps: the User takes in `create(7,1)`, `lookup(7)` and `register(9, e₀⁻)` and writes them on $e_0^+$; Root creates the service and records $(7,e_1^+)$ (Create, `created`), refusing `register(9, e₀⁻)`; Root connects the User to the service (Lookup, `connected`, `discovery_run`); the service writes `create(8,1)` on $e_1^-$; the User reacquires and takes the register path for $f^+$; Root reacquires, records $(10,g^+)$ (Register) and refuses `create(8,1)` read through $e_1^+$. On the run: S-1 (`typed_run`), retention (`user_retention_run`), the configuration endpoint (`configuration_endpoint_run`), name uniqueness (`names_run`), request provenance for `register(10, g⁺)` (`provenance_run`); the negative cases as handler facts (`refuse_register_e0n`: every edge for `register(n, e₀⁻)` keeps Root's state; `refuse_nonadmin`: every edge for `create(n,k)` through $p\neq e_0^-$ keeps it) and on the run (`refusals_run`, `final_root`) |
| 4 | Generic Provider with $\operatorname{Prov}$ as a parameter (C11.3) |
| 5 | Creation endpoints; $O'_b$ for a finite $G$ (C11.3.1) |
| 6 | Registration consistency for registries created at run time ($D_{SP}$) |

Lean work starts only after this specification is approved (design rule 3).

**Open points and removed features.**

**Open:**
1. **Registries created at run time.** *Closed 2026-12-07:* R-1 (`registration_consistency`), applied in Run B. CEM proves registration consistency for a registry of $M_0$. $D_{SP}$ belongs to an executor created at run time, so the theorem must extend: the invariant at creation, kept by its own commits and others', with its scope limited after a restore to before the creation. It uses the existing creation identities and ownership facts.

**Removed under design rule 0** (no established requirement):
- *Root policy table, policy order, `assign` protocol and attenuation chain.* Authorization is external.
- *Per-name discovery restriction at Root.* Separate registries give it by composition.
- *Endpoint labels, capability provenance and a general authority-preservation theorem.* Isolation is proved for the programs of a composition, not as a general model.
- *Request–answer correlation keys as a Core scheme* (C3.2).
- *List* in Root's protocol.
- *A non-transferability guarantee for endpoints.*

### C12.2 Formalization plan of the Generic Registry and Provider

*Superseded by C12.3. Its scenario table is superseded by the final completion scope (C12.3, Runs A–E). Scenarios not run are covered by the general theorems.*

1. $\mathsf{Registry}[\operatorname{Allow},\operatorname{Prov},\mathrm{Res}]$ as a Standard Program, with the revised Root as its instance. Every existing Root, User–Root and `BootstrapRun` theorem is kept with its statement (the legacy instance).
2. R-1 for registries created at run time; R-2 and R-3.
3. R-4 and R-5; then R-6.
4. The Generic Provider with finite $G$, handover and refusal; V-0–V-2.
5. The environment clause, E3 delivery and the child's handler; EnvironmentAccess 1–3 with inheritance.
6. A concrete Core run without SEL, from the bootstrap $\{u,r_0\}$:

| Scenario | Shows |
|---|---|
| $u$ has $r_0$ create a provider $P$ | bootstrap, E1 |
| $r_0$ creates a registry $R_1$ with RegistryRef $\mathsf{Self}$ | dynamic, independent environment (E0) |
| $R_1$ registers $P$, obtained through $r_0$ | provider sharing |
| a client $A$ of $r_0$ obtains $B_0$ from $P$ in environment $r_0$ | ordinary provisioning, E3 |
| $R_1$ obtains $B$ from $P$ in environment $R_1$ | fixed point (C6.3) |
| $B$, a non-registry executor, obtains $C$ from $P$ and delivers its own environment | recursive E3; $C$ uses $R_1$ |
| $P$ refuses one request | refusal, no ownership change |
| the same name registered in $r_0$ and $R_1$ | local names |
| a Worker is replaced | state is kept |
| restores to prefixes before and after $R_1$'s creation | recovery of dynamic registries and environments |
| a registry created with a non-empty initial table | $\operatorname{RInit}$ beyond the empty table |
| restores to prefixes with $B$ pending, delivered (owning $d$) and ready | the four facts of C6.1 restored exactly |
| $R_1$, a registry using $r_0$, frames its child in itself | framing |

Additions to the plan (2026-12-07, no new definition):
- **Step 0, Core runs on CEM.** A run conforming for Core's programs is a CEM run (the conformance only restricts commit labels of named executors). Every guarantee is stated for an arbitrary instance and set of types and assumes nothing of other executors, so adding developer programs keeps it (open extensibility).
- **The composition unit as one theorem** (C6.4): after the bind, provisioning, handover, delivery and acceptance commits, under H1–H3 and the retention hypotheses, $B$ was created with its typed initial state, $A$ holds a channel to $B$, and $B$ has persistent access to $R$. "$B$ is live" needs the hypothesis that $B$ has not ended (K7).
- **Recursive composition:** $\mathsf{reg}(A_i)=R$ along a finite chain of standard provisioning, by induction.
- C12.3 replaces steps 1–6 above (C2–C6 approved 2026-12-07).

Then the Core closing review and the four gates. SEL formalization starts only after Core is approved and closed.

### C12.3 Formalization plan of the contracts (current)

1. Core runs on CEM; open extensibility.
2. Executor contracts as predicates on local executions and on an executor's history in the replayed journal: X1, R, P. Run theorems for **every** conforming executor, generalizing `registry_entries_owned` to executors created at run time.
3. **Witnesses:** revised Standard Programs (answers, cleanup) proved to satisfy the contracts. Legacy `rootProgram`, `userProgram` and `BootstrapRun` are unchanged.
4. Environment theorems with exact hypotheses; inheritance by induction; reconfiguration and decomposition.
5. **Realization runs** A–E (final scope, approved 2026-12-07): contract conformance and construction (A, B), system composition (C), registry and provider roles in one executor (D), external provisioning and independent decomposition (E).
6. Closing review and the four gates.

**Statements after the X1 simplification of 2026-12-07** (Lean, `Contract/Statements.lean`): R-1, R-4 (`additions_accepted`, proved), the R-4 shape of X1 (`answer_accepted`, proved), R-5/R-5′, V-1/V-2 (`ProvisioningCorrectness`, with SEM typed initialization), V-2′, X4.1, X4.2 (`persistent_access_of_retention`, proved), X4.3, C6.4 steps 2–5 (`CompositionUnit`) and steps 1–5 (`SystemComposition`). `RequestResultAssociation` and `ResultHandover` are removed.

**childHeld correspondence, proved 2026-12-07** (`Contract/Proofs/ChildHeld.lean`): in a CEM commit with canonical names whose step $i$ spawns with spawn end $q$, the child $b$ is new, owns $\bar q$, and owns after the commit exactly `Provider.childHeld q i lw` (`Provider.childHeld_owner`, from `Provider.childFold_owner` along the realization). This is the ownership part of V-2: the contract's exactness, stated over `childHeld`, is exactness over actual ownership, under legality and CanonicalNames only.

**V-1/V-2 proved 2026-12-07** (`Contract/Proofs/Provisioning.lean`, `provisioning_correctness`): three facts derived separately: the child's data allowed by $\operatorname{Prov}$ (contract P), a typed initial state (SEM clause 4 for the provider's type, `ChildrenTypedFor`), and the child new, with that data, owning exactly $\{\bar q\}\cup\{f_k\}\cup\{h\}$ (`Provider.spawned_child` and P's exactness). No hypothesis beyond the statement's.

**V-2′ proved 2026-12-07** (`Contract/Proofs/Counterparts.lean`, `child_counterparts`), with the no-later-move condition on $g$ after its transfer (see V-2′ above).

**R-5/R-5′ proved 2026-12-07** (`Contract/Proofs/Discovery.lean`, `discovery_correctness`), as stated: the lookup's only moving effect step is the transfer of $g$.

**X4.1 proved 2026-12-07** (`Contract/Proofs/EnvironmentDelivery.lean`, `environment_delivery_correctness`). The registry part is C6.2's statement, as stated. The Lean statement's second part, that the owner of $\bar g$ at the commit receives $d$, now assumes that nothing in the delivery commit moves $\bar g$ (the part of H3 this commit needs): if $A$ itself held $\bar g$, it could transfer it away before transferring $d$ (review correction 2026-12-07).

**X4.3 proved 2026-12-07** (`Contract/Proofs/ObservedOwnership.lean`, `observed_ownership`), from the DEM simulation invariant (`ViewRelated`, D-4); its CanonicalNames hypothesis is not used.

**R-1 proved 2026-12-07** (`Contract/Proofs/Registration.lean`, `registration_consistency`), as stated, for a registry of $M_0$ or created at run time: the CEM invariant (`RegistrationInvariant`) with two added facts, that every commit of the registry is in its retained history right after it, and that a registry created by another executor's commit has an empty retained history there (a retained commit sits no lower in the journal than the record that created its identity).

**C6.4 steps 2–5 proved 2026-12-07** (`Contract/Proofs/CompositionUnit.lean`, `composition_unit`), as stated, with no new hypothesis. The child's data and the two ends of $g$ come from V-1 and the hypotheses; persistent access from X4.2. The one derived fact is that the `env` occurrence $B$ accepts is $\mathsf{env}(d)$. It is G5 provenance with multiset occurrences and no message identities, over the journal of the state $B$'s commit starts from:
- the journal starts with the journal right after the provisioning commit, because $B$, created there, exists until the acceptance (H3), so no restore goes below that record;
- in the provisioning commit, $g$'s channel is new at the dup that allocates it, and the later steps write no `env` occurrence on $g$ (H2);
- a later retained record that writes at $g$ is a commit of $A$, because $A$ holds $g$ at every commit boundary (H1) and an actor writes only through endpoints it owns. That commit is in $A$'s history retained at the acceptance, at the same journal position, so H2 or the delivery's single $\mathsf{env}(d)$ applies;
- in $B$'s commit, the steps before the read write nothing at $g$.

Restored records are never sources, and no final history is used for an earlier observation.

**Message provenance (formerly X-1, layer 1) proved 2026-12-07** (`Contract/Proofs/Origin.lean`). A consequence of the CEM, kept apart; Core's theorems do not use it:
- `originFrom_of_run`: every record of the journal at $t$, from the journal at $t_0$ on, that writes occurrences of $\mu$ at $p$ is the record of a commit of its own executor made in $[t_0,t)$. That commit is still in the executor's history retained at $t$, at the same journal position, and its local steps write occurrences of $\mu$ through $p$;
- `payload_from_prefix`: when the journal at $t$ extends the journal at $t_0$, the payload at $p$ is bounded by the payload at $t_0$ plus what the later records wrote;
- `journal_provenance`: the combination of the two, giving the actual writer of an occurrence new since $t_0$;
- `write_owner` (attribution): a write through $p$ is by the owner of $p$ at the commit's start.

**X1 simplified and C6.4 steps 1–5 proved 2026-12-07** (`Contract/Proofs/SystemComposition.lean`, `system_composition`). The narrowed X1 is approved (C3.4). The composition theorem, corrected after review the same day so that discovery feeds provisioning, **approved 2026-12-07 (commit 2e216f0)**, with the abstract Core contract formalization within its stated scope. The temporal order and the retention of $g_L$ are composition hypotheses, sufficient conditions of this theorem, not execution restrictions: a lookup and a provisioning in one commit stay legal. The Registry's `injective` and `disjoint` stay, specific to contract R, not a general request–answer mechanism. Next: the witness programs, their conformance proofs, and the realization runs (C12.3 steps 3 and 5).
- the registry's and the provider's effect commits are found from their own ok-answers in their histories retained at the observation points $j_L$ and $j_P$ (X1), with the accepted reads ($\operatorname{Allow}$, $\operatorname{Accepts}$) in the conclusion;
- R-5/R-5′ give the requester $g_L$ and the service $\bar g_L$ at the lookup commit $j_R<j_L$;
- **the access discovery gave is what provisioning uses**: the provisioning commit $j_2$ comes at or after $j_L$ (a temporal-order composition condition), so $j_R<j_2$; the requester keeps $g_L$ up to $j_P$ (retention), so it holds $g_L$ at $j_2$, and V-2′ then gives it $g$. The conclusion states $j_R<j_L\le j_2<j_P$ and $A$'s ownership of $g_L$ at $j_2$;
- V-1, V-2 give the child and its data (allowed by $\operatorname{Prov}$, typed); X4.1 the delivered endpoints; `composition_unit` the rest;
- the child is $B$ by retention of $h=\bar g$, and it is not $A$: its identity is allocated by the provisioning commit, and $A$'s exists before it. So $A$'s delivery commit cannot transfer $\bar g$ (`transfer_by_owner`), and the delivery-undisturbed condition excludes closing its channel.

Why the order is a hypothesis and not derived: in the lookup commit itself, a registry that is also the provider may transfer $g$ over $\bar g_L$ before it hands $g_L$ to the requester, and $g$ then does not reach the requester. Freshness (G3, `prescribed_names_fresh`, `allocationOccurrence_unique`) shows $g_L$'s channel is new at $j_R$, but it cannot exclude this same-commit case, so the order is a composition condition; with it no freshness argument and no `InitialNames` is needed (`RunHypotheses` is unchanged).

Composition conditions, each on one party: `LookupConditions` (on every registry commit executing the lookup: the requester holds $c$, PeerRetained for the looked-up entries, the no-later-move condition of R-5); `ProvisioningConditions` (on every provider commit executing the request: at or after $j_L$, E3 with $\mathsf{Pending}(h)$, no `env` occurrence on $g$, the no-later-move conditions of V-2′); retention of $g_L$ by $A$ to $j_P$. No message provenance is used, and `Origin.lean` is no longer in Core's import graph: it is imported only by the root module, and its structural lemma `path_actor` moved to `CompositionUnit.lean`. New lemmas: `retained_commitsAt`, `ownerIs_unique`, `transfer_by_owner`.

**Witness stage, step 1: retained histories are linked, proved 2026-12-07** (`Contract/Proofs/Linked.lean`, `retained_linked`). Infrastructure for the witness conformance proofs, no new definition in the model: in a Core run, the retained history of every executor at every prefix of the run, restores included, starts from the executor's creation data, and each commit starts from the data the previous one ended with. A witness's contract is then a property of the chain of its own commits (its own state carried from commit to commit), and a conformance proof reduces to a statement about such chains. Proof: an invariant over every prefix of the journal, the data an executor has in its replay being where its commits below that prefix end; a commit appends an entry that starts from the right's view (D-4) and ends with the data after it (D-V2); a restore keeps a prefix of the history (journal positions increase along it).

**Witness stage, step 2: the Generic Provider witness with $G=\emptyset$, proved 2026-12-07** (`Witness/GenericProvider.lean`). A staged witness, not a narrowing of C4.1 or contract P: the general finite $G$, external provisioning and the environment cases stay in the specification, and the witness is extended to arbitrary finite $G$ (with a non-empty-$G$ realization run) before the closing review. The witness is a Standard Program (C9), not a new request-processing abstraction. Its implementation choices, approved 2026-12-07 and not Core requirements: one request per read step; acceptance at intake (the handler queues $(m,\rho)$ only if $m$ is a provisioning request accepted by the policy on the view at its read, otherwise it ignores the message); one job per transition, first in first out; eligibility at execution (the head job is executed only if $\rho$ is the provider's on the transition's view and $\operatorname{Prov}$ allows the child's data with $G=\emptyset$; otherwise it is refused with a written refusal or dropped); the ok-answer in the same commit as its effects: spawn, dup across the spawn end, transfer of the new end over $\rho$ (the handover), write of $\mathsf{ok}[g]$ through $\rho$. The queue and its history invariant are local to the witness (`JobsRead`, `jobsRead_invariant`: every queued job was read in an earlier commit through its endpoint and accepted on the view at that read).
- `GenericProvider.satisfies_contract`: on a linked history of the witness's commits from an empty queue, contract P holds (`Provider.Contract`): every ok-answer has the accepted read of its request no later and, in its own commit, the effect of C4.2 with the spawn, the handover dup and transfer, the environment clause from $\operatorname{Prov}$'s premise, the exact step set, and the child holding exactly $\bar q$ and $h$ (`provisioning_effect`; the requester's end is on another channel by local legality, `provisioningSteps_fresh`).
- `GenericProvider.satisfies_contract_throughout`: along a Core run, for an executor whose commits follow the witness (conformance, the Worker contract of SEM S3, stated on its retained histories) and whose creation data decode to an empty queue, contract P holds of its retained history at every prefix, restores included (from `retained_linked`).
- Hypotheses, each on the parameters: the witness's answer messages are the protocol's `ok` and `refused` answers (`ProtocolAnswers`), the protocol keeps `Stop` out of the requests (X2), and the queue encoding decodes (C9 well-formedness clause 1). Nothing is assumed of the requester or of other executors.
- Next: the extension to finite $G$, and the C12 realization runs, where the witnesses' well-formedness as SEM programs (C9 clauses 2–4) is checked on a concrete instance.

**Witness stage, step 3: the Generic Registry witness, proved 2026-12-07** (`Witness/GenericRegistry.lean`). A Standard Program (C9) for C5.1 with Create, Register, Unregister and Lookup, using the same approved implementation choices as the provider witness: one request per read step; acceptance at intake (a registry request accepted by $\operatorname{Allow}$ on the view at its read is queued as a job $(m,\rho,s)$ with its sequence number $s$, anything else is ignored); one job per transition, first in first out; conditions checked at execution on the transition's view (Create: $n\notin\operatorname{dom}D$, a spawn end not in $\mathrm{Res}$, $\operatorname{Prov}$ with E0 or E1; Register: $f\in O^\Lambda$, $f\notin\mathrm{Res}$, $n\notin\operatorname{dom}D$; Lookup: $D(n)=q$ with $q,\rho\in O^\Lambda$); the ok-answer in the same commit as its effects; refusal or dropping of jobs. $\mathrm{Res}$ is a list in the state that this witness never changes. The witness does not accept ordinary provisioning (its provider part is used by Create only). The queue, the sequence numbers and their invariants are local to the witness. The Create check "the spawn end is not in $\mathrm{Res}$" is how this program keeps $\operatorname{ran}(D)\cap\mathrm{Res}=\varnothing$ (C5.1: every edge keeps it); it is a condition of the witness, not of the contract.
- `GenericRegistry.satisfies_contract`: on a linked history of the witness's commits from a state with an empty queue, contract R holds (`Registry.Contract`): consistency in every commit (`consistent`), the addition assignment (`addition_assignment`), X1 with fresh-binding lookup and the committed-table effects of Create, Register and Unregister (`answers_grounded`), and X2.
- The addition assignment is computed from the history, with no choice principle: an adding commit takes a head job (`headJob`, from its decoded state and its intake), and the request occurrence is the first *queue read* of that job no later than the commit (`isQueueRead`, decidable: a read whose handler took the decoded counter from $s$ to $s+1$ with the job last in the queue). Soundness of a queue read (`isQueueRead_sound`) gives the read, its message and $\operatorname{Allow}$ on the view at the read. Injectivity: one occurrence is the queue read of one job (`isQueueRead_unique`), and two adding commits take different jobs, because every commit that adds takes a head job below the watermark of every later commit (`queueInvariant`, `head_above`). Disjointness holds because a commit of the witness adds entries of one name at most (`adds_unique_name`).
- `GenericRegistry.satisfies_contract_throughout`: along a Core run, for an executor whose commits follow the witness and whose creation data decode to a state with an empty queue, contract R holds of its retained history at every prefix, restores included.
- Hypotheses, each on the parameters: the answer messages are the protocol's `ok` and `refused` answers (`ProtocolAnswers`), X2 for the role's requests, the encoding decodes (C9 well-formedness clause 1), the role's interpretations read the decoded state (`InterpretsState`: $\operatorname{ent}$ is the table's first binding, $\mathrm{Res}$ the reserved list), and the message type is inhabited (the addition assignment is a total function on every name and commit).

**Approved 2026-12-07 (e4324b1, 01ebef6).** The provider and registry witnesses and their conformance theorems are approved, with every reported implementation choice and theorem condition: the Create check that the spawn end is not reserved, the fixed reserved list, the FIFO queue and sequence numbers, the addition assignment computed by a search of the history, `ProtocolAnswers`, X2, `dec_enc`, `InterpretsState`, `Inhabited Msg` (a technical condition of Lean's total functions, not a semantic restriction), and the empty initial queue. These are local witness choices, not general Core requirements; the sequence numbers are the registry program's own state, not a Core request identifier. The registry restricted to Create, Register, Unregister and Lookup is a valid staged witness; C5.1 is not narrowed to match it. Before the closing review, the remaining approved functionality is covered by extensions or separate conforming witnesses: arbitrary finite access grants with a non-empty-$G$ run; externally initiated provisioning; composition of the registry and ordinary provider roles; non-empty initial registry tables; environment acceptance, resource return, cleanup and lifecycle. `Rest := True` establishes no progress guarantee; extensions keep E12's rest and external-waiting semantics.

**Witness stage, step 4: finite access grants, proved 2026-12-07** (`Witness/GenericProvider.lean`, extending step 2). The provisioning transition takes a finite list $gs$ of access grants $(k,f,\sigma)$ with $k$ owned by the provider on the transition's view, alongside $\rho$; $\operatorname{Prov}$ is asked for the list of the $k$ and the environment clause receives the granted ends. The fragment is the comp step that records the child's data, the spawn, then for each grant `duplicate k f σ` and `transfer ⟨f,σ⟩ q` across the spawn end $q$ (`grantSteps`), then the handover and the answer as before (`handoverSteps`). Every other choice of step 2 is kept; $G=\emptyset$ is the case $gs=[]$.
- `provisioning_effect`: the provisioning commit gives the C4.2 effect with the grants `accessGrants`, the step set (the spawn, each grant's dup and transfer, the handover's dup and transfer) and the child holding exactly its spawn end's dual, the granted ends and the handover end (`childFold_grantSteps`, `childFold_handoverSteps`).
- `provisioningSteps_fresh`: from the local legality of the fragment, the child's channel, the grants' channels and the handover channel are fresh, so they differ from $\rho$'s and every owned endpoint's channel (`grantSteps_keep_owned`).
- `answers_grounded`, `GenericProvider.satisfies_contract` and `GenericProvider.satisfies_contract_throughout` hold unchanged in statement; their hypotheses are unchanged.
- Not covered by this witness at this step: externally initiated provisioning (added by witness extension 2, stage 1); a non-empty-$G$ run comes with the C12 realization runs.

**Approved 2026-12-07 (a66b224).** The finite access-grant extension is approved; the existing contracts and the general finite-$G$ specification are kept. Run A approved as proposed, with the concrete `cli` and `child` programs (witness choices, not Core concepts), and three clarifications: Run A establishes construction from the bootstrap, typed Standard Program validity, discovery followed by provisioning, exact initial capabilities with non-empty $G$, successful and refused requests, and actual use of the granted capability; `system_composition` is not forced into Run A (its hypotheses include E3 delivery, environment acceptance and persistent access) and is demonstrated in a later run that naturally contains those operations; a type with no RegistryRef is not E0 (E0 is `Self` for an independent registry). The realization runs are split into several runs.

**Realization run A, proved 2026-12-07** (`Core/Runs/Provisioning.lean`). A concrete CEM instance with five types, all Standard Programs: the approved User (C11.1, `UserRootParams.userProgram`, only its User part used), Root as the Generic Registry witness, the Generic Provider witness, and two scripted programs that exist only to exercise the run, a client and the provisioned child. Witness choices of the instance: the witnesses' queues are encoded as message chains (so that equality of messages stays decidable); Root's `Allow` admits Create, Register and Unregister only through $e_0^-$ and Lookup through any endpoint; Root's Create `Prov` allows a provider or a client; the provider accepts every provisioning request at intake and its `Prov` allows the child only for `prov(1)`, with any access grants. Environment interpretation: registry data has RegistryRef `Self` (E0, an independent registry); every other type has none, for which the clause is void (not E0).
- The run (21 CEM steps from $M_0=\{u,r\}$, one channel, $e_0^-$ reserved, Root's table empty): $u$ writes `create(1,1)` and `create(2,2)`; Root reads both and creates the provider and the client (two commits, each spawn end kept and registered); the client writes `lookup(1)`; Root answers it by fresh binding ($g^+$ to the client, $g^-$ to the provider); the client writes `prov(1)` and `prov(0)` through $g^+$; the provider reads both and provisions the child for `prov(1)` with one access grant, a dup across $e_1^-$ (its endpoint to Root) whose new end goes to the child, hands $f_5^+$ to the client and answers `ok [f₅⁺]`; it refuses `prov(0)` with a written refusal; the child writes `lookup(2)` through its granted end $f_4^+$; Root reads it through $f_4^-$ and answers it, giving the child an endpoint to the client. Releases and reacquisitions let Root, the client and the provider observe arrivals.
- P-1 (`programs`) from the well-formedness of each program; S-1 on the run (`typed_run`).
- The run as a Core run (`coreRun`), and the witnesses' contracts on it: contract P for the provider (`provider_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout`) and contract R for Root (`registry_satisfies_contract_throughout`, from `GenericRegistry.satisfies_contract_throughout`), at every prefix.
- V-1/V-2 with non-empty $G$, exactly (`child_exact`, from `provisioning_correctness` with the effect from `provisioning_effect`): right after the provisioning commit the child owns exactly $e_3^-$, $f_4^+$ and $f_5^-$; their peers are held by the provider, Root and the client (`provisioned`).
- Use of the granted capability: Root's right holds $f_4^-$ with the child's request on it (`arrived4`), and Root's answer connects the child to the client (`child_connected`). Both answers reach the client (`answered`).
- Generic lemmas added for the witnesses, without changing any contract: well-formedness of each witness as an SEM program when its policies read only what a Worker observes and `Prov` allows only typed initial data (`GenericProvider.wellFormed`, `GenericRegistry.wellFormed`, with `Observable`); conformance throughout a trace from conformance of each commit (`satisfiedThroughout_of_commits`); creation data stable along a trace with no restore (`stateFrom_journal_prefix`, `creData_prefix`).
- Not in Run A: E3 delivery, environment acceptance and `system_composition`; restores; external provisioning; non-empty initial tables; Stop; decomposition; cleanup. These belong to later realization runs.
- Directly computed on the concrete run, not applications of the general theorems: `created`, `discovered` (the fresh binding is shown by computing ownership, not by `discovery_correctness`), `provisioned`, `answered`, `arrived1`–`arrived4`, `child_connected`. Applications of the general theorems: `programs` (P-1), `typed_run` (S-1), `provider_satisfies_contract_throughout`, `registry_satisfies_contract_throughout`, `child_exact` (`provisioning_correctness`). The scripted client writes its requests through owned endpoints chosen by its script; it does not read the lookup answer to choose them.

**Approved 2026-12-07 (f6a9f02).** Run A is approved. `Observable` and the typed-initialization condition are approved as sufficient conditions for the validity of these Standard Program witnesses, consistent with observational equivalence and C9; they are not added to the general role contracts and Local View semantics is unchanged. The concrete message encoding and the unused `UserRootParams` fields are acceptable implementation choices. Order: Run B, Run C, then the witness extensions. In Run C a requester actually reads the lookup and provisioning answers, records the returned endpoints and uses them in later operations; `system_composition` is instantiated there, with E3 delivery and acceptance. A provider creating a registry is distinct from one executor implementing both the registry and an ordinary provider role; both are covered before Core closes. Records distinguish properties computed directly on a concrete run from applications of the general theorems.

**Realization run B, proved 2026-12-07** (`Core/Runs/RuntimeRegistry.lean`). A registry created at run time by an ordinary provider, with a non-empty initial table, and a restore with a Worker replacement. The instance has run A's five types; two programs differ, both witness choices: the provider's `Prov` allows, for `prov(2)` only, registry data whose table has one entry and nothing reserved (with any access grants), and the scripted client writes `lookup(1)`, `prov(2)` and `lookup(7)` through owned endpoints chosen by its script. The created registry $Q$ is an executor of the registry type, with the registry witness and Root's role (it serves Lookup; configuration is accepted only through $e_0^-$, which $Q$ does not hold). Its RegistryRef is `Self` (E0, an independent registry).
- The run (24 CEM transitions from $M_0$): run A's first twelve (Root creates the provider and the client; the client discovers the provider); the client writes `prov(2)` through $g^+$; the provider provisions $Q$ with the initial table $\{7\mapsto f_4^+\}$ and one access grant, a dup across $e_1^-$ whose new end $f_4^+$ goes to $Q$ (the entry names $f_4^+$ by its canonical name, fixed by the provider's right); it hands $f_5^+$ to the client and answers `ok [f₅⁺]`; the client writes `lookup(7)` through $f_5^+$; $Q$ answers it by fresh binding across its entry ($h_1^+$ to the client, $h_1^-$ to Root); a restore to the journal prefix before $Q$'s commit ends every right and drops that commit; another Worker acquires $Q$ under a new right and answers again with new canonical names $h_2$; the client acquires and holds $h_2^+$.
- Applications of the general theorems: P-1 (`programs`); S-1 after the restore (`typed_run`); contract P for the provider (`provider_satisfies_contract_throughout`), contract R for Root (`registry_satisfies_contract_throughout`) and for $Q$ (`registry_Q_satisfies_contract_throughout`), at every prefix, across the restore (from `GenericProvider.satisfies_contract_throughout` and `GenericRegistry.satisfies_contract_throughout`, with creation data stable across the restore, `creData_constant`); V-1/V-2 for a registry child, exactly (`registry_child_exact`, `provisioning_correctness`): $Q$'s data was allowed by `Prov`, is a typed initial state, and $Q$ owns exactly $e_3^-$, $f_4^+$ and $f_5^-$; R-1 for a registry created at run time (`registration_consistency_Q`, `registration_consistency`), whose initial-data hypothesis is checked exactly where $Q$'s retained history is empty: from its creation to its first commit, and again after the restore (`Q_initial_owned`); R-5 for the lookup after the restore (`discovered_Q`, `discovery_correctness`): the client holds $h_2^+$ and Root, the counterpart of $Q$'s initial entry, holds $h_2^-$, with $h_2$ new.
- Directly computed on the run: `registry_created`, `answered`, `bound_before_restore`, `restored` (after the restore $Q$ has its initial table and owns its entry, the client's `lookup(7)` is unread again, $h_1$ does not exist, no right is held), `found`.
- Run A's conformance proofs of the User and Root are reused through `reindex_translation` (the two instances have the same `ℓ`); no definition or contract changed.
- Not in Run B: one executor implementing both a registry and an ordinary provider role (distinct from a provider creating a registry); a requester that reads answers and uses the returned endpoints, E3 delivery, acceptance and `system_composition` (Run C); external provisioning; Stop; decomposition; cleanup and return.

**Realization run C, proved 2026-12-07** (`Core/Runs/Composition.lean`). The whole composition of C6.4 on a concrete run, with a requester that reads the lookup and provisioning answers, records the returned endpoints and uses them; `system_composition` is applied to it. Five types, all Standard Programs: the User (C11.1), Root as the Generic Registry witness, the Generic Provider witness, and two concrete programs, the requester $A$ and the child $B$ (witness choices, not Core concepts):
- $A$'s data carries a RegistryRef `Endpoint(r)` and the list of endpoints it has recorded. Its intake reads any single message; an `ok [n]` answer to the request it is waiting for (`lookup(1)` in phase 1, `prov(1)` in phase 3) records $n$ and advances the phase. Its transitions: `lookup(1)` through $r$; `prov(1)` through the endpoint recorded from the lookup answer; E3 delivery by inheritance through the endpoint recorded from the provisioning answer (a dup across $r$, the transfer of the new end over the recorded endpoint, one `env` message carrying it).
- $B$'s data carries a RegistryRef and a flag. Its intake turns `Pending(h)` into `Endpoint(d)` when it reads `env(d)` through $h$; its one transition writes `lookup(1)` through its `Endpoint(d)`.
- Root's `Prov` allows, through Create only, a provider (kind 1) or a requester whose RegistryRef is an endpoint (kind 2, E1: Root creates $A$ with `Endpoint(e₂⁻)`, the far end of its spawn end, whose other end it keeps). The provider's `Prov` allows, for `prov(1)` only, a child with RegistryRef `Pending(h)` (E3). Environment interpretation: registry data has `Self` (E0); $A$'s and $B$'s data carry their RegistryRef; the User's and the provider's data have none (not E0).
- The run (20 CEM transitions from $M_0$): `u` writes `create(1,1)` and `create(2,2)` on $e_0^+$; Root creates $P$ (entry $1\mapsto e_1^+$) and $A$ (entry $2\mapsto e_2^+$, RegistryRef `Endpoint(e₂⁻)`); $A$ writes `lookup(1)` through $e_2^-$; Root answers by fresh binding across $e_1^+$ ($g^+$ to $A$, $g^-$ to $P$, `ok [g⁺]` on $e_2^+$); $A$ reads the answer, records $g^+$ and writes `prov(1)` through it; $P$ provisions $B$ with `Pending(f₅⁻)`, hands $f_5^+$ to $A$ over $g^-$ and answers `ok [f₅⁺]`; $A$ reads the answer, records $f_5^+$, duplicates across $e_2^-$, transfers the new end $d^+$ over $f_5^+$ (Root receives $d^-$) and writes `env(d⁺)` on $f_5^+$; $B$ reads `env(d⁺)` through $f_5^-$, records `Endpoint(d⁺)` and writes `lookup(1)` through $d^+$, which reaches Root.
- Applications of the general theorems: P-1 (`programs`); S-1 at the end of the run (`typed_run`, `type_stability_in`); contract P for the provider and contract R for Root at every prefix (`provider_satisfies_contract_throughout`, `registry_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout` and `GenericRegistry.satisfies_contract_throughout`); C6.4 steps 1–5 (`composed`, `system_composition`). The result, at the run's observation points ($j_L = 10$, $j_P = 15$, delivery at 17, acceptance at 19, $j = 20$): an accepted lookup executed before 10 connects $A$ and $P$ by the new channel $g$; a request through $g^-$ accepted by $P$ and executed between 10 and 15, while $A$ holds $g^+$, creates $B$ with data allowed by `Prov` and typed (S-2); at 20, $A$ holds $f_5^+$, $B$ holds $f_5^-$, and $B$ has persistent access to Root through $d^+$.
- The hypotheses of `system_composition` are checked on the run, not assumed: canonical names for every commit (`canonicalNames_all`); the ok-answers in the histories retained at 10 and 15, computed by evaluation (`histR10`, `histP15`); the lookup conditions (`lookup_conditions`: $A$ holds $e_2^-$ and $P$ holds $e_1^-$ at the lookup commit, and only the transfer of $g^+$ moves an endpoint, `movesR3`); the provisioning conditions (`provisioning_conditions`: at 14 ≥ 10, `Pending(f₅⁻)`, no `env` on $f_5^+$, only the handover transfer moves an endpoint, `movesP1`); the provider's commits conform to its type (`provider_conforms_each_commit`); retention of $g^+$, $f_5^+$, $f_5^-$, $d^-$, $d^+$ from their allocation (`keptByHolder_gp`, `keptByHolder_f5p`, `keptByHolder_f5n`, `keptByHolder_ddn`, `keptByHolder_ddp`, from `keptByHolder_of`); the delivery and its no-later-move condition (`delivery`, `undisturbed`); no other `env` on $f_5^+$ in $A$'s other commits (`noEnvironmentMessage_other_commits_A`, on `histA20`); $B$'s acceptance contract on its retained history at every prefix (`child_acceptance_throughout`, `child_accepts_environment`); $B$'s RegistryRef kept from its acceptance (`registryRef_kept`).
- Directly computed on the run: `created`, `arrivedL` (the lookup answer reaches $A$ on $e_2^-$), `arrivedP` (`prov(1)` reaches $P$ on $g^-$), `provisioned`, `arrivedA` (the provisioning answer reaches $A$ on $g^+$), `delivered`, `used` ($B$'s RegistryRef is `Endpoint(d⁺)`, it holds $d^+$, Root holds $d^-$, and $B$'s `lookup(1)` is on $d^-$).
- No definition or contract changed; the requester and the child are witness programs of this run. No restore in Run C (restores are in Run B).
- Not in Run C: one executor implementing both a registry and an ordinary provider role; external provisioning; Stop; decomposition; cleanup and return.

**Approved 2026-12-07 (15993ca).** The concrete application of `system_composition` establishes that the principal Core composition theorem is realizable; Run C is kept as a regression witness. Order of the witness extensions: (1) registry and ordinary provider roles in one executor, shown as one ordinary Standard Program satisfying both existing role contracts, with no composite executor type, role-composition mechanism or execution abstraction, the role policies independent, and registry Create, ordinary provisioning and external provisioning kept distinct; (2) external provisioning; (3) Stop, return, cleanup and decomposition. Design decisions are reported before formalization.

**Witness extension 1, stage 1: registry and ordinary provider roles in one executor, proved 2026-12-07** (decisions 1–3 approved the same day). No new concept: C5.1 already lets a registry accept ordinary provisioning for its provider part, and contract R already judges it (`Registry.Acceptance`: the provider part's `accepts`; `Registry.Result`: its `ProvisioningResult`).
- The Generic Registry witness (`Witness/GenericRegistry.lean`) now accepts ordinary provisioning. Intake queues a message accepted by `Registry.Acceptance` (`Allow` for registry requests, the provider part's `accepts` for provisioning requests that are not registry requests; the two policies stay independent). A new transition case executes an ordinary provisioning job with the Generic Provider witness's fragment (spawn, access grants, handover over $\rho$, `ok [g]`) when, on the transition's view, $\rho$ and the access endpoints are owned and the provider part's $\operatorname{Prov}$ allows the child with E0, E2 or E3; the table is unchanged (the child is handed over, not registered). Create is unchanged (no handover, registered, E0 or E1). The validity condition `Observable` gains the provider part's `accepts` (as in the provider witness).
- The statements of `GenericRegistry.satisfies_contract` and `GenericRegistry.satisfies_contract_throughout` are unchanged; their proofs gain the new case: consistency (`providerPart_steps_keep_owned`: the fragment moves only endpoints it allocates; the table and `Res` are unchanged), the addition assignment (a provisioning commit adds no entry; `Allow` is read off `Registry.Acceptance` for Create and Register), X1 (the fifth disjunct of `Registry.Result`, from the provider witness's effect).
- The provider witness's `provisioning_effect` is now a corollary of `provisioningSteps_effect`, the same proof generic in the data before and after the fragment, so that both witnesses use one fragment and one effect proof. Statement of `provisioning_effect` unchanged.
- `provider_of_registry` (`Contract/Proofs/Roles.lean`): contract R for a registry on a retained history gives contract P for its provider part on the same history, if the provider part's requests are not registry requests. Disjointness is a sufficient hypothesis of this theorem only, not a restriction on programs or execution; a role whose classes overlap is legal and its contract P is shown directly.
- Runs A–C: only mechanical proof updates (the acceptance at intake through `Registry.Acceptance`, one more transition disjunct, the third `Observable` field); no statement, hypothesis or execution changed. Their Root has no provisioning requests (`isRequest = False`), so the new case never applies there.

**Realization run D, done 2026-12-07** (`Core/Runs/CombinedRoles.lean`): registry and ordinary provider roles in one executor. The instance reuses run C's messages, types, User, encodings, environment interpretation and child program. It makes two witness choices, which are not Core concepts. Root's provider part allows Create of a requester and the ordinary provisioning of `prov(1)` with a child `Pending(h)`; its request classes are disjoint (`req` and `provReq` messages). A requester `A` writes `prov(1)` through its RegistryRef endpoint, to Root itself. Nine CEM steps from the bootstrap, no restore:
1. `u` writes `create(2,2)` on `e₀⁺`.
2. Root creates `A` (registered creation: entry `2 ↦ e₂⁺`, RegistryRef `Endpoint(e₂⁻)`).
3. `A` writes `prov(1)` through `e₂⁻`.
4. Root reads it through `e₂⁺` and provisions `B` (ordinary provisioning): data `Pending(f₅⁻)`, an access grant of `f₄⁺` (a dup across `e₀⁻`, so `u` holds `f₄⁻`), the handover of `f₅⁺` to `A` over `e₂⁺`, and the answer `ok [f₅⁺]`.

*Computed on the run:*
- `histR`: Root's retained history holds the Create (at 3) and the ordinary provisioning (at 8).
- `create_registered`: the Create adds `2 ↦ e₂⁺` to an empty table.
- `ordinary_unregistered`: the table is the same before and after the provisioning commit (only the sequence number advances), and no entry designates an endpoint of the child's channels.
- `provisioned`: `B` holds `e₃⁻`, `f₄⁺`, `f₅⁻`; Root holds `e₃⁺`, `u` holds `f₄⁻`, `A` holds `f₅⁺`.

*Applications of the general theorems:*
- P-1 (`programs`, with Root's `Prov` typed for both creation kinds), S-1 (`typed_run`).
- Contract R for Root at every prefix (`registry_satisfies_contract_throughout`, from `GenericRegistry.satisfies_contract_throughout`).
- Contract P for Root's provider part on the same retained histories (`provider_satisfies_contract_throughout`, from `provider_of_registry` with `request_classes_disjoint`). Both together: `roles_together`.
- V-1/V-2, exactly, for the ordinarily provisioned child with a non-empty grant (`child_exact`, from `provisioning_correctness`). The effect comes from `provisioningSteps_effect` on the registry's provider fragment (`provisioning_effect_R`).

V-2′ (`child_counterparts`) is not applied: its no-other-move hypotheses add nothing this run exercises, and the counterparts are computed (`provisioned`). The requester does not read the answer; reading and using answers is run C's.

**Approved 2026-12-07 (70c10c0): Run D and the external provisioning decisions X1–X4.**
- X1: contracts P and R are unchanged; no external-request occurrence and no model state are added. External input stays the program's nondeterminism (CEM K4), entering by Compute, so a retained history has no request occurrence for it. Contract P does not guarantee policy conformance of external provisioning; a concrete witness does. Its external commits are shown to have the existing `ProvisioningEffect` with $\rho=\mathsf{ext}$ and no handover, and the existing V-1/V-2 theorem applies.
- X2: witness choices for the Generic Provider: `Input := Msg`; a job's endpoint is `Option (Endpoint E)`; an external request is admitted when it is a provisioning request and queued with no acceptance check at intake; $\operatorname{Prov}$ with $\rho=\mathsf{ext}$ is judged at execution; no handover and no channel answer; a refused external job is dropped.
- X3: the same for the registry's provider part, after the standalone provider; an externally provisioned child is not registered. *Removed from the witness requirements by the final scope (2026-12-07):* the standalone provider realizes external provisioning; a registry may still provision externally (C5.1), and the registry witness does not implement it.
- X4: Run E. The provider's external ingress is a deployment-level exposure through the External API (CEM K4), not a property of every provider.
- Authentication and user-specific authorization of external input belong to the later SEL programs; no Core mechanism.

**Witness extension 2, stage 1: external provisioning in the Generic Provider witness, proved 2026-12-07.**
- `Witness/GenericProvider.lean`: the queue holds `Msg × Option (Endpoint E)`; the intake handler also takes an `ext m` event (admitted when `isRequest m`) and queues `(m, none)`; a new transition case executes an external job with `externalProvisioningSteps` (spawn, access grants; no handover, no answer) when the access endpoints are owned, $\operatorname{Prov}(\Lambda,\mathsf{ext},m,v,G)$ holds and the child's environment satisfies the clause with no handover end (no RegistryRef, `Self`, or `Endpoint(f_k)`); the external job may also be dropped. The queue invariant `JobsRead` constrains channel jobs only.
- `external_provisioning_effect` (from `externalProvisioningSteps_fresh` and `externalProvisioningSteps_effect`): a legal external fragment after an intake has the existing `ProvisioningEffect` with $\rho=\mathsf{ext}$, no handover and $N=[\,]$; the child holds exactly $\bar e$ and the grants' ends.
- Statements of `GenericProvider.satisfies_contract`, `GenericProvider.satisfies_contract_throughout`, `provisioning_effect`, `provisioningSteps_effect` and `GenericProvider.wellFormed` unchanged (only the queue's element type changed). The registry witness is unchanged. Runs A–D: mechanical updates only (the provider encodings carry `Option (Endpoint E)`, channel jobs as `some ρ`, one more disjunct wrap on the provider transitions and intake).

**Final completion scope (minimality review, approved 2026-12-07; replaces the gap-review plan of the same day).** Core's completion criterion is C0's: definitions, theorems, realizability. The general semantic definitions and contracts are kept unchanged. The witnesses are not required to implement everything the specification permits.

*Specification versus witnesses.*

| Functionality | Permitted by | Generic Provider witness | Generic Registry witness |
|---|---|---|---|
| ordinary provisioning, finite access grants, handover, refusal | C4.1, P | implemented | implemented (provider part, Run D) |
| external provisioning ($\rho=\mathsf{ext}$) | C4.1, C5.1 | implemented (`external_provisioning_effect`) | not implemented |
| Create, Register, Unregister, Lookup | C5.1, R | — | implemented |
| Create with access grants | C5.1 (C4.1 steps 1–2) | — | not implemented (Create gives no grants) |
| non-empty initial table | C5.1 RInit | — | implemented (Run B) |
| acting as a requester | C2.1, C3.4 operation scope | not implemented | not implemented |
| return, cleanup, ending; acting on $\mathsf{Stop}$ | C3.5, C3.6, K7 | not implemented ($\mathsf{Stop}$ is ignored) | not implemented ($\mathsf{Stop}$ is ignored) |
| environment acceptance ($\mathsf{Pending}$) | C6.1 | — | not implemented (run C's child does) |

Not implemented means only that the witness does not do it. The contracts allow it, and a program that does it is checked against the same contracts. Lifecycle policies, automatic return and cleanup, registry ending, service-replacement management and registry client behaviour belong to SEL or concrete systems where needed.

*Derivations recorded, no separate Lean theorem* (each with its hypotheses; nothing beyond them is claimed):
- **R-2 / V-0 for the standard programs.** Every transition fragment of the witnesses keeps every endpoint owned on the commit's view: `transition_keeps_owned`, `providerPart_steps_keep_owned`, and `grantSteps_keep_owned` for the provider's fragments, which transfer only endpoints they allocate. The witnesses contain no close and no return. With the DEM simulation (the view's endpoints are the executor's, D-4), the commit's realization, and Theorem 5.10 (others cannot take an executor's endpoints), the executor owns after each of its commits every endpoint it owned before. *Hypothesis:* the executor's commits follow the witness. It is not a consequence of contracts R or P.
- **Environment inheritance along a chain.** `composition_unit` concludes that $B$ has persistent access to $R$ at $j$ (any $j$ after acceptance up to which the retention hypotheses hold). Applied with $j$ at $B$'s later delivery commit, this gives exactly the next link's delivery-state hypothesis: $R$ owns $\bar d$, with $d$ the endpoint $B$ delivers through. So a finite chain follows by applying `composition_unit` once per link. *Hypotheses:* each link's `CompositionHypotheses` and `RunHypotheses`, canonical names, and the retention of every link's $d$, $\bar d$ and RegistryRef from its delivery on. Without them nothing is claimed.
- **Provider independence (E3).** In `CompositionHypotheses` the provisioning commit's child data says only $\mathsf{Pending}(h)$, and the registry $R$ of the conclusion is fixed by the delivery-state condition on the requester's commit. No parameter of the provider determines $R$. *Hypotheses:* those of `composition_unit`.
- **R-6:** CEM `owner_kept_along_segment`. **R-3:** $\operatorname{ent}$ is a function. **Stop safety, creation independence, dismantling:** K7, `terminate_refused_open_view`, D-I; these are safety only, with no eventual observation, cleanup or termination.
- **Admin-only configuration:** proved for the User–Root composition (`root_admin_only_configuration`, `request_provenance`, with $H_{admin}$). For the revised Root, only R-4 with $\operatorname{Allow}_r$ (additions through $e_0^-$).

*Remaining work:* Run E (external provisioning with exact initial capabilities, voluntary termination of the child through resource return, continued provisioning by the provider; done, below), then the closing review and the four gates. No further requirement, definition, theorem group or realization run is added.

Removed from the remaining witness requirements: lifecycle implementations, registry client behaviour, registry Create with grants, registry external provisioning.

**Realization run E, proved 2026-12-07** (`Core/Runs/ExternalProvisioning.lean`). External provisioning and independent decomposition. The instance reuses run C's messages, types, encodings, environment interpretation, User and Root, and run D's requester program. Two witness choices, not Core concepts:
- the provider's `Prov` allows, for the external request `prov(1)` only, a child whose RegistryRef is an endpoint among its granted ends (E2);
- the child program: its intake reads and ignores; in its first phase it returns owned endpoints by $\mathsf{xfer}\ e\ e$; in its second phase it commits $\mathsf{term}$.

The provider's external ingress is a deployment-level exposure through the External API (CEM K4), not a property of every provider. The run has 15 CEM transitions from $M_0$, with no restore:
- 1–5: as in run C.
- 6–7: the provider takes the external request `prov(1)` and provisions $X$ with one access grant: a dup across $e_1^-$, whose new end $f_4^+$ goes to $X$. $X$'s data names `Endpoint(f₄⁺)`. Nothing is handed over and no answer is written.
- 8–10: $X$ returns $e_3^-$, which goes to the provider, and $f_4^+$, which goes to Root.
- 11–13: $X$ releases, acquires under a fresh right with an empty, closed view, and commits $\mathsf{term}$.
- 14–15: the provider takes another external request and provisions $Y$ in the same way.

*Applications of the general theorems:*
- P-1 (`programs`) and S-1 (`typed_run`).
- V-1/V-2 for external provisioning, exactly (`external_child_exact`): the effect comes from `external_provisioning_effect` (`provisioning_effect_P`), with $\rho=\mathsf{ext}$, no handover and $N=[\,]$, and then `provisioning_correctness` is applied. $X$'s data was allowed by `Prov` and is a typed initial state. $X$ owns exactly $e_3^-$ and $f_4^+$, with no handover end.
- Contract P for the provider at every prefix (`provider_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout`). Its two commits are external and write no ok-answer, so X1 constrains nothing in them. The witness's external behaviour is what `external_child_exact` shows.
- That $X$ owns nothing after its return (`child_owns_nothing`) is derived from `external_child_exact` and the two returns (`ownerOf_apply_transfer`). This gives the closed view that the `terminate` commit needs (`committable_X2`, D-I).

*Computed on the run:*
- `provisioned`;
- `returned`: each returned endpoint goes to the owner of its dual (Rule 5.6). Neither the provider nor Root learns from this that $X$ has ended or will end.
- `ended`: $X$ is no longer an executor and holds no right, while the provider is still live;
- `provisioned2`: the provider provisions again after $X$ ended;
- `histP`: the provider's retained history holds its two external commits.

No definition, contract or witness changed.

**Closing review, 2026-12-07: Core is closed.** The review is against C0's revised criterion: definitions, theorems and realizability, within the final completion scope.

*Definitions* (spec → Lean):

| Definition | Specification | Lean |
|---|---|---|
| Standard Program Model | C9 | `Core/StandardProgram.lean` (`StandardProgram`, `Intake`, `Translation`, `WellFormed`) |
| Interaction contracts X1, X2; X3 derived | C3.4–C3.6 | `Contract/Request.lean` (`AnswersGrounded`, `StopReserved`, `release_step`) |
| Provider contract P | C4.2 | `Contract/Provider.lean` (`ProvisioningEffect`, `childHeld`, `Contract`) |
| Registry contract R | C5.2 | `Contract/Registry.lean` (`Role`, `Contract`) |
| Environment clause, E3 delivery, acceptance, persistent access | C6.1, C6.2 | `Contract/Environment.lean` |
| Core runs, retained histories | C8.4 T1 | `Contract/Trace.lean` |
| Bootstrap | C7 | `M0` of every run |
| User, Root (legacy) | C11.1, C11.2 | `Core/Bootstrap.lean` |
| Generic Provider, Generic Registry (standard programs) | C4.1, C5.1; implemented scope in the table above | `Witness/GenericProvider.lean`, `Witness/GenericRegistry.lean` |
| External implementation contracts | C3.7 (a form) | — |

*Theorems* (C8.2, C8.4 → Lean or a recorded derivation → run):

| Guarantee | Lean, or derivation | Applied on a run |
|---|---|---|
| T1 Core runs on CEM | `coreRun_reachable` | every run (`coreRun`) |
| T2 realizability | `commit_applicable`, `prescribed_name_realizability` (inherited) | — |
| T3 open extensibility | the parametric form of every theorem below | every run, instance-specific programs |
| Program correctness P-1–P-7 | `programs_of_wellFormed`, `translation_read_handled`, `history_expansion`, `history_follows_graph`, `history_refines`, `history_preserves_invariant` | `programs` in every run; `Runs/ProgramRun.lean` |
| X1 policy conformance (R-4 shape) | `answer_accepted` | inside `system_composition` (run C) |
| X2 Stop | `StopReserved`; K7, `closed_observed_view_exact` (inherited) | the witnesses' hypotheses in every run |
| X3 release lemma | `release_step` | run E (returns computed: `returned`) |
| R-1 registry consistency | `registration_consistency` | run B (`registration_consistency_Q`) |
| R-2, V-0 retention | recorded derivation (`transition_keeps_owned`, `providerPart_steps_keep_owned`, `grantSteps_keep_owned`, Theorem 5.10) | — |
| R-3 local names | recorded (`entry` is a function) | — |
| R-4 additions | `additions_accepted`; contract R for the witness (`GenericRegistry.satisfies_contract`, `GenericRegistry.satisfies_contract_throughout`) | runs A–D (`registry_satisfies_contract_throughout`) |
| Admin-only configuration (User–Root) | `root_admin_only_configuration`, `request_provenance` (with $H_{admin}$) | `BootstrapRun` |
| R-5, R-5′ discovery | `discovery_correctness` | run B (`discovered_Q`), run C |
| R-6 binding retention | `owner_kept_along_segment` (inherited) | run C (PeerRetained in `lookup_conditions`) |
| V-1, V-2 typed provisioning, exact initial capabilities | `provisioning_correctness`, `Provider.childHeld_owner`; contract P for the witness (`GenericProvider.satisfies_contract`, `GenericProvider.satisfies_contract_throughout`) | runs A, B, D (`child_exact`, `registry_child_exact`), E (`external_child_exact`) |
| External provisioning | `external_provisioning_effect` | run E |
| V-2′ handover | `child_counterparts` | run C (inside `system_composition`) |
| Registry and provider roles in one executor | `provider_of_registry` | run D (`roles_together`) |
| Environment correctness (X4.1–X4.3) | `environment_delivery_correctness`, `persistent_access_of_retention`, `observed_ownership` | run C |
| C6.4 composition | `composition_unit`, `system_composition` | run C (`composed`) |
| Environment inheritance, recursive composition | recorded derivation: `composition_unit` per link | run C (one link); run B (a registry child) |
| Provider independence (E3) | recorded: read off `composition_unit`/`system_composition` | run C |
| Lifecycle independence, creation independence | K7, `closed_observed_view_exact` (inherited) | run E (`ended`, `provisioned2`) |
| Recovery | statements over journal prefixes; S-1 (`type_stability_in`) | run B (restore, Worker replacement); S-1 in every run |
| Bootstrap validity | CEM K8 | every run (`valid_M0`) |

*Realizability.* Runs A–E, each with the general theorems applied, show the following:
- the contracts are satisfiable together;
- concretely constructed systems meet the theorems' hypotheses, with every hypothesis of `system_composition` checked on run C;
- contract conformance and construction (A, B);
- system composition (C);
- role composition (D);
- external provisioning and independent decomposition (E).

*Specification versus witnesses.* The general semantics are unchanged. What the witnesses implement is stated in the table above. Functionality the specification permits but no witness implements is left to developers, SEL or concrete systems: Stop policies, return, cleanup and ending of standard programs, registry client behaviour, registry Create with grants, registry external provisioning.

*Gates on the closing commit:*
- `lake build` succeeds;
- `#print axioms` in `Checks.lean` shows only `propext` and `Quot.sound`;
- `lake env leanchecker Entelia` exits 0, under a 16 GiB memory limit;
- there is no `sorry`, `admit` or `axiom`.

*No open item remains within Core's scope.* Not changed: the Foundations, EM, DEM, SEM and CEM, the approved contracts, and every theorem statement. SEL formalization may start (`sel.md`), on Core's minimal contracts.

### C12.4 Four answers

**For C4.1, C5.1 and C6.1 (formerly C10.7).**

**RegistryRef, including $\mathsf{Pending}$.**
- **Why necessary.** Standard provisioning must give a new executor its environment (approved requirement), and a program must know which endpoint to use for lookups.
- **Why Core.** It is the standard provisioning contract.
- **Why not derived.** The CEM has no notion of a program's environment.
- **What it excludes.** A machine-level registry relation, implicit environments, an environment chosen by anyone other than the creator's policy or the requester, and environment-dependent work while pending.

**$\mathsf{Registry}[\operatorname{Allow},\operatorname{Prov},\mathrm{Res}]$.**
- **Why necessary.** C11.2 mixes Root's policy with the registry semantics, and registries created at run time are required (independent environments; the Session Provider's table).
- **Why Core.** It is a program contract.
- **Why not derived.** C11.2 is one instance. CEM's witness `RegistryProgram` registers the endpoint a request is read through and allows duplicate names.
- **What it excludes.** Registry kinds, a privileged Root, and registering reserved endpoints.

**The environment clause and E3 delivery.**
- **Why necessary.** The requester's environment must reach the child independently of the provider's.
- **Why Core.** It is the provisioning contract of C4.1 and the contract of programs that use a registry.
- **Why not derived.** C11.3 gives no environment.
- **What it excludes.** A provider handling the requester's capabilities (C6.6), and an every-executor registry invariant.

**R-2 and V-0** are derived from the protocols. They add no definition.

**For the contracts (formerly C11.6, part of the restriction review).** See C12.7.

### C12.5 Not included (design rule 0)

**From C4–C6 (formerly C10.9).**

- a global $\mathsf{RegistryOf}$;
- namespace identifiers;
- a mandatory hierarchy;
- an invariant that every live executor holds a registry endpoint;
- registry termination (ending is now derived: C3.6, C6.5);
- hierarchical or delegated lookup. It would need program transitions and asynchronous interaction, not a different $\operatorname{Allow}$. It is expressible later as a Standard Program, without a mechanism.

**From the contracts (formerly C11.7).**

- Administration, a superuser, relaying.
- A common ending state machine; an authorization model; forced termination; a global executor table; lifecycle coupling; garbage collection.
- Changing program code at run time; environment migration or re-delivery; hierarchical lookup; FIFO; global exactly-once.
- Signals other than $\mathsf{Stop}$; atomic replacement; detection or cleanup of dissolved or mis-delivered environments.

### C12.6 Approval records

**Generic Registry, Generic Provider and environments (formerly C10).**

**Status.**
- Proposed 2026-12-07. Revised the same day after review: environment delegation now happens after handover (C6.1, C6.6; **C6.6 approved 2026-12-07**), and ownership conditions are made exact (V-2). Second revision the same day: general registry initialization, creation versus delivery versus readiness, exact provenance and inheritance hypotheses, the scope of R-2, state-dependent reserved endpoints, the three request kinds, and environment framing (C6.1, C8.2).
- **Approved as a whole 2026-12-07**, with four precision corrections made afterwards: H2's interval, historical delivery versus persistent access, Provider independence scoped to E3, and R-1's hypothesis on the creating commit with Create choosing E0 or E1. Formalization follows C12.2.
- On approval: C5.1 replaces C11.2, with Root as its initial instance and the approved C11.2.1 and C11.2.2 as Root's parameters. C4.1 and C6.1 replace C11.3. C8.2 and C12.2 replace C8 and C12.1.
- Nothing below changes the Foundations, the EM, the DEM, the SEM, the CEM, C9 or C7.
- It adds none of the following: machine state, operations, transitions, a type hierarchy, a global registry table, namespace identifiers, or an every-executor invariant.
- Registry, Provider and Leaf are roles of ordinary programs. A program may play several roles, and no role is a type.

**Contracts (formerly C11).**

**Status.**
- **Approved 2026-12-07:**
  - the method and architecture (C2.1);
  - the purpose statement, now in C0;
  - reordering `core.md` into System Model, Programming Model and Interfaces, with a renumbering map. The reorder is done once these contracts are approved, so that labels move only once.
- **The minimal contracts, the top-level principles and the review criteria were approved 2026-12-07** with six final corrections, applied below: X1 associates answers with request occurrences and disjoint effect steps, several per commit, identifiably through a shared answer function; X2 has one shared class; the release lemma is about the step; X4 states retention from delivery; R separates discovery from fresh binding, keeps CanonicalNames as a hypothesis, and makes R-4 additions-only; P separates the exact set, the counterparts and retention, and refusal from unrelated effects. Operation scope is principle 7.
- **History of the contracts.** They are revised after two reviews of 6718b7f:
  - the precision corrections: X1 tied to requests and executions, voluntary ending, provenance, the four environment statements, the registry and provider contracts as executions, and Administration removed;
  - the minimality and semantic-preservation review, with the DEM's D11 and D12 as precedent. A restriction is kept only with its requirement, a counterexample without it, why a weaker condition is insufficient, and what it excludes (C12.7).
- Unchanged:
  - the Foundations, the EM, the DEM, the SEM, the CEM, C9 and C7;
  - the approved texts of C11.1, C11.2 and C4–C6, now witnesses. Their satisfaction of these contracts is proved separately; approved proofs are not read as proofs of new contracts.
  - every Lean proof.

### C12.7 Restrictions that remain, with their justification

| Restriction | Requirement | Counterexample without it | Why weaker is insufficient | Excludes |
|---|---|---|---|---|
| X1 policy conformance | request-driven operations respect the policy (R-4 shape) | a lookup or provisioning answered without an accepted request | none weaker gives the R-4 shape | ok-answers to the role's own requests without an accepted read and effect steps; nothing else |
| R1 consistency | R-1 | a dangling entry after the endpoint is given away | none weaker gives R-1 | giving away a designated endpoint without first dropping the designation |
| R2 additions | R-4 | unrequested entries | none weaker gives R-4 | entries added outside an accepted request |
| R3 fresh binding | repeated, independent binds (C5.2 R3) | handing over an existing endpoint uses up the registration or shares one channel among clients | discovery alone does not give independence | lookup answers that are not fresh bindings; other access protocols stay available as non-Core protocols |
| P "exactly" | V-2 equality | a child given capabilities the policy did not choose | inclusion only (the user required equality) | extra transfers to a child in its creating commit |

Removed after the review: shared retention; the ending path and $\mathsf{xfer}\ e\ e$ as definitions; no provisioning or lookup while ending; the self-channel lookup exclusion; the environment use condition and the race repair; required decoders for accepted work, designations and ending; the stop acceptance obligation; Administration.

## Renumbering (2026-12-07, reorder)

Approved with C11 (now C2–C6). Definitions, theorems, hypotheses and approvals are unchanged; only labels and positions change.

| Before | Now |
|---|---|
| C0, C1 | C0, C1 |
| C2 (Standard Program Model), C2.1–C2.6 | C9, C9.1–C9.6 |
| C3.1–C3.3 | C3.1–C3.3 |
| C3.4 (external implementation contracts) | C3.7 |
| C4 (bootstrap) | C7 |
| C5 (User), C6 (Root), C6.1, C6.2 | C11.1, C11.2, C11.2.1, C11.2.2 (witnesses) |
| C7 (Generic Provider of 2026-12-06), C7.1 | C11.3, C11.3.1 |
| C8 | C8.1 |
| C9 | C12.1 |
| C10 status; C10.0; C10.1; C10.2; C10.3; C10.4; C10.5; C10.6; C10.7; C10.8; C10.9; C10.10 | C12.6; C6.0; C5.1; C4.1; C6.1; C6.3; C6.4; C8.2; C12.4; C6.6; C12.5; C12.2 |
| C11 status; C11.1; C11.2; C11.3 (orientation, X1, X2, X3; X4; R; P); C11.4; C11.5; C11.6; C11.6a; C11.7; C11.8 | C12.6; C2.1; C2.2; C3.4–C3.6; C6.2; C5.2; C4.2; C6.5; C8.3; C12.7; C2.3; C12.5; C12.3 |

## Renumbering (2026-12-07)

This map predates the reorder: its right-hand labels are those before the reorder. Compose it with the map above to get the current labels.

| Before | Now |
|---|---|
| `core.md` C0–C11, C-L1–C-L5 (former Core) | `cem.md` K0–K11, K-L1–K-L5 |
| former Core C4 (Root is not the Engine; $u$ is the entry point; the user executor), C5 (actual configuration) | C4 |
| SEL0, SEL1 (Core facts) | C0, C1 (and `sel.md` SEL0, SEL1) |
| SEL2, SEL3 | C2, C3 |
| SEL4 (general form), SEL4.1 | C3.4, `sel.md` SEL2.1 |
| SEL5, SEL6, SEL7 | C5, C6, C7 |
| SEL8, SEL9, SEL10, SEL11 | `sel.md` SEL3, SEL4, SEL5, SEL6 |
| SEL12: SEL-1–SEL-5, SEL-10, SEL-11 | C8: C-1–C-7 |
| SEL12: SEL-6–SEL-9 | `sel.md` SEL7: SEL-1–SEL-4 |
| SEL13: Phase I steps 1–6, SEL-L1–SEL-L7 | C9 steps 1–6, C-L1–C-L7 |
| SEL13: steps 7–9 | `sel.md` SEL8 |
