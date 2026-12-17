# Entelia-Core

Part I System Model ([the purpose of system composition](#purpose-and-scope) to [the guarantees of system composition](#guarantees)), Part II Programming Model ([the Standard Program Model](#standard-program-model)), Part III Interfaces ([interfaces of system composition](#interfaces)), Part IV Witnesses and formalization ([witness programs](#witness-programs), [formalization and verification](#formalization-and-verification)). Programs over the Concrete Execution Model ([`cem.md`](cem.md)), used unchanged, and through it over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(derived)** add no definition: they say how Concrete Execution Model semantics are used. Every other definition, program contract or assumption carries the four answers of the design rules (why necessary, why this model, why not derived, what it excludes). [what is not included](#not-included) lists the features removed under design rule 0.

# Part I. System Model

## Purpose and scope

The Foundations, the Atomic Execution Model, the Distributed Execution Model and the Typed Program Model are general mathematical models; the Concrete Execution Model is their concrete instance, on which any program runs. **Entelia-Core defines the common semantic contracts that make arbitrary Concrete Execution Model executors interoperable and composable into a coherent execution system** ([method](#method)). The Concrete Execution Model guarantees that executors can run and exchange messages; Core gives the common meanings by which arbitrary programs discover their execution environments, request and receive new executors, interact directly, construct new environments, and take compositions apart again, all by ordinary program execution under the Concrete Execution Model's execution contract. Executors and execution environments alike are built by programs.

**Completion criterion.** Core is complete when it provides three things:
- **Definitions:** the minimal contracts and standard programs by which independently developed executors interact and compose ([common executor contracts](#common-executor-contracts) to [bootstrap](#bootstrap-the-actual-systems-initial-configuration), [the Standard Program Model](#standard-program-model), [witness programs](#witness-programs)).
- **Theorems:** the general safety and composition properties for every program satisfying those contracts, each under its stated hypotheses ([the guarantees of system composition](#guarantees)).
- **Realizability:** programs satisfying the contracts exist, and concretely constructed systems meet the hypotheses of the general theorems. Representative runs show contract conformance, system composition, external provisioning and independent decomposition ([formalization of the contracts](#formalization-of-the-contracts)).

Completeness of Core is not completeness of a production system, and not exhaustive functionality of its witnesses. What the specification permits (registration, sharing, framing, reconfiguration, return, cleanup and ending, registries acting as requesters, and so on) is kept as general semantics. Developers build it with existing semantics, and SEL or a concrete system builds it where needed. A property that follows directly from the general theorems or the lower models is recorded with its derivation and hypotheses, and needs no run of its own. None of this needs Session, Agent, Tool, an LLM or user authentication: Core is useful and complete without SEL.

| In Core | Not in Core |
|---|---|
| program execution contracts ([the Standard Program Model](#standard-program-model), [common executor contracts](#common-executor-contracts)) | agent algorithms |
| bootstrap and User ([bootstrap](#bootstrap-the-actual-systems-initial-configuration), [the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)) | user authentication, roles |
| Generic Registry, Generic Provider ([provider](#provider) to [environments, composition and decomposition](#environments-composition-and-decomposition)) | Session policies (SEL) |
| initial environment assignment and delivery ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)) | tool protocols, sandbox implementations |
| dynamic construction of environments, composition, recovery | an exactly-once guarantee for external effects |
| local name resolution in each registry | a global namespace |
| conditional ownership and access guarantees | enforced isolation of all programs |

It contains

- the **Standard Program Model** ([the Standard Program Model](#standard-program-model)): a general, optional way of writing an executor program, translated into a Typed Program Model program; not an executor type;
- **standard interaction contracts** and the general form of **external implementation contracts** ([common executor contracts](#common-executor-contracts)), used by every program of Core and SEL;
- the **bootstrap** ([bootstrap](#bootstrap-the-actual-systems-initial-configuration)): the actual system's initial configuration, $M_0=\{u,r\}$ with one channel;
- the **system programs**: the User ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)), Root, the initial registry (the initial instance of [the Generic Registry](#generic-registry); the concrete program of the bootstrap run is [the Root program](#root-the-program-of-the-bootstrap-run)), and the Generic Provider ([the Generic Provider](#generic-provider); [the provisioning program](#generic-provider-the-provisioning-program)).

Any executor, of Core, of SEL or of a developer, may be written with the Standard Program Model or directly as a Typed Program Model program. The Typed Program Model says what a program is, Concrete Execution Model where it runs, and the Standard Program Model how to write one systematically.

Core adds no machine state, operation, transition or right. Every Core executor is an ordinary Concrete Execution Model executor, and a developer could write the same program with the SDK ([`overview.md`](overview.md) §1.2). Root is not a privileged executor type or a different operational mechanism. Concrete Execution Model's guarantees [refinement to distributed execution](cem.md#refinement-to-distributed-execution) to [stability and preservation of types](cem.md#stability-and-preservation-of-types) hold for every set of types ([open types](cem.md#open-types)).

Standard functionality built on Core (Session, Agent, Tool, Workspace, Sandbox, Model) is Entelia-SEL ([`sel.md`](sel.md)). Core does not depend on SEL: general external input, computation and effect contracts are Core's ([external implementation contracts](#external-implementation-contracts)); Agent- and Tool-specific contracts are SEL's.

| Level | Programs | Model |
|---|---|---|
| System | User, Root, Generic Provider | Core: administration, registration, discovery, creation |
| User | Session Provider, Session | SEL: per-user environments from external authorization |
| Task | Agent, Tool; Workspace, Sandbox, Model where needed | SEL: work and external effects |

## What the Concrete Execution Model already decides

Core can use these facts; it cannot change them.

| Fact | Source | Consequence for Core |
|---|---|---|
| Payloads are finite multisets; every message occurrence read was written to that endpoint by its owner at the time | [message multisets](cem.md#message-multisets), [message provenance](cem.md#message-provenance) | Request and answer are messages. There is no FIFO order ([no message order](#no-message-order)). Who can have written a message is structural. |
| Allocation names $(x,n,i)$; $\operatorname{CanonicalNames}$ keeps them | [allocation names from rights](cem.md#allocation-names-from-rights), [canonical names](cem.md#canonical-names), [name preservation](cem.md#name-preservation) | A program can name a channel it allocates in the same commit ([endpoint handover](#endpoint-handover)). |
| Create, connect, register, discover and give access are compositions | [composition by programs](cem.md#composition) | Root and provider protocols are compositions, not operation kinds. |
| Registration consistency, discovery, provisioning and access | [the guarantees of the concrete model](cem.md#guarantees), `registry_program_entries_owned`, `lookup_connects_requester`, `provision_connects_child`, `provisioned_child_reaches_registry`, `owner_kept_along_segment` | [the Root program](#root-the-program-of-the-bootstrap-run) and [the provisioning program](#generic-provider-the-provisioning-program) instantiate them. |
| An executor ends only by itself, in a fresh activation, owning no endpoint | [executor lifecycle](cem.md#lifecycle) | No Core or SEL executor, the superuser's included, can end another. |
| External ingress, egress and acknowledgement; effects may repeat; restore does not undo them | [the execution and external interfaces](cem.md#interfaces), [durability](distributed.md#durability) | Effect assumptions are $H_{\mathcal F}$ ([external implementation contracts](#external-implementation-contracts); for tools, [the Tool contract](sel.md#tool)). |
| To observe new arrivals, a Worker releases its right and acquires a new one | [the execution and external interfaces](cem.md#interfaces), [view advancement by own commits](distributed.md#view-advancement-by-own-commits) | Continuous interaction is a sequence of activations. |
| An executor waiting for external input does not declare $()$ | [the execution and external interfaces](cem.md#interfaces), [executability](execution.md#executable) | User, Session and Agent stay executable while they wait. |
| Registry and provider are roles; the composition theorems mention no type | [concrete programs](cem.md#concrete-programs) | Root and the Generic Provider are Core types playing those roles. |

## Method and principles

### Method

**Purpose** ([the purpose of system composition](#purpose-and-scope)). Core defines the common semantic contracts that make arbitrary Concrete Execution Model executors interoperable and composable.
- Core programs are the Concrete Execution Model programs satisfying its contracts.
- Core adds no state, transition or primitive.

**Top-level principles.** Every Core definition and theorem is judged by them.

1. **Independent development.**
   - An executor can be written knowing only the shared contracts, never another executor's representation, algorithm or implementation.
   - Theorems are parametric: they hold for every program satisfying the relevant contracts. So replacing a registry by a completely different program that satisfies the same contract, under the same composition conditions, keeps every guarantee derived from that contract.
   - Restrictions are allowed where a guarantee needs them. Core does not allow every implementation, only every implementation of the contracts.
2. **Distributed execution.**
   - A program decides its executions from its own observation.
   - A locally legal execution under a valid right stays committable ([preservation of executability](distributed.md#preserving-executable)).
   - Core adds no commit-time check against hidden or global state, no synchronization requirement and no cross-executor dependency.
3. **Atomic boundary.**
   - A commit is the legal steps of one executor: Spawn + Write, Dup + Transfer + Write, Read + Compute + Write, and dropping data + Close are each one commit.
   - A logical interaction among several executors, such as a request and the processing of its answer, or spawning a child and the child's first execution, is a composition of commits of different executors, never a new atomic operation.
4. **Three levels, kept apart.**
   - Structural legality: The Distributed Execution Model, $\operatorname{LExec}_n$.
   - Program conformance: The Typed Program Model, $\mathcal B_	au$.
   - Core contract conformance.

   Core contracts restrict which executions a program chooses. They never change which executions the Distributed Execution Model accepts. A failed Core contract or composition hypothesis does not make a legal Concrete Execution Model execution illegal: the corresponding theorem simply does not apply.
5. **Limits of local observation**, inherited and stated, not removed:
   - a counterpart's ownership may change between observation and commit, so a write through $p$ reaches the owner of $\bar p$ at the commit, which may not be the observed one;
   - endpoints and messages may arrive after the observation, and not appear in the view;
   - the view is a subset of the actual state, not equal to it.
6. **Conditions where they belong.** When a stronger guarantee needs counterpart retention, stable bindings, message association or cooperation, the need is stated either as a local program contract (satisfiable from the program's own observation) or as an explicit composition hypothesis of that theorem. It is never assumed silently, and never enforced by the machine.
   - Example: [discovery by lookup](#discovery-by-lookup) connects to the actual counterpart at the commit. [discovery of a retained peer](#registry-contract-r), with the hypothesis that the peer keeps its end ([binding retention](#binding-retention)), connects to the intended service. No lookup commit is refused because the peer changed.
7. **Operation scope.** A semantic contract may restrict the behaviour of a particular protocol operation: its effect steps and its answer. It must not restrict the executor's other legal computations in the same or other commits, its role composition, independent development or distributed execution. The property of one logical operation is never extended to the whole commit, and a sufficient implementation strategy is never made a necessary condition.
8. **No theorem first.** Core does not state an impossible or overly strong theorem and then narrow definitions or legal executions to prove it.
9. **Developer-facing limits.** The limits of 5 and 6 are part of the executor programming contract and the interfaces. The Standard Program Model preserves them: its handlers and transitions are relations on the view ([the Standard Program Model](#standard-program-model)), and its translation is a Typed Program Model program relation.

**Criteria** for every definition and theorem:
- **Atomicity:** one executor's legal steps.
- **Observability:** only observed information.
- **Realizability:** Distributed Execution Model realizability preserved.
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
| Local execution realizability | a legal local execution under a held right is committable, whatever others did ([preservation of executability](distributed.md#preserving-executable): $\operatorname{ValidRight}\wedge\operatorname{LExec}_n\Rightarrow$ commit) |
| Program generality | no representation, data structure or algorithm is required |
| Role composability | one executor may play several roles, and act as an ordinary requester too |
| Lifecycle independence | creation never becomes a termination dependency |
| Recovery | restore by journal replay is unchanged |

**Minimality.** A concept that can be expressed by composing existing semantics is derived, not defined. Administration, administrability, a superuser, relaying, a common ending state machine and an authorization model are all derived or left to programs.

**Kinds of condition.**
- *Executor contracts* are conditions on what one executor commits: each commit's view and local execution, or, where stated, its own committed history in the replayed journal. They are stated for one role's operations, never for every commit of an executor merely because it plays a role.
- *Composition conditions* are on a run: which executors conform, policies, H1–H3, retention of ends, and initial and creating-commit conditions.
- **Theorems** have the form Concrete Execution Model run ∧ conformance of $A$ ∧ composition conditions ⟹ system property. No liveness is claimed.
- No contract contains its theorem. Inherited results keep their exact hypotheses:
  - [Message provenance](cem.md#message-provenance) needs $h=0$ in $M_0$ and speaks of occurrences in the replayed history;
  - [Name preservation](cem.md#name-preservation) needs CanonicalNames;
  - [Freshness of prescribed names](cem.md#freshness-of-prescribed-names) is about allocated names and allocation occurrences;
  - [Completeness of closed views](distributed.md#completeness-of-closed-views), [realizability of local executions](distributed.md#realizability-of-local-executions), [type stability](specialized.md#type-stability) and restore are as stated.

**Interpretations, not representations.** A contract may need an interpretation of program data: the entries $\operatorname{ent}$, the reserved endpoints $\mathrm{Res}$, the environment reference $\operatorname{env}$ ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)).
- Only these are required, and only of the programs claiming the role.
- Accepted work, results and ending flags are proof auxiliaries of particular witnesses, never required data. A program that reads and executes a request in one commit has no accepted-work state.

**Witnesses.** The Standard Programs ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u), [the Root program](#root-the-program-of-the-bootstrap-run), [provider](#provider) to [environments, composition and decomposition](#environments-composition-and-decomposition)) and the concrete runs show that the contracts can be satisfied together, including role composition. They are one implementation each, never the only permitted one.

### The contracts against the top-level principles

**Labels.** [the clauses of the registry contract](#registry-contract-r) are the clauses of contract R ([the registry contract](#registry-contract-r): consistency, additions, lookup), and [the registry theorems](#registry-contract-r) are theorems ([the guarantees of system composition](#guarantees)). P is the provider contract ([the provider contract](#provider-contract-p)), $\mathsf P$ a Standard Program, and [the program guarantees](#standard-program-model) the theorems of the Standard Program Model ([the Standard Program Model](#standard-program-model)). [the four environment cases](#initial-environment-the-standard-provisioning-contract) are the cases of the environment clause ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)), not theorems.

| Item | Locally satisfiable from own observation (2) | Within one executor's commit (3) | Parametric, no peer internals (1) | Role composition kept | Failure only disables a theorem (4) |
|---|---|---|---|---|---|
| [Policy-conforming answers](#policy-conforming-answers) | yes: own reads, own steps, own data | yes | yes; $\operatorname{Ans}$ is a shared message relation | yes: scoped to the role's own requests and answers | yes |
| [The stop contract](#stop) | no obligation | — | yes | yes | yes |
| [Registry consistency clause](#registry-contract-r) | yes: $\operatorname{ent}$, $\mathrm{Res}$ and $O^\Lambda$ are observed | yes | yes | yes; other endpoints free | yes |
| [Registry additions clause](#registry-contract-r) | yes: $f\in O^\Lambda$, own table, own policy | yes | yes | yes | yes |
| [Fresh-binding clause](#registry-contract-r) | yes: dup across an observed owned entry; no check of who owns $\bar q$ | yes | yes | yes; self-channels and own client use allowed | yes |
| P exact capabilities | yes: only the commit's own steps toward its own spawn end | yes; the child's first execution is a later commit of the child | yes | yes; helper spawns free | yes |
| [Discovery by lookup](#discovery-by-lookup), [discovery of a retained peer](#registry-contract-r), [binding retention](#binding-retention) | — | — | yes | — | yes: PeerRetained is a hypothesis, never a commit condition |
| [The environment statements](#environment-statements) | — | delivery and acceptance are separate commits | yes | framing kept | yes: the actual-state conditions are hypotheses; non-observation proves nothing |
| Inheritance, reconfiguration, dismantling | — | compositions of commits | yes | yes | yes |

No contract refers to a counterpart's ownership, data or program. Every condition on another executor is a hypothesis of a theorem.

## Common executor contracts

<a id="request-and-answer"></a>**Request and answer.** A request is a message written by the owner of $p$ to $h(p)$; an answer is written back over the same channel. The answer goes to whoever owns $\bar p$ when it is committed, which need not be the executor that wrote the request (Rule 5.6).

<a id="no-message-order"></a>**No message order.** $h(p)$ is a multiset and a read takes any sub-multiset (Rule 4.10, [message multisets](cem.md#message-multisets)): no FIFO order, no implicit pairing. A program that needs either encodes it itself: its own keys, or one channel per outstanding request, obtained by $\mathsf{dup}$.

<a id="endpoint-handover"></a>**Endpoint handover.** Writing a channel's name into a message transfers nothing. An endpoint changes holder only by $\mathsf{xfer}$ (Rule 5.6), committed by its owner. A program that hands over an endpoint and names it in a message does both in one commit. If the endpoint is allocated in that commit, the name is actual under $\operatorname{CanonicalNames}$ ([canonical names](cem.md#canonical-names), [name preservation](cem.md#name-preservation)).

**Orientation and provenance (used in [policy-conforming answers](#policy-conforming-answers) to [resources](#resources) and [provider](#provider) to [environments, composition and decomposition](#environments-composition-and-decomposition)).** The requester holds $c$; the executor that answers holds $\bar c$. An *end* is an endpoint in a given role: the spawn end, the handover end, the child's end.
- A write through $c$ is read through $\bar c$, and a write through $\bar c$ is read through $c$.
- $\mathsf{xfer}\ e\ \bar c$ gives $e$ to $o(c)$.
- **Provenance ([message provenance](cem.md#message-provenance), with $h=0$ in $M_0$):** an occurrence read through $\bar c$ was written through $c$ by the owner of $c$ at the time of writing, in the replayed history, and symmetrically.


### Policy-conforming answers

- **Requirement.** Standard request-driven operations (lookup, provisioning, Create, Register) respect the role's policy: an operation a role performs *as the answer to a request* was requested and accepted by its policy. In the [accepted additions](#accepted-additions) form: executes the request $\Rightarrow$ accepted the request. Nothing else: no request–answer tracking, no message origin, no authentication.
- **Policy is not authorization.** $\operatorname{Allow}$, $\operatorname{Accepts}$ and $\operatorname{Prov}$ are arbitrary developer-defined semantic policies (resources, names, anything the program decides on its view). Authentication, user identity, credentials and specific access control are SEL's.
- **Definition.**
  - **Shared answer relation.** The protocol fixes a partial function from answer messages to request messages and outcomes, $\operatorname{ans}(v)=(m,\mathit{out})$, with $\mathit{out}=\mathsf{ok}(N)$ or $\mathsf{refused}$. Its encoding is the protocol's, not Core's.
  - **Effects.** The role fixes $\operatorname{ResultOf}(m,c,N,S)$: steps $S$ of one commit that execute request $m$ received through $\bar c$ and produce $N$ (R and P below).
  - **Occurrences** are message occurrences, as in [message provenance](cem.md#message-provenance): a payload is a multiset, and one read or write may carry several messages (`MessageOccurrence`).
  - **Scope of the guarantee.** Declaring an ok-answer implies an accepted request and its effects. Effects the role performs without writing an ok-answer are not claimed to rest on any policy.
- **Executor contract** (`AnswersGrounded`), on the role's retained history, for the requests of the role's own class only: every ok-answer $\operatorname{ans}(v)=(m,\mathsf{ok}(N))$ it writes through $\bar c$ has a read occurrence of $m$ through $\bar c$, in the same commit or an earlier one, accepted by the role's policy on the view at that read, and some commit between them (inclusive) contains $S$ with $\operatorname{ResultOf}(m,c,N,S)$. A refusal needs nothing.
- **Operation scope.** The ok-answer is the role's own declaration, in its own history, that it executed a request; it is what tells a request-driven operation apart from the same steps done for the role's own purposes. Internal spawns and channel operations, self-directed work and externally initiated provisioning write no ok-answer and are unconstrained. Roles with disjoint request classes compose in one executor without constraining each other.
- **What is not required.** No assignment of distinct answers to distinct requests, no exclusive effect steps (one table update may ground two identical $\mathsf{register}$ answers), no tracking of who wrote the request or who reads the answer. The order is by commit index only; inside a commit the steps are in any legal order, so the correspondence is semantic, in the committed history, not causal.
- **Theorem ([accepted additions](#accepted-additions) shape, `answer_accepted`).** On a history satisfying the contract, an ok-answer to a request of the role's class comes from a read of that request through the same end, no later, accepted by the policy at its read.
- **Not claimed.** No request provenance, no result correspondence for the requester and no capability handover from what the requester observes: that is message origin and counterpart attribution, which Core does not need. [policy-conforming answers](#policy-conforming-answers) has no injective answer assignment and no disjoint channel operations. Handover is a fact of the role's effect steps ([discovery by lookup](#discovery-by-lookup), [counterparts and handover](#counterparts-and-handover)); composition uses the role theorems directly ([the composition unit](#the-composition-unit)). The general provenance result (`Contract/Proofs/Origin.lean`) is a consequence of the Concrete Execution Model; Core does not depend on it.
- **Witness.** Accepted-work and result fields in the Standard Programs. This is one sufficient strategy.

### Stop

- **Requirement.** One message meaning, shared by all interoperating programs, for asking an executor to end itself.
- **Definition.**
  - The protocol fixes one class $\mathsf{Stop}\subseteq C$, the same for every program that claims [the stop contract](#stop). Its meaning, shared by all of them, is: "the writer asks the receiver to end itself".
  - The encoding is fixed once by the protocol, not by each program.
  - Whether, when and how the receiver acts on it (acceptance, timing, cleanup) is the receiver's policy, a special case of its ordinary acceptance of requests.
  - There is no program obligation and no required ending state. Voluntary ending, cancellation and refusing every $\mathsf{Stop}$ are allowed.
- **Restriction.** No program may give a $\mathsf{Stop}$ message a different meaning, for example treat it as some other request. That is the whole of interoperability for stop.
- **Theorems.**
  - Holding a channel to $X$ is the capability to *send* $\mathsf{Stop}$. [message provenance](cem.md#message-provenance) identifies the writer.
  - No executor is ended by $\mathsf{Stop}$, or by anything but its own $\mathsf{term}$ owning nothing ([executor lifecycle](cem.md#lifecycle), `terminate_refused_open_view`, `ClosedObservedViewExact`).

### Resources

- Return, cleanup and close are Concrete Execution Model semantics:
  - $\mathsf{xfer}\ e\ e$ gives $e$ to $o(\bar e)$ (Rule 5.6);
  - a channel held at both ends with empty payloads can be closed (Rule 4.14);
  - a counterpart observes a return only in a view obtained by an acquisition after the returning commit, if one happens ([view advancement by own commits](distributed.md#view-advancement-by-own-commits), [the execution and external interfaces](cem.md#interfaces)).
- **Release lemma (derived, about the step).** The step $\mathsf{xfer}\ e\ e$ moves $e$ to the executor that owns $\bar e$, which already holds the other end of that channel. That step gives no executor a channel to anyone it was not already connected to.
  - It says nothing about the other steps of the same commit, which may legitimately create connections (spawn, dup and transfer of new ends).
  - It is a witness strategy, not a definition of ending.
- **Data consistency is role-specific** (clause [registry consistency clause](#registry-contract-r) of contract R, [the registry contract](#registry-contract-r)). No program is required to keep any endpoint, except what its role's interpretations designate.

### External implementation contracts

**External implementation contracts.** A program that uses external functionality is a Typed Program Model program relation with a parameter $\mathcal F$: the contract of the external functionality it uses.

$$\mathcal B_\tau[\mathcal F],\qquad \text{guarantees of the form}\quad \underbrace{H_{\mathcal F}}_{\text{external assumptions}}\ \wedge\ \underbrace{\operatorname{Conforms}_A}_{\text{programs}}\ \Longrightarrow\ G.$$

- **How $\mathcal F$ enters.** External functionality enters a local execution only as Compute and as the program's nondeterminism ([external input and boundaries](specialized.md#external-input-and-boundaries), [the execution and external interfaces](cem.md#interfaces)). Ingress chooses among the local executions $\mathcal B_\tau[\mathcal F]$ allows; egress is an external effect or committed data.
- **Where its correctness lives.** That a Worker's results lie in $\mathcal F$ is part of conformance to $\mathcal B_\tau[\mathcal F]$, so it is a hypothesis on that Worker, never a consequence of the model. Assumptions about effects outside the state (an effect happened, happened once, is idempotent) are $H_{\mathcal F}$.
- **What "external" means.** Not defined by Entelia. It need not be a separate process or server: a library the Worker runs is external in this sense.

SEL specifies each of its programs in this form ([the purpose and boundary of the library](sel.md#purpose-scope-and-boundary): initial data, accepted requests, committed effect, results, supplied capabilities, external-implementation hypotheses).

- **Why necessary.** Agents, tools, identity providers, storage and models change independently of Entelia. Guarantees must hold for any implementation meeting a contract, and must say which assumptions are the implementation's.
- **Why Core.** Core is the first model that gives particular programs ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u) to [the provisioning program](#generic-provider-the-provisioning-program)); the general form is independent of SEL, which uses it for Agent- and Tool-specific contracts.
- **Why not derived.** The Typed Program Model gives program relations but no convention for separating external functionality from them.
- **What it excludes.**
  - Core or SEL definitions of reasoning, planning, tool algorithms, authentication protocols, role models or storage;
  - any Core or SEL guarantee about external functionality itself (correct answers, goal achievement, exactly-once effects).

Every program of [the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u) to [the provisioning program](#generic-provider-the-provisioning-program) and of SEL (`sel.md`), and a Standard Program $\mathsf P[\mathcal F]$, uses this form. Effect assumptions specific to tools are in [the Tool contract](sel.md#tool).

## Provider

The Generic Provider ([the Generic Provider](#generic-provider)) and the semantic Provider contract P ([the provider contract](#provider-contract-p)), of which the Generic Provider is the standard witness.

### Generic Provider

**Policy.** As in [the provisioning program](#generic-provider-the-provisioning-program), with $G\subseteq O^\Lambda$ the provider's own endpoints that it gives access to:
$$\operatorname{Prov}(\Lambda,x,\rho,\mathit{req},s',\langle\tau,s_0\rangle,G),\qquad \rho\in O^\Lambda\sqcup\{\mathsf{ext}\},$$
together with the environment clause of [the initial environment contract](#initial-environment-the-standard-provisioning-contract). The provider's own environment, and the registry through which it was discovered, appear nowhere in its parameters.

**Provisioning commit.** One commit, with canonical names:
1. Take the request in, compute, and spawn the child with $s_0$. The provider keeps the spawn end $q$.
2. For each $k\in G$: dup across $k$, then xfer of the provider's new end over $q$.
3. For a channel request only, hand the child to the requester: dup across $q$, then xfer of the provider's new end over $\rho$. The child holds the other end, $h$.

**Transfers.** As for a registry, every xfer in a provisioning or refusal commit of this program moves an endpoint allocated earlier in the same commit. So such a commit never hands over the provider's service, request or environment endpoints, and the provider keeps every endpoint it owned before it ([provider retention](#provider-retention)). [provider retention](#provider-retention) is a property of this program, which neither returns nor closes. It is not a consequence of contract P, which lets a provider return, close or transfer its endpoints. A provider program extended with returns or ending (SEL, a concrete system) has [provider retention](#provider-retention) only for its other commits.

**Refusal.** A request the policy refuses, or whose conditions fail at the transition, is dropped by a commit that reads, computes and writes but transfers nothing.
- No ownership changes. Nothing is returned, because the requester delegated nothing to the provider ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)).
- A request not yet handled is work in the provider's state.
- A restore follows the journal.
- No liveness is claimed.

**Guarantees** (for a conforming provider; proved in Lean or recorded with their derivations, [formalization of the contracts](#formalization-of-the-contracts)).
- <a id="provider-retention"></a>**Provider retention:** as [registry retention](#registry-retention): a property of this program, recorded with its derivation ([formalization of the contracts](#formalization-of-the-contracts)), not a consequence of contract P.
- <a id="provisioned-child"></a>**Provisioned child:** `provision_connects_child` and [typed creation](specialized.md#typed-creation), generalized to a finite $G$ and to $\rho$. The child $b$ is new, $\Gamma'(b)=\{\langle\tau,s_0\rangle\}$, and $s_0\in\operatorname{Init}_\tau$.
- <a id="initial-capabilities-of-a-child"></a>**Initial capabilities of a child.** With $e$ the spawn channel, $h$ the child's end of the handover channel and $f_k$ the child's end of the access channel for $k\in G$:
  $$O'_b=\{\bar e\}\cup\{h:\rho\neq\mathsf{ext}\}\cup\{f_k:k\in G\}.$$
  The far ends are owned, at the end of the commit, as follows:
  - of $\bar e$: the provider;
  - of $h$: $o(\bar\rho)$ at the start of the commit. This is the provider itself if it owns $\bar\rho$ (a self-request; Rule 5.6 allows the self-target).
  - of $f_k$: $o(\bar k)$ at the start of the commit, possibly the provider.

  These owners do not change within the commit. The only endpoints transferred are new ones, and $\bar\rho$ and $\bar k$ existed before the commit, so neither is new. The child takes no step in the commit. The structural half, which endpoints a commit can give a new executor, needs no conformance ([initial capabilities of the provisioned child](#initial-capabilities-of-the-provisioned-child)). This extends [initial capabilities of the provisioned child](#initial-capabilities-of-the-provisioned-child) from one access endpoint to $G$ and states the self-target cases; [initial capabilities of the provisioned child](#initial-capabilities-of-the-provisioned-child)'s $a$ is $o(\bar\rho)$.

### Provider contract P

- **Requirement.**
  - Children created by policy, with exactly the policy's initial capabilities.
  - Handover to the requester.
  - A refused request produces nothing.
- **Definition.** $\operatorname{ResultOf}(\mathit{req},\rho,\{g\},S)$ holds when $S$ consists of:
  - the spawn of a child $b$ with $\langle\tau,s_0\rangle$ allowed by $\operatorname{Prov}$ for $(\mathit{req},\rho)$, with the environment clause, the provider holding the spawn end $q$;
  - for the $G$ that $\operatorname{Prov}$ chose, a dup across each $k\in G$ with the transfer of its new end over $q$;
  - if $\rho\neq\mathsf{ext}$, a dup across $q$ whose new end $g$ is transferred over $\rho$.

  And, in the commit containing $S$, the endpoints given to $b$ are exactly those of $S$: $\bar e$, $h$ and the $f_k$. "Given to $b$" is read semantically, whatever steps do it: $b$ holds $\bar e$ from the spawn, and a step gives it one more endpoint exactly when it transfers over, or dups across, an endpoint whose dual $b$ already holds (Rules 5.5, 5.6); $b$ takes no step in that commit and loses nothing. This set is computed from the commit's steps (`Provider.childHeld`), with no list of permitted paths. A description by paths, such as "transferred over $q$ or allocated across $q$", would miss $g$ before its transfer and far access ends the provider holds itself. [initial capabilities of a child](#initial-capabilities-of-a-child) is proved from it through the correspondence of `Provider.childHeld` with the actual ownership after the commit, under legality and CanonicalNames.

  Spawns that are not provisioning effects, for example a provider's own helpers, are unconstrained.
- **Restriction and why.** "Exactly" is needed for [initial capabilities of a child](#initial-capabilities-of-a-child)'s equality: without it a provider could give a child capabilities its policy did not choose. It excludes only other transfers to that child in its creating commit.
- **Theorems.** Three statements, kept apart because nothing obliges the provider to keep its ends:
  - **[Provisioned child](#provisioned-child):** $b$ is new, $\Gamma'(b)=\{\langle\tau,s_0\rangle\}$, $s_0\in\operatorname{Init}_\tau$ (`provision_connects_child`, [typed creation](specialized.md#typed-creation)). Two facts kept apart: $\operatorname{Prov}$ allowed $\langle\tau,s_0\rangle$ (contract P), and $s_0\in\operatorname{Init}_\tau$, from the provider's commit conforming with a type whose children are typed (Typed Program Model clause 4, `typed_creation_in`), not from P.
  - **[Initial capabilities of a child](#initial-capabilities-of-a-child), the exact initial set:** at the end of the creating commit, $O_b=\{\bar e\}\cup\{h:\rho\neq\mathsf{ext}\}\cup\{f_k:k\in G\}$. This follows from the contract and Rules 5.5 and 5.6: a new executor receives endpoints only over or across its spawn channel, in its creating commit, and it takes no step there.
  - **[Counterparts and handover](#counterparts-and-handover), the counterparts at the end of that commit:**
    - of $\bar e$, the owner of $q$;
    - of $h$, the owner of $g$;
    - of $f_k$, the owner of the dup's other new end.

    These are the provider, $o(\bar\rho)$ at the transfer, and $o(\bar k)$ at the dup, respectively, **if** the provider does not move $q$, $g$ or those ends later in the same commit. That condition holds for the witness. In general it is a hypothesis, since the provider's other steps are free. For $g$, "later" means every later step of the commit, effect steps included (`NoMoveAfter` after the transfer): in a self-request the provider receives $g$, and an access step with $k=q$ may transfer it on to the child, so a condition only on steps outside $S$ is not enough. For $q$ and the access ends the condition outside $S$ suffices: the steps of $S$ move only endpoints allocated in the commit, which canonical names and liveness keep apart from them.
  - **Retention after the commit:** a composition hypothesis on the provider, the requester and the child.
  - **Refusal:** an answer $\mathsf{refused}$ has no effect steps assigned, so the refused request produces no child and no endpoint for the requester. Other steps of the same commit (other requests, returns) are unaffected and unconstrained.
- **Ending.** A provider ends like any executor ([executor lifecycle](cem.md#lifecycle)). The release lemma is a witness strategy, and Core does not require a provider to stop provisioning before ending.

## Registry

The Generic Registry ([the Generic Registry](#generic-registry)) and the semantic Registry contract R ([the registry contract](#registry-contract-r)), of which the Generic Registry is the standard witness.

### Generic Registry

$\mathsf{Registry}[\operatorname{Allow},\operatorname{Prov},\mathrm{Res}]$, a Standard Program ([the Standard Program Model](#standard-program-model)).

**State.**
- The entries $D$: a list with distinct names, of endpoints the registry owns.
- The accepted work not yet done ([the Standard Program Model](#standard-program-model) [event handling](#event-handling), deferred work).
- Its RegistryRef.
- The state of its provider part ([the Generic Provider](#generic-provider)).

**Protocol.** Requests are read through any $p\in O^\Lambda$:
- $\mathsf{create}(n,k)$: provisioning by the registry's own provider part, with $\operatorname{Prov}$ ([the Generic Provider](#generic-provider), steps 1–2). Instead of handing the child to the requester, the registry keeps the spawn end $q$ and records $D(n)=q$. The child's environment is [a self environment](#initial-environment-the-standard-provisioning-contract) or [the creator's environment](#initial-environment-the-standard-provisioning-contract) ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)).
- $\mathsf{register}(n,f)$: record $D(n)=f$.
- $\mathsf{unregister}(n)$: remove the entry. The endpoint stays owned ([executor lifecycle](cem.md#lifecycle)).
- $\mathsf{lookup}(n)$, which is discover and bind in one: if $D(n)=q$, connect the owner of $\bar p$ to the current owner of $\bar q$ ([composition by programs](cem.md#composition)). This is a dup across $q$, then an xfer of the registry's new end over $p$.

**Registry and provider roles together.** A registry may also accept ordinary provisioning requests for its provider part. The three kinds of creation differ only in what is done with the child:

| Request | Read | The child afterwards |
|---|---|---|
| registry Create | through $p$, accepted by $\operatorname{Allow}$ | registered: the registry keeps the spawn end and records $D(n)=q$ |
| ordinary provisioning | through $p$ ([the Generic Provider](#generic-provider), $\rho=p$) | handed over to the owner of $\bar\rho$; not registered |
| external provisioning | as external input ([the Generic Provider](#generic-provider), $\rho=\mathsf{ext}$) | reached through the External API if the deployment exposes it; not registered unless the policy also records it |

A registry need not register what it creates. The Session Provider ([the Session Provider](sel.md#session-provider-and-a-realizable-initialization)) uses external provisioning with no new mechanism.

**Initialization.** An initial state $x_0$ of a registry type satisfies $\operatorname{RInit}$:
- the names of $D_0$ are distinct, and $\operatorname{ran}(D_0)\cap\mathrm{Res}(x_0)=\varnothing$ (local, on $x_0$);
- every endpoint of $D_0$ is owned by the registry once it exists: in $M_0$, $\operatorname{ran}(D_0)\subseteq O_r$; for a registry created at run time, $\operatorname{ran}(D_0)\subseteq O'_b$, the endpoints the creating commit gives it ([initial capabilities of a child](#initial-capabilities-of-a-child)). Names of channels allocated in that commit are actual only under CanonicalNames.

The empty table is the special case. A Session's registry ([Session and User executor](sel.md#session-and-the-user-executor)) is created with a non-empty table of its access ends.

**Parameters.**
- $\operatorname{Allow}(\Lambda,x,p,\mathit{req})$: which requests the registry accepts, through which endpoint, on its view and state.
- $\operatorname{Prov}$: the creation policy of its provider part.
- $\mathrm{Res}(x)$: endpoints never registered. These are its configuration endpoints and its environment endpoint. $\mathrm{Res}$ may depend on the state. Every edge that changes it keeps $\operatorname{ran}(D)\cap\mathrm{Res}(x)=\varnothing$: an edge that adds an endpoint to $\mathrm{Res}$ requires that it is not an entry (for example, accepting an environment $d\notin\operatorname{ran}D$, [the initial environment contract](#initial-environment-the-standard-provisioning-contract)).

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
- $\operatorname{Allow}_r$ is [configuration through the User channel](#configuration-through-the-user-channel).
- $\operatorname{Prov}_r(\mathsf{create}(n,k))=\langle\tau_k,\operatorname{init}(k)\rangle$, with no access endpoints.
- $\mathrm{Res}=\{e_0^-\}$ is the register condition $f\neq e_0^-$ of [execution paths of the Root program](#execution-paths-of-the-root-program).
- [Execution paths of the Root program](#execution-paths-of-the-root-program) is exactly this instance. In Root, Register is done by the handler, so its conditions are evaluated at intake, which is also when it executes.
- **Root and [the Root program](#root-the-program-of-the-bootstrap-run).** [the Root program](#root-the-program-of-the-bootstrap-run) is the concrete Root program of the bootstrap run `BootstrapRun`. It does not ask $\operatorname{init}(k)$ to record a RegistryRef; its theorems and `BootstrapRun` hold as stated. The Root instance of [the Generic Registry](#generic-registry) adds the [the initial environment contract](#initial-environment-the-standard-provisioning-contract) clause for [the creator's environment](#initial-environment-the-standard-provisioning-contract): when $\tau_k$ uses a registry, $\operatorname{init}(k)$ records $\mathsf{Endpoint}$ of the child's spawn end. No theorem about `rootProgram` ([the Root program](#root-the-program-of-the-bootstrap-run)) is read as establishing this clause.

**Guarantees** (proved in Lean or recorded with their derivations, [formalization of the contracts](#formalization-of-the-contracts)), for a registry executor $r$ that conforms in a Concrete Execution Model run with canonical names, from the commit that creates it or from $M_0$. Restores are included.
- <a id="registry-ownership-consistency"></a>**Registry ownership consistency:** $\operatorname{ran}(D_r)\subseteq O_r$. **Hypotheses:** $r$'s initial state satisfies $\operatorname{RInit}$, and the creating commit establishes it, that is, every initial entry is among the endpoints that commit gives $r$ (for $M_0$: owned in $M_0$). The registry's own conformance afterwards does not give this; it is a hypothesis on the creating commit (a conforming creator).
  - Before $r$ exists, it holds vacuously.
  - At creation, it holds by $\operatorname{RInit}$: every initial entry is among the endpoints the creating commit gives the registry.
  - It is kept by $r$'s commits, and by others' commits, which cannot take $r$'s endpoints (Theorem 5.10).
  - A restore to a prefix before the creation removes $r$.
  - This extends Concrete Execution Model's `registry_entries_owned` (stated for an executor of $M_0$) through the creation identities.
- <a id="registry-retention"></a>**Registry retention:** $r$ owns, after each of its commits, every endpoint it owned before that commit. It follows from the transfer property and Theorem 5.10. It is a property of this program, recorded with its derivation ([formalization of the contracts](#formalization-of-the-contracts)), not a consequence of contract R, which lets a registry return, close or transfer any non-designated endpoint.
  - **Scope.** [registry retention](#registry-retention) is a property of commits that conform to the Generic Registry contract. A program that extends the contract, for example with an ending path that gives endpoints away (for instance a lifecycle extension that ends a registry), has [registry retention](#registry-retention) only for the commits outside that extension. Such an extension is not part of Core.
  - In particular, $r$ keeps $\mathrm{Res}$, its entries and the far ends of all its client channels, and no endpoint of $\mathrm{Res}$ is ever an entry.
  - For Root this is `root_configuration_endpoint`.
  - A consequence: a registry running this program never ends while it owns an endpoint ([executor lifecycle](cem.md#lifecycle)). Ending, return and cleanup are permitted by contract R (removals are free; non-designated endpoints may be returned or closed) and are built by programs that extend this one (SEL, a concrete system). Core's standard program does not implement them.
- <a id="registry-local-invariant"></a>**Registry local invariant:** the names of $D_r$ are distinct, and $\operatorname{ran}(D_r)\cap\mathrm{Res}(x_r)=\varnothing$. Both hold by $\operatorname{RInit}$ and are kept by every edge ([the Standard Program Model](#standard-program-model) [program invariant preservation](#program-invariant-preservation)). Ownership consistency ([registry ownership consistency](#registry-ownership-consistency)), exclusion of reserved endpoints (here) and retention ([registry retention](#registry-retention)) are three separate statements. This generalizes `root_names_unique`. Different registries are separate tables, so the same name in two registries is unrelated (local names).
- <a id="accepted-additions"></a>**Accepted additions.**: over $r$'s history, every change of $D_r$ is made by an edge for a request that a handler took in through some $p$, with $\operatorname{Allow}$ true at that point. This is a property of the chain of edges ([the Standard Program Model](#standard-program-model) [program transition integrity](#program-transition-integrity)), not of one edge.
  - For Root, with $p=e_0^-$ and [the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)'s provenance (`request_provenance`), it gives admin-only configuration.
- <a id="discovery-by-lookup"></a>**Discovery by lookup.**: suppose a commit of $r$ executes the lookup transition for work $(n,p)$ with $D_r(n)=q$. Then after the commit, the owner of $\bar p$ at the commit holds an endpoint whose dual is owned by the owner of $\bar q$ at the commit.
  - If either owner is $r$ itself, the statement still holds as written: a self-target is allowed (Rules 5.5, 5.6).
- <a id="binding-retention"></a>**Binding retention.**: suppose $b$ owns $\bar f$ when $D_r(n)=f$ is recorded, and $b$'s program never transfers $\bar f$. Then $\bar f$ stays $b$'s for as long as the entry stays (`owner_kept_along_segment`).
  - That $b$ is the service the administrator meant is outside the model ($H_{admin}$).
  - Core claims no unconditional service binding ([the Root program](#root-the-program-of-the-bootstrap-run)): binding retention is [binding retention](#binding-retention), conditional on the service keeping its end.

### Registry contract R

- **Requirement.**
  - Entries are endpoints the registry owns.
  - Names are local and unique.
  - Additions come only from accepted requests.
  - A lookup gives the requester a fresh, independent channel to the entry's actual counterpart.
  - Children are created by policy.
- **Definition.** Interpretations $\operatorname{ent}$ and $\mathrm{Res}$, and the registry's policies $\operatorname{Allow}$ and $\operatorname{Prov}$:
  1. **Consistency**, in every commit: if $\operatorname{ran}(\operatorname{ent})\cup\mathrm{Res}\subseteq O^\Lambda$, then $\operatorname{ran}(\operatorname{ent})\cup\mathrm{Res}\subseteq O^{\Lambda'}$, on the local view and its local names. Distinct names and $\operatorname{ran}(\operatorname{ent})\cap\mathrm{Res}=\varnothing$ are kept. $\operatorname{RInit}$ holds of the initial state.
  2. **Additions**, on the registry's history and its *committed* tables (the data at commit boundaries, which is what other executors observe; data inside a commit is free). An entry added by a commit is assigned, injectively, an accepted request, read with $\operatorname{Allow}$ true at that read (an accepted registration request is a request for one operation, not a permanent authorization, so re-registering after an unregister needs another accepted request; Register may still introduce aliases, and several requests may share a computation):
     - $\mathsf{create}(n,k)$: a spawn with an initial state allowed by $\operatorname{Prov}$ ([a self environment](#initial-environment-the-standard-provisioning-contract) or [the creator's environment](#initial-environment-the-standard-provisioning-contract)), and the entry is its spawn end; different Creates share no channel operation (distinct Creates establish distinct creations; one executor under several names is Register's job);
     - $\mathsf{register}(n,f)$: at the end of the adding commit, $f\in O^{\Lambda'}$ and $f\notin\mathrm{Res}$.

     $n\notin\operatorname{dom}$ is a condition of the Generic Registry witness ([the Generic Registry](#generic-registry)), not of the contract: $\operatorname{ent}$ is a function, so names stay distinct, and one commit may unregister and register a name together.

     Removals are free: unregister, cleanup or ending, as the registry's policy decides.

     **Ok-answers are executed requests**, on the committed table of the effect commit: $\mathsf{ok}$ to $\mathsf{create}(n,k)$ means its provisioning steps and that the commit adds $(n,q)$, $q$ the spawn end; to $\mathsf{register}(n,f)$, that the commit adds $(n,f)$ with $f$ owned and not reserved at its end; to $\mathsf{unregister}(n)$, that $n$ has no entry at its end. Register and Unregister have no effect steps of their own, so one computation may apply several and they may be answered together. Accepted work whose conditions fail is refused or not answered.
  3. **Lookup is fresh binding.** $\operatorname{ResultOf}(\mathsf{lookup}(n),c,\{g\},S)$ holds when $S$ consists of a dup across $q$, with $(n,q)$ an entry of a committed table of that commit (at its start or at its end), and the transfer of its new end $g$ over $\bar c$. An entry that exists only inside a commit is not registry state. If one commit changes $D(n)$ from $q_1$ to $q_2$, a lookup of $n$ in that commit may bind to either; which one is the program's choice, and Core claims no ordering between a lookup and a change in the same commit. A connection through an entry that exists only inside a commit is legal the Concrete Execution Model, but it is not this contract's lookup.
     - **Why fresh binding is part of the contract.** Discovery alone could be provided otherwise, for example by handing over an existing endpoint. Core's lookup is defined as fresh binding for two reasons:
       - the registration stays usable for any number of binds, since the entry is never handed away;
       - each requester's channel is independent of every other requester's, so one client transferring or closing its channel affects no other.
     - A program may offer other access protocols. They are not Core's lookup.
     - No condition is put on whether $\bar q$ is the registry's own, or on other dups across entries: the registry may use its services as a client.
- **Restrictions and why.**
  - (1) [registry ownership consistency](#registry-ownership-consistency) is false without it: a dangling entry.
  - (2) [accepted additions](#accepted-additions) is false without it: unrequested entries.
  - (3) is the fresh-binding contract above.
  - What they exclude: dangling active entries, unrequested entries, and lookup answers that are not fresh bindings across the entry. The registry may return, close or transfer any non-designated endpoint at any time.
- **Theorems.**
  - **[Registry ownership consistency](#registry-ownership-consistency) over the whole lifecycle**, for registries created at run time. From RInit established by the creating commit, (1), and Theorem 5.10, with **CanonicalNames for the registry's commits** as a hypothesis. Without it the realization may rename the commit's allocations, and names in the registry's data need not be actual ([canonical names](cem.md#canonical-names), `rpath_id_of_canonical`). Core does not make CanonicalNames a conformance condition.
  - **[Registry local invariant](#registry-local-invariant).**
  - **[Accepted additions](#accepted-additions) (additions only):** every entry added was requested through some $p$ and accepted by $\operatorname{Allow}$ at its read.
    - Removals are free, so admin-only *configuration* in general, removals included, is not derived from this contract.
    - It remains a property of the Root witness: `root_admin_only_configuration` and `request_provenance`, with [the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)'s provenance.
  - **[Discovery by lookup](#discovery-by-lookup):** a lookup connects the owner of $c$ at the commit to the owner of $\bar q$ at the dup (`lookup_connects_requester`), by a channel allocated in that commit. If that owner is the registry (a deliberate self-channel, or a returned service end), the statement is the same.
  - **[Discovery of a retained peer](#registry-contract-r) (conditional):** if the service $P$ owns $\bar q$ from the registration through the lookup's dup (PeerRetained, a hypothesis on $P$, given for example by [binding retention](#binding-retention)), the requester is connected to $P$. When it fails, the lookup is still legal and [discovery by lookup](#discovery-by-lookup) describes it.
  - **[Binding retention](#binding-retention):** as in [the Generic Registry](#generic-registry).
  - **Retention, derived:** the registry keeps its entries and $\mathrm{Res}$ while they are designated. Other endpoints it may return, close or transfer. Persistent access for its clients is a hypothesis on it ([environment retention](#environment-statements)).
- **Witness.** The [the Generic Registry](#generic-registry) program, with answers and cleanup of returned entries. Root is an instance; its commits never give anything away, so [registry retention](#registry-retention) holds for it.

## Environments, composition and decomposition

### Roles, environments and four independent relations

**Roles.**
- **Registry:** a program that keeps a table of entries $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, endpoints it owns. It connects requesters to them ([the Generic Registry](#generic-registry)).
- **Provider:** a program that creates executors and hands them to their requesters ([the Generic Provider](#generic-provider)).
  - A registry's Create is provisioning, so a registry also plays the provider role, for the executors it creates.
  - A registry may also register providers it obtained elsewhere, through the register path.
- **Leaf:** any other program. Core gives it no contract beyond its initial environment ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)).

**Environment of a program.** The registry it uses, recorded in its own private data:
$$\mathrm{RegistryRef}=\mathsf{Self}\ \mid\ \mathsf{Endpoint}(e)\ \mid\ \mathsf{Pending}(h).$$
This is a representation in program data (part of $S$, [the Standard Program Model](#standard-program-model)), not a machine relation.
- $\mathsf{Endpoint}(e)$: "send lookups through my endpoint $e$".
- $\mathsf{Self}$, for a registry only: "look up in my own table". No channel to itself is needed, and no lookup message is sent.
- $\mathsf{Pending}(h)$: "my environment is the endpoint my requester delivers over my endpoint $h$" ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)).

**Notation only.** $\mathsf{reg}(a)$ is the registry that $a$'s RegistryRef designates. It is used below to explain, and is not a definition, an invariant or an Engine relation.
- A registry with $\mathsf{reg}(r)=r$ is **independent**, and any registry may be independent.
- Root is the independent registry of the initial configuration ([bootstrap](#bootstrap-the-actual-systems-initial-configuration)).

**Four independent relations.** Each can be chosen without the others:

| Relation | Question | Set by |
|---|---|---|
| creation | who spawned $b$ | the provider's commit |
| registration | in which registries $b$ is reachable by name | entries of registries |
| provisioning | who received a channel to $b$ | the handover ([the Generic Provider](#generic-provider) step 3) |
| environment | which registry $b$ uses | $b$'s RegistryRef ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)) |

An optional upstream registry for delegated lookup is a fifth, and is not included ([what is not included](#not-included)).

### Initial environment: the standard provisioning contract

**Environment clause.** Standard provisioning, whether by a provider or by a registry's Create, assigns the child a valid RegistryRef in $s_0$, one of the following:

| Case | RegistryRef in $s_0$ | Environment endpoint | Available |
|---|---|---|---|
| [A self environment](#initial-environment-the-standard-provisioning-contract) | $\mathsf{Self}$ | none | at creation; only if $\tau$ is a registry program |
| [The creator's environment](#initial-environment-the-standard-provisioning-contract), registry Create | $\mathsf{Endpoint}(\bar e)$, the child's spawn end | the creating registry holds $e$ and registers it | at creation |

Registry Create chooses, by its policy and the child's type, [a self environment](#initial-environment-the-standard-provisioning-contract) (an independent registry) or [the creator's environment](#initial-environment-the-standard-provisioning-contract) (a child that uses the creating registry).
| [A provider's environment](#initial-environment-the-standard-provisioning-contract), provider access | $\mathsf{Endpoint}(f_k)$ for some $k\in G$ | the dup across $k$; its far end is $o(\bar k)$ | at creation |
| [A requester's choice of environment](#initial-environment-the-standard-provisioning-contract), requester's choice | $\mathsf{Pending}(h)$, $h$ the child's handover end | the endpoint the requester delivers over $h$ | after the requester's delivery commit; channel requests only |

- If the type uses no registry, the clause is void for it.
- An external request has no requester to deliver an environment, so it uses [a self environment](#initial-environment-the-standard-provisioning-contract), [the creator's environment](#initial-environment-the-standard-provisioning-contract) or [a provider's environment](#initial-environment-the-standard-provisioning-contract), as the provider's policy decides.
- Names of channels allocated in the creating commit ($\bar e$, $h$, $f_k$) are actual in $s_0$ only under CanonicalNames ([canonical names](cem.md#canonical-names), [name preservation](cem.md#name-preservation)).

**[A requester's choice of environment](#initial-environment-the-standard-provisioning-contract) delivery.** One commit of the requester $A$, which holds the handover end $g=\bar h$. $A$ chooses which registry $B$ will use and gives $B$ an endpoint into it. Delivery is the requester's choice, so the provider has no part in it.

| Choice | When | Steps of $A$'s commit | $\mathsf{reg}(B)$ |
|---|---|---|---|
| **inheritance** (the default of the standard requester protocol) | $A$ has $\mathsf{Endpoint}(r_A)$ | dup across $r_A$, which sends the second new end to $o(\bar r_A)$ (Rule 5.5); xfer of $A$'s new end $d$ over $g$; write $\mathsf{env}(d)$ on $g$ | $\mathsf{reg}(A)$ |
| **inheritance from a Self registry** | $A$ has $\mathsf{Self}$ | dup across $g$, which gives $B$ the new end $d$ directly; write $\mathsf{env}(d)$ on $g$ | $A=\mathsf{reg}(A)$ |
| **framing** | $A$ is a registry, whatever its own RegistryRef | as in the previous row: dup across $g$, write $\mathsf{env}(d)$ | $A$, a new local environment even if $\mathsf{reg}(A)\neq A$ |
| **substitution** | $A$ holds an endpoint $r'$ into another registry $R'$ | as inheritance, with $r'$ in place of $r_A$ | $R'$ |

- All four use only dup, xfer and write.
- The name $d$ in the message is actual under CanonicalNames.
- A conforming requester writes exactly one $\mathsf{env}$ message on $g$. This matters because payloads are unordered multisets ([no message order](#no-message-order)): with two messages pending, the child could read either.

**The child's side: Pending, delivery and readiness.** This is a clause of every type that uses a registry and may be created with $\mathsf{Pending}$.
- **Acceptance**, judged on each commit's committed result. A commit that starts in $\mathsf{Pending}(h)$ ends in $\mathsf{Pending}(h)$, or in $\mathsf{Endpoint}(d)$ where it read an occurrence of $\mathsf{env}(d)$ through $h$ and, at its end, $d\in O^{\Lambda'}$ and $d$ is not an entry; if the type is a registry, $d\in\mathrm{Res}$ at its end. A commit that starts in $\mathsf{Endpoint}(d)$ and reads an $\mathsf{env}$ message ends in $\mathsf{Endpoint}(d)$. Data inside a commit is free (Typed Program Model keeps the type only at commit boundaries).
- **Pending is committed program state**, and nothing more: a pending program may take any legal step. Keeping the environment after acceptance is a composition hypothesis ([environment statements](#environment-statements)), not a contract.
- **Rest.** A pending program waits for a channel message, so it may rest ([executability](execution.md#executable)): the delivery changes its context. A program that also waits for external input keeps the rule that it does not rest while doing so ([the execution and external interfaces](cem.md#interfaces)).
- **No liveness.** Nothing guarantees that a requester delivers, or that a child accepts. A child may stay pending forever.

Four facts hold at four different commits:

| Fact | Holds from |
|---|---|
| $B$ exists | the provider's spawn commit |
| $A$ has access to $B$ | the same commit (handover, [initial capabilities of a child](#initial-capabilities-of-a-child)) |
| $B$ owns its environment endpoint $d$ | $A$'s delivery commit |
| $B$ is ready: RegistryRef $=\mathsf{Endpoint}(d)$ | the commit of $B$ whose expansion contains the acceptance handler |

A restore to a journal prefix gives exactly the fact that prefix contains: no $B$, $B$ pending, $B$ pending and owning $d$, or $B$ ready. Each of the three later states is a committed state of $B$'s program ([the Standard Program Model](#standard-program-model) [program recovery](#program-recovery)).

**EnvironmentAccess.** Three statements, each with its own hypotheses.
1. **Structural access.**
   - For [the creator's environment](#initial-environment-the-standard-provisioning-contract) and [a provider's environment](#initial-environment-the-standard-provisioning-contract), the child owns its environment endpoint after the creating commit ([initial capabilities of a child](#initial-capabilities-of-a-child)).
   - For [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract), it owns $d$ after the delivery commit: by Rule 5.6, or by Rule 5.5 in the Self and framing rows.
   - Only the conformance of the committing executor is needed.
2. **Initialization and provenance.**
   - For [a self environment](#initial-environment-the-standard-provisioning-contract), [the creator's environment](#initial-environment-the-standard-provisioning-contract) and [a provider's environment](#initial-environment-the-standard-provisioning-contract), $s_0$ records RegistryRef (the environment clause of $\operatorname{Prov}$).
   - For [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract), when $B$ accepts $\mathsf{env}(d)$, that message occurrence was written at $g$ by $g$'s owner at the time of writing ([message provenance](cem.md#message-provenance)).
   - [Message provenance](cem.md#message-provenance) alone does not make that writer the original requester, nor make $d$ the right endpoint. Hypotheses:
     - (H1) $A$ holds $g$ from the handover commit until its delivery commit, and does not transfer $g$ before delivering;
     - (H2) $A$'s delivery commit is a conforming [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) execution, and its $\mathsf{env}$ message is the only $\mathsf{env}$ occurrence written at $g$ from the allocation of the handover channel until $B$'s acceptance: none in the provisioning commit, and none in $A$'s other commits up to the acceptance, in $A$'s history retained at the acceptance. Uniqueness only until delivery would not do: a later $\mathsf{env}$ written before acceptance could be read first, since payloads are unordered;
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
     - $R$ keeps $\bar d$: by [registry retention](#registry-retention) within its scope, since others cannot take its endpoints (Theorem 5.10).
   - **Under restore.** Restores are judged on the retained journal prefix: persistent access holds after a restore exactly when the three conditions hold in the state that prefix replays. A prefix containing the acceptance and the retention gives it back. A prefix before delivery gives $B$ pending again, or no $B$.
   - **Inheritance along provisioning.** If $A$'s environment is correct and H1–H3 hold, $B$'s is correct; by induction this extends to every executor in a chain of standard provisioning. The base cases are:
     - independent registries ([a self environment](#initial-environment-the-standard-provisioning-contract));
     - [The creator's environment](#initial-environment-the-standard-provisioning-contract): the creating registry keeps $e$ ([registry retention](#registry-retention));
     - [A provider's environment](#initial-environment-the-standard-provisioning-contract): $o(\bar k)$ is a conforming registry.

**Composition guarantees** (named in [guarantees of composition](#guarantees-of-core)). Each holds under the hypotheses above.
- **Environment inheritance.** A standard request with the default delivery gives $\mathsf{reg}(B)=\mathsf{reg}(A)$ once $B$ is ready.
- **Environment construction (framing).** Creating a registry creates a new environment, by [a self environment](#initial-environment-the-standard-provisioning-contract) or by any registry's Create. That registry's children get it by the framing row. A registry may frame its children in itself even while it uses another registry. Framing fixes which names a program resolves and which capabilities it is offered. It does not, by itself, isolate programs or make lifecycles depend on each other.
- **Provider independence** (for [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) only). In [the first three environment cases](#initial-environment-the-standard-provisioning-contract) the creation policy decides the environment: the provider's policy for [a self environment](#initial-environment-the-standard-provisioning-contract) and [a provider's environment](#initial-environment-the-standard-provisioning-contract), the creating registry for [the creator's environment](#initial-environment-the-standard-provisioning-contract). For requester-chosen delivery ([a requester's choice of environment](#initial-environment-the-standard-provisioning-contract)), no provisioning commit writes or transfers anything that determines $B$'s environment: $s_0$ says only $\mathsf{Pending}(h)$, and the delivery is $A$'s. This is a statement about roles, not identities: if the requester and the provider are the same executor (a self-request), the delivery is still the requester's step, a separate commit from the provisioning. So $\mathsf{reg}(B)$ does not depend on the provider's environment or on where the provider is registered. The same provider serves children in different environments.

### Environment statements

1. **Historical delivery correctness** ([the initial environment contract](#initial-environment-the-standard-provisioning-contract) EnvironmentAccess 3). Under H1–H3, if at $A$'s delivery commit, in the actual state, $o(\bar r_A)=R$ (or $o(\bar r')=R'$; $A$ for framing), then right after that commit $o(\bar d)$ is that registry.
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

### Fixed point: a registry using itself

A registry $R$ with RegistryRef $=\mathsf{Self}$ obtains $B$ from a provider $P$ with environment $R$:
1. Lookup at itself is a read of its own table: no message.
2. $R$ requests $B$ from $P$ over its channel $p$, with $o(\bar p)=P$; $P$ provisions with $\mathsf{Pending}(h)$ and hands $B$ to $R$.
3. $R$ dups across its handover end $g$, so $B$ receives a channel to $R$ directly, and $R$ writes $\mathsf{env}(d)$.

There is no channel from $R$ to itself and no new primitive.
- When $R$ creates $B$ itself (Create, [the creator's environment](#initial-environment-the-standard-provisioning-contract)), the spawn channel already connects them.
- A registry created at run time may be independent ($\mathsf{reg}(r)=r$) or use another registry.
- It may be registered in any registry, or in none, in any combination. Not being registered anywhere does not by itself make it unreachable: reachability is who holds channels to it.

### The composition unit

An executor $A$ with environment $R$ obtains $B$ in environment $R$:

| Step | Executor | What happens | Basis |
|---|---|---|---|
| 1. discover and bind | $A\to R$ | lookup of a provider's name; $R$ connects $A$ to $P$ | [discovery by lookup](#discovery-by-lookup) |
| 2. provision | $A\to P\to B$ | request; $P$ spawns $B$ with $\mathsf{Pending}(h)$ | [provisioned child](#provisioned-child), [initial capabilities of a child](#initial-capabilities-of-a-child) |
| 3. handover | $P\to A$ | $A$ receives $g$, with $o(\bar g)=B$ | [initial capabilities of a child](#initial-capabilities-of-a-child) |
| 4. deliver | $A\to B$ | $A$ gives $B$ an endpoint into $R$ (inheritance), or into itself if $A$ is a registry (framing) | [the initial environment contract](#initial-environment-the-standard-provisioning-contract) [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) |
| 5. accept | $B$ | $B$ records its environment: ready | [the initial environment contract](#initial-environment-the-standard-provisioning-contract), the child's side |
| 6. execute | $B\leftrightarrow R$, $A\leftrightarrow B$ | $B$ looks up through $d$; $A$ and $B$ interact | EnvironmentAccess, [executor lifecycle](cem.md#lifecycle) |

Each step is a commit of one executor. The steps of different executors are separated by release and acquire ([the execution and external interfaces](cem.md#interfaces)). $B$ may itself be a registry or a provider, so the unit applies recursively.

### Derived system properties

- **Reconfiguration.** Unregistering $n$ and registering $q_2$:
  - changes no existing connection ([executor lifecycle](cem.md#lifecycle));
  - later lookups of $n$ connect to $o(\bar q_2)$ ([discovery by lookup](#discovery-by-lookup));
  - the old service runs or ends independently.
  - The two services are distinct executors with distinct creation identities. The registry name identifies neither.
  - No atomic replacement is claimed.
- **Creation independence** (unconditional, [executor lifecycle](cem.md#lifecycle)). **Environment retention** (conditional, [environment retention](#environment-statements)). If the ending executor is $\operatorname{reg}(B)$, $B$'s access ends.
- **Graceful dismantling.** Suppose every counterpart returns its end, the registry does not give the returned ends away, and an acquisition by the registry happens after the last return. Then that view contains every channel at both ends. It may drain and close them once the payloads are empty, and then commit $\mathsf{term}$ from a closed view in a fresh activation ([executor lifecycle](cem.md#lifecycle), [completeness of closed views](distributed.md#completeness-of-closed-views)). Nothing guarantees that the acquisition happens, or any eventual observation or cleanup. This is safety only.
- **Administration.** It is ordinary interaction: an executor holding a channel to $X$ sends requests or $\mathsf{Stop}$, and $X$'s policies decide. Administrability is a property of a particular composition, provable for it. The User–Root configuration ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u), [the Root program](#root-the-program-of-the-bootstrap-run)) is a witness with its proofs.

### Why delegation is after handover, not through the provider

An alternative would have the requester transfer an environment endpoint $d$ to the provider with the request, and the provider pass it on ($G_{\mathrm{xfer}}$).

**Its defect.** A provider cannot observe which endpoints arrived with which message. "Named in the request, owned, not reserved" is only an eligible endpoint, not delegation provenance. A non-conforming requester could therefore name an endpoint of the provider's other clients, for example the new end of a lookup connection not yet read, and have it handed to a child. That is a safety problem for third parties, and conditional guarantees cannot remove it.

**Its costs.** It would need:
- a definition of $\operatorname{Deleg}$;
- the residual case;
- disposition of unused delegated endpoints on success;
- returning endpoints on refusal, with its self-target conditions.

**Delivery after handover** removes all of these:
- The provider transfers only endpoints it allocates in the same commit ([provider retention](#provider-retention)). It cannot be made to give away anything.
- A requester can only give away its own endpoints.
- The provider is structurally irrelevant to the environment.

**The price.** For a requester-chosen environment ([a requester's choice of environment](#initial-environment-the-standard-provisioning-contract)), the environment is available one delivery commit after creation, not at creation, and nothing guarantees that the requester delivers it (no liveness). A child pending its environment rests. [the creator's environment](#initial-environment-the-standard-provisioning-contract) and [a provider's environment](#initial-environment-the-standard-provisioning-contract) give an environment at creation.

The provider-mediated form remains expressible as an ordinary program, but it is not the standard contract.

## Bootstrap: the actual system's initial configuration

The conditions every Concrete Execution Model initial configuration meets are [initial configuration](cem.md#initial-configuration); this is the actual system's choice among them.

**Configuration.** Two ordinary executors, the user executor $u$ and Root $r$, connected by one initially empty channel $e_0$:

$$A_0=\{u,r\},\qquad L_0=\{e_0\},\qquad o_0(e_0^+)=u,\ o_0(e_0^-)=r,\qquad h_0(e_0^\pm)=0,$$
$$\Gamma_0(u)=\{\langle\tau_u,s_u\rangle\},\ s_u\in\operatorname{Init}_{\tau_u};\qquad \Gamma_0(r)=\{\langle\tau_r,s_r\rangle\},\ s_r\in\operatorname{Init}_{\tau_r}.$$

The types and programs of $u$ and $r$ are parameters. The External API initially exposes only $u$ ([the execution and external interfaces](cem.md#interfaces)). The Distributed Execution Model state is $\operatorname{dinit}(M_0)$: no right is issued, and the first acquire of $u$ by the User Worker is an ordinary acquire. System initialization is therefore not a transition: it is the choice of the Typed Program Model's initial state. Root is special only in being there at the start and reachable from $u$; [the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u) gives the User's program, and Root's is the Generic Registry of [the Generic Registry](#generic-registry), of which Root is the initial instance ([the Root program](#root-the-program-of-the-bootstrap-run) is the concrete Root program of the bootstrap run; [concrete programs](cem.md#concrete-programs) gives witness programs).

- **Why necessary.** The outside world owns no endpoint ([the execution and external interfaces](cem.md#interfaces)), so something must be exposed. Exposing $u$ rather than Root keeps the user-facing boundary hypotheses ([external input and boundaries](specialized.md#external-input-and-boundaries)) off Root and every program that does not itself interact with the outside world.
- **Why Core.** The initial state of the actual system is Core's decision.
- **Why not derived.** The Typed Program Model takes $M_0$ as given.
- **What it excludes.** A Root that handles external input itself, in the actual system's configuration. The general conditions of [initial configuration](cem.md#initial-configuration) still allow other configurations, and [refinement to distributed execution](cem.md#refinement-to-distributed-execution) to [stability and preservation of types](cem.md#stability-and-preservation-of-types) hold for all of them.

**Root is not the Engine (derived; a clarification, not a definition).** Root is not an abstraction, representation, proxy or logical interface of the Engine. It is an ordinary executor, executed by an ordinary Worker under exactly the same Engine–Worker contract as every other executor: acquire, observe, commit, release, revoke, restore.

- **Everything Root does is program execution.** Creation, registration, discovery, connection and the interactions that lead to termination are local executions built from existing steps (spawn, dup, xfer, read, write, compute) and channels ([composition by programs](cem.md#composition)). The Engine does not distinguish Root's commits from any other executor's.
- **The Engine does not depend on Root.** It is independent of Root's existence, identity, type, program and lifecycle. Root's Worker can fail while the Engine runs on, be replaced by another Worker, and have its right revoked. Root can end under the ordinary conditions ([executor lifecycle](cem.md#lifecycle)), and its ending ends neither the Engine nor any other executor.
- **Placement has no semantic significance.** An implementation may run Root's Worker in the Engine's process or elsewhere. Colocation may make physical failures coincide. It grants no privilege, and the semantics are the same either way.
- **Planes.** Root belongs to the logical interaction plane, not to the Engine's execution control plane.
- **Nothing is added for Root.** No special execution right, direct state access, management operation or privileged Engine interface.

Root's only distinction is that, in the initial configuration, it is connected to $u$ ([bootstrap](#bootstrap-the-actual-systems-initial-configuration)).

**$u$ is the entry point, not the only boundary.** Two things are kept apart:
- *the system's initial external entry point:* the user executor $u$, the only executor the External API exposes at the start ([bootstrap](#bootstrap-the-actual-systems-initial-configuration));
- *external interaction of any executor:* any executor's program may take external input or perform external effects, such as a Model executor calling an LLM API or a Tool executor calling an external service. Each does so under its own [external input and boundaries](specialized.md#external-input-and-boundaries) contract, with the hypotheses on its own Worker, under the ingress, egress, acknowledgement and restore rules of [the execution and external interfaces](cem.md#interfaces).

$u$ does not monopolize external interaction. A guarantee about a program that interacts with the outside world states that program's [external input and boundaries](specialized.md#external-input-and-boundaries) hypotheses; a guarantee about a program that does not (such as the registry of [concrete programs](cem.md#concrete-programs)) needs none.

**The user executor.** The actual system represents the outside world inside the model by an ordinary executor $u$ ([bootstrap](#bootstrap-the-actual-systems-initial-configuration)). Its Worker serves the External API: it turns external input into $u$'s local executions, commits them, and writes requests to channels. Every interaction after that commit is the Typed Program Model: other executors see only channel messages from $u$. So the user-facing boundary hypotheses ([external input and boundaries](specialized.md#external-input-and-boundaries)) concern only $u$'s Worker, and Root's guarantees do not depend on the outside world. $u$'s right is an ordinary right: acquired, released, revoked and lost on restore like any other, and acquired again by the ordinary Distributed Execution Model acquire. While held, no other Worker can execute $u$ (exclusive execution), and no other executor can change $u$'s private data (Theorem 5.10).

## Guarantees

### Guarantees [the guarantees of the common model](#guarantees-c-1c-7)

The guarantees of the bootstrap programs; [guarantees of composition](#guarantees-of-core) and [guarantee map of the contracts](#guarantee-map-of-the-contracts) extend them. Guarantees about Session, protected services, Agent and Tool are [the theorems of the library](sel.md#theorems).

| Label | Guarantee | Assumptions | Basis | Lean |
|---|---|---|---|---|
| <a id="validity-of-the-bootstrap"></a>Validity of the bootstrap | Bootstrap: $M_0$ valid; $u$, $r$ executable | — | [the guarantees of the concrete model](cem.md#guarantees) | `CEM.Run.valid_M0`, `CEM.Run.executable_init` |
| <a id="admin-only-configuration"></a>Admin-only configuration | Admin-only configuration | $H_{\mathrm{admin}}$; $u$, $r$ conform | [the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u), [message provenance](cem.md#message-provenance) | `root_admin_only_configuration`, `request_provenance` |
| <a id="consistency-of-root-and-discovery"></a>Consistency of Root and discovery | Root ownership consistency, partial function; discovery (no unconditional service binding: [binding retention](#binding-retention) is conditional) | Root conforms; services keep their ends | [the Root program](#root-the-program-of-the-bootstrap-run) | `root_ownership_consistency`, `root_names_unique`, `root_discovery` |
| <a id="provisioning-for-a-requester"></a>Provisioning for a requester | Provisioning: typed child, handed to the requester | provider conforms | [the provisioning program](#generic-provider-the-provisioning-program), `provision_connects_child`, [typed creation](specialized.md#typed-creation) | `provision_connects_child`, `typed_creation_in` |
| <a id="capabilities-of-provisioned-children"></a>Capabilities of provisioned children | Initial capabilities $O'_b$; creation endpoints with no conformance | provider conforms | [initial capabilities of the provisioned child](#initial-capabilities-of-the-provisioned-child) | `provisioning_correctness`, `Provider.childHeld_owner` |
| <a id="independent-lifecycle"></a>Independent lifecycle | Lifecycle: independent, ended only by itself | — | [executor lifecycle](cem.md#lifecycle) | `closed_observed_view_exact`, `other_executors_preserved` |
| <a id="invariants-kept-by-restore"></a>Invariants kept by restore | Recovery: invariants kept by restore | as above | [the guarantees of the concrete model](cem.md#guarantees), [type stability](specialized.md#type-stability) | `registry_entries_owned`, `type_stability_in` |

### Guarantees of Core

| Guarantee | Meaning | Theorem | Hypotheses |
|---|---|---|---|
| Program correctness | transitions and invariants of a program | [the program guarantees](#standard-program-model) ([the Standard Program Model](#standard-program-model)) | conformance; `InitAgree` |
| Bootstrap validity | valid, executable initial system | [validity of the bootstrap](#validity-of-the-bootstrap) ([the guarantees of the concrete model](cem.md#guarantees)) | — |
| Registry consistency | entries are the registry's endpoints | [registry ownership consistency](#registry-ownership-consistency) | $\operatorname{RInit}$ established by the creating commit; the registry conforms; canonical names |
| Retention | the standard registry and provider programs keep what they own | [registry retention](#registry-retention), [provider retention](#provider-retention): properties of these programs, recorded derivations ([formalization of the contracts](#formalization-of-the-contracts)) | the executor runs the standard program; not a consequence of contracts R and P |
| Local registry invariant | one entry per name, per registry; no reserved endpoint is an entry | [registry local invariant](#registry-local-invariant) | $\operatorname{RInit}$; conformance |
| Policy conformance | additions only from accepted requests | [accepted additions](#accepted-additions); admin-only configuration is proved for the User–Root composition ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u), [the Root program](#root-the-program-of-the-bootstrap-run): `root_admin_only_configuration`, `request_provenance`); for the Root instance of [the Generic Registry](#generic-registry), [accepted additions](#accepted-additions) with $\operatorname{Allow}_r$ gives additions only through $e_0^-$, and nothing more is claimed | conformance; for the User–Root proof, $H_{admin}$ |
| Discovery correctness | bind connects to the entry's actual far end | [discovery by lookup](#discovery-by-lookup) | conformance |
| Binding retention | an entry keeps leading to its service | [binding retention](#binding-retention) | the service keeps its end |
| Typed provisioning | the child has the policy's type and initial state | [provisioned child](#provisioned-child), [typed creation](specialized.md#typed-creation) | provider conforms |
| Initial capabilities | the child's endpoints are exactly the contract's | [initial capabilities of a child](#initial-capabilities-of-a-child) | provider conforms (the structural half: none) |
| Handover | the requester holds a channel to the child | [initial capabilities of a child](#initial-capabilities-of-a-child) | provider conforms |
| Environment correctness | the child uses the intended registry: the historical fact at delivery, then persistent access while child and registry retain their ends, and under restore as the retained prefix decides | EnvironmentAccess 1–3 | H1–H3; the child retains $d$ and RegistryRef; the registry conforms; CanonicalNames |
| Environment inheritance | default delivery gives $\mathsf{reg}(B)=\mathsf{reg}(A)$ | `composition_unit`, applied link by link (derivation recorded in [formalization of the contracts](#formalization-of-the-contracts)) | each link's hypotheses, as above |
| Environment construction | a new registry is a new environment; a registry may frame its children in itself | [a self environment](#initial-environment-the-standard-provisioning-contract), [the creator's environment](#initial-environment-the-standard-provisioning-contract), the framing row; [registry ownership consistency](#registry-ownership-consistency) from creation | as above |
| Provider independence ([a requester's choice of environment](#initial-environment-the-standard-provisioning-contract)) | in requester-chosen delivery, the provisioning does not decide the child's environment | read off `composition_unit`/`system_composition` ([formalization of the contracts](#formalization-of-the-contracts)) | provider conforms; the hypotheses of those theorems |
| Lifecycle independence | creators do not end children | [executor lifecycle](cem.md#lifecycle) | — |
| Recovery | the above are kept by restore | the R and V theorems include restore; [type stability](specialized.md#type-stability) | as above |
| Recursive composition | a child may be a registry or a provider | [provisioned child](#provisioned-child) with $\tau$ a registry or provider type; [registry ownership consistency](#registry-ownership-consistency) from creation (The runtime registry run: a registry child) | as above |

No guarantee holds merely because programs run: each states its conformance, retention and naming hypotheses.

### Guarantee map of the contracts

| Guarantee | From | Hypotheses | Lower results |
|---|---|---|---|
| Core runs on the Concrete Execution Model; open extensibility | definitions | — | the Concrete Execution Model, `programs_of_wellFormed` |
| Policy conformance of answers (`answer_accepted`) | [policy-conforming answers](#policy-conforming-answers) | role conforms | — |
| Stop: send capability only; termination safety | [the stop contract](#stop) | — | [message provenance](cem.md#message-provenance), [executor lifecycle](cem.md#lifecycle), [completeness of closed views](distributed.md#completeness-of-closed-views) |
| Release lemma (about the step $\mathsf{xfer}\ e\ e$) | — | — | Rule 5.6 |
| [Registry ownership consistency](#registry-ownership-consistency) over the lifecycle, run-time registries | [registry consistency clause](#registry-contract-r) | RInit established by the creating commit; CanonicalNames for the registry's commits | Theorem 5.10, creation identities, restore over prefixes |
| [Registry local invariant](#registry-local-invariant), [accepted additions](#accepted-additions) (additions only; admin-only removal remains a Root-witness property) | [registry consistency clause](#registry-contract-r), [registry additions clause](#registry-contract-r) | conformance | [message provenance](cem.md#message-provenance) for provenance |
| [Discovery by lookup](#discovery-by-lookup) (fresh binding to the actual counterpart), [discovery of a retained peer](#registry-contract-r) | [fresh-binding clause](#registry-contract-r) | conformance; CanonicalNames; for [discovery of a retained peer](#registry-contract-r) PeerRetained | `lookup_connects_requester` |
| [Binding retention](#binding-retention) | — | the service keeps its end | `owner_kept_along_segment` |
| [Provisioned child](#provisioned-child), [initial capabilities of a child](#initial-capabilities-of-a-child) (exact set), refusal (no effects for the refused request) | P | provider conforms | `provision_connects_child`, [typed creation](specialized.md#typed-creation), Rules 5.5, 5.6 |
| [Counterparts and handover](#counterparts-and-handover) counterparts at the end of the creating commit; handover | P | the provider does not move $q$, $g$ or the access ends later in that commit | Rules 5.5, 5.6 |
| EnvironmentAccess 1–3, inheritance, framing, provider independence ([a requester's choice of environment](#initial-environment-the-standard-provisioning-contract)) | [the initial environment contract](#initial-environment-the-standard-provisioning-contract), [the environment statements](#environment-statements) | H1–H3; the delivery-state condition; retention of every link | [message provenance](cem.md#message-provenance), Rule 5.5 |
| Observed return | [observed ownership](#environment-statements) | a held right | D simulation ($O^\Lambda\subseteq O_B$) |
| Reconfiguration; creation independence; environment retention | derived | as stated | [executor lifecycle](cem.md#lifecycle), [freshness of prescribed names](cem.md#freshness-of-prescribed-names), [discovery by lookup](#discovery-by-lookup) |
| Recovery | all | as above | restore over prefixes, [type stability](specialized.md#type-stability) |

### Theorem structure

These are the theorem groups Core proves, mapped to the labels above. Each holds for **every** program satisfying the named contracts ([justified uncertainty](sel.md#tool)), under the stated composition conditions. None changes the execution semantics.

| Group | Theorem | Label | Note |
|---|---|---|---|
| Foundation | [Core runs on the concrete model](#theorem-structure) | [formalization of the contracts](#formalization-of-the-contracts) step 1 | a conforming run is a Concrete Execution Model run, by definition; Concrete Execution Model safety holds even where Core contracts fail |
| | [result introduction](sel.md#tool) realizability preserved | [realizability of local executions](distributed.md#realizability-of-local-executions), `commit_applicable` | inherited: a legal $\operatorname{LExec}_n$ under a valid right is committable whatever the contracts say |
| | [justified uncertainty](sel.md#tool) implementation-independent composition | the form of every theorem below | parametric over conforming programs |
| Interaction | policy conformance of request-driven operations | [policy-conforming answers](#policy-conforming-answers) ([policy-conforming answers](#policy-conforming-answers)), `answer_accepted` | [accepted additions](#accepted-additions) shape; no provenance or answer tracking |
| | Stop: shared meaning; self-termination safety | [the stop contract](#stop); [executor lifecycle](cem.md#lifecycle) | |
| Registry | registration consistency | [registry ownership consistency](#registry-ownership-consistency) | initial, run-time, after register, unregister, return, close, restore |
| | local naming | [registry local invariant](#registry-local-invariant) | part of the interpretation $\operatorname{ent}$ (distinct names), so not a headline theorem |
| | registration policy (additions) | [accepted additions](#accepted-additions) | |
| | discovery correctness | [discovery by lookup](#discovery-by-lookup) | ownership at the dup |
| | conditional binding stability | [discovery of a retained peer](#registry-contract-r), [binding retention](#binding-retention) | PeerRetained |
| Provider | typed provisioning | [provisioned child](#provisioned-child) | |
| | exact initial capabilities | [initial capabilities of a child](#initial-capabilities-of-a-child) | |
| | handover | [counterparts and handover](#counterparts-and-handover) | under the no-later-move condition |
| | provisioning independence | provider independence ([a requester's choice of environment](#initial-environment-the-standard-provisioning-contract)), [the initial environment contract](#initial-environment-the-standard-provisioning-contract) | |
| Environment | establishment; inheritance; framing; persistence; dissolution | [the initial environment contract](#initial-environment-the-standard-provisioning-contract) EnvironmentAccess, [environment statements](#environment-statements) [the environment statements](#environment-statements) | these statements are not the cases [the four environment cases](#initial-environment-the-standard-provisioning-contract) of the environment clause ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)) |
| System | composition theorem (the representative theorem) | [the composition unit](#the-composition-unit) as one theorem | B correctly initialized, $A$ has access to $B$, $B$ has environment access to $R$ |
| | recursive composition | inheritance by induction | |
| | shared provider composition | [the initial environment contract](#initial-environment-the-standard-provisioning-contract) provider independence, [a registry using itself](#fixed-point-a-registry-using-itself) | |
| | open extensibility | [justified uncertainty](sel.md#tool) | a new program that violates a theorem's composition condition makes only that theorem inapplicable |
| Decomposition and recovery | reconfiguration; registry cleanup; creation independence; conditional dismantling; lifecycle consistency; recovery | [derived system properties](#derived-system-properties), [registry ownership consistency](#registry-ownership-consistency) over the lifecycle, restore over prefixes | no eventual cleanup or termination |
| Existence | bootstrap validity | [guarantees of the common model](#guarantees-c-1c-7) [validity of the bootstrap](#validity-of-the-bootstrap) | |
| | non-vacuous realization | the realization runs up to external provisioning, [formalization of the contracts](#formalization-of-the-contracts) step 5 | contract conformance, system composition, external provisioning, independent decomposition |

The Standard Program Model's [the program guarantees](#standard-program-model) stay independent of these. That a Standard Program witness satisfies a contract is a separate witness-correctness theorem.

# Part II. Programming Model

## Standard Program Model

A general way of writing an executor program as the developer's intended state machine, extended with asynchronous event handlers, so that the intended semantics survive asynchronous input. Writing $\mathcal B_\tau$ directly, as a relation on local executions, is low-level. The model gives a structured program $\mathsf P$ and a translation into a Typed Program Model program:

$$\mathsf P=(S,D,\operatorname{Init},T,H)\ \xrightarrow{\ \text{translation}\ }\ (S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau).$$

It is not an executor type, not a new execution model and not mandatory. Its method is that of the Entelia agent model (repository `entelia-archive`, branch `0.0.2-dev`, `formal/lean/Entelia/Model/Agent.lean`: `Program`, `Commit`, `Handle`, `state_follows_graph`, `Phi_restores`), without that model's execution machinery ([what the concrete model supplies](#standard-program-model)).

*Requirement.* A developer specifies a business state machine. Messages arrive asynchronously, from other executors or from outside through the Worker: requests, results, interrupts, additional input. The developer needs these guarantees, and the Concrete Execution Model alone does not state them for a program:
- graph conformance: every committed change of the business state follows the intended graph or an explicitly permitted handler edge;
- refinement, where wanted: through a projection, every run, expanded into its handler and transition steps, is a run of the intended base machine up to stuttering;
- invariants: a state invariant preserved by every transition and handler holds in every committed state;
- atomic intake: an event's consumption and its handler's state change are committed together or not at all; each channel-message occurrence is taken in at most once in the history the journal replays;
- deferral: a channel event not admitted now, or admitted with its work postponed, is not lost.

*Specification.* A program $\mathsf P=(S,D,\operatorname{Init},T,H)$, optionally $\mathsf P[\mathcal F]$ when its transitions or handlers use external functionality ([external implementation contracts](#external-implementation-contracts)), consists of:
- $X=S\times D$: control state $S$, durable data $D$, initial states $\operatorname{Init}\subseteq X$. The executor's private data between commits is exactly $\{\langle\tau,\operatorname{enc}(x)\rangle\}$, and $x$ is decoded from it.
- **Input events** (`InputEvent`), from two sources:
  - a *channel event* $(p,m)$: a message $m$ read from an observed endpoint $p$, by $\mathsf{read}$;
  - an *external event* $\iota$: input that enters by Compute, as the program's nondeterminism ([external input and boundaries](specialized.md#external-input-and-boundaries), [the execution and external interfaces](cem.md#interfaces)).
- $\operatorname{Admit}(\Lambda,x,e)$: whether the program takes event $e$ in now.
- **Handlers** $H\subseteq\mathrm{LocalView}\times X\times\mathrm{InputEvent}\times X$, with $R_h\subseteq S\times S$:
  - each handler step has $s'=s$ (state-preserving) or $R_h(s,s')$ (state-changing);
  - handlers perform no channel operation other than the read of a channel event. Effects belong to $T$.
- **Normal transitions** $T\subseteq\mathrm{LocalView}\times X\times\mathrm{LocalStep}^*\times X$, with the intended graph $R_t\subseteq S\times S$:
  - $(\Lambda,x,\hat o,x')\in T$ gives the next state $x'$ and the fragment $\hat o$ of the commit's channel operations: Compute, write, spawn, dup, xfer, close, possibly ending with $\mathsf{term}$;
  - each step has $s'=s$ or $R_t(s,s')$;
  - $\hat o$ contains no $\mathsf{read}$: input is taken in by handlers.
  
  The fragment prepares in private data what its writes consume and its spawns copy (Rules 5.4, 4.9: a write takes its payload out of private data; a spawn's data is part of it). It must be legal from the view reached.
- **Rest policy** $\operatorname{Rest}\subseteq\mathrm{LocalView}\times X$: when the program may declare the empty execution.
- Optional: an invariant $\operatorname{Inv}\subseteq X$, and a projection $\pi:X\to X_{\mathrm{base}}$ to a base machine $(X_{\mathrm{base}},R_{\mathrm{base}})$.

*Translation into a Typed Program Model program (no new primitive).* $\mathcal B_\tau[\mathsf P](\Lambda_0,\hat w)$, with $x_0$ decoded from $\Lambda_0$'s private data, holds iff one of these holds:

**(rest)** $\hat w=[]$ and $\operatorname{Rest}(\Lambda_0,x_0)$.

**(step)** $\hat w=\hat w_1\cdots\hat w_k\cdot\hat o\cdot\hat f$ is a legal local execution ($\operatorname{LExec}$), with at least one handler step ($k\ge1$) or a transition chosen (a transition may keep the state). A commit that does neither is not a step: the only way to commit nothing is a rest. Where:
1. **intake**, for $i=1..k$ ($k\ge0$), from the view $\Lambda_{i-1}$ reached so far:
   - for a channel event, $\hat w_i=[\mathsf{read}\ p_i\ u_i\ m_i,\ \mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x_i)\rangle\}]$;
   - for an external event, $\hat w_i=[\mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x_i)\rangle\}]$;
   
   in both cases with $\operatorname{Admit}(\Lambda_{i-1},x_{i-1},e_i)$ and $(\Lambda_{i-1},x_{i-1},e_i,x_i)\in H$. Each handler sees the view after the previous reads: the events already consumed are gone from it. No message that arrived after the right was acquired is in it ([view advancement by own commits](distributed.md#view-advancement-by-own-commits)).
2. **transition:** $(\Lambda_k,x_k,\hat o,x')\in T$; or none, with $\hat o=[]$ and $x'=x_k$;
3. **final state:** $\hat f=[\mathsf{comp}\ \{\langle\tau,\operatorname{enc}(x')\rangle\}]$, unless $\hat o$ ends with $\mathsf{term}$; then $\hat f=[]$.

So the private data of a live executor after every commit is exactly the typed state, whatever $\hat o$ did in between. Reads, handler state changes and the transition form one commit. The order of intake, and whether a commit takes events in or advances $T$, is the program's scheduling, a parameter.

**Clauses** ([program refinement](#program-refinement)). $\mathcal B_\tau[\mathsf P]$ is a Typed Program Model program when:
- $H$, $T$, $\operatorname{Admit}$ and $\operatorname{Rest}$ are invariant under view agreement: $\Lambda_1\sim\Lambda_2$ ([sufficiency of the observation](distributed.md#sufficiency-of-the-observation), `LocalView.Agree`) gives the same answers for the same arguments (clause 1). $\operatorname{LExec}$ and the step function are already invariant ([sufficiency of the observation](distributed.md#sufficiency-of-the-observation)), and $x_0$ is decoded from the private data, which agreeing views share;
- legality is required in (step) (clause 2);
- clause 3 holds by the final Compute, given that $\operatorname{enc}$ encodes a state of type $\tau$;
- every spawn in $\hat o$ copies a typed initial state, of any type (clause 4).

*Guarantees (Lean: [formalization of the Standard Program Model](#formalization-of-the-standard-program-model-user-and-root), [the Lean modules of the Standard Program Model](#formalization-of-the-standard-program-model-user-and-root); for an executor $a$ conforming to $\mathcal B_\tau[\mathsf P]$ in a Concrete Execution Model run, over the history the current journal replays).* The **expansion** of a commit (step) is its path $x_0\xrightarrow{H,e_1}x_1\cdots\xrightarrow{H,e_k}x_k\xrightarrow{T}x'$ (no $T$-edge when there is no transition). The expansion of $a$'s history is the concatenation of the expansions of its commits, in journal order, from its initial state.

| | Guarantee | Statement | Source |
|---|---|---|---|
| <a id="program-refinement"></a>Program refinement | Semantic refinement | $\mathcal B_\tau[\mathsf P]$ is a Typed Program Model program (clauses above), so every execution of $\mathsf P$ is a Concrete Execution Model execution, with the Concrete Execution Model's and the Typed Program Model's guarantees | Lean: `programs_of_wellFormed`, `keptFor_of_wellFormed` (`translation_agree_iff`, `translation_legal`, `translation_keeps_type`, `translation_spawns_typed`). Hypothesis: the clauses (`WellFormed`) |
| <a id="program-transition-integrity"></a>Program transition integrity | State transition integrity | the expansion of $a$'s history is a path in which each edge has $s'=s$, $R_h(s,s')$ (handler) or $R_t(s,s')$ (transition): `state_follows_graph`, per edge. With a projection $\pi$ such that every $H$- and $T$-edge has $\pi(x')=\pi(x)$ or $R_{\mathrm{base}}(\pi(x),\pi(x'))$, the $\pi$-image of the expansion is a run of $(X_{\mathrm{base}},R_{\mathrm{base}})$ up to stuttering. Committed states alone are related only by the reflexive–transitive closure, since a commit may contain several edges | Lean: per commit `commit_expansion` with `expansion_follows_graph`, `expansion_refines`; over a run `history_follows_graph`, `history_refines` (from `history_expansion`, `history_expansion_cem`), restores included. Hypotheses: `WellFormed`, `FollowsGraph` or the projection's edge conditions, `InitAgree`, typed initial states, a run conforming for $a$'s set |
| <a id="event-handling"></a>Event handling | Event handling | input is taken in only by handlers, only when admitted. Two kinds of deferral, with no new event state: *deferred admission*, where the channel event is not read and stays in $h(p)$; and *deferred work*, where the event is admitted and read, and a handler keeps it in $D$ for a later transition. An external event not taken in is outside the model ([the execution and external interfaces](cem.md#interfaces)). Deferral keeps an event; it does not ensure it is ever handled | Structural, Lean: `translation_read_handled` (every read of a commit is an admitted, handled channel event). Deferred admission, derived: an occurrence not read stays in $h(p)$ by [message provenance](cem.md#message-provenance)'s accounting identity (`message_provenance`). Deferred work: the program's contract (kept in $D$), no theorem. Eventual handling: not claimed |
| <a id="state-preservation-by-handlers"></a>State preservation by handlers | State preservation | a state-preserving handler leaves $S$ unchanged (`Phi_restores`); what it may change in $D$ is the developer's contract, through [program invariant preservation](#program-invariant-preservation) | By definition: `FollowsGraph.h_graph` classifies each handler step as $s'=s$ or $R_h(s,s')$; over a run, `history_follows_graph`. No separate theorem |
| <a id="atomic-event-consumption"></a>Atomic event consumption | Atomic event consumption | each **channel** event taken in is a message occurrence written to $p$ by its owner, read once, in the same commit as its handler's state change. For external events, duplicates are excluded only by an external contract ([external implementation contracts](#external-implementation-contracts)) | Derived, no separate theorem: the read and its handler's Compute are in one local execution (the translation), committed as one journal record (Distributed Execution Model commit atomicity, [realization](distributed.md#realization)); the read takes the occurrence out of the view (`applyLocalStep`); across the history, occurrences of $m$ read from $p$ are at most those written there, by the owner at the time ([message provenance](cem.md#message-provenance): `read_occurrences_written`, `message_provenance`) |
| <a id="program-invariant-preservation"></a>Program invariant preservation | Invariant preservation | if $\operatorname{Inv}$ holds initially and every $H$- and $T$-edge preserves it, it holds at every state of the expansion, committed states included | Lean: per commit `expansion_preserves_invariant`; over a run `history_preserves_invariant`, restores included. Hypotheses as [program transition integrity](#program-transition-integrity) |
| <a id="program-recovery"></a>Program recovery | Recovery | after a Worker failure, revoke or restore, $a$ can resume from a committed state of $\mathsf P$. Uncommitted intake and transition work is lost; external effects follow [external implementation contracts](#external-implementation-contracts). That a Worker actually resumes it is [Worker semantics](execution.md#worker-semantics)'s progress, not claimed | Lean: `history_expansion`: in every state of a conforming run, revokes and restores included, $a$'s data decodes to a state of $\mathsf P$ reached from $\operatorname{Init}$ by the expansion, from which $\mathcal B_\tau[\mathsf P]$ applies in a new right (acquire requires $\operatorname{Executable}$, [Worker semantics](execution.md#worker-semantics)/D12). Lost work, derived: an uncommitted local execution has no journal record ([durability](distributed.md#durability)). Progress: not claimed |

*Verification.* [program refinement](#program-refinement), [program transition integrity](#program-transition-integrity) and [program invariant preservation](#program-invariant-preservation) are Lean theorems, for every program and over every conforming run, restores included. [event handling](#event-handling) is a Lean theorem for its structural part; deferral and [atomic event consumption](#atomic-event-consumption) are derived from the translation, Distributed Execution Model commit atomicity and [message provenance](cem.md#message-provenance), with no new execution semantics. [state preservation by handlers](#state-preservation-by-handlers) holds by definition (`FollowsGraph`). [program recovery](#program-recovery) is `history_expansion` read as recovery; progress after recovery is [Worker semantics](execution.md#worker-semantics)'s, not claimed. The concrete run (`lean/Entelia/Core/Runs/ProgramRun.lean`) exercises [program refinement](#program-refinement), [program transition integrity](#program-transition-integrity), [event handling](#event-handling) and [program invariant preservation](#program-invariant-preservation) on two acquires and two commits; it contains no restore, rest, Worker change or deferred event, which rest on the general theorems.

*Rest and waiting.* A rest is [Worker semantics](execution.md#worker-semantics)'s empty execution: it declares the program done on its current context, which becomes executable again when the context changes, for example when a message arrives ([executability](execution.md#executable)). $\operatorname{Rest}$ is the program's policy. A natural choice is that no admitted channel event is observable and no transition is enabled. A program waiting for **external** input must not rest ([the execution and external interfaces](cem.md#interfaces)); for User, Session and Agent, $\operatorname{Rest}$ excludes states that wait for external input.

*Uses.* Any program may use it: User, Root, Providers, Session, Agent, Tool, and developer programs. The examples are illustrations, not definitions:
- an Agent: $\mathsf{Idle}\to\mathsf{Reason}\to\mathsf{Invoke}\to\mathsf{Wait}\to\mathsf{Reason}$, with handlers for user messages (state-preserving, appended to pending input), tool results, and interrupt (state-changing, to a drain state); the reasoning itself is $\mathcal F_A$ ([the Agent contract](sel.md#agent));
- a Tool: $\mathsf{Idle}\to\mathsf{Execute}\to\mathsf{Respond}\to\mathsf{Idle}$, with handlers for cancel and progress. A simple Tool needs no state machine: one local execution reads the request and writes the result.

An interrupt does not stop a running computation in place. A handler records it, and a later normal transition acts on it.

*Supplied by the Concrete Execution Model, not by the model.* the Concrete Execution Model supplies execution, isolation, atomicity and recovery. So the model has none of these parts of the agent model's execution machinery:
- engine handling ($\Phi_e$, $t_H$, the measure $\mu$) and engine defaults (drop, forward to parent, resolve Failed);
- request validation by the engine (`applyReq`): LExec and the Distributed Execution Model commit do it;
- revisions against stale proposals: Distributed Execution Model rights do it;
- agent lifecycle states (Active, Stopped, Ending) as machine state: [executor lifecycle](cem.md#lifecycle) does it, with a program's own control states if it wants them;
- kernel commands and privileged operations.

- **Why necessary.** [the program guarantees](#standard-program-model) are what a developer needs to keep a business state machine's meaning under asynchronous input. The Concrete Execution Model gives atomicity and provenance but no statement about a program's intended graph.
- **Why Core.** It is a reusable way of constructing program relations, above the Concrete Execution Model and below no particular executor.
- **Why not derived.** The Typed Program Model's $\mathcal B_\tau$ is arbitrary. The model, its translation and [program transition integrity](#program-transition-integrity), [state preservation by handlers](#state-preservation-by-handlers), [program invariant preservation](#program-invariant-preservation) are new; [event handling](#event-handling), [atomic event consumption](#atomic-event-consumption) and [program recovery](#program-recovery) are derived from the Concrete Execution Model.
- **What it excludes.**
  - a mandatory executor type or an Agent-specific machine;
  - handlers with effects;
  - engine-level event handling, defaults or scheduling;
  - preemption of a running computation.

# Part III. Interfaces

## Interfaces

The contracts an implementation must keep; the software architecture is decided at implementation.

- **Concrete Execution Model Engine API and SDK** ([the execution and external interfaces](cem.md#interfaces)): rights, commits, the primitive steps, CanonicalNames as an SDK convention.
- **Core protocols** as shared message relations: the answer function $\operatorname{ans}$ ([policy-conforming answers](#policy-conforming-answers)), the class $\mathsf{Stop}$ ([the stop contract](#stop)), the registry and provider requests ([provider](#provider), [registry](#registry)), $\mathsf{env}$ delivery ([the initial environment contract](#initial-environment-the-standard-provisioning-contract)).
- **A programming SDK** whose mathematical basis is the Standard Program Model ([the Standard Program Model](#standard-program-model)). A convenience such as `provision()` is a composition of existing steps (request, handover, delivery, acceptance) and adds no primitive.
- **Developer-facing limits** ([method](#method) principle 9) are part of these interfaces: counterparts may change, arrivals may be unobserved, the view is a subset of the state, and retention needs contracts or hypotheses.

# Part IV. Witnesses and formalization

## Witness programs

Concrete programs that satisfy the contracts, with their proofs. They are one implementation each ([method](#method)).

### User: a program for the bootstrap's external entry executor $u$

**Purpose.** The system's initial external entry point ([bootstrap](#bootstrap-the-actual-systems-initial-configuration); [the execution and external interfaces](cem.md#interfaces)), used by the system's administrator. Individual users act through Sessions ([Session and User executor](sel.md#session-and-the-user-executor)).

- **Internal semantics** (a Standard Program, [the Standard Program Model](#standard-program-model)).
  - State: the administrative items accepted and not yet sent, a list. An item is a configuration request $\mathsf{send}(r)$ for Root, or $\mathsf{regVia}(n,p)$: register under name $n$ the service reached through $u$'s endpoint $p$.
  - Initial state: $\Gamma_0(u)=\{\langle\mathrm{User},[\,]\rangle\}$, $o_0(e_0^+)=u$.
  - External events: a list of items, appended to the state (the only way an item enters it). Channel events: read and kept in the state unchanged (an answer is reported externally after its commit, [the execution and external interfaces](cem.md#interfaces)).
  - Transitions: write the requests of a non-empty prefix of $\mathsf{send}$ items on $e_0^+$, one write each, and drop them; or, for a first item $\mathsf{regVia}(n,p)$, the register path of [execution paths of the Root program](#execution-paths-of-the-root-program): dup across $p$ (a new channel $g$, the service gets one end), transfer the other end $\langle g,\sigma\rangle$ to Root over $e_0^+$, write $\mathsf{register}(n,\langle g,\sigma\rangle)$ on $e_0^+$, and drop the item.
  - Rest: never. The User waits for external input ([the execution and external interfaces](cem.md#interfaces), [the program guarantees](#standard-program-model)).
- **External semantics.** Administrator authentication is external.
- **Interface contract.**
  - $H_{\mathrm{admin}}$: only the authorized administrator reaches $u$'s External API. This is a hypothesis on the deployment and on $u$'s Worker ([external input and boundaries](specialized.md#external-input-and-boundaries)), not a Concrete Execution Model mechanism, and it stays explicit in every guarantee that uses it.
  - **Retention:** $\mathcal B_{\mathrm{User}}$ never transfers $e_0^+$. The administrative endpoint is never handed to a Session or any other executor.
- **Guarantees.**
  - *Retention:* $u$ owns $e_0^+$ in every state of a run in which $u$ conforms, restores included.
  - *Request provenance*, in two parts, neither of them an audit trail from each input to each request:
    - *structural:* every message occurrence read from $e_0^-$ was written at $e_0^+$ by $u$, in a commit of $u$ that is a step of $\mathcal B_{\mathrm{User}}$. From retention and [message provenance](cem.md#message-provenance) (every occurrence read was written by the owner of the endpoint at the time);
    - *program-level:* in a step of $\mathcal B_{\mathrm{User}}$, every write on $e_0^+$ is the request of an item of the state the commit reached by its intake; items enter that state only by external events, and channel events leave it unchanged.
    
    With $H_{\mathrm{admin}}$, the external events of $u$ are the administrator's inputs. No event log, identifier or other state is added to the User for this.
- **Limits.** The superuser is a logical administrator, not a privileged executor. $u$ has an ordinary right, and no access to other executors' private data. It has no operation that takes endpoints and cannot end other executors. It is distinct from the Engine's physical control plane ([the execution and external interfaces](cem.md#interfaces)).

- **Why necessary.** $u$ is exposed. Without $H_{\mathrm{admin}}$ and retention, anyone reaching the External API, or any executor $u$ handed $e_0^+$ to, could configure Root.
- **Why Core.** It is the User program's contract.
- **Why not derived.** the Concrete Execution Model fixes $u$'s position, not its program or its users.
- **What it excludes.** Configuration by ordinary users through $u$; delegation of the administrative channel; configuration requests caused by channel input to $u$.

### Root: the program of the bootstrap run

Root's normative program is the Generic Registry, of which Root is the initial instance ([the Generic Registry](#generic-registry)). This section gives the concrete Root program of the bootstrap run (`BootstrapRun`, [formalization of the Standard Program Model](#formalization-of-the-standard-program-model-user-and-root)), whose theorems are proved in Lean ([formalization of the Standard Program Model](#formalization-of-the-standard-program-model-user-and-root), [the Lean modules of the bootstrap](#formalization-of-the-standard-program-model-user-and-root)).

**Purpose.** The system's service registry: creation, registration, connection and discovery. It plays the registry role of [concrete programs](cem.md#concrete-programs).

- **Internal semantics** (a Standard Program, [the Standard Program Model](#standard-program-model)).
  - State: $D_r:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, endpoints Root owns, kept as a list of entries with distinct names, and the accepted work not yet done ([the Standard Program Model](#standard-program-model) [event handling](#event-handling), deferred work).
  - Initial state: $D_r^0=\varnothing$, no work.
  - Protocol: Create, Register, Unregister, Lookup. Handlers change only the state; the effects of Create and Lookup are a transition ([the definition of a Standard Program](#standard-program-model)).
- **External semantics.** The deployment's configuration decisions, made by the administrator through $u$. Root has no external interaction.
- **Program.** It plays Concrete Execution Model's registry role ([concrete programs](cem.md#concrete-programs)) with its own steps; Concrete Execution Model's `RegistryProgram` program is not reused, since it registers the endpoint a request is read through and allows duplicate names. The registry is Root's data, not the Engine's list of executors.

<a id="configuration-through-the-user-channel"></a>**Configuration through the User channel.**

$$\operatorname{Allow}_r(p,\mathsf{lookup}(n))\ \text{for every } p\in O_r;\qquad \operatorname{Allow}_r(p,\mathsf{req})\iff p=e_0^-\ \text{ for } \mathsf{req}\in\{\mathsf{create},\mathsf{register},\mathsf{unregister}\}.$$

Root keeps no per-user state, roles or policies. A channel to Root is itself a capability: discovery of the whole registry. It is not access to any particular service. A request Root does not accept is read and dropped, leaving the state unchanged; Root may also drop a request it would accept (no progress is claimed).

<a id="execution-paths-of-the-root-program"></a>**Execution paths of the Root program.**
- **Create** $\mathsf{create}(n,k)$, read through $e_0^-$: a handler records the work. A transition spawns the child with the initial data $\operatorname{init}(k)$ (a typed initial state, [concrete programs](cem.md#concrete-programs) create), keeps the spawn end $q$, and records $D_r(n)=q$, if $n\notin\operatorname{dom}D_r$; otherwise the work is dropped.
- **Register** $\mathsf{register}(n,f)$, read through $e_0^-$, naming an endpoint $f$. The User first holds an endpoint to the service; its register path ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)) gives the service a new end and Root the other, $f$, with the request. Root records $D_r(n)=f$ exactly when
  $$\operatorname{RegisterAllowed}(\Lambda,n,f)\iff f\in O^\Lambda\ \wedge\ f\neq e_0^-\ \wedge\ n\notin\operatorname{dom}D_r.$$
  The condition $f\neq e_0^-$ is needed: that the request names an endpoint does not exclude $e_0^-$, since $e_0^-\in O^\Lambda$. Without it $\mathsf{register}(n,e_0^-)$ would pass the check, and $\mathsf{lookup}(n)$ would then connect any requester to the owner of $e_0^+$, the User. The condition $f\neq e_0^-$ is a restriction of Root's program only.
- **Unregister** $\mathsf{unregister}(n)$, read through $e_0^-$: remove the entry. The endpoint stays owned ([executor lifecycle](cem.md#lifecycle)).
- **Lookup** $\mathsf{lookup}(n)$, read through any $p$: a handler records the work with $p$. A transition, if $D_r(n)=q$, connects the owner of $\bar p$ to the current owner of $\bar q$ ([composition by programs](cem.md#composition)): dup across $q$, transfer the new end over $p$.
- **Names.** A create or register of a name already in $\operatorname{dom}D_r$ is not recorded, so $D_r$ stays a partial function.

**Guarantees** (for a run in which $u$ and Root conform with canonical names; restores included).
- *Ownership consistency:* $\operatorname{ran}(D_r)\subseteq O_r$ (CEM's `registry_entries_owned`, with Root's own steps).
- *Configuration endpoint:* Root keeps $e_0^-$, and $e_0^-\notin\operatorname{ran}(D_r)$. **Scope:** this says only that the administrative configuration endpoint itself is never registered. It does not exclude other channels to the User (for instance one the User registers itself); no requirement asks for that.
- *Name uniqueness:* the names of $D_r$ are distinct.
- *Admin-only configuration:* every change of $D_r$ by create, register or unregister comes from a request read through $e_0^-$; with [the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)'s provenance, from a request $u$ wrote by its program, on items that entered it only by external events, which are the administrator's under $H_{\mathrm{admin}}$.
- *Discovery:* a lookup transition connects the requester to the current owner of $\bar q$ (as `lookup_connects_requester`).
- *Service binding:* $D_r(n)$ connects to the service the administrator registered. It holds at registration under $H_{\mathrm{admin}}$, and afterwards as long as that service keeps its end. A conforming service program keeps its end of every channel a registry holds to it, as part of its contract.

- **Why necessary.** Configuration must be the administrator's alone ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)). Register needs an execution path that names a real endpoint, which is not the configuration endpoint. Lookup by name needs one entry per name.
- **Why Core.** These are conditions and steps of one program.
- **Why not derived.** Concrete Execution Model's `RegistryProgram` registers the endpoint a request is read through, and allows duplicate names. Its policies take only the name.
- **What it excludes.**
  - configuration by any executor other than $u$;
  - authority claimed in message content (`role=admin` grants nothing);
  - registering $e_0^-$;
  - discovery restricted per name or per user at Root. If needed, a deployment runs separate ordinary registries, which is a composition.

### Generic Provider: the provisioning program

The provisioning program whose policy and initial capabilities [the Generic Provider](#generic-provider) uses. [the Generic Provider](#generic-provider) and [the initial environment contract](#initial-environment-the-standard-provisioning-contract) add the environment clause; the semantic Provider contract is P ([the provider contract](#provider-contract-p)).

**Purpose.** Create executors of any type, with an initial environment, as a policy decides.

- **Internal semantics.** State $S_P$. A request comes from one of two sources: read through a channel $p\in O^\Lambda$, or taken in as external input by Compute ([external input and boundaries](specialized.md#external-input-and-boundaries)) when the provider is exposed through the External API ([the execution and external interfaces](cem.md#interfaces)). One commit with canonical names:
  1. take the request in, compute, spawn the child;
  2. give access for each $k\in G$: dup across $k$, then xfer of the provider's new end to the child;
  3. for a channel request only, hand the child to the requester: dup across the kept spawn end, then xfer over $p$.
  
  An external requester owns no endpoint ([the execution and external interfaces](cem.md#interfaces)), so nothing is handed over. The child is reached from outside through the External API, if the deployment exposes it: a configuration of the interface, not a step of the model. The provider may write messages naming the new channels ([endpoint handover](#endpoint-handover)).
- **External semantics.** The creation policy, a parameter:

  $$\operatorname{Prov}(\Lambda,\rho,q,s',\langle\tau,s_0\rangle,G),\qquad \rho\in O^\Lambda\sqcup\{\mathsf{ext}\},\ s_0\in\operatorname{Init}_\tau,\ G\subseteq O^\Lambda,$$

  decided on the provider's local view. It may consult external systems (an IdP, a quota service) through Compute.
- **Interface contract.** The provider handles every request it reads under its program, provisioning or not. Later requests that arrive through channels it gave a child, such as the spawn channel, are decided by the same policy. A channel to the provider carries no authority beyond what the policy grants on it.

**Guarantee (provisioning;** from `provision_connects_child` and [typed creation](specialized.md#typed-creation), for a conforming provider). For a channel request through $p$, let $a$ be the owner of $\bar p$ at the commit. Then:

$$b\in A',\qquad \Gamma'(b)=\{\langle\tau,s_0\rangle\},\qquad s_0\in\operatorname{Init}_\tau.$$

For a channel request, the requester $a$ holds an endpoint whose dual $b$ owns; $a$ is the holder of the request channel at commit time, not necessarily the executor that wrote the request. For an external request, the first two hold and nothing is handed over.

- **Independent lifecycle.** The child's lifecycle is independent of the provider ([executor lifecycle](cem.md#lifecycle)). Access channels go directly to their targets ([composition by programs](cem.md#composition), `owner_kept_along_segment`).

<a id="initial-capabilities-of-the-provisioned-child"></a>**Initial capabilities of the provisioned child.** Lean: the structural half is `Provider.childHeld_owner`; the exact set is [initial capabilities of a child](#initial-capabilities-of-a-child) ([the provider contract](#provider-contract-p)), `provisioning_correctness`.

*Creation endpoints (structural; no conformance).* After the commit that creates $b$, $b$ owns exactly the endpoints the commit gave it, minus those it no longer owns at the end of the commit:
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

- **Why necessary.** A Session's environment is what it holds at creation ([the call protocol](sel.md#the-call-protocol-and-keyed-grounding)). Sessions with different access come from one program with different $G$.
- **Why Core.** It is the Generic Provider's contract.
- **Why not derived.** Concrete Execution Model's provider gives access through one fixed endpoint. The exact $O'_b$ is a new theorem; its creation-endpoints half is derived.
- **What it excludes.**
  - handing the child the provider's own endpoint at creation; access is by a new channel;
  - access through an endpoint not in the provider's view.

## Formalization and verification

### Formalization of the Standard Program Model, User and Root

The Lean modules [the Lean modules of Core](#formalization-of-the-standard-program-model-user-and-root), in `lean/Entelia/Core/`.

**Standard Program Model ([the Standard Program Model](#standard-program-model)):** $\mathsf P$, the translation $\mathcal B_\tau[\mathsf P]$ and its clauses, [the program guarantees](#standard-program-model), and a concrete program with a state-preserving and a state-changing handler in a Concrete Execution Model run. The executors below may use it, but need not.
- <a id="definitions"></a>**Definitions.** (`lean/Entelia/Core/`): `StandardProgram`, `Intake`, the translation `StandardProgram.Translation`, `WellFormed`, `FollowsGraph`; [program refinement](#program-refinement) (`translation_agree_iff`, `translation_legal`, `translation_keeps_type`, `translation_spawns_typed`, `programs_of_wellFormed`, `keptFor_of_wellFormed`); the expansion of a commit (`commit_expansion`); [program transition integrity](#program-transition-integrity) and [program invariant preservation](#program-invariant-preservation) on expansions (`expansion_follows_graph`, `expansion_refines`, `expansion_preserves_invariant`).
- <a id="program-theorems"></a>**Program theorems.** (`StandardProgram/Proofs/History.lean`): [program transition integrity](#program-transition-integrity) and [program invariant preservation](#program-invariant-preservation) over a run's history: every live executor of type $\tau$ in a conforming run (Distributed Execution Model `ConformingDEMStep` or Concrete Execution Model `ConformingCEMStep`) holds a state reached from an initial state by a chain of handler and transition edges, and keeps type $\tau$ (`history_expansion`, `history_expansion_cem`), hence graph conformance (`history_follows_graph`), refinement (`history_refines`) and invariant preservation (`history_preserves_invariant`); hypothesis: initial states of type $\tau$ decode to $\operatorname{Init}$ states (`InitAgree`).
- <a id="program-run"></a>**Program run.** (`Runs/ProgramRun.lean`): a Concrete Execution Model run of two Standard Programs from $M_0=\{u,r\}$: `user` handles an external input and writes it on $e_0^+$ by a transition; `sm`, a two-state machine, reads `tick` and `ping` in one commit, each handled on the view after the earlier read (`tick` changes the control state, `ping` keeps it and counts to a bound). Both types are Typed Program Model types by [program refinement](#program-refinement) (`programs`); [type stability](specialized.md#type-stability) (`typed_run`); `r`'s history (`r_history`), graph conformance (`r_graph`) and invariant (`r_inv`) on the run. The instance's programs are the translations, through `reindex_translation` (a translation depends on the instance only through $\ell$). `translation_read_handled` ([event handling](#event-handling), structural) is applied on the run (`r_reads`); the sources of [the program guarantees](#standard-program-model) are in [the program guarantees](#standard-program-model).

**User as a Standard Program ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)):** retention, program-level provenance.
- <a id="user-and-root-proofs"></a>**User and root proofs.** (`Core/Bootstrap.lean`, `Bootstrap/Proofs/User.lean`): `userProgram`, `user_wellFormed` ([program refinement](#program-refinement)), `user_channel_event`, `user_external_event`, `user_intake_items`, `user_write_request`, `user_provenance` (program-level provenance), `user_keeps_e0`, `user_retention` (from `registry_entries_owned` with the constant entry $e_0^+$, restores included).

**Root as a Standard Program ([the Root program](#root-the-program-of-the-bootstrap-run)):** configuration through $e_0^-$, the register path with $\operatorname{RegisterAllowed}$, the name rule; ownership consistency, the configuration endpoint, discovery. Then the User–Root composition (admin-only configuration, request provenance, recovery) and a concrete run with Create, Register and Lookup, including a configuration request through a non-administrative endpoint and $\mathsf{register}(n,e_0^-)$, both refused.
- <a id="user-and-root-composition"></a>**User and root composition.** (`Bootstrap/Proofs/Root.lean`, `Bootstrap/Proofs/RootRun.lean`): `rootProgram` with `RegisterAllowed`, `UserRootParams.root_wellFormed` ([program refinement](#program-refinement)), `root_admin_only_configuration` and `root_transition_entries` (admin-only configuration, program level), `root_keeps_held`, `root_ownership_consistency` (ownership consistency and Root keeps $e_0^-$, from `registry_entries_owned` with the entry relation `RootHolds`), `root_handler_names_nodup`, `root_transition_names_nodup`, `root_discovery` (CEM's `lookup_connects_requester` with an intake in front).
- <a id="bootstrap-run"></a>**Bootstrap run.** (`Bootstrap/Proofs/UserRoot.lean`): the composition, for a Concrete Execution Model run in which User and Root conform with canonical names (`UserRootStep`), restores included: the User never ends and owns $e_0^+$ (`user_no_term`, `user_live_retains_e0`); Root's entries are endpoints it owns, Root keeps $e_0^-$, and $e_0^-$ is never an entry (`root_configuration_endpoint`: the administrative configuration endpoint itself is never registered; on the create path by freshness, on the register path by $f\neq e_0^-$); every write at $e_0^+$ in the history is by a User commit that is a step of $\mathcal B_{User}$, realized by that record from a view whose data is the User's data just before it in the history (`e0_writes_by_user`; the view is tied to the right the commit used, through the Distributed Execution Model simulation invariant); request provenance (`request_provenance`): in the free payload monoid, every message occurrence read from $e_0^+$'s payload in a prefix of the history was written at $e_0^+$ in that prefix by such a commit, as the request of an item in the User's state or of an external event of the commit (structural: retention and [message provenance](cem.md#message-provenance); program level: `user_provenance`; $H_{admin}$ external); name uniqueness over a run (`root_names_unique`, [program invariant preservation](#program-invariant-preservation)).
- <a id="contracts-and-witnesses"></a>**Contracts and witnesses.** (`Core/Runs/BootstrapRun.lean`): a concrete Concrete Execution Model run of User, Root and a service Root creates (three Standard Programs, Typed Program Model types by [program refinement](#program-refinement)), 13 steps: the User takes in `create(7,1)`, `lookup(7)` and `register(9, e₀⁻)` and writes them on $e_0^+$; Root creates the service and records $(7,e_1^+)$ (Create, `created`), refusing `register(9, e₀⁻)`; Root connects the User to the service (Lookup, `connected`, `discovery_run`); the service writes `create(8,1)` on $e_1^-$; the User reacquires and takes the register path for $f^+$; Root reacquires, records $(10,g^+)$ (Register) and refuses `create(8,1)` read through $e_1^+$. On the run: [type stability](specialized.md#type-stability) (`typed_run`), retention (`user_retention_run`), the configuration endpoint (`configuration_endpoint_run`), name uniqueness (`names_run`), request provenance for `register(10, g⁺)` (`provenance_run`); the negative cases as handler facts (`refuse_register_e0n`: every edge for `register(n, e₀⁻)` keeps Root's state; `refuse_nonadmin`: every edge for `create(n,k)` through $p\neq e_0^-$ keeps it) and on the run (`refusals_run`, `final_root`).

### Formalization of the contracts

The formalization of [method and principles](#method-and-principles) to [the guarantees of system composition](#guarantees) has six parts:
1. **Core runs on the Concrete Execution Model; open extensibility.** A run conforming for Core's programs is a Concrete Execution Model run (the conformance only restricts commit labels of named executors). Every guarantee is stated for an arbitrary instance and set of types and assumes nothing of other executors, so adding developer programs keeps it (open extensibility).
2. **Executor contracts** as predicates on local executions and on an executor's history in the replayed journal: [policy-conforming answers](#policy-conforming-answers), R, P. Run theorems hold for **every** conforming executor, generalizing `registry_entries_owned` to executors created at run time.
3. **Witnesses:** the Generic Provider and Generic Registry Standard Programs, proved to satisfy contracts P and R on linked retained histories (`retained_linked`). `rootProgram`, `userProgram` and `BootstrapRun` ([formalization of the Standard Program Model](#formalization-of-the-standard-program-model-user-and-root)) are separate witnesses, with their own statements.
4. **Environment theorems** with exact hypotheses; inheritance by induction; reconfiguration and decomposition. The composition unit is one theorem ([the composition unit](#the-composition-unit)): after the bind, provisioning, handover, delivery and acceptance commits, under H1–H3 and the retention hypotheses, $B$ was created with its typed initial state, $A$ holds a channel to $B$, and $B$ has persistent access to $R$. "$B$ is live" needs the hypothesis that $B$ has not ended ([executor lifecycle](cem.md#lifecycle)). Recursive composition: $\mathsf{reg}(A_i)=R$ along a finite chain of standard provisioning, by induction.
5. **Realization runs** A–E: contract conformance and construction (A, B), system composition (C), registry and provider roles in one executor (D), external provisioning and independent decomposition (E). A further run (F) composes an executor's own history with existing results only.
6. **The Lean gates** (below).

**The saved state run: an executor's own saved state** (`Runs/SavedState.lean`, `saved_state_run`). No new theory: restoring a program's own saved state is a commit (M4 compute, Atomic Execution Model commit), branching is a spawn ([executor lifecycle](cem.md#lifecycle)), and ending is hand-over and termination in a fresh activation ([derived system properties](#derived-system-properties), [executor lifecycle](cem.md#lifecycle), [completeness of closed views](distributed.md#completeness-of-closed-views)). A Concrete Execution Model run from $M_0=\{A,B\}$ with one channel: $A$ advances to state $1$ keeping state $0$ saved in its data and signals $B$; $B$ reads the signal and advances, a change caused by talking with $A$ and made by $B$'s own commit; in a new activation $A$ restores state $0$ by a commit, spawns a child $C$ from it and hands $C$ both its ends, so $C$ continues the conversation with $B$; $A$ terminates in a fresh activation from a view with no endpoint; $B$ commits again under the right it has held since its first commit (`b_holds_right`), concurrently with all of $A$'s steps. On the run: the restoration is a commit, not a Distributed Execution Model restore (the generation is unchanged, and the journal keeps every earlier record); $C$ starts from the saved state; $A$ has ended; $B$'s data changes only at $B$'s commits, and $B$ owns $e_0^-$ throughout. The programs are not the subject: the run uses the Concrete Execution Model execution relation only.

**Statements** (`Contract/Statements.lean`): [registry ownership consistency](#registry-ownership-consistency), [accepted additions](#accepted-additions) (`additions_accepted`, proved), the [accepted additions](#accepted-additions) shape of [policy-conforming answers](#policy-conforming-answers) (`answer_accepted`, proved), [discovery by lookup](#discovery-by-lookup)/R-5′, [provisioned child](#provisioned-child)/V-2 (`ProvisioningCorrectness`, with Typed Program Model typed initialization), [counterparts and handover](#counterparts-and-handover), [environment delivery](#environment-statements), [environment retention](#environment-statements) (`persistent_access_of_retention`, proved), [observed ownership](#environment-statements), [the composition unit](#the-composition-unit) steps 2–5 (`CompositionUnit`) and steps 1–5 (`SystemComposition`).

**childHeld correspondence** (`Contract/Proofs/ChildHeld.lean`): in a Concrete Execution Model commit with canonical names whose step $i$ spawns with spawn end $q$, the child $b$ is new, owns $\bar q$, and owns after the commit exactly `Provider.childHeld q i lw` (`Provider.childHeld_owner`, from `Provider.childFold_owner` along the realization). This is the ownership part of [initial capabilities of a child](#initial-capabilities-of-a-child): the contract's exactness, stated over `childHeld`, is exactness over actual ownership, under legality and CanonicalNames only.

**[Provisioned child](#provisioned-child)/V-2** (`Contract/Proofs/Provisioning.lean`, `provisioning_correctness`): three facts derived separately: the child's data allowed by $\operatorname{Prov}$ (contract P), a typed initial state (Typed Program Model clause 4 for the provider's type, `ChildrenTypedFor`), and the child new, with that data, owning exactly $\{\bar q\}\cup\{f_k\}\cup\{h\}$ (`Provider.spawned_child` and P's exactness). No hypothesis beyond the statement's.

<a id="counterparts-and-handover"></a>**Counterparts and handover.** (`Contract/Proofs/Counterparts.lean`, `child_counterparts`), with the no-later-move condition on $g$ after its transfer (see [counterparts and handover](#counterparts-and-handover) in [the provider contract](#provider-contract-p)).

**[Discovery by lookup](#discovery-by-lookup)/R-5′** (`Contract/Proofs/Discovery.lean`, `discovery_correctness`), as stated: the lookup's only moving effect step is the transfer of $g$.

**Environment delivery.** (`Contract/Proofs/EnvironmentDelivery.lean`, `environment_delivery_correctness`). The registry part is [environment statements](#environment-statements)'s statement, as stated. The Lean statement's second part, that the owner of $\bar g$ at the commit receives $d$, assumes that nothing in the delivery commit moves $\bar g$ (the part of H3 this commit needs): if $A$ itself held $\bar g$, it could transfer it away before transferring $d$.

**Observed ownership.** (`Contract/Proofs/ObservedOwnership.lean`, `observed_ownership`), from the Distributed Execution Model simulation invariant (`ViewRelated`, [validity of held views](distributed.md#validity-of-held-views)); its CanonicalNames hypothesis is not used.

**Registry ownership consistency.** (`Contract/Proofs/Registration.lean`, `registration_consistency`), as stated, for a registry of $M_0$ or created at run time: The Concrete Execution Model invariant (`RegistrationInvariant`) with two added facts, that every commit of the registry is in its retained history right after it, and that a registry created by another executor's commit has an empty retained history there (a retained commit sits no lower in the journal than the record that created its identity).

**Composition unit steps 2–5** (`Contract/Proofs/CompositionUnit.lean`, `composition_unit`), as stated, with no hypothesis beyond the statement's. The child's data and the two ends of $g$ come from [provisioned child](#provisioned-child) and the hypotheses; persistent access from [environment retention](#environment-statements). The one derived fact is that the `env` occurrence $B$ accepts is $\mathsf{env}(d)$. It is [message provenance](cem.md#message-provenance) provenance with multiset occurrences and no message identities, over the journal of the state $B$'s commit starts from:
- the journal starts with the journal right after the provisioning commit, because $B$, created there, exists until the acceptance (H3), so no restore goes below that record;
- in the provisioning commit, $g$'s channel is new at the dup that allocates it, and the later steps write no `env` occurrence on $g$ (H2);
- a later retained record that writes at $g$ is a commit of $A$, because $A$ holds $g$ at every commit boundary (H1) and an actor writes only through endpoints it owns. That commit is in $A$'s history retained at the acceptance, at the same journal position, so H2 or the delivery's single $\mathsf{env}(d)$ applies;
- in $B$'s commit, the steps before the read write nothing at $g$.

Restored records are never sources, and no final history is used for an earlier observation.

**Message provenance** (`Contract/Proofs/Origin.lean`). A consequence of the Concrete Execution Model, kept apart; Core's theorems do not use it:
- `originFrom_of_run`: every record of the journal at $t$, from the journal at $t_0$ on, that writes occurrences of $\mu$ at $p$ is the record of a commit of its own executor made in $[t_0,t)$. That commit is still in the executor's history retained at $t$, at the same journal position, and its local steps write occurrences of $\mu$ through $p$;
- `payload_from_prefix`: when the journal at $t$ extends the journal at $t_0$, the payload at $p$ is bounded by the payload at $t_0$ plus what the later records wrote;
- `journal_provenance`: the combination of the two, giving the actual writer of an occurrence new since $t_0$;
- `write_owner` (attribution): a write through $p$ is by the owner of $p$ at the commit's start.

**Composition unit steps 1–5** (`Contract/Proofs/SystemComposition.lean`, `system_composition`), with discovery feeding provisioning, within its stated scope. The temporal order and the retention of $g_L$ are composition hypotheses, sufficient conditions of this theorem, not execution restrictions: a lookup and a provisioning in one commit stay legal. The Registry's `injective` and `disjoint` are specific to contract R, not a general request–answer mechanism.
- the registry's and the provider's effect commits are found from their own ok-answers in their histories retained at the observation points $j_L$ and $j_P$ ([policy-conforming answers](#policy-conforming-answers)), with the accepted reads ($\operatorname{Allow}$, $\operatorname{Accepts}$) in the conclusion;
- [Discovery by lookup](#discovery-by-lookup)/R-5′ give the requester $g_L$ and the service $\bar g_L$ at the lookup commit $j_R<j_L$;
- **the access discovery gave is what provisioning uses**: the provisioning commit $j_2$ comes at or after $j_L$ (a temporal-order composition condition), so $j_R<j_2$; the requester keeps $g_L$ up to $j_P$ (retention), so it holds $g_L$ at $j_2$, and [counterparts and handover](#counterparts-and-handover) then gives it $g$. The conclusion states $j_R<j_L\le j_2<j_P$ and $A$'s ownership of $g_L$ at $j_2$;
- [Provisioned child](#provisioned-child), [initial capabilities of a child](#initial-capabilities-of-a-child) give the child and its data (allowed by $\operatorname{Prov}$, typed); [environment delivery](#environment-statements) the delivered endpoints; `composition_unit` the rest;
- the child is $B$ by retention of $h=\bar g$, and it is not $A$: its identity is allocated by the provisioning commit, and $A$'s exists before it. So $A$'s delivery commit cannot transfer $\bar g$ (`transfer_by_owner`), and the delivery-undisturbed condition excludes closing its channel.

Why the order is a hypothesis and not derived: in the lookup commit itself, a registry that is also the provider may transfer $g$ over $\bar g_L$ before it hands $g_L$ to the requester, and $g$ then does not reach the requester. Freshness ([freshness of prescribed names](cem.md#freshness-of-prescribed-names), `prescribed_names_fresh`, `allocationOccurrence_unique`) shows $g_L$'s channel is new at $j_R$, but it cannot exclude this same-commit case, so the order is a composition condition; with it no freshness argument and no `InitialNames` is needed (`RunHypotheses` is unchanged).

Composition conditions, each on one party: `LookupConditions` (on every registry commit executing the lookup: the requester holds $c$, PeerRetained for the looked-up entries, the no-later-move condition of [discovery by lookup](#discovery-by-lookup)); `ProvisioningConditions` (on every provider commit executing the request: at or after $j_L$, [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) with $\mathsf{Pending}(h)$, no `env` occurrence on $g$, the no-later-move conditions of [counterparts and handover](#counterparts-and-handover)); retention of $g_L$ by $A$ to $j_P$. No message provenance is used, and `Origin.lean` is not in Core's import graph: it is imported only by the root module, and its structural lemma `path_actor` is in `CompositionUnit.lean`. Lemmas: `retained_commitsAt`, `ownerIs_unique`, `transfer_by_owner`.

**Retained histories are linked** (`Contract/Proofs/Linked.lean`, `retained_linked`). Infrastructure for the witness conformance proofs, no new definition in the model: in a Core run, the retained history of every executor at every prefix of the run, restores included, starts from the executor's creation data, and each commit starts from the data the previous one ended with. A witness's contract is then a property of the chain of its own commits (its own state carried from commit to commit), and a conformance proof reduces to a statement about such chains. Proof: an invariant over every prefix of the journal, the data an executor has in its replay being where its commits below that prefix end; a commit appends an entry that starts from the right's view ([validity of held views](distributed.md#validity-of-held-views)) and ends with the data after it ([view advancement by own commits](distributed.md#view-advancement-by-own-commits)); a restore keeps a prefix of the history (journal positions increase along it).

**The Generic Provider witness** (`Witness/GenericProvider.lean`). A Standard Program ([the Standard Program Model](#standard-program-model)) for [the Generic Provider](#generic-provider) with finite access grants and external provisioning, not a new request-processing abstraction. Its implementation choices, which are not Core requirements:
- one request per read step;
- acceptance at intake: the handler queues $(m,\mathsf{some}\ \rho)$ only if $m$ is a provisioning request accepted by the policy on the view at its read, otherwise it ignores the message; an external event `ext m` is admitted when `isRequest m` and queued as $(m,\mathsf{none})$, with no acceptance check at intake (the queue holds `Msg × Option (Endpoint E)`);
- one job per transition, first in first out;
- eligibility at execution: a channel job is executed only if $\rho$ is the provider's on the transition's view, the access endpoints are owned and $\operatorname{Prov}$ allows the child's data with the access grants; otherwise it is refused with a written refusal or dropped. An external job is executed when the access endpoints are owned, $\operatorname{Prov}(\Lambda,\mathsf{ext},m,v,G)$ holds and the child's environment satisfies the clause with no handover end (no RegistryRef, `Self`, or `Endpoint(f_k)`); an external job may also be dropped;
- the provisioning transition takes a finite list $gs$ of access grants $(k,f,\sigma)$ with $k$ owned by the provider on the transition's view, alongside $\rho$; $\operatorname{Prov}$ is asked for the list of the $k$ and the environment clause receives the granted ends. The fragment is the comp step that records the child's data, the spawn, then for each grant `duplicate k f σ` and `transfer ⟨f,σ⟩ q` across the spawn end $q$ (`grantSteps`), then for a channel job the handover and the answer (`handoverSteps`: dup across the spawn end, transfer of the new end over $\rho$, write of $\mathsf{ok}[g]$ through $\rho$, in the same commit as the effects). $G=\emptyset$ is the case $gs=[]$. An external job uses `externalProvisioningSteps` (spawn, access grants; no handover, no answer).

The queue and its history invariant are local to the witness (`JobsRead`, `jobsRead_invariant`: every queued channel job was read in an earlier commit through its endpoint and accepted on the view at that read; the invariant constrains channel jobs only).
- `provisioning_effect`: the provisioning commit gives the [the provider contract](#provider-contract-p) effect with the grants `accessGrants`, the step set (the spawn, each grant's dup and transfer, the handover's dup and transfer) and the child holding exactly its spawn end's dual, the granted ends and the handover end (`childFold_grantSteps`, `childFold_handoverSteps`). It is a corollary of `provisioningSteps_effect`, the same proof generic in the data before and after the fragment, which both witnesses use.
- `provisioningSteps_fresh`: from the local legality of the fragment, the child's channel, the grants' channels and the handover channel are fresh, so they differ from $\rho$'s and every owned endpoint's channel (`grantSteps_keep_owned`).
- `external_provisioning_effect` (from `externalProvisioningSteps_fresh` and `externalProvisioningSteps_effect`): a legal external fragment after an intake has the existing `ProvisioningEffect` with $\rho=\mathsf{ext}$, no handover and $N=[\,]$; the child holds exactly $\bar e$ and the grants' ends.
- `GenericProvider.satisfies_contract`: on a linked history of the witness's commits from an empty queue, contract P holds (`Provider.Contract`): every ok-answer has the accepted read of its request no later and, in its own commit, the effect of [the provider contract](#provider-contract-p) with the spawn, the access grants, the handover dup and transfer, the environment clause from $\operatorname{Prov}$'s premise, the exact step set, and the child holding exactly what [the provider contract](#provider-contract-p) gives it (`provisioning_effect`; the requester's end is on another channel by local legality, `provisioningSteps_fresh`).
- `GenericProvider.satisfies_contract_throughout`: along a Core run, for an executor whose commits follow the witness (conformance, the Worker contract of [conformance](specialized.md#conformance), stated on its retained histories) and whose creation data decode to an empty queue, contract P holds of its retained history at every prefix, restores included (from `retained_linked`).
- Hypotheses, each on the parameters: the witness's answer messages are the protocol's `ok` and `refused` answers (`ProtocolAnswers`), the protocol keeps `Stop` out of the requests ([the stop contract](#stop)), and the queue encoding decodes ([the Standard Program Model](#standard-program-model) well-formedness clause 1). Nothing is assumed of the requester or of other executors.

**External provisioning and the contracts.** Contracts P and R have no external-request occurrence, and the model has no state for one. External input is the program's nondeterminism ([the execution and external interfaces](cem.md#interfaces)), entering by Compute, so a retained history has no request occurrence for it. Contract P does not guarantee policy conformance of external provisioning; a concrete witness does: its external commits have the existing `ProvisioningEffect` with $\rho=\mathsf{ext}$ and no handover, and the existing [provisioned child](#provisioned-child)/V-2 theorem applies. The provider's external ingress is a deployment-level exposure through the External API ([the execution and external interfaces](cem.md#interfaces)), not a property of every provider. Authentication and user-specific authorization of external input belong to SEL programs; Core has no mechanism for them.

**The Generic Registry witness** (`Witness/GenericRegistry.lean`). A Standard Program ([the Standard Program Model](#standard-program-model)) for [the Generic Registry](#generic-registry) with Create, Register, Unregister and Lookup, and ordinary provisioning for its provider part, using the same implementation choices as the provider witness:
- one request per read step;
- acceptance at intake: a message accepted by `Registry.Acceptance` is queued as a job $(m,\rho,s)$ with its sequence number $s$, anything else is ignored. `Registry.Acceptance` is $\operatorname{Allow}$ for registry requests and the provider part's `accepts` for provisioning requests that are not registry requests; the two policies are independent;
- one job per transition, first in first out;
- conditions checked at execution on the transition's view: Create: $n\notin\operatorname{dom}D$, a spawn end not in $\mathrm{Res}$, $\operatorname{Prov}$ with [a self environment](#initial-environment-the-standard-provisioning-contract) or [the creator's environment](#initial-environment-the-standard-provisioning-contract) (no handover, registered); Register: $f\in O^\Lambda$, $f\notin\mathrm{Res}$, $n\notin\operatorname{dom}D$; Lookup: $D(n)=q$ with $q,\rho\in O^\Lambda$; ordinary provisioning: $\rho$ and the access endpoints owned and the provider part's $\operatorname{Prov}$ allowing the child with [a self environment](#initial-environment-the-standard-provisioning-contract), [a provider's environment](#initial-environment-the-standard-provisioning-contract) or [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract), executed with the Generic Provider witness's fragment (spawn, access grants, handover over $\rho$, `ok [g]`), the table unchanged (the child is handed over, not registered);
- the ok-answer in the same commit as its effects; refusal or dropping of jobs.

$\mathrm{Res}$ is a list in the state that this witness never changes. The witness does not implement external provisioning. The queue, the sequence numbers and their invariants are local to the witness. The Create check "the spawn end is not in $\mathrm{Res}$" is how this program keeps $\operatorname{ran}(D)\cap\mathrm{Res}=\varnothing$ ([the Generic Registry](#generic-registry): every edge keeps it); it is a condition of the witness, not of the contract. The validity condition `Observable` includes the provider part's `accepts` (as in the provider witness).
- `GenericRegistry.satisfies_contract`: on a linked history of the witness's commits from a state with an empty queue, contract R holds (`Registry.Contract`): consistency in every commit (`consistent`; for provisioning, `providerPart_steps_keep_owned`: the fragment moves only endpoints it allocates, and the table and `Res` are unchanged), the addition assignment (`addition_assignment`; a provisioning commit adds no entry, and $\operatorname{Allow}$ is read off `Registry.Acceptance` for Create and Register), [policy-conforming answers](#policy-conforming-answers) with fresh-binding lookup and the committed-table effects of Create, Register and Unregister (`answers_grounded`; for provisioning the fifth disjunct of `Registry.Result`, from the provider witness's effect), and [the stop contract](#stop). Contract R judges the provider part through `Registry.Acceptance` (the provider part's `accepts`) and `Registry.Result` (its `ProvisioningResult`).
- The addition assignment is computed from the history, with no choice principle: an adding commit takes a head job (`headJob`, from its decoded state and its intake), and the request occurrence is the first *queue read* of that job no later than the commit (`isQueueRead`, decidable: a read whose handler took the decoded counter from $s$ to $s+1$ with the job last in the queue). Soundness of a queue read (`isQueueRead_sound`) gives the read, its message and $\operatorname{Allow}$ on the view at the read. Injectivity: one occurrence is the queue read of one job (`isQueueRead_unique`), and two adding commits take different jobs, because every commit that adds takes a head job below the watermark of every later commit (`queueInvariant`, `head_above`). Disjointness holds because a commit of the witness adds entries of one name at most (`adds_unique_name`).
- `GenericRegistry.satisfies_contract_throughout`: along a Core run, for an executor whose commits follow the witness and whose creation data decode to a state with an empty queue, contract R holds of its retained history at every prefix, restores included.
- Hypotheses, each on the parameters: the answer messages are the protocol's `ok` and `refused` answers (`ProtocolAnswers`), [the stop contract](#stop) for the role's requests, the encoding decodes ([the Standard Program Model](#standard-program-model) well-formedness clause 1), the role's interpretations read the decoded state (`InterpretsState`: $\operatorname{ent}$ is the table's first binding, $\mathrm{Res}$ the reserved list), and the message type is inhabited (the addition assignment is a total function on every name and commit).

**Registry and provider roles in one executor** (`Contract/Proofs/Roles.lean`, `provider_of_registry`): contract R for a registry on a retained history gives contract P for its provider part on the same history, if the provider part's requests are not registry requests. Disjointness is a sufficient hypothesis of this theorem only, not a restriction on programs or execution; a role whose classes overlap is legal and its contract P is shown directly. One ordinary Standard Program satisfies both role contracts, with no composite executor type, role-composition mechanism or execution abstraction; registry Create, ordinary provisioning and external provisioning stay distinct.

**Status of the witness conditions.** The implementation choices and theorem conditions of the two witnesses are local witness choices, not general Core requirements: the Create check that the spawn end is not reserved, the fixed reserved list, the FIFO queue and sequence numbers, the addition assignment computed by a search of the history, `ProtocolAnswers`, [the stop contract](#stop), `dec_enc`, `InterpretsState`, `Inhabited Msg` (a technical condition of Lean's total functions, not a semantic restriction), and the empty initial queue. The sequence numbers are the registry program's own state, not a Core request identifier. [the Generic Registry](#generic-registry) is not narrowed to match the witnesses. `Rest := True` establishes no progress guarantee; the witnesses keep [Worker semantics](execution.md#worker-semantics)'s rest and external-waiting semantics. In The realization runs up to composition, Root has no provisioning requests (`isRequest = False`), so the registry witness's provisioning case does not apply there. `Observable` and the typed-initialization condition are sufficient conditions for the validity of these Standard Program witnesses, consistent with observational equivalence and [the Standard Program Model](#standard-program-model); they are not part of the general role contracts, and Local View semantics is unchanged by them.

*Specification versus witnesses.* Core's completion criterion is [the purpose of system composition](#purpose-and-scope)'s: definitions, theorems, realizability. The witnesses are not required to implement everything the specification permits.

| Functionality | Permitted by | Generic Provider witness | Generic Registry witness |
|---|---|---|---|
| ordinary provisioning, finite access grants, handover, refusal | [the Generic Provider](#generic-provider), P | implemented | implemented (provider part, The combined roles run) |
| external provisioning ($\rho=\mathsf{ext}$) | [the Generic Provider](#generic-provider), [the Generic Registry](#generic-registry) | implemented (`external_provisioning_effect`) | not implemented |
| Create, Register, Unregister, Lookup | [the Generic Registry](#generic-registry), R | — | implemented |
| Create with access grants | [the Generic Registry](#generic-registry) ([the Generic Provider](#generic-provider) steps 1–2) | — | not implemented (Create gives no grants) |
| non-empty initial table | [the Generic Registry](#generic-registry) RInit | — | implemented (The runtime registry run) |
| acting as a requester | [method](#method), [policy-conforming answers](#policy-conforming-answers) operation scope | not implemented | not implemented |
| return, cleanup, ending; acting on $\mathsf{Stop}$ | [the stop contract](#stop), [resources](#resources), [executor lifecycle](cem.md#lifecycle) | not implemented ($\mathsf{Stop}$ is ignored) | not implemented ($\mathsf{Stop}$ is ignored) |
| environment acceptance ($\mathsf{Pending}$) | [the initial environment contract](#initial-environment-the-standard-provisioning-contract) | — | not implemented (the composition run's child does) |

Not implemented means only that the witness does not do it. The contracts allow it, and a program that does it is checked against the same contracts. Lifecycle policies, automatic return and cleanup, registry ending, service-replacement management and registry client behaviour belong to SEL or concrete systems where needed.

*Derivations recorded, no separate Lean theorem* (each with its hypotheses; nothing beyond them is claimed):
- **Registry retention / [provider retention](#provider-retention) for the standard programs.** Every transition fragment of the witnesses keeps every endpoint owned on the commit's view: `transition_keeps_owned`, `providerPart_steps_keep_owned`, and `grantSteps_keep_owned` for the provider's fragments, which transfer only endpoints they allocate. The witnesses contain no close and no return. With the Distributed Execution Model simulation (the view's endpoints are the executor's, [validity of held views](distributed.md#validity-of-held-views)), the commit's realization, and Theorem 5.10 (others cannot take an executor's endpoints), the executor owns after each of its commits every endpoint it owned before. *Hypothesis:* the executor's commits follow the witness. It is not a consequence of contracts R or P.
- **Environment inheritance along a chain.** `composition_unit` concludes that $B$ has persistent access to $R$ at $j$ (any $j$ after acceptance up to which the retention hypotheses hold). Applied with $j$ at $B$'s later delivery commit, this gives exactly the next link's delivery-state hypothesis: $R$ owns $\bar d$, with $d$ the endpoint $B$ delivers through. So a finite chain follows by applying `composition_unit` once per link. *Hypotheses:* each link's `CompositionHypotheses` and `RunHypotheses`, canonical names, and the retention of every link's $d$, $\bar d$ and RegistryRef from its delivery on. Without them nothing is claimed.
- **Provider independence ([a requester's choice of environment](#initial-environment-the-standard-provisioning-contract)).** In `CompositionHypotheses` the provisioning commit's child data says only $\mathsf{Pending}(h)$, and the registry $R$ of the conclusion is fixed by the delivery-state condition on the requester's commit. No parameter of the provider determines $R$. *Hypotheses:* those of `composition_unit`.
- **Binding retention.** Concrete Execution Model `owner_kept_along_segment`. **[registry local invariant](#registry-local-invariant):** $\operatorname{ent}$ is a function. **Stop safety, creation independence, dismantling:** [executor lifecycle](cem.md#lifecycle), `terminate_refused_open_view`, [completeness of closed views](distributed.md#completeness-of-closed-views); these are safety only, with no eventual observation, cleanup or termination.
- **Admin-only configuration:** proved for the User–Root composition (`root_admin_only_configuration`, `request_provenance`, with $H_{admin}$). For the Root instance of [the Generic Registry](#generic-registry), only [accepted additions](#accepted-additions) with $\operatorname{Allow}_r$ (additions through $e_0^-$).

**Realization runs.** Each run records separately the properties computed directly on the concrete run and the applications of the general theorems. A provider creating a registry (The runtime registry run) is distinct from one executor implementing both the registry and an ordinary provider role (The combined roles run).

**The provisioning run** (`Core/Runs/Provisioning.lean`). A concrete Concrete Execution Model instance with five types, all Standard Programs: the User ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u), `UserRootParams.userProgram`, only its User part used), Root as the Generic Registry witness, the Generic Provider witness, and two scripted programs that exist only to exercise the run, a client and the provisioned child (witness choices, not Core concepts). The provisioning run establishes construction from the bootstrap, typed Standard Program validity, discovery followed by provisioning, exact initial capabilities with non-empty $G$, successful and refused requests, and actual use of the granted capability. Witness choices of the instance: the witnesses' queues are encoded as message chains (so that equality of messages stays decidable); Root's `Allow` admits Create, Register and Unregister only through $e_0^-$ and Lookup through any endpoint; Root's Create `Prov` allows a provider or a client; the provider accepts every provisioning request at intake and its `Prov` allows the child only for `prov(1)`, with any access grants. The concrete message encoding and the unused `UserRootParams` fields are implementation choices. Environment interpretation: registry data has RegistryRef `Self` ([a self environment](#initial-environment-the-standard-provisioning-contract), an independent registry); every other type has none, for which the clause is void (not [a self environment](#initial-environment-the-standard-provisioning-contract)).
- The run (21 Concrete Execution Model steps from $M_0=\{u,r\}$, one channel, $e_0^-$ reserved, Root's table empty): $u$ writes `create(1,1)` and `create(2,2)`; Root reads both and creates the provider and the client (two commits, each spawn end kept and registered); the client writes `lookup(1)`; Root answers it by fresh binding ($g^+$ to the client, $g^-$ to the provider); the client writes `prov(1)` and `prov(0)` through $g^+$; the provider reads both and provisions the child for `prov(1)` with one access grant, a dup across $e_1^-$ (its endpoint to Root) whose new end goes to the child, hands $f_5^+$ to the client and answers `ok [f₅⁺]`; it refuses `prov(0)` with a written refusal; the child writes `lookup(2)` through its granted end $f_4^+$; Root reads it through $f_4^-$ and answers it, giving the child an endpoint to the client. Releases and reacquisitions let Root, the client and the provider observe arrivals.
- [Program refinement](#program-refinement) (`programs`) from the well-formedness of each program; [type stability](specialized.md#type-stability) on the run (`typed_run`).
- The run as a Core run (`coreRun`), and the witnesses' contracts on it: contract P for the provider (`provider_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout`) and contract R for Root (`registry_satisfies_contract_throughout`, from `GenericRegistry.satisfies_contract_throughout`), at every prefix.
- [Provisioned child](#provisioned-child)/V-2 with non-empty $G$, exactly (`child_exact`, from `provisioning_correctness` with the effect from `provisioning_effect`): right after the provisioning commit the child owns exactly $e_3^-$, $f_4^+$ and $f_5^-$; their peers are held by the provider, Root and the client (`provisioned`).
- Use of the granted capability: Root's right holds $f_4^-$ with the child's request on it (`arrived4`), and Root's answer connects the child to the client (`child_connected`). Both answers reach the client (`answered`).
- Generic lemmas for the witnesses, without changing any contract: well-formedness of each witness as a Typed Program Model program when its policies read only what a Worker observes and `Prov` allows only typed initial data (`GenericProvider.wellFormed`, `GenericRegistry.wellFormed`, with `Observable`); conformance throughout a trace from conformance of each commit (`satisfiedThroughout_of_commits`); creation data stable along a trace with no restore (`stateFrom_journal_prefix`, `creData_prefix`).
- Not in The provisioning run: [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) delivery, environment acceptance and `system_composition` (its hypotheses include [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) delivery, environment acceptance and persistent access; it is applied in The composition run); restores; external provisioning; non-empty initial tables; Stop; decomposition; cleanup.
- Directly computed on the concrete run, not applications of the general theorems: `created`, `discovered` (the fresh binding is shown by computing ownership, not by `discovery_correctness`), `provisioned`, `answered`, `arrived1`–`arrived4`, `child_connected`. Applications of the general theorems: `programs` ([program refinement](#program-refinement)), `typed_run` ([type stability](specialized.md#type-stability)), `provider_satisfies_contract_throughout`, `registry_satisfies_contract_throughout`, `child_exact` (`provisioning_correctness`). The scripted client writes its requests through owned endpoints chosen by its script; it does not read the lookup answer to choose them.

**The runtime registry run** (`Core/Runs/RuntimeRegistry.lean`). A registry created at run time by an ordinary provider, with a non-empty initial table, and a restore with a Worker replacement. The instance has the provisioning run's five types; two programs differ, both witness choices: the provider's `Prov` allows, for `prov(2)` only, registry data whose table has one entry and nothing reserved (with any access grants), and the scripted client writes `lookup(1)`, `prov(2)` and `lookup(7)` through owned endpoints chosen by its script. The created registry $Q$ is an executor of the registry type, with the registry witness and Root's role (it serves Lookup; configuration is accepted only through $e_0^-$, which $Q$ does not hold). Its RegistryRef is `Self` ([a self environment](#initial-environment-the-standard-provisioning-contract), an independent registry).
- The run (24 Concrete Execution Model transitions from $M_0$): the provisioning run's first twelve (Root creates the provider and the client; the client discovers the provider); the client writes `prov(2)` through $g^+$; the provider provisions $Q$ with the initial table $\{7\mapsto f_4^+\}$ and one access grant, a dup across $e_1^-$ whose new end $f_4^+$ goes to $Q$ (the entry names $f_4^+$ by its canonical name, fixed by the provider's right); it hands $f_5^+$ to the client and answers `ok [f₅⁺]`; the client writes `lookup(7)` through $f_5^+$; $Q$ answers it by fresh binding across its entry ($h_1^+$ to the client, $h_1^-$ to Root); a restore to the journal prefix before $Q$'s commit ends every right and drops that commit; another Worker acquires $Q$ under a new right and answers again with new canonical names $h_2$; the client acquires and holds $h_2^+$.
- Applications of the general theorems: [program refinement](#program-refinement) (`programs`); [type stability](specialized.md#type-stability) after the restore (`typed_run`); contract P for the provider (`provider_satisfies_contract_throughout`), contract R for Root (`registry_satisfies_contract_throughout`) and for $Q$ (`registry_Q_satisfies_contract_throughout`), at every prefix, across the restore (from `GenericProvider.satisfies_contract_throughout` and `GenericRegistry.satisfies_contract_throughout`, with creation data stable across the restore, `creData_constant`); [provisioned child](#provisioned-child)/V-2 for a registry child, exactly (`registry_child_exact`, `provisioning_correctness`): $Q$'s data was allowed by `Prov`, is a typed initial state, and $Q$ owns exactly $e_3^-$, $f_4^+$ and $f_5^-$; [registry ownership consistency](#registry-ownership-consistency) for a registry created at run time (`registration_consistency_Q`, `registration_consistency`), whose initial-data hypothesis is checked exactly where $Q$'s retained history is empty: from its creation to its first commit, and again after the restore (`Q_initial_owned`); [discovery by lookup](#discovery-by-lookup) for the lookup after the restore (`discovered_Q`, `discovery_correctness`): the client holds $h_2^+$ and Root, the counterpart of $Q$'s initial entry, holds $h_2^-$, with $h_2$ new.
- Directly computed on the run: `registry_created`, `answered`, `bound_before_restore`, `restored` (after the restore $Q$ has its initial table and owns its entry, the client's `lookup(7)` is unread again, $h_1$ does not exist, no right is held), `found`.
- The provisioning run's conformance proofs of the User and Root are reused through `reindex_translation` (the two instances have the same `ℓ`).
- Not in The runtime registry run: one executor implementing both a registry and an ordinary provider role (distinct from a provider creating a registry); a requester that reads answers and uses the returned endpoints, [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) delivery, acceptance and `system_composition` (The composition run); external provisioning; Stop; decomposition; cleanup and return.

**The composition run** (`Core/Runs/Composition.lean`). The whole composition of [the composition unit](#the-composition-unit) on a concrete run, with a requester that reads the lookup and provisioning answers, records the returned endpoints and uses them; `system_composition` is applied to it. This concrete application establishes that the principal Core composition theorem is realizable. Five types, all Standard Programs: the User ([the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u)), Root as the Generic Registry witness, the Generic Provider witness, and two concrete programs, the requester $A$ and the child $B$ (witness choices, not Core concepts):
- $A$'s data carries a RegistryRef `Endpoint(r)` and the list of endpoints it has recorded. Its intake reads any single message; an `ok [n]` answer to the request it is waiting for (`lookup(1)` in phase 1, `prov(1)` in phase 3) records $n$ and advances the phase. Its transitions: `lookup(1)` through $r$; `prov(1)` through the endpoint recorded from the lookup answer; [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) delivery by inheritance through the endpoint recorded from the provisioning answer (a dup across $r$, the transfer of the new end over the recorded endpoint, one `env` message carrying it).
- $B$'s data carries a RegistryRef and a flag. Its intake turns `Pending(h)` into `Endpoint(d)` when it reads `env(d)` through $h$; its one transition writes `lookup(1)` through its `Endpoint(d)`.
- Root's `Prov` allows, through Create only, a provider (kind 1) or a requester whose RegistryRef is an endpoint (kind 2, [the creator's environment](#initial-environment-the-standard-provisioning-contract): Root creates $A$ with `Endpoint(e₂⁻)`, the far end of its spawn end, whose other end it keeps). The provider's `Prov` allows, for `prov(1)` only, a child with RegistryRef `Pending(h)` ([a requester's choice of environment](#initial-environment-the-standard-provisioning-contract)). Environment interpretation: registry data has `Self` ([a self environment](#initial-environment-the-standard-provisioning-contract)); $A$'s and $B$'s data carry their RegistryRef; the User's and the provider's data have none (not [a self environment](#initial-environment-the-standard-provisioning-contract)).
- The run (20 Concrete Execution Model transitions from $M_0$): `u` writes `create(1,1)` and `create(2,2)` on $e_0^+$; Root creates $P$ (entry $1\mapsto e_1^+$) and $A$ (entry $2\mapsto e_2^+$, RegistryRef `Endpoint(e₂⁻)`); $A$ writes `lookup(1)` through $e_2^-$; Root answers by fresh binding across $e_1^+$ ($g^+$ to $A$, $g^-$ to $P$, `ok [g⁺]` on $e_2^+$); $A$ reads the answer, records $g^+$ and writes `prov(1)` through it; $P$ provisions $B$ with `Pending(f₅⁻)`, hands $f_5^+$ to $A$ over $g^-$ and answers `ok [f₅⁺]`; $A$ reads the answer, records $f_5^+$, duplicates across $e_2^-$, transfers the new end $d^+$ over $f_5^+$ (Root receives $d^-$) and writes `env(d⁺)` on $f_5^+$; $B$ reads `env(d⁺)` through $f_5^-$, records `Endpoint(d⁺)` and writes `lookup(1)` through $d^+$, which reaches Root.
- Applications of the general theorems: [program refinement](#program-refinement) (`programs`); [type stability](specialized.md#type-stability) at the end of the run (`typed_run`, `type_stability_in`); contract P for the provider and contract R for Root at every prefix (`provider_satisfies_contract_throughout`, `registry_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout` and `GenericRegistry.satisfies_contract_throughout`); [the composition unit](#the-composition-unit) steps 1–5 (`composed`, `system_composition`). The result, at the run's observation points ($j_L = 10$, $j_P = 15$, delivery at 17, acceptance at 19, $j = 20$): an accepted lookup executed before 10 connects $A$ and $P$ by the new channel $g$; a request through $g^-$ accepted by $P$ and executed between 10 and 15, while $A$ holds $g^+$, creates $B$ with data allowed by `Prov` and typed ([typed creation](specialized.md#typed-creation)); at 20, $A$ holds $f_5^+$, $B$ holds $f_5^-$, and $B$ has persistent access to Root through $d^+$.
- The hypotheses of `system_composition` are checked on the run, not assumed: canonical names for every commit (`canonicalNames_all`); the ok-answers in the histories retained at 10 and 15, computed by evaluation (`histR10`, `histP15`); the lookup conditions (`lookup_conditions`: $A$ holds $e_2^-$ and $P$ holds $e_1^-$ at the lookup commit, and only the transfer of $g^+$ moves an endpoint, `movesR3`); the provisioning conditions (`provisioning_conditions`: at 14 ≥ 10, `Pending(f₅⁻)`, no `env` on $f_5^+$, only the handover transfer moves an endpoint, `movesP1`); the provider's commits conform to its type (`provider_conforms_each_commit`); retention of $g^+$, $f_5^+$, $f_5^-$, $d^-$, $d^+$ from their allocation (`keptByHolder_gp`, `keptByHolder_f5p`, `keptByHolder_f5n`, `keptByHolder_ddn`, `keptByHolder_ddp`, from `keptByHolder_of`); the delivery and its no-later-move condition (`delivery`, `undisturbed`); no other `env` on $f_5^+$ in $A$'s other commits (`noEnvironmentMessage_other_commits_A`, on `histA20`); $B$'s acceptance contract on its retained history at every prefix (`child_acceptance_throughout`, `child_accepts_environment`); $B$'s RegistryRef kept from its acceptance (`registryRef_kept`).
- Directly computed on the run: `created`, `arrivedL` (the lookup answer reaches $A$ on $e_2^-$), `arrivedP` (`prov(1)` reaches $P$ on $g^-$), `provisioned`, `arrivedA` (the provisioning answer reaches $A$ on $g^+$), `delivered`, `used` ($B$'s RegistryRef is `Endpoint(d⁺)`, it holds $d^+$, Root holds $d^-$, and $B$'s `lookup(1)` is on $d^-$).
- The requester and the child are witness programs of this run. No restore in The composition run (restores are in The runtime registry run).
- Not in The composition run: one executor implementing both a registry and an ordinary provider role; external provisioning; Stop; decomposition; cleanup and return.

**The combined roles run** (`Core/Runs/CombinedRoles.lean`): registry and ordinary provider roles in one executor. The instance reuses the composition run's messages, types, User, encodings, environment interpretation and child program. It makes two witness choices, which are not Core concepts. Root's provider part allows Create of a requester and the ordinary provisioning of `prov(1)` with a child `Pending(h)`; its request classes are disjoint (`req` and `provReq` messages). A requester `A` writes `prov(1)` through its RegistryRef endpoint, to Root itself. Nine Concrete Execution Model steps from the bootstrap, no restore:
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
- [Program refinement](#program-refinement) (`programs`, with Root's `Prov` typed for both creation kinds), [type stability](specialized.md#type-stability) (`typed_run`).
- Contract R for Root at every prefix (`registry_satisfies_contract_throughout`, from `GenericRegistry.satisfies_contract_throughout`).
- Contract P for Root's provider part on the same retained histories (`provider_satisfies_contract_throughout`, from `provider_of_registry` with `request_classes_disjoint`). Both together: `roles_together`.
- [Provisioned child](#provisioned-child)/V-2, exactly, for the ordinarily provisioned child with a non-empty grant (`child_exact`, from `provisioning_correctness`). The effect comes from `provisioningSteps_effect` on the registry's provider fragment (`provisioning_effect_R`).

[Counterparts and handover](#counterparts-and-handover) (`child_counterparts`) is not applied: its no-other-move hypotheses add nothing this run exercises, and the counterparts are computed (`provisioned`). The requester does not read the answer; reading and using answers is the composition run's.

**The external provisioning run** (`Core/Runs/ExternalProvisioning.lean`). External provisioning and independent decomposition. The instance reuses the composition run's messages, types, encodings, environment interpretation, User and Root, and the combined roles run's requester program. Two witness choices, not Core concepts:
- the provider's `Prov` allows, for the external request `prov(1)` only, a child whose RegistryRef is an endpoint among its granted ends ([a provider's environment](#initial-environment-the-standard-provisioning-contract));
- the child program: its intake reads and ignores; in its first phase it returns owned endpoints by $\mathsf{xfer}\ e\ e$; in its second phase it commits $\mathsf{term}$.

The provider's external ingress is a deployment-level exposure through the External API ([the execution and external interfaces](cem.md#interfaces)), not a property of every provider. The run has 15 Concrete Execution Model transitions from $M_0$, with no restore:
- 1–5: as in the composition run.
- 6–7: the provider takes the external request `prov(1)` and provisions $X$ with one access grant: a dup across $e_1^-$, whose new end $f_4^+$ goes to $X$. $X$'s data names `Endpoint(f₄⁺)`. Nothing is handed over and no answer is written.
- 8–10: $X$ returns $e_3^-$, which goes to the provider, and $f_4^+$, which goes to Root.
- 11–13: $X$ releases, acquires under a fresh right with an empty, closed view, and commits $\mathsf{term}$.
- 14–15: the provider takes another external request and provisions $Y$ in the same way.

*Applications of the general theorems:*
- [Program refinement](#program-refinement) (`programs`) and [type stability](specialized.md#type-stability) (`typed_run`).
- [Provisioned child](#provisioned-child)/V-2 for external provisioning, exactly (`external_child_exact`): the effect comes from `external_provisioning_effect` (`provisioning_effect_P`), with $\rho=\mathsf{ext}$, no handover and $N=[\,]$, and then `provisioning_correctness` is applied. $X$'s data was allowed by `Prov` and is a typed initial state. $X$ owns exactly $e_3^-$ and $f_4^+$, with no handover end.
- Contract P for the provider at every prefix (`provider_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout`). Its two commits are external and write no ok-answer, so [policy-conforming answers](#policy-conforming-answers) constrains nothing in them. The witness's external behaviour is what `external_child_exact` shows.
- That $X$ owns nothing after its return (`child_owns_nothing`) is derived from `external_child_exact` and the two returns (`ownerOf_apply_transfer`). This gives the closed view that the `terminate` commit needs (`committable_X2`, [completeness of closed views](distributed.md#completeness-of-closed-views)).

*Computed on the run:*
- `provisioned`;
- `returned`: each returned endpoint goes to the owner of its dual (Rule 5.6). Neither the provider nor Root learns from this that $X$ has ended or will end.
- `ended`: $X$ is no longer an executor and holds no right, while the provider is still live;
- `provisioned2`: the provider provisions again after $X$ ended;
- `histP`: the provider's retained history holds its two external commits.

**Verification summary.** Against [the purpose of system composition](#purpose-and-scope)'s criterion: definitions, theorems and realizability, within the scope stated in the table *Specification versus witnesses* above.

*Definitions* (spec → Lean):

| Definition | Specification | Lean |
|---|---|---|
| Standard Program Model | [the Standard Program Model](#standard-program-model) | `Core/StandardProgram.lean` (`StandardProgram`, `Intake`, `Translation`, `WellFormed`) |
| Interaction contracts [policy-conforming answers](#policy-conforming-answers), [the stop contract](#stop); [the release of resources](#resources) derived | [policy-conforming answers](#policy-conforming-answers) to [resources](#resources) | `Contract/Request.lean` (`AnswersGrounded`, `StopReserved`, `release_step`) |
| Provider contract P | [the provider contract](#provider-contract-p) | `Contract/Provider.lean` (`ProvisioningEffect`, `childHeld`, `Contract`) |
| Registry contract R | [the registry contract](#registry-contract-r) | `Contract/Registry.lean` (`Role`, `Contract`) |
| Environment clause, [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) delivery, acceptance, persistent access | [the initial environment contract](#initial-environment-the-standard-provisioning-contract), [environment statements](#environment-statements) | `Contract/Environment.lean` |
| Core runs, retained histories | [theorem structure](#theorem-structure) [Core runs on the concrete model](#theorem-structure) | `Contract/Trace.lean` |
| Bootstrap | [bootstrap](#bootstrap-the-actual-systems-initial-configuration) | `M0` of every run |
| User, Root (the bootstrap-run program) | [the User program](#user-a-program-for-the-bootstraps-external-entry-executor-u), [the Root program](#root-the-program-of-the-bootstrap-run) | `Core/Bootstrap.lean` |
| Generic Provider, Generic Registry (standard programs) | [the Generic Provider](#generic-provider), [the Generic Registry](#generic-registry); implemented scope in the table above | `Witness/GenericProvider.lean`, `Witness/GenericRegistry.lean` |
| External implementation contracts | [external implementation contracts](#external-implementation-contracts) (a form) | — |

*Theorems* ([guarantees of composition](#guarantees-of-core), [theorem structure](#theorem-structure) → Lean or a recorded derivation → run):

| Guarantee | Lean, or derivation | Applied on a run |
|---|---|---|
| [Core runs on the concrete model](#theorem-structure) | `coreRun_reachable` | every run (`coreRun`) |
| [Result introduction](sel.md#tool) realizability | `commit_applicable`, `prescribed_name_realizability` (inherited) | — |
| [Justified uncertainty](sel.md#tool) open extensibility | the parametric form of every theorem below | every run, instance-specific programs |
| Program correctness [the program guarantees](#standard-program-model) | `programs_of_wellFormed`, `translation_read_handled`, `history_expansion`, `history_follows_graph`, `history_refines`, `history_preserves_invariant` | `programs` in every run; `Runs/ProgramRun.lean` |
| [Policy-conforming answers](#policy-conforming-answers) ([accepted additions](#accepted-additions) shape) | `answer_accepted` | inside `system_composition` (the composition run) |
| [The stop contract](#stop) | `StopReserved`; [executor lifecycle](cem.md#lifecycle), `closed_observed_view_exact` (inherited) | the witnesses' hypotheses in every run |
| [The release of resources](#resources) | `release_step` | the external provisioning run (returns computed: `returned`) |
| [Registry ownership consistency](#registry-ownership-consistency) | `registration_consistency` | the runtime registry run (`registration_consistency_Q`) |
| [Registry retention](#registry-retention), [provider retention](#provider-retention) | recorded derivation (`transition_keeps_owned`, `providerPart_steps_keep_owned`, `grantSteps_keep_owned`, Theorem 5.10) | — |
| [Registry local invariant](#registry-local-invariant) | recorded (`entry` is a function) | — |
| [Accepted additions](#accepted-additions) | `additions_accepted`; contract R for the witness (`GenericRegistry.satisfies_contract`, `GenericRegistry.satisfies_contract_throughout`) | the realization runs up to combined roles (`registry_satisfies_contract_throughout`) |
| Admin-only configuration (User–Root) | `root_admin_only_configuration`, `request_provenance` (with $H_{admin}$) | `BootstrapRun` |
| [Discovery by lookup](#discovery-by-lookup), [discovery of a retained peer](#registry-contract-r) | `discovery_correctness` | the runtime registry run (`discovered_Q`), the composition run |
| [Binding retention](#binding-retention) | `owner_kept_along_segment` (inherited) | the composition run (PeerRetained in `lookup_conditions`) |
| [Provisioned child](#provisioned-child), [initial capabilities of a child](#initial-capabilities-of-a-child) | `provisioning_correctness`, `Provider.childHeld_owner`; contract P for the witness (`GenericProvider.satisfies_contract`, `GenericProvider.satisfies_contract_throughout`) | runs A, B, D (`child_exact`, `registry_child_exact`), E (`external_child_exact`) |
| External provisioning | `external_provisioning_effect` | the external provisioning run |
| [Counterparts and handover](#counterparts-and-handover) | `child_counterparts` | the composition run (inside `system_composition`) |
| Registry and provider roles in one executor | `provider_of_registry` | the combined roles run (`roles_together`) |
| Environment correctness ([environment delivery, retention and observed ownership](#environment-statements)) | `environment_delivery_correctness`, `persistent_access_of_retention`, `observed_ownership` | the composition run |
| [The composition unit](#the-composition-unit) | `composition_unit`, `system_composition` | the composition run (`composed`) |
| Environment inheritance, recursive composition | recorded derivation: `composition_unit` per link | the composition run (one link); the runtime registry run (a registry child) |
| Provider independence ([a requester's choice of environment](#initial-environment-the-standard-provisioning-contract)) | recorded: read off `composition_unit`/`system_composition` | the composition run |
| Lifecycle independence, creation independence | [executor lifecycle](cem.md#lifecycle), `closed_observed_view_exact` (inherited) | the external provisioning run (`ended`, `provisioned2`) |
| Recovery | statements over journal prefixes; [type stability](specialized.md#type-stability) (`type_stability_in`) | the runtime registry run (restore, Worker replacement); [type stability](specialized.md#type-stability) in every run |
| Bootstrap validity | [the guarantees of the concrete model](cem.md#guarantees) | every run (`valid_M0`) |

*Realizability.* The realization runs up to external provisioning, each with the general theorems applied, show the following:
- the contracts are satisfiable together;
- concretely constructed systems meet the theorems' hypotheses, with every hypothesis of `system_composition` checked on the composition run;
- contract conformance and construction (A, B);
- system composition (C);
- role composition (D);
- external provisioning and independent decomposition (E).

*Specification versus witnesses.* What the witnesses implement is stated in the table above. Functionality the specification permits but no witness implements is left to developers, SEL or concrete systems: Stop policies, return, cleanup and ending of standard programs, registry client behaviour, registry Create with grants, registry external provisioning.

*Lean gates* (in `lean/`):
- `lake build` succeeds;
- `#print axioms` in `Checks.lean` shows only `propext` and `Quot.sound`;
- `lake env leanchecker Entelia` exits 0, under a 16 GiB memory limit;
- there is no `sorry`, `admit` or `axiom`.

### Four answers

**For [the Generic Provider](#generic-provider), [the Generic Registry](#generic-registry) and [the initial environment contract](#initial-environment-the-standard-provisioning-contract).**

**RegistryRef, including $\mathsf{Pending}$.**
- **Why necessary.** Standard provisioning must give a new executor its environment, and a program must know which endpoint to use for lookups.
- **Why Core.** It is the standard provisioning contract.
- **Why not derived.** The Concrete Execution Model has no notion of a program's environment.
- **What it excludes.** A machine-level registry relation, implicit environments, an environment chosen by anyone other than the creator's policy or the requester, and environment-dependent work while pending.

**$\mathsf{Registry}[\operatorname{Allow},\operatorname{Prov},\mathrm{Res}]$.**
- **Why necessary.** [the Root program](#root-the-program-of-the-bootstrap-run) mixes Root's policy with the registry semantics, and registries created at run time are required (independent environments; the Session Provider's table).
- **Why Core.** It is a program contract.
- **Why not derived.** [the Root program](#root-the-program-of-the-bootstrap-run) is one instance. Concrete Execution Model's witness `RegistryProgram` registers the endpoint a request is read through and allows duplicate names.
- **What it excludes.** Registry kinds, a privileged Root, and registering reserved endpoints.

**The environment clause and [a requester's choice of environment](#initial-environment-the-standard-provisioning-contract) delivery.**
- **Why necessary.** The requester's environment must reach the child independently of the provider's.
- **Why Core.** It is the provisioning contract of [the Generic Provider](#generic-provider) and the contract of programs that use a registry.
- **Why not derived.** [the provisioning program](#generic-provider-the-provisioning-program) gives no environment.
- **What it excludes.** A provider handling the requester's capabilities ([why delegation is after handover](#why-delegation-is-after-handover-not-through-the-provider)), and an every-executor registry invariant.

**Registry retention and [provider retention](#provider-retention)** are derived from the protocols. They add no definition.

**For the contracts:** [remaining restrictions](#restrictions-that-remain-with-their-justification).

### Not included

**Environments and registries ([provider](#provider) to [environments, composition and decomposition](#environments-composition-and-decomposition)).**

- a global $\mathsf{RegistryOf}$;
- namespace identifiers;
- a mandatory hierarchy;
- an invariant that every live executor holds a registry endpoint;
- registry termination (ending is derived: [resources](#resources), [derived system properties](#derived-system-properties));
- hierarchical or delegated lookup. It would need program transitions and asynchronous interaction, not a different $\operatorname{Allow}$. It is expressible as a Standard Program, without a mechanism.

**Contracts.**

- Administration, a superuser, relaying.
- A common ending state machine; an authorization model; forced termination; a global executor table; lifecycle coupling; garbage collection.
- Changing program code at run time; environment migration or re-delivery; hierarchical lookup; FIFO; global exactly-once.
- Signals other than $\mathsf{Stop}$; atomic replacement; detection or cleanup of dissolved or mis-delivered environments.

**Bootstrap programs ([witness programs](#witness-programs))** (no established requirement):
- *Root policy table, policy order, `assign` protocol and attenuation chain.* Authorization is external.
- *Per-name discovery restriction at Root.* Separate registries give it by composition.
- *Endpoint labels, capability provenance and a general authority-preservation theorem.* Isolation is proved for the programs of a composition, not as a general model.
- *Request–answer correlation keys as a Core scheme* ([no message order](#no-message-order)).
- *List* in Root's protocol.
- *A non-transferability guarantee for endpoints.*

### Restrictions that remain, with their justification

| Restriction | Requirement | Counterexample without it | Why weaker is insufficient | Excludes |
|---|---|---|---|---|
| [Policy-conforming answers](#policy-conforming-answers) | request-driven operations respect the policy ([accepted additions](#accepted-additions) shape) | a lookup or provisioning answered without an accepted request | none weaker gives the [accepted additions](#accepted-additions) shape | ok-answers to the role's own requests without an accepted read and effect steps; nothing else |
| [Registry consistency clause](#registry-contract-r) | [registry ownership consistency](#registry-ownership-consistency) | a dangling entry after the endpoint is given away | none weaker gives [registry ownership consistency](#registry-ownership-consistency) | giving away a designated endpoint without first dropping the designation |
| [Registry additions clause](#registry-contract-r) | [accepted additions](#accepted-additions) | unrequested entries | none weaker gives [accepted additions](#accepted-additions) | entries added outside an accepted request |
| [Fresh-binding clause](#registry-contract-r) | repeated, independent binds ([the registry contract](#registry-contract-r) [fresh-binding clause](#registry-contract-r)) | handing over an existing endpoint uses up the registration or shares one channel among clients | discovery alone does not give independence | lookup answers that are not fresh bindings; other access protocols stay available as non-Core protocols |
| P "exactly" | [initial capabilities of a child](#initial-capabilities-of-a-child) equality | a child given capabilities the policy did not choose | inclusion only does not give [initial capabilities of a child](#initial-capabilities-of-a-child)'s equality | extra transfers to a child in its creating commit |

Not restrictions of Core: shared retention; the ending path and $\mathsf{xfer}\ e\ e$ as definitions; no provisioning or lookup while ending; the self-channel lookup exclusion; the environment use condition and the race repair; required decoders for accepted work, designations and ending; the stop acceptance obligation; Administration.
