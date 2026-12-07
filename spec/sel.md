# Entelia-SEL (Standard Executor Library)

**Not part of v0.1.0. Proposal 2026-12-07, for review; not approved; developed on `docs/sel-spec` for a later version. Replaces the draft of 2026-12-06/07 (correspondence at the end).** This is SEL's specification phase: no Lean before approval. Standard functionality over Entelia-Core ([`core.md`](core.md), closed 2026-12-07) and CEM ([`cem.md`](cem.md)), both used unchanged, and through them over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(derived)** add no definition: they show how Core and CEM semantics give the result. Items marked **(proposed)** add a definition, a program contract or an assumption. Each carries the four answers (why necessary, why SEL, why not derived, what it excludes). Core's definitions, contracts and theorem statements are fixed; nothing here changes them.

## SEL0. Purpose, scope and completion criterion

**Purpose (proposed).** Core makes arbitrary executors interoperable and composable. It knows no users and no external functionality beyond the general form $\mathcal B_\tau[\mathcal F]$ (`core.md` C3.7). **SEL fixes the few common meanings by which independently developed external functionality (identity providers, agent harnesses, tools) becomes part of an Entelia system and interoperates there:**
- which external user a set of executors acts for, and with which access;
- how a caller asks an executor backed by external functionality for a result, and what a result it reads means;
- what an executor backed by external functionality guarantees about its committed state and its external effects under Worker failure and restore.

SEL standardizes contracts, not implementations. Reasoning, tool algorithms, protocols such as MCP, authentication protocols, storage and models are external (C3.7).

**The criterion for a standard executor (proposed).** A program or contract belongs to SEL only if independently developed programs must agree on it to interoperate, and Core does not already give it. Otherwise it belongs to the Example System (SEL8) or to a developer. Overview §1.2's executor test applies too: a standard executor exists only where durable state, an independent lifecycle, recovery or channel interaction is needed.

**Completion criterion (proposed; the lesson of `core.md` C0).** SEL is complete when it provides three things:
- **Definitions:** the external relations, the shared call protocol and the minimal program contracts of SEL1–SEL5.
- **Theorems:** the general properties of SEL6, each under its stated hypotheses. A property that follows directly from Core, CEM or the lower models is recorded with its derivation and hypotheses, with no new Lean.
- **Realizability:** conforming programs exist, and two representative runs of the Example System meet the hypotheses of the general theorems (SEL7).

Completeness of SEL is not completeness of the Example System, nor of a production agent platform. What the contracts permit (session ending, reconfiguration, revocation, further services) is general semantics, not witness functionality.

**What SEL adds.** No machine state, operation, transition, right, executor kind, authority model or general effect framework. Every SEL executor is an ordinary executor a developer could write with the SDK (overview §1.2). The type split $\mathcal T=\mathcal T_{\mathrm{Core}}\sqcup\mathcal T_{\mathrm{SEL}}\sqcup\mathcal T_{\mathrm{dev}}$ records origin, not privilege; G1–G6 hold for every $\mathcal T$ (`cem.md` K2.3).

| In SEL | Not in SEL (Example System, developer, or external) |
|---|---|
| $\operatorname{Auth}$, $\operatorname{Allow}$ as external relations; VerifiedAuth (SEL1) | authentication protocols, role models, policy languages, an Auth executor |
| Session Provider and Session as instances of Core's Provider and Registry (SEL2) | user management, session ending and timeout policies, administration UIs |
| the call protocol (SEL3) | tool schemas, MCP, model APIs |
| the Tool contract, with effect classes (SEL4) | the functions tools compute; Workspace, Sandbox, Model, MCP, human interaction as types |
| the Agent contract (SEL5) | reasoning, planning, memory, context management, subagent strategies |
| SEL-1–SEL-6 (SEL6) | correct answers, goal achievement, exactly-once effects, sandbox isolation |

## SEL1. External authorization (proposed)

**External relations.** SEL fixes no structure for them:

$$\operatorname{Auth}:\mathcal K\rightharpoonup\mathcal U\times\mathcal C,\qquad \operatorname{Allow}\subseteq\mathcal U\times\mathcal C\times\mathcal Q.$$

- $\mathcal K$ are credentials, $\mathcal U$ users and $\mathcal C$ verified claims. With OIDC, a user is an `(iss, sub)` pair and the claims carry roles or groups.
- $\mathcal Q$ are the requests programs decide on. SEL names two kinds: $\mathsf{createSession}$ and $\mathsf{access}(n)$ for a service name $n$. RBAC, ABAC or a policy engine all fit.

**VerifiedAuth.** A hypothesis on a Worker (SEM S6), never a consequence of the model. When the Worker accepts a credential $k$ in a local execution, the $(u,c)$ it uses is $\operatorname{Auth}(k)$, and its $\operatorname{Allow}$ answers are the external policy's. Token checks are Compute and external interaction.

**Authorized acceptance (optional clause).** A program that claims it decides a request class $Q$ from a credential the request carries:

$$\operatorname{Accepted}(k,q)\ \wedge\ \operatorname{Auth}(k)=(u,c)\ \Longrightarrow\ \operatorname{Allow}(u,c,q).$$

This is Core's X1 (`core.md` C3.4) with the policy $\operatorname{Allow}\circ\operatorname{Auth}$. It is a clause a program claims, not a system-wide model. Holding a channel to a service is not authorization at that service unless its program claims the clause.

- **Why necessary.** The established goal of per-user environments of different authority (`core.md` C0 levels table) needs authority decided outside Entelia to reach executors in a checkable way.
- **Why SEL.** Core knows no users (`cem.md` K0; `core.md` C3.4: "authentication, user identity, credentials and specific access control are SEL's").
- **Why not derived.** $\operatorname{Auth}$ and $\operatorname{Allow}$ are external inputs. Only the clause's shape is X1's.
- **What it excludes.**
  - an Entelia authentication system, role model, policy language or Auth executor;
  - authority attached to messages rather than to verified credentials or held endpoints;
  - a general system-level isolation theorem. Isolation is a property of a given composition, shown on its programs (SEL7, run S1).

## SEL2. Session Provider and Session (proposed: two policies, no new contract)

**Purpose.** Each external user gets their own environment: an executor exposed to them, offering exactly the services the external policy allows and the system can give. External users own no endpoint (`cem.md` K4), so this entry point is how external identity becomes executors' access.

**SEL2.1 Session Provider.** A Generic Provider (`core.md` C4.1) with contract P, its policy $\operatorname{Prov}_{\mathrm{Session}}$, and a name map $D_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ in its data.
- **$D_{SP}$** is fixed when the Session Provider is created: its initial capabilities and initial data, by V-1/V-2 of the provisioning that creates it (as in Core Run B). Reconfiguration through a register path is permitted (`core.md` C5.1) but not required.
- **Entry.** A session request is external input ($\rho=\mathsf{ext}$) on the Session Provider's External API, which the deployment exposes (`cem.md` K4). It carries a credential $k$. The new Session is exposed to its user through the External API.
- **Policy.** $\operatorname{Prov}_{\mathrm{Session}}(\Lambda,\mathsf{ext},k,s',\langle\mathrm{Session},s_0\rangle,G)$ holds iff:
  1. $\operatorname{Auth}(k)=(u,c)$ and $\operatorname{Allow}(u,c,\mathsf{createSession})$;
  2. $s_0=\operatorname{init}(u,c,T)$ with $T=\{(n,f_{D_{SP}(n)}):D_{SP}(n)\in G\}$, the Session's ends of the grants under canonical names;
  3. $G=\{D_{SP}(n):n\in\operatorname{dom}D_{SP},\ \operatorname{Allow}(u,c,\mathsf{access}(n)),\ D_{SP}(n)\in O^\Lambda\}$;
  4. the environment clause is E0: the Session is an independent registry (`core.md` C6.1).
  
  A request without a valid credential, or not allowed, is refused (dropped: external requests get no answer, `core.md` C4.1).

**SEL2.2 Session.** One Standard Program (`core.md` C9) with two parts, as Core Run D combines two roles in one executor.
- **Registry part.** A Generic Registry (`core.md` C5.1) with RegistryRef $=\mathsf{Self}$ and contract R. Its initial table is $T$ (`core.md` RInit). Its $\operatorname{Allow}$ accepts lookups through endpoints in its table's environment. It needs no register path.
- **Requester part.** On input from its user, it asks a provider in its table for an executor, and delivers itself as the child's environment (`core.md` C6.1 E3, inheritance from a Self registry). It keeps H1 and H2 of EnvironmentAccess (`core.md` C6.1). Core gives requesters no contract; this is the Session's program.
- **External input.** The Session's Worker accepts input only with a credential that verifies to its $u$ (VerifiedAuth). It observes arrivals by release and acquire (`cem.md` K4).

Ending a Session (return or close its endpoints, then $\mathsf{term}$) is permitted by Core (C3.6) and is an Example System choice. R-2 is a witness property, not part of contract R (`core.md` C5.1), so it needs no contract extension.

- **Why necessary.** Per-user environments are the established first goal, and an external user needs an executor that holds their access.
- **Why SEL.** The policies use $\operatorname{Auth}$ and $\operatorname{Allow}$ (SEL1), which Core does not know. Every system with external users needs the same entry point, so it is standard, not application-specific.
- **Why not derived.** The Provider and Registry semantics are Core's; the two policies are new instances.
- **What it excludes.**
  - a Session type with its own contract;
  - a Session Provider that is a registry (nobody looks up in it);
  - mandatory reconfiguration, session lifecycle or revocation machinery.

## SEL3. The call protocol (proposed)

**Requirement.** Agents, tools and their callers are developed independently. A caller must be able to ask a service backed by external functionality for a result, and to know which of its calls a result it reads answers. Payloads are unordered multisets (`core.md` C3.2), so the pairing must be in the messages.

**Definition.**
- One shared pair of message classes, fixed once by the protocol like X2's $\mathsf{Stop}$ (`core.md` C3.5):
  - $\mathsf{call}(\kappa,q)$, written by the caller through $c$;
  - $\mathsf{reply}(\kappa,\mathit{out})$, written by the service through $\bar c$, with $\mathit{out}=\mathsf{ok}(r)$ or $\mathsf{uncertain}$.
- Keys $\kappa$ are the caller's. The answer relation is $\operatorname{ans}(\mathsf{reply}(\kappa,\mathsf{ok}(r)))=(\mathsf{call}(\kappa,q),\mathsf{ok}(r))$ for the call with key $\kappa$ on that channel (`core.md` C3.4).
- **Caller discipline.** A caller that claims correspondence (SEL-5) uses each key at most once on a channel. One channel per call, obtained by $\mathsf{dup}$, is the special case of one key.
- **Service obligation.** None beyond the program contracts of SEL4 and SEL5. A service may refuse, delay or never answer.

- **Why necessary.** Without a shared encoding and key discipline, an Agent and a Tool written independently cannot pair results with calls (C3.2).
- **Why SEL.** It is the meaning shared by SEL's external-functionality programs. Core deliberately removed request–result association (`core.md` C3.4, X-1 removed) because Core's own roles do not need it.
- **Why not derived.** Core fixes only X1's shape and $\mathsf{Stop}$; it fixes no call or reply class.
- **What it excludes.**
  - ordering, sessions, streaming or schemas in the protocol;
  - a global request identifier;
  - any obligation to answer;
  - tool or model APIs (MCP and the others are adapters inside implementations).

## SEL4. Tool (proposed)

**Purpose.** An executor that offers a function supplied by an arbitrary external implementation: a library, an HTTP API, a shell command, an MCP server, a model, a sandbox, a human. These are Tool instances with different $\mathcal F_T$, not types.

**External semantics.** $\mathcal F_T\subseteq S_T\times Q_T\times S_T\times R_T$, a functional relation, not an algorithm, and an **effect class**, one of the following:

| Class | $H_{\mathcal F_T}$ (an assumption on the implementation) |
|---|---|
| read-only | the call has no external effect |
| idempotent | repeating a call gives the same effect as once |
| deduplicated | the implementation performs at most one effect per key $\kappa$ it is given |
| non-repeatable | none |

**Internal semantics** ($\mathcal B_{\mathrm{Tool}}[\mathcal F_T]$, as a Standard Program or directly). The Tool's state holds $s\in S_T$ and a record $\mathit{rec}:\kappa\rightharpoonup\{\mathsf{intent}(q),\mathsf{done}(q,r)\}$ per call channel.
1. **Read** $\mathsf{call}(\kappa,q)$ through $\bar c$.
2. **Invoke** the implementation in Compute: the external effect.
3. **Commit** $s'$ and $\mathit{rec}(\kappa)=\mathsf{done}(q,r)$, with $(s,q,s',r)\in\mathcal F_T$, and write $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $\bar c$, in one commit.

For the **non-repeatable** class only, an intent commit comes first. A commit records $\mathit{rec}(\kappa)=\mathsf{intent}(q)$ before the invocation. Invocation then happens only in an execution whose view has $\mathit{rec}(\kappa)=\mathsf{intent}(q)$ and was acquired after that commit; this is a hypothesis on the Worker. A view showing an intent with no result means uncertain work: the Tool answers $\mathsf{reply}(\kappa,\mathsf{uncertain})$ and does not invoke again.

**Contract (proposed).**
- (T1) **Grounded replies.** Every $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ written through $\bar c$ answers a $\mathsf{call}(\kappa,q)$ read through $\bar c$ in that commit or an earlier one. The commit that writes the reply records $\mathsf{done}(q,r)$ with a step in $\mathcal F_T$. This is X1 with $\operatorname{ResultOf}$ the $\mathcal F_T$ step.
- (T2) **One result per key.** A commit records $\mathsf{done}$ for $\kappa$ only if its view has no $\mathsf{done}$ for $\kappa$. For the non-repeatable class, its view also has $\mathsf{intent}(q)$.
- (T3) **Uncertain only when uncertain.** $\mathsf{reply}(\kappa,\mathsf{uncertain})$ only if the view has $\mathsf{intent}$ and no $\mathsf{done}$ for $\kappa$.

**Guarantees.** SEL-3 and SEL-4 (SEL6).

**Limits.** No exactly-once effect, no correctness of $\mathcal F_T$ itself, no at-most-once for non-repeatable effects across a restore that drops the intent, nothing about a revoked Worker still calling out (`cem.md` K4).

- **Why necessary.** The established requirement (overview §1.2, Tool) is the relation between a tool's external effects and its logical execution under Worker failure and restore. Callers can only rely on that relation if it is a contract.
- **Why SEL.** It is Tool-specific (`core.md` C3.7: effect assumptions specific to tools are SEL's).
- **Why not derived.** Core gives atomic commits and replayed state, but no record discipline that ties an external call to committed state.
- **What it excludes.**
  - an effect log or external-world model in the formal semantics (effects stay $H_{\mathcal F_T}$);
  - retries, timeouts and compensation as contract;
  - Workspace, Sandbox, Model, MCP and human interaction as standard types.

## SEL5. Agent (proposed)

**Purpose.** An executor that carries out tasks with an arbitrary external Agent implementation (any harness), and survives Worker failure from committed state.

**External semantics.** $\mathcal F_A\subseteq H_A\times I_A\times H_A\times O_A$.
- $H_A$ is the durable work state the implementation uses.
- $I_A$ are inputs: task calls, replies to its own calls, messages.
- $O_A$ are outputs: task replies, calls to tools and agents, provisioning requests.

SEL defines no algorithm.

**Internal semantics** ($\mathcal B_{\mathrm{Agent}}[\mathcal F_A]$). Each commit:
1. reads inputs from channels it holds;
2. takes one $\mathcal F_A$ step in Compute;
3. commits the new work state $h'\in H_A$;
4. writes the outputs.

Continuous work is a sequence of commits. A subagent is an Agent provisioned like any executor; there is no Subagent type.

**Contract (proposed).**
- (A1) **Committed work state.** The Agent's committed state is the $H_A$ component of the last $\mathcal F_A$ step. Harness state not committed is either reconstructible from committed state or lost, as the implementation's contract ($H_{\mathcal F_A}$) says.
- (A2) **Grounded task replies.** As (T1). Every $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ answers a task $\mathsf{call}(\kappa,q)$ read earlier through the same end, and is an output of an $\mathcal F_A$ step in its commit.
- (A3) **Calls by the caller discipline** (SEL3), when it claims SEL-5 for its own calls.

**Guarantees.** SEL-3, SEL-5 for its calls, SEL-6 (SEL6).

**Limits.** Not guaranteed:
- correct reasoning, goal achievement or reliable model output;
- termination of the implementation;
- recovery of uncommitted harness state;
- that an Agent resumes. That needs a Worker to run it (E12 progress conditions) and, for harness state, the implementation's recovery contract.

- **Why necessary.** Agent harnesses change independently of Entelia (overview §1.2). Any harness must plug in through one adapter contract, and callers and subagents must be able to rely on its replies.
- **Why SEL.** Agent-specific (`core.md` C3.7).
- **Why not derived.** Core gives the form $\mathcal B_\tau[\mathcal F]$ only; which part of the state is committed and how replies relate to $\mathcal F_A$ is this contract.
- **What it excludes.**
  - agent algorithms and memory models;
  - a Subagent type;
  - orchestration patterns as contracts.

## SEL6. Guarantees

Every guarantee is of the form $H_{\mathcal F}\wedge\operatorname{Conforms}_A\Rightarrow G$ (`core.md` C3.7). Core's C8 guarantees, including recovery and P/R, apply unchanged.

| | Guarantee | Hypotheses | Status |
|---|---|---|---|
| SEL-1 | **Authorized provisioning.** A Session $b$ created on a request with $\operatorname{Auth}(k)=(u,c)$ has $\operatorname{Allow}(u,c,\mathsf{createSession})$, data $\operatorname{init}(u,c,T)$, and owns exactly its spawn end and its ends of $G$ (SEL2.1 item 3): what the policy allows **and** the provider holds. | VerifiedAuth for the Session Provider's Worker; it conforms (P); canonical names | **derived**: V-1/V-2 for external provisioning through the witness effect lemma `ext_effect` (as Run E's `ext_exact`) with $\operatorname{Prov}_{\mathrm{Session}}$. No new Lean; applied in run S1. |
| SEL-2 | **Authorized acceptance.** A program claiming the clause accepts only allowed requests. | VerifiedAuth; it conforms | **derived**: `answer_accepted` with policy $\operatorname{Allow}\circ\operatorname{Auth}$. |
| SEL-3 | **Grounded replies.** Every ok-reply of a conforming Tool or Agent answers a call read through the same end, no later, with an $\mathcal F$ step in its commit. | conforms (T1/A2) | **derived**: `answer_accepted` and AnswersGrounded with $\operatorname{ResultOf}$ the $\mathcal F$ step. |
| SEL-4 | **Tool record.** In every retained history of a conforming Tool: at most one $\mathsf{done}$ per key; for the non-repeatable class each $\mathsf{done}$ follows its $\mathsf{intent}$; after a restore, the uncertain keys are exactly the intents without $\mathsf{done}$ in the retained prefix. | conforms (T2/T3) | **proposed theorem** (Lean, on the contract): induction over the retained history with `state_follows_graph`/P-7. |
| SEL-5 | **Call correspondence.** If a caller $A$ holds $c$ from writing $\mathsf{call}(\kappa,q)$ until it reads $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $c$, uses $\kappa$ once on $c$, and $\bar c$ is held by a conforming service $S$ whenever a reply is written through it, then $S$ read *that* call and $r$ is an $\mathcal F_S$ result for $q$. | caller discipline; retention of $c$ and $\bar c$; $S$ conforms | **proposed theorem** (Lean): G5 provenance (`origin_from`) twice, with SEL-3. This is the pairing of overview §1.2 (Model, human interaction). |
| SEL-6 | **Agent recovery.** After a restore, the Agent's state is the work state of the last $\mathcal F_A$ step in the retained prefix. | conforms (A1) | **derived**: C9 P-7, `cem.md` G3; resumption under E12 progress. |

**Recorded derivations, with no Lean** (effects are hypotheses, not modelled):
- read-only and idempotent: repetition after Worker failure or restore is harmless, by $H$;
- deduplicated: at most one effect per key, if $\kappa$ is in committed data before the call and survives restore, by $H$ and SEL-4;
- non-repeatable: at most one invocation per key as long as the intent is retained, under the Worker hypothesis of SEL4 and no revoked Worker calling out. No guarantee if a restore drops the intent.

**Not claimed.** Isolation of users in general (shown per composition, run S1), revocation (a service refuses under the policy's current answer when it claims the clause; SEL2 removes no endpoint), and exactly-once.

## SEL7. Formalization and acceptance (after approval)

| Stage | Work |
|---|---|
| L1 | Definitions: $\operatorname{Auth}$, $\operatorname{Allow}$ as parameters; $\operatorname{Prov}_{\mathrm{Session}}$; the call classes; the Tool and Agent contracts as propositions over retained histories. |
| L2 | SEL-4 and SEL-5. |
| L3 | Minimal witnesses: the Session Provider as the Generic Provider witness with $\operatorname{Prov}_{\mathrm{Session}}$; a Session program (registry with requester and external input); one Tool and one Agent as Standard Programs with concrete $\mathcal F$. They implement only what the runs need. |
| L4 | Run S1 and run S2 (below), then the closing review and the four gates. |

**Run S1 (authorization and composition).**
1. From the bootstrap, a Session Provider is created with $D_{SP}=\{\mathit{tool}\mapsto t,\ \mathit{agents}\mapsto a\}$.
2. Two external session requests, with credentials of users $u_1$ (allowed $\mathit{tool}$ and $\mathit{agents}$) and $u_2$ (allowed $\mathit{agents}$ only), and one request with an invalid credential, refused.
3. Session 1 provisions an Agent and delivers itself (E3, Self).
4. The Agent looks up $\mathit{tool}$ in Session 1, calls the Tool, reads the reply, and answers its task.

Applied: SEL-1 for both Sessions; SEL-3 and SEL-5 for the call; Core P, R and EnvironmentAccess. Computed: Session 2 never holds an endpoint to the Tool in the run.

**Run S2 (recovery and effects).**
1. A non-repeatable Tool commits an intent; its Worker fails and is revoked.
2. Another Worker sees the intent with no result, answers $\mathsf{uncertain}$ and does not invoke.
3. A restore past an Agent commit; the Agent's state is the retained work state.

Applied: SEL-4, SEL-6, Core's recovery.

No further run: other compositions follow from the general theorems.

## SEL8. The Example System (proposed; application, not SEL)

**A team agent workspace.** Members of a team sign in with an external OIDC provider. Each gets a Session. In it they start agents that work on a shared code repository through tools. Its purpose is to show SEL in a real composition and to hold application-specific features out of SEL.

| Component | Built from | Application-specific choices (not SEL) |
|---|---|---|
| Identity and policy | OIDC IdP; $\operatorname{Allow}$ from group claims (`viewer`, `developer`) | the role model and rules |
| Session Provider, Sessions | SEL2 | session ending on sign-out or timeout; the UI over the External API |
| Agent Provider | Core Generic Provider | which harness; per-team limits |
| Coding agent | SEL5 Agent with an external harness | prompts, planning, memory, subagent use |
| Model | SEL4 Tool, read-only, $\mathcal F$ = the inference provider's relation | model choice, caching |
| Repository | SEL4 Tool, deduplicated writes by key; claims authorized acceptance (per-user write rights) | storage backend, file layout, conflict handling |
| Sandbox runner | SEL4 Tool, non-repeatable (runs commands) | container technology, resource limits |
| Approval | SEL4 Tool whose implementation is the user, through their Session's external input | when approval is asked |

Policy example: `viewer` gets Model and Repository read; `developer` also gets the Sandbox and Repository writes. Run S1 and run S2 are slices of this system. The full system is built in `entelia` with the SDK. It is not part of SEL's completion.

## SEL9. Records

**Correspondence with the draft of 2026-12-06/07.**

| Draft | Proposal |
|---|---|
| SEL0 purpose; Phase I/II | SEL0 with the standard-executor criterion and the completion criterion; no phases |
| SEL1 table of Core facts | used throughout; Core's facts are in `core.md` C1 and C3–C9 |
| SEL2 program specification headings | `core.md` C3.7's form, used in SEL4 and SEL5 |
| SEL3.1 $\operatorname{Auth}$, $\operatorname{Allow}$, VerifiedAuth | SEL1 |
| SEL3.1 Session Provider as a registry with a register path | SEL2.1: a Provider; $D_{SP}$ fixed at its creation; reconfiguration permitted, not required |
| SEL3.1 Session lifecycle extension of R-2 | removed: R-2 is a witness property (`core.md` C5.1); ending is an Example System choice |
| SEL3.1 Session configuration from its user | removed (rule 0) |
| SEL3.2 Authorized provisioning | SEL-1, derived from V-1/V-2 |
| SEL3.3 Protected services | SEL1 authorized acceptance; SEL-2 derived from X1 |
| SEL4 Agent | SEL5, with (A1)–(A3) |
| SEL5 Tool | SEL4, with (T1)–(T3) and the call protocol SEL3 |
| SEL5.2 Workspace, Sandbox, Model | Tool instances in the Example System (SEL8) |
| SEL6 system composition | runs S1 and S2 and SEL8 |
| SEL7 SEL-1–SEL-4 | SEL-1–SEL-6 |
| SEL8 formalization | SEL7 |

**Removed under design rule 0.**
- Entelia's own authentication, roles, policy language and Auth executor.
- A Session type with its own contract; Session lifecycle and configuration in SEL.
- Workspace, Sandbox, Model, MCP and human interaction as standard types.
- A generic Environment type; a Subagent type.
- An external-effect framework; exactly-once.
- SEL definitions of agent algorithms, tool protocols, storage or models.
