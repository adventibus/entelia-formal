# Entelia-SEL (Standard Executor Library)

**Revision 4 draft, 2026-12-08, for review; not approved.** Proposed to replace revision 3 (approved 2026-12-07; L1 approved 2026-12-08) on approval. It integrates the revision 4 scope proposal ([`../reports/2026-12-08-sel-revision-4-proposal.md`](../reports/2026-12-08-sel-revision-4-proposal.md)) with the corrections of the SEL-S1 review ([`../reports/2026-12-08-sel-s1-review.md`](../reports/2026-12-08-sel-s1-review.md), findings F1–F15). Revision 3's definitions SEL1–SEL5, its theorem statements SEL-1–SEL-5 and the L1 definitions are unchanged, except the descriptions added to SEL2.1 (SEL6). No Lean for the added scope before approval. Not part of v0.1.0; developed on `docs/sel-spec`. Standard functionality over Entelia-Core ([`core.md`](core.md), v0.1.0) and CEM ([`cem.md`](cem.md)), both used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md). The Example System is a separate design document, [`example-system.md`](example-system.md), outside SEL's completion.

Items marked **(derived)** add no definition: they show how Core and CEM semantics give the result. Items marked **(proposed)** add a definition, a program contract or an assumption, each with the four answers (why necessary, why SEL, why not derived, what it excludes). Core's definitions, contracts and theorem statements are fixed (v0.1.0); nothing here changes them. Section numbers changed in this revision (map in SEL15); theorem labels did not.

## SEL0. Purpose, scope and completion criterion

**Purpose (approved in direction).** Core makes arbitrary executors interoperable and composable; it knows no users and no external functionality beyond the general form $\mathcal B_\tau[\mathcal F]$ (`core.md` C3.7). **SEL fixes the few common meanings by which independently developed external functionality (identity providers, agent harnesses, tools) becomes part of an Entelia system and interoperates there:**
- which external user a set of executors acts for, and with which access;
- how a caller asks an executor backed by external functionality for a result, and what a reply it reads means;
- how a client finds what its environment offers, and how shared external resources (workspaces, sandboxes) are reached within a scope;
- how standard executors are created with their initial state and environment, and how their work survives the loss of an activation;
- what such an executor guarantees about its committed state and its external effects under Worker failure and restore.

SEL standardizes contracts, not implementations. Reasoning, tool algorithms, protocols such as MCP, authentication protocols, storage and models are external (C3.7).

**Criterion for a standard executor or contract.** It belongs to SEL only if independently developed programs must agree on it to interoperate and Core does not already give it. Otherwise it belongs to the Example System or to a developer. Overview §1.2's executor test applies to standard executors. Not being an SEL type says nothing about how a feature is implemented: a Workspace or a Workflow may be an ordinary executor with its own state and lifecycle.

**Completion criterion (approved in direction).**
- **Definitions:** SEL1–SEL10 (SEL11 is derived).
- **Theorems:** SEL12, each under its stated hypotheses. Properties following directly from Core, CEM or the lower models are recorded with their derivations, with no new Lean.
- **Realizability:** conforming programs exist, and runs S1–S3 (SEL13) meet the hypotheses of the general theorems.

Completeness of SEL is not completeness of the Example System. What the contracts permit (session ending, reconfiguration, further services) is general semantics, not witness functionality.

**What SEL adds.** No machine state, operation, transition, right, executor kind, authority model, external-world model or effect framework. Every SEL executor is an ordinary executor a developer could write with the SDK.

**Common setting of every statement below.** A CEM run $tr$ (Core's `RunHypotheses`) with canonical names (`CanonicalNamesAll`) and empty payloads in $M_0$ (G5's hypothesis). $J_t$ is the journal at trace index $t$; $\mathcal H_x(t)$ is the retained history of executor $x$ at $t$ (`retainedHistory`), restores included. Retained histories are linked from creation data (`retained_linked`). A program **conforms** when the commits of its retained history are in its program relation $\mathcal B_\tau[\mathcal F]$ (SEM S3), which for external functionality is a hypothesis on its Worker (C3.7).

## SEL1. External authorization (proposed; corrected ①)

**External relations**, parameters of every statement, fixed for a run; SEL fixes no structure for them:

$$\operatorname{Auth}:\mathcal K\rightharpoonup\mathcal U\times\mathcal C,\qquad \operatorname{Allow}\subseteq\mathcal U\times\mathcal C\times\mathcal Q.$$

$\mathcal K$ credentials, $\mathcal U$ users, $\mathcal C$ verified claims (with OIDC, a user is an `(iss, sub)` pair and claims carry groups); $\mathcal Q$ the decisions programs ask for, including $\mathsf{createSession}$ and $\mathsf{access}(n)$ for a service name $n$.

**Authorization predicate.** For a request class with a credential projection $\operatorname{cred}$ and a decision projection $\operatorname{dec}$ (each request $m$ carries $\operatorname{cred}(m)\in\mathcal K$ and asks for $\operatorname{dec}(m)\in\mathcal Q$):

$$\operatorname{Authorized}(m)\ :\Longleftrightarrow\ \exists u\,c.\ \operatorname{Auth}(\operatorname{cred}(m))=(u,c)\ \wedge\ \operatorname{Allow}(u,c,\operatorname{dec}(m)).$$

An undefined $\operatorname{Auth}(\operatorname{cred}(m))$ (an invalid credential) makes $\operatorname{Authorized}(m)$ false.

**Three things kept apart.**

| | What it is | What SEL claims |
|---|---|---|
| **Acceptance policy** | $\operatorname{Authorized}$ used as the program's acceptance predicate ($\operatorname{Acc}$ of `core.md` C3.4, or of SEL3) | nothing by itself: an internal decision with no observable effect is not constrained |
| **Authorized answers** | a guarantee on ok-answers: Core X1 (`AnswersGrounded`) or SEL3's keyed grounding, with $\operatorname{Acc}=\operatorname{Authorized}$ | SEL-2: every ok-answer rests on a read of an authorized request |
| **Authorized effects** | a program contract on effects that no answer declares (external provisioning, actions on external input): every commit with such an effect for request $m$ has $\operatorname{Authorized}(m)$ on the view at the effect | a program obligation; Core's X1 does not give it. Used by SEL-1 through $\operatorname{Prov}_{\mathrm{Session}}$ |

**VerifiedAuth.** The hypothesis that a Worker's commits conform to a program relation in which $\operatorname{Auth}$ and $\operatorname{Allow}$ are the actual external relations: token checks and policy queries are Compute and external interaction (SEM S6). In the formal statements it is the conformance hypothesis itself; it is never a consequence of the model.

- **Why necessary.** Per-user environments of different authority are the established goal (`core.md` C0 levels table); authority decided outside Entelia must reach executors checkably. The correction makes an invalid credential unacceptable, and separates what X1 gives (answers) from what must be a program obligation (unanswered effects).
- **Why SEL.** Core knows no users; `core.md` C3.4 assigns identity, credentials and access control to SEL.
- **Why not derived.** $\operatorname{Auth}$, $\operatorname{Allow}$ are external inputs; the effect contract is a new program obligation.
- **What it excludes.** An Entelia authentication system, role model, policy language or Auth executor; authority attached to messages rather than to verified credentials or held endpoints; time-varying policies inside the model (a policy change is outside a run's fixed relations; revocation is not claimed); a general isolation theorem (isolation is computed on run S1).

## SEL2. Session Provider and Session (proposed: policies on Core programs; corrected ⑤)

**Purpose.** Each external user gets their own environment: an executor exposed to them, offering exactly the services the external policy allows by name and the system can give. External users own no endpoint (`cem.md` K4).

**SEL2.1 Session Provider.** A Generic Provider (`core.md` C4.1) whose role has the policy $\operatorname{Prov}_{\mathrm{Session}}$, with a name map $D_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ and descriptions $\Delta_{SP}$ (SEL6) in its data, fixed at its creation (its initial capabilities and data, by V-1/V-2, as in Core Run B). Distinct names may map to the same endpoint (aliases).

- **Entry.** A session request $m$ is external input ($\rho=\mathsf{ext}$) on the Session Provider's External API, which the deployment exposes (`cem.md` K4). $\operatorname{cred}(m)=k$, $\operatorname{dec}(m)=\mathsf{createSession}$.
- **Allowed names.** For $\operatorname{Auth}(k)=(u,c)$ and a view $\Lambda$:
  $$A(u,c,\Lambda)=\{n\in\operatorname{dom}D_{SP}:\ \operatorname{Allow}(u,c,\mathsf{access}(n))\ \wedge\ D_{SP}(n)\in O^{\Lambda}\}.$$
- **Policy.** $\operatorname{Prov}_{\mathrm{Session}}(\Lambda,\mathsf{ext},m,v,G)$ holds iff there are $u,c$ with
  1. $\operatorname{Auth}(k)=(u,c)$ and $\operatorname{Allow}(u,c,\mathsf{createSession})$;
  2. $G=\{D_{SP}(n):n\in A(u,c,\Lambda)\}$, as a list without repetition: one grant per distinct endpoint;
  3. $v$ decodes to the Session state $\operatorname{init}(u,c,T)$ whose table has **exactly the names of $A(u,c,\Lambda)$**, each once. The value of each entry is fixed by the effect obligation below: the table is built per name,
     $$T=\{(n,\ f_{D_{SP}(n)}):\ n\in A(u,c,\Lambda)\},$$
     where $f_g$ is the child's end of the grant across $g$, under its canonical name. $\operatorname{Prov}(\Lambda,\rho,m,v,G)$ (`core.md` C4.1) sees the view at the spawn, the child's data and the granted endpoints, not the names allocated for the child's ends later in the same commit, so this link is a condition on the commit (`TableGranted`), not on the policy (approved 2026-12-08);
  4. the environment clause is E0 (the Session is an independent registry, `core.md` C6.1).

  An alias $n'$ with $D_{SP}(n')=D_{SP}(n)$, $n\in A$ and $n'\notin A$ is not in $T$, although the endpoint is granted. Two allowed aliases share one Session end.
- **Effect obligation (authorized effects).** Every commit of the Session Provider that spawns a child for an external request $m$ has the external provisioning effect of C4.2 with $\rho=\mathsf{ext}$ and $\operatorname{Prov}_{\mathrm{Session}}$ on the view at the spawn (`Provider.ProvisioningEffect` with no handover), and its table is linked to the grants: each entry $(n,f)$ has $f=f_{D_{SP}(n)}$, the child's end of the grant across $D_{SP}(n)$ (`TableGranted`). The policy decides what may be provisioned; the effect obligation ties the Session's initial table to the endpoints actually allocated. The Generic Provider witness gives the first part at every external provisioning commit (`external_provisioning_effect`), since it checks $\operatorname{Prov}$ at execution; the Session Provider witness (L3) is that program with `TableGranted` added to its transition, so the existing effect lemmas still apply, and the $D_{SP}$ in its creation data agrees with the policy parameter. Contract P alone does not: it constrains only answered requests, and external requests have no answer (`core.md` C4.1). A refused request (invalid credential, not allowed) is dropped.

**SEL2.2 Session.** One Standard Program (`core.md` C9) with two parts, as Core Run D combines two roles in one executor.
- **Registry part.** A Generic Registry (`core.md` C5.1), RegistryRef $=\mathsf{Self}$, contract R, initial table $T$ (`core.md` RInit: its endpoints are owned at creation by V-2, none reserved). $\operatorname{Allow}_{\mathrm{Session}}$ accepts lookups through endpoints the Session holds that are not table entries, and refuses register and Create.
- **Requester part.** On input from its user, it asks a provider in its table for an executor and delivers itself as the child's environment (`core.md` C6.1 E3, inheritance from a Self registry), keeping H1 and H2 of EnvironmentAccess. Core gives requesters no contract.
- **External input (authorized effects).** Every commit of the Session that acts on external input uses input whose credential verifies to its own $u$: $\operatorname{Auth}(\operatorname{cred})=(u,c')$ for some $c'$.

Ending a Session is permitted by Core (C3.6) and is an Example System choice; R-2 is a witness property, not part of contract R, so it needs no contract extension.

- **Why necessary.** Per-user environments are the established goal; the per-name table is needed so that name-level authorization is not bypassed by aliases.
- **Why SEL.** The policies use $\operatorname{Auth}$, $\operatorname{Allow}$; every system with external users needs the same entry point.
- **Why not derived.** Provider and Registry semantics are Core's; the two policies and the effect obligation are new instances.
- **What it excludes.** A Session type with its own contract; a Session Provider that is a registry; mandatory reconfiguration, lifecycle or revocation; name-level control over an endpoint once granted (authority is the endpoint: an executor holding $f_g$ reaches the service whatever name it used, see Limits in SEL12).

## SEL3. The call protocol and keyed grounding (proposed; corrected ②)

**Requirement.** Agents, tools and their callers are developed independently. A caller must be able to ask a service for a result and know which of its calls a reply answers. Payloads are unordered (`core.md` C3.2).

**Why not Core's answer function.** Core's $\operatorname{ans}:\mathrm{Msg}\rightharpoonup\mathrm{Msg}\times\mathrm{Outcome}$ is stateless, and its outcome carries endpoints. A reply carrying only a key and a result determines its call only relative to a history. SEL therefore defines the association itself, relative to the retained history of the service end, and does not instantiate $\operatorname{ans}$.

**Messages.** One shared pair of classes, fixed once by the protocol (like $\mathsf{Stop}$, `core.md` C3.5):
- $\mathsf{call}(\kappa,q)$, written through the caller's end $c$;
- $\mathsf{reply}(\kappa,\mathit{out})$, written through the service's end $\bar c$, with $\mathit{out}\in\{\mathsf{ok}(r),\mathsf{uncertain}\}$.

$\kappa$ is the caller's key. A request $q$ may carry a credential, with $\operatorname{cred}$ and $\operatorname{dec}$ as in SEL1.

**Keyed grounding** (the service-side contract, parameterized by an acceptance policy $\operatorname{Acc}$ and a result relation $\operatorname{RS}(\kappa,q,r,\mathit{cm})$ on a key, a request, a result and a committed execution). $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS},h)$ holds of a retained history $h$ iff for every write occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $\bar c$ in commit $h_k$:

$$\exists\,q,\ \text{a read occurrence of }\mathsf{call}(\kappa,q)\text{ through }\bar c\text{ in }h_{k'},\ k'\le k,\ \text{with }\operatorname{Acc}(\Lambda,\bar c,q)\text{ on the view }\Lambda\text{ at that read},\ \text{and}\ \operatorname{RS}(\kappa,q,r,h_k).$$

It constrains ok-replies only, like X1; $\mathsf{uncertain}$ is constrained by T3 (SEL4). Occurrences are message occurrences (`MessageOccurrence`).

**Caller discipline (key uniqueness).** The hypothesis SEL-4 uses is about the journal, not about the caller's intentions: every write occurrence of a call with key $\kappa$ through $c$ in the journal carries the same request $q$. A caller ensures it by never reusing a key on a channel; one channel per call (by $\mathsf{dup}$) is the special case of one key.

- **Why necessary.** Without a shared encoding and a stated association, independently written callers and services cannot pair replies with calls.
- **Why SEL.** Core removed request–result association (`core.md` C3.4) because its own roles do not need it.
- **Why not derived.** Core fixes only X1's stateless shape and $\mathsf{Stop}$.
- **What it excludes.** Ordering, sessions, streaming or schemas in the protocol; a global request identifier; any obligation to answer; tool or model APIs (adapters inside implementations).

## SEL4. Tool (proposed; corrected ③④)

**Purpose.** An executor offering a function supplied by an external implementation: a library, an HTTP API, a shell command, an MCP server, a model, a sandbox, a human. These are Tool instances with different $\mathcal F_T$, not types.

**External semantics.** $\mathcal F_T\subseteq S_T\times Q_T\times S_T\times R_T$, and an effect class with its assumption $H_{\mathcal F_T}$:

| Class | $H_{\mathcal F_T}$ |
|---|---|
| read-only | an invocation has no external effect |
| idempotent | repeating an invocation gives the same effect as once |
| deduplicated | the implementation performs at most one effect per key it is given |
| non-repeatable | none |

**State.** $s\in S_T$ and a record $\mathit{rec}:P_E\times\kappa\rightharpoonup\{\mathsf{intent}(q),\mathsf{done}(q,r)\}$, empty in $\operatorname{Init}$.

**Normal path.** Read $\mathsf{call}(\kappa,q)$ through $\bar c$; invoke the implementation in Compute; commit $s'$ and $\mathit{rec}(\bar c,\kappa)=\mathsf{done}(q,r)$ with $(s,q,s',r)\in\mathcal F_T$, and write $\mathsf{reply}(\kappa,\mathsf{ok}(r))$, in one commit. For the non-repeatable class, a separate earlier commit records $\mathsf{intent}(q)$ first.

**Contract** (on every commit of the Tool, with view state $(s,\mathit{rec})$ and final state $(s',\mathit{rec}')$):
- **(T0) Monotone record.** $\mathit{rec}'$ extends $\mathit{rec}$: an entry $\mathsf{done}(q,r)$ is kept unchanged; an entry $\mathsf{intent}(q)$ is kept or becomes $\mathsf{done}(q,r)$ for the same $q$; no entry is removed. A new entry for $(\bar c,\kappa)$ with request $q$ requires a read of $\mathsf{call}(\kappa,q)$ through $\bar c$ in that commit or an earlier one of the retained history.
- **(T1) Grounded replies.** $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS}_T,h)$ for every service end $\bar c$, with $\operatorname{RS}_T(\kappa,q,r,\mathit{cm})$: the final record of $\mathit{cm}$ has $\mathit{rec}(\bar c,\kappa)=\mathsf{done}(q,r)$. A reply may be repeated in a later commit, always with the recorded $r$.
- **(T2) Result introduction.** A commit changes $\mathit{rec}(\bar c,\kappa)$ to $\mathsf{done}(q,r)$ only if $\mathit{rec}(\bar c,\kappa)$ is not $\mathsf{done}$ in its view, $(s,q,s',r)\in\mathcal F_T$ for its state change, and, for the non-repeatable class, $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$ in its view.
- **(T3) Uncertain only when uncertain.** $\mathsf{reply}(\kappa,\mathsf{uncertain})$ through $\bar c$ only if, in the view, $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$ for some $q$.

T0 is what T2 alone lacked: without it, $\mathsf{intent};\mathsf{done}(r_1);\text{delete};\mathsf{done}(r_2)$ would conform. Uniqueness of the current map's entry is a fact about one state; SEL-3 is uniqueness over the retained history, which needs T0.

**Non-repeatable invocation (implementation hypothesis $H_{\mathrm{NR}}$; resolves ④).** A view with $\mathsf{intent}(q)$ and no $\mathsf{done}$ arises both on the normal path, right after the intent commit, and in recovery by a replacement Worker. The state cannot tell them apart, and SEL does not make it: the distinction is the Worker's own knowledge of its activation (DEM: $\mathsf{acquire};\mathsf{commit}_1;\dots;\mathsf{commit}_n$, ended by release, terminating commit, revoke or restore). $H_{\mathrm{NR}}$, a hypothesis on the Tool's Workers:
1. A Worker invokes the implementation for $(\bar c,\kappa)$ only in the activation whose commit **introduced** the entry: the commit whose view has no entry for $(\bar c,\kappa)$ and whose final record has $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$. It invokes in a local execution of that activation after that commit. A commit that only keeps an existing intent does not qualify its activation.
2. It does so at most once per introducing commit.
3. A Worker whose activation has ended starts no invocation. An invocation already under way when the activation ends is the one of item 2.
4. Any other execution that finds $\mathsf{intent}$ without $\mathsf{done}$ does not invoke. It may answer $\mathsf{uncertain}$ (T3) or leave the entry.

The DEM gives what the done commit needs: a commit under a held right is applicable (D-T at the DEM). If the right was revoked after the invocation, the done commit is rejected and the replacement finds the intent. No new operation, right, lease or external-world model is added: $H_{\mathrm{NR}}$ is about when a Worker calls out, like VerifiedAuth.

- **Why necessary.** The established requirement (overview §1.2, Tool) is the relation between a tool's external effects and its logical execution under Worker failure and restore; callers can rely on it only as a contract with stated hypotheses.
- **Why SEL.** Tool-specific (`core.md` C3.7).
- **Why not derived.** Core gives atomic commits and replayed state, not a record discipline tying an external call to committed state.
- **What it excludes.** An effect log or external-world model; retries, timeouts, compensation; pruning of records (pruning a key voids SEL-3 for it); Model, MCP and human interaction as standard types (they are Tool instances, SEL11). Workspace services and Sandboxes are Tools with the additional contracts of SEL7 and SEL8, not types.

## SEL5. Agent (proposed; clarified ⑥)

**Purpose.** An executor that carries out tasks with an arbitrary external Agent implementation (any harness) and survives Worker failure from committed state.

**External semantics.** $\mathcal F_A\subseteq H_A\times I_A\times H_A\times O_A$: $H_A$ the durable work state, $I_A$ inputs (messages read, external input), $O_A$ outputs (messages written: task replies, calls, provisioning requests). SEL defines no algorithm.

**State.** $(h,\mathit{x})$: the work state $h\in H_A$ and program data $\mathit{x}$ that is not the harness's (for example pending inputs, the RegistryRef). $\operatorname{Init}$ gives $h_0$, part of the creation data.

**Contract.**
- **(A1) Advance or stutter.** Each commit is advancing or stuttering (both, when an $\mathcal F_A$ step leaves $h$ unchanged), or it ends the Agent (no work state after it; not constrained):
  - **advancing:** one $\mathcal F_A$ step $(h,\iota,h',o)\in\mathcal F_A$, where $h$ is the view's work state, $h'$ the final one, $\iota$ consists of the messages the commit reads and of a selection, with multiplicity, of the pending inputs committed in $\mathit x$, and $o$ is exactly what it writes through its endpoints as outputs;
  - **stuttering:** $h'=h$. This covers the empty commit (E12), environment acceptance, reading inputs into $\mathit{x}$, and handling $\mathsf{Stop}$.
  
  Inputs a stuttering commit reads survive only if committed in $\mathit{x}$; that is the program's choice. Harness state not in $h$ is reconstructible from committed state or lost, as $H_{\mathcal F_A}$ says.
- **(A2) Grounded task replies.** $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS}_A,h)$ with $\operatorname{RS}_A(\kappa,q,r,\mathit{cm})$: $\mathit{cm}$ is advancing and its $\mathcal F_A$ step outputs the reply. The relation of $r$ to $q$ goes through the work state and is the harness's. The Agent read the task, and its reply is a harness output.
- **(A3) Calls by the caller discipline** (SEL3), when it relies on SEL-4 for its own calls.

**Limits.** Correct reasoning, goal achievement, termination of the implementation, recovery of uncommitted harness state, and that an Agent resumes at all are not guaranteed. Resumption needs a Worker (E12 progress conditions) and, for harness state, $H_{\mathcal F_A}$.

- **Why necessary.** Harnesses change independently of Entelia; any harness plugs in through one adapter contract, and callers rely on its replies.
- **Why SEL.** Agent-specific (`core.md` C3.7).
- **Why not derived.** Core gives only the form $\mathcal B_\tau[\mathcal F]$.
- **What it excludes.** Agent algorithms, memory models, a Subagent type, orchestration patterns as contracts.

## SEL6. Discovery: descriptions and listing (proposed; S1 F5, F6)

**Requirement (Q6).** Core's lookup needs a known name (`core.md` C5.1). A client must be able to find what a registry offers, with enough description to choose, before it binds.

**Definitions.**
- A **description** $\delta\in\mathrm{Desc}$ is data attached to a registry entry: kind, interface identifier, text. SEL fixes no schema; interface identifiers and schemas are the SDK's.
- A **describing registry** has, besides its table $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, a description map $\Delta:\mathrm{Name}\rightharpoonup\mathrm{Desc}$ with $\operatorname{dom}\Delta\subseteq\operatorname{dom}D$, both read from its data.
- **Listing** is a call (SEL3): $\mathsf{call}(\kappa,\mathsf{list}(\varphi))$ with a filter $\varphi\subseteq\mathrm{Name}\times\mathrm{Desc}$ (a predicate fixed by the protocol), answered by $\mathsf{reply}(\kappa,\mathsf{ok}(L))$ with $L$ a finite list of pairs $(n,\delta)$.
- **Listing contract (D1).** $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS}_{\mathrm{list}},h)$ for the registry's service ends, where $\operatorname{RS}_{\mathrm{list}}(\kappa,\mathsf{list}(\varphi),L,\mathit{cm})$ holds iff, for the table $D'$ and descriptions $\Delta'$ at the end of $\mathit{cm}$:
  - *sound:* every $(n,\delta)\in L$ has $n\in\operatorname{dom}D'$, $\Delta'(n)=\delta$ and $\varphi(n,\delta)$;
  - *complete:* every $n\in\operatorname{dom}\Delta'$ with $\varphi(n,\Delta'(n))$ occurs in $L$.
- **Session extension of SEL2.1.** The Session Provider has $\Delta_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Desc}$ besides $D_{SP}$, fixed at its creation; the Session's initial state carries $\Delta_{SP}(n)$ for each $n\in A(u,c,\Lambda)$, and nothing for other names. $A$, the grants and `TableGranted` are unchanged.

Discovery is not authorization: a listed name gives no endpoint. Access is the lookup, accepted by the registry's policy, with R-5's effect if it is executed. Listing reveals the matching part of one committed table; a registry that must hide entries from some clients does so by authority structure (separate registries, such as per-user Sessions), not by partial listings.

- **Why necessary.** Q6; with soundness alone the empty list conforms and no client can conclude absence.
- **Why SEL.** Registries and clients written independently must agree on it.
- **Why not derived.** Core entries have no descriptions and Core has no enumeration; contract R leaves other messages free, so listing adds to R without changing it.
- **What it excludes.** Search semantics, ranking, schemas, a global directory, freshness across registries, any claim that a listed name can be bound (F6).

## SEL7. Workspace: resource, service and scopes (proposed; S1 F1–F4)

**Requirement (Q3).** Agents, Tools and Sandboxes share a persistent workspace, each within its own scope, through a service (pattern A) or directly with a credential (pattern B).

**Three things kept apart.**
- The **Workspace resource** is external: an identifier $w$, a resource state, operations $\mathcal F_W$, assumptions $H_W$. Its content is not in the journal; persistence, consistency and isolation are $H_W$'s.
- The **Workspace service** is an ordinary executor exposing $w$: a Tool (SEL4) whose operations are Tool calls, with a scope record.
- **Workspace access** is holding an endpoint $c$ whose dual $\bar c$ is a service end with a recorded scope.

**Scopes.** A preorder $(\mathrm{Scope},\sqsubseteq)$, a parameter (for example path prefixes $\times$ {read, read-write}). SEL fixes no structure.

**State.** The Tool state $(s,\mathit{rec})$ and a partial scope record $\mathit{scope}:\mathrm{Endpoint}\rightharpoonup\mathrm{Scope}$, with $\operatorname{Init}$ giving scopes for initial ends only.

**Requests.** Operations $\mathsf{op}(o)$ (Tool calls with $\mathcal F_T=\mathcal F_W$), $\mathsf{narrow}(\sigma')$ and $\mathsf{attach}(\sigma')$, each in a $\mathsf{call}$ (SEL3); a predicate $\operatorname{within}(o,\sigma)$ says that operation $o$ lies in scope $\sigma$ (a parameter of $\mathcal F_W$).

**Contract W** (on every commit of the service's retained history, besides T0–T3):
- **(W0) Scope record.** An entry $\mathit{scope}(e)$, once set, is kept unchanged. A commit sets a new entry only for an end it allocates in that commit by a narrowing dup (W1).
- **(W1) Narrowing.** A commit that dups across $\bar c$ and sets $\mathit{scope}(e)=\sigma'$ for the new service end $e$ reads an accepted $\mathsf{call}(\kappa,\mathsf{narrow}(\sigma'))$ through $\bar c$ (in it or earlier in the retained history), with $\mathit{scope}(\bar c)$ defined in its view and $\sigma'\sqsubseteq\mathit{scope}(\bar c)$. The dup gives the other end to the owner of $c$ at that step (Foundations Rule 5.5); an ok-reply names that end (meaningful under canonical names) and is grounded by $\operatorname{KeyedGrounded}$ with this relation.
- **(W2) Operations within scope; fail-closed.** A commit introduces $\mathsf{done}$ for an operation $o$ read through $\bar c$ (T2) only if $\mathit{scope}(\bar c)$ is defined in its view and $\operatorname{within}(o,\mathit{scope}(\bar c))$. An end with no recorded scope gets no operation, no narrowing (W1) and no credential (W3).
- **(W3) Attachment credentials.** An ok-reply to $\mathsf{attach}(\sigma')$ through $\bar c$ carries a credential $k$ for $(w,\sigma')$, with $\mathit{scope}(\bar c)$ defined and $\sigma'\sqsubseteq\mathit{scope}(\bar c)$ in the view of the commit that introduced the result. Issuing a credential is an operation of $\mathcal F_W$ (a Tool result, T0–T2).

**Why fail-closed (F1).** Any owner of an endpoint may dup across it, and the other end goes to the complementary owner (Rule 5.5); an endpoint can also be transferred to the service (Rule 5.6). So a service may own ends it never created. W0–W2 constrain only the service's own commits, which is all a contract can constrain; ends it did not make give nothing. Core's topology rules are unchanged. A scope belongs to the service end, so it follows the capability: a holder that transfers its end $c$ delegates exactly that scope.

**Concurrency and consistency (F4).** The service's commits are totally ordered in the journal, so its *records* are ordered. The order in which operations take effect on $w$ is not commit order: an operation runs in Compute before its commit, and an invocation under way when an activation is revoked continues ($H_{\mathrm{NR}}$ item 3) while a replacement may start another. Effect order, direct access (pattern B) and several services on one $w$ are $H_W$'s. The minimum $H_W$ for a shared workspace, assumed by the guarantees that need it: an acknowledged write is durable and visible to later operations on the same object through any attachment of $w$ (per-object linearizability). Conditional writes, versions and snapshots are operations an implementation may offer in $\mathcal F_W$.

**Restore.** Entelia restore drops commits; it does not revert $w$. Writes are non-repeatable, or deduplicated when the storage accepts the key; SEL12's recorded derivations apply. A restore that drops a narrowing commit drops its record and its channel; a credential already issued and used externally is not withdrawn.

- **Why necessary.** Q3: endpoints alone give all-or-nothing access to a service; every access path must respect one scope.
- **Why SEL.** Agents, Tools and Sandboxes from different developers must agree on narrowing and attachment.
- **Why not derived.** Core has no sub-capability of a service; SEL4 has no scopes.
- **What it excludes.** Storage technology, formats, mount paths; revocation of scopes or credentials; any coupling of Entelia restore to the resource; any claim on effect order beyond $H_W$; requiring that every service end have a scope.

## SEL8. Attachment and Sandbox (proposed; S1 F9, F10)

**Requirement (Q4, Q3 pattern B).** A Sandbox, or a Tool that touches storage directly, configures its external implementation with workspace access, which must stay within what it was given in Entelia.

**$H_K$ attachment hypothesis** (on the Workers of an executor $b$ whose implementation uses direct access; an implementation hypothesis like $H_{\mathrm{NR}}$, F9): every credential with which a Worker of $b$ configures the implementation was read by $b$, in a committed read, in an ok-reply to $\mathsf{attach}$ through an endpoint $c$ that $b$ owned at that read.

Authority stays on endpoints: a credential is obtained only through a held Workspace endpoint, and its scope is bounded by W3. That a credential is not leaked or forged and that the resource enforces its scope are $H_W$.

**Sandbox.** A Tool (SEL4) whose $\mathcal F_S$ runs commands in an external runtime, with:
- a **runtime configuration** in its initial data (runtime, network policy, resource limits, lifecycle policy), decided by its provider's policy (SEL9); SEL treats it as opaque;
- $H_K$ for its attachments; it receives Workspace endpoints by provisioning grant or by transfer after creation;
- a **runtime identity**: the runtime is created and removed as external effects keyed by the Sandbox's creation identity, which is unique across restores (CEM G3), so creation is create-if-absent under $H_S$.

**$H_S$** (the runtime's assumption): its effects on workspaces lie within its attached credentials' scopes, its network and resources within its configuration, and it has no other access.

**Restore and lifecycle (F10).** A restore that drops the Sandbox's creation leaves its runtime in place; a later Sandbox has another identity and never adopts it. Removing orphaned runtimes is the implementation's, under $H_S$. Runtime creation and removal are not atomic with commits.

- **Why necessary.** Q4: callers must know what a Sandbox can touch; without $H_K$ nothing in Entelia bounds direct access.
- **Why SEL.** Agents, Sandboxes and Workspace services from different developers interoperate through it.
- **Why not derived.** Configuring an external implementation is outside the model; a Sandbox is otherwise SEL4.
- **What it excludes.** Container technology, images, mount paths; credentials from initial data or Skills (a deployment that wants pre-configured access grants a Workspace endpoint instead); guarantees about the runtime beyond $H_S$.

## SEL9. Configured provisioning (proposed; S1 F12)

**Requirement (Q7).** Every standard executor is created with its initial state and resources; one provider may create several types.

**Policy shape.** For the Generic Provider (`core.md` C4.1), one shape, not a provider kind per executor:

$$\operatorname{Prov}_{\mathrm{cfg}}[\mathcal T,\operatorname{init},\operatorname{Ok}](\Lambda,\rho,m,v,G)\iff \exists\,\tau\in\mathcal T,\ \mathit{def}.\ m=\mathsf{prov}(\tau,\mathit{def})\ \wedge\ \operatorname{Ok}(\Lambda,\tau,\mathit{def},G)\ \wedge\ v=\operatorname{init}_\tau(\mathit{def}).$$

$\mathit{def}$ is the requester's definition, $\operatorname{init}_\tau(\mathit{def})$ a typed initial state of $\tau$, $\operatorname{Ok}$ the provider's admission (allowed types and configurations, which of its own endpoints it grants; $G\subseteq O^\Lambda$ by V-2). The environment clause is E3 by default: the child starts with $\mathsf{Pending}$ and accepts the registry its requester delivers (`core.md` C6.1).

**Agent definition** (what SEL fixes; the rest is $h_0$):

| Field | Where it goes |
|---|---|
| harness | the child's type $\tau$ (one Agent program per harness adapter) |
| instructions, skills, memory | references in $h_0$ (Workspace locations, descriptions); data, no authority |
| model, tools, workspace, sandbox, delegation targets | names in its data, looked up or listed in the environment; or endpoints the provider holds and grants |
| policy | the environment registry's table and acceptance policy; the provider's $\operatorname{Ok}$ |

A requester's own endpoint reaches the child only by a transfer after the handover (Core C4.2); a provider never grants an endpoint it does not hold. Provisioning (the spawn commit) and environment readiness (the child's acceptance commit) are separate.

- **Why necessary.** Q7: requesters and providers written independently must agree on what a definition produces.
- **Why SEL.** Core leaves $\operatorname{Prov}$ free; the standard definition shape for SEL executors is SEL's.
- **Why not derived.** $\operatorname{Prov}$ is a parameter in Core.
- **What it excludes.** Provider kinds per executor; configuration languages; provisioning of external resources atomically with the commit.

## SEL10. Execution discipline: interaction boundaries (proposed; amendment of 2026-12-08)

**Requirement (Q12).** A logical task's lifetime is independent of an activation's. A standard Agent does not hold its right across a wait for an independently executable service; uncommitted work stays small. No duration limit and no legality condition is added to the engine, CEM or Core.

**What Core and the DEM already give.** An executor's committed state does not depend on uncommitted worker state; worker failure is not a transition, and the failed worker's right ends by revoke; observation is at acquisition, and arrivals after it are not seen under the same right (D-V1, D-V2); an executor waiting for a reply declares rest by an empty commit and becomes executable again when its context changes, with no lost wakeup (D-W).

**$H_A^{\mathrm{step}}$, step-local harness** (hypothesis on a standard Agent's Workers):
1. the $\mathcal F_A$ step of an advancing commit is computed from the view's $h$ and the commit's $\iota$; the Worker neither invokes nor waits for an external service while computing it;
2. model inference, tool and sandbox operations and subagent work are requested as calls in $o$ (SEL3), and their results enter a later step's $\iota$ as replies;
3. the step has no direct external effect: writes go through a Workspace service or Sandbox; direct reads of an attached workspace under $H_K$ are allowed.

The adapter is resumable, $(h,\iota)\mapsto(h',o)$. For a standard Agent it replaces $H_{\mathcal F_A}$: the only harness state not in $h$ is the current step's computation. Agents whose harness runs loops inside an activation remain legal executors meeting A1; SEL-10(iii) does not apply to them.

**$H_{\mathrm{NR}}$ precision and the asynchronous pattern.** *Invocation* means starting the external operation; observing or completing it through a reference committed in $s$ is not an invocation, provided observation has no effect and returns the operation's outcome (part of $H_{\mathcal F_T}$). For Tools, Model Tools and Sandboxes with durable references: (1) a commit introduces $\mathsf{intent}(q)$; (2) in that activation, after it, the Worker starts the operation, passing (creation identity, $\bar c$, $\kappa$) as an idempotency key where accepted; (3) a commit records the reference in $s$, and the Worker releases; (4) a later activation, by any Worker, observes completion by the reference and commits $\mathsf{done}(q,r)$ with $(s,q,s',r)\in\mathcal F_T$, then replies. While operations are outstanding the Tool does not declare rest, so it stays executable; how often it is acquired is implementation policy, and a boundary executor turning completion notices into messages is an alternative (F11).

| Loss | What it is | After a Worker failure |
|---|---|---|
| uncommitted computation | work in an activation not yet committed | lost; recomputed from committed state by any Worker |
| recoverable operation state | $\mathsf{intent}(q)$ with a committed reference | completed by a later activation through the reference |
| uncertain external effect | $\mathsf{intent}(q)$ with no reference and no $\mathsf{done}$ | non-repeatable: $\mathsf{uncertain}$ (T3); deduplicated: start again with the same key, under the service's contract |

- **Why necessary.** Q12; without $H_A^{\mathrm{step}}$ a standard Agent may hold its right across every model and tool wait.
- **Why SEL.** It is the Agent's external implementation contract (`core.md` C3.7), as $H_{\mathrm{NR}}$ is the Tool's.
- **Why not derived.** A1 is the same for a step-local step and for an in-activation loop.
- **What it excludes.** In-activation loops as standard Agents; no duration limit; no exactly-once execution; no atomicity of an external start with a commit; no completion of an external operation.

## SEL11. Standard configuration and derived functionality (derived)

**Standard configuration from the bootstrap** (no new initialization or transition; every step is an ordinary commit of a Core or SEL program):

1. $M_0=\{u,r\}$ with one channel (`core.md` C7); the administrator acts through $u$.
2. Through Root, the administrator creates providers and registers services (Core C5, C11.2).
3. A provider creates the Session Provider with $D_{SP}$, $\Delta_{SP}$ and the endpoints it grants (V-1/V-2, as Core Run B).
4. An external user's session request reaches the Session Provider through its External API (`cem.md` K4).
5. The Session Provider computes $A(u,c,\Lambda)$ and spawns a Session with exactly those grants (SEL-1).
6. The Session is an independent describing registry (E0, $\mathsf{Self}$) and a requester.
7. On its user's input, the Session provisions executors through providers in its table and delivers itself as their environment (E3).
8. Those executors list, look up and call services through the Session.

The relations kept apart: creation (spawn), registration (a registry entry), provisioning and handover (a provider's effect), environment delivery and acceptance (E3), discovery (listing), capability ownership (endpoints held), external resource access (credentials under $H_K$, $H_W$).

**Derived functionality, no new definition.**

| Feature | How it is obtained |
|---|---|
| Model | a Tool, read-only class; the recorded result (SEL-3) makes a nondeterministic answer stable in the retained history |
| MCP import | a Tool whose $\mathcal F_T$ is the MCP server; its tool list maps to descriptions (SEL6) |
| MCP export | the External API exposing a Session; request ids map to keys, credentials to $\operatorname{cred}$; SEL2.2's external-input obligation applies |
| Subagent, delegation | configured provisioning with E3 (SEL9) and calls (SEL3); `system_composition`, SEL-4 |
| Workflow, agentic workflow | a Standard Program (C9): a deterministic node is a transition, a Tool or Agent node a call, an agentic node a provisioning then a call, a human node external input, a sub-workflow a call; parallel nodes are distinguished by keys |
| Human interaction | external input through a Session, or a Tool whose $\mathcal F_T$ is a person |
| Skills, instructions, memory | data: Workspace content or initial data. Authority is held endpoints, which change only by spawn, dup, xfer and close; data gives none. A credential written in data is a bearer secret outside the model ($H_K$ excludes using it) |
| Dynamic environment construction | provision a registry (Create, R-1 at run time) and frame children with it (E3 framing), or grant endpoints by transfer; a Session's own table does not change (S1 F13) |
| Graph engineering | control-flow graphs are program state graphs; capability graphs are ownership graphs; reconfiguration is committed executions |
| Custom programs | registration is of an endpoint; provisioning needs an installed type (CEM open types); installing code is the implementation's |

**Deployments.** A deployment has the executors it creates. Every SEL contract is a hypothesis of the theorems that use it, so a system with no Sandbox or no Agent needs no SEL definition to say so (S1 F15).

## SEL12. Theorems (exact statements)

Common setting of SEL0. Each statement names its Lean status. SEL-1–SEL-5 are revision 3's, unchanged. "Derived" means no new general Lean: the result is an application of existing theorems, made in the runs.

**SEL-1 Authorized Session provisioning (derived).** Let $\mathit{sp}$ be a Session Provider, $\mathit{cm}\in\mathcal H_{\mathit{sp}}(t)$ the commit at journal position $j$ that spawns $b$ at step index $i$ for the external request $m$, with $\operatorname{cred}(m)=k$. Assume:
- (H0) **run:** `RunHypotheses` for $tr$, and $\mathit{cm}$ is the commit of $\mathit{sp}$ at journal position $j$ (`CommitsAt`);
- (H1) **effect:** the steps of $\mathit{cm}$ satisfy `Provider.ProvisioningEffect` with $\rho=\mathsf{ext}$, no handover, $N=[]$, and $\operatorname{Prov}_{\mathrm{Session}}$ on the view at index $i$ (the effect obligation of SEL2.1; VerifiedAuth for its Worker);
- (H2) **canonical names** for $\mathit{sp}$ (`CanonicalNamesFor`);
- (H3) **SEM conformance and typed children:** $\mathit{cm}$ conforms to the SEM program of $\mathit{sp}$'s type, which lies in a set $\mathcal T'$ of types (`ConformingCommitIn` $I$ $\mathcal T'$), and every type in $\mathcal T'$ satisfies SEM clause 4, children typed (`ChildrenTypedFor` $I$ $\mathcal T'$).

Then there are $u,c$ with:
1. $\operatorname{Auth}(k)=(u,c)$ and $\operatorname{Allow}(u,c,\mathsf{createSession})$;
2. $b$ is new, its data in the state after $\mathit{cm}$ is $v$, and $v$ is a typed initial state (`TypedInitialData`, V-1, from H3) that decodes to $\langle\mathrm{Session},\operatorname{init}(u,c,T)\rangle$ with $T$ per name as in SEL2.1 (policy clause 3);
3. $O_b=\{\bar q\}\cup\{f_{D_{SP}(n)}:n\in A(u,c,\Lambda_i)\}$ exactly, with $\bar q$ the child's end of the spawn channel (V-2);
4. every name in $T$ is allowed: $(n,f)\in T\Rightarrow\operatorname{Allow}(u,c,\mathsf{access}(n))$, and $f$ is an actual endpoint of $b$, by canonical names.

*Derivation:* (H0)–(H3) are exactly the premises of `provisioning_correctness` (`ProvisioningCorrectness`) with the role's policy $\operatorname{Prov}_{\mathrm{Session}}$. Its first conclusion gives the policy at the spawn, hence item 1 (clause 1) and the decoding in item 2 (clause 3); its `TypedInitialData` conclusion and its ownership conclusion give items 2 and 3; item 4 is policy clause 3 with canonical names. Contract P is not used. Applied in run S1 to both users.

**SEL-2 Authorized answers (derived).** For a program whose retained history $h$ satisfies Core's `AnswersGrounded` $\pi$ $\mathit{cls}$ $\operatorname{Acc}$ $\operatorname{RO}$ $h$, or SEL3's $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS},h)$, with $\operatorname{Acc}(\Lambda,\bar c,m)=\operatorname{Authorized}(m)$: every ok-answer (ok-reply) in $h$ to a request $m$ through $\bar c$ comes from a read occurrence of a request $m$ through $\bar c$ no later in $h$ with $\operatorname{Authorized}(m)$, so $\operatorname{Auth}(\operatorname{cred}(m))$ is defined and allows $\operatorname{dec}(m)$. *Derivation:* `answer_accepted`, or the definition of $\operatorname{KeyedGrounded}$. Nothing is claimed about internal acceptance or about unanswered effects (SEL1 table).

**SEL-3 Tool record (proposed theorem, Lean).** Let $b$ be a Tool whose every commit in $h=\mathcal H_b(t)$ satisfies T0–T3, starting from the empty record. For every end $\bar c$ and key $\kappa$:
1. **at most one introduction:** at most one commit of $h$ introduces an entry for $(\bar c,\kappa)$ (its view has none, its final record has one), and at most one commit of $h$ changes $\mathit{rec}(\bar c,\kappa)$ to a $\mathsf{done}$ entry; call the latter $h_d$, with entry $\mathsf{done}(q,r)$;
2. **stable result:** in every commit of $h$ from $h_d$ on, $\mathit{rec}(\bar c,\kappa)=\mathsf{done}(q,r)$ at the end;
3. **replies agree:** every write occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r'))$ through $\bar c$ in $h$ is in $h_d$ or later and has $r'=r$;
4. **intent first:** for the non-repeatable class, some commit of $h$ before $h_d$ introduces $\mathsf{intent}(q)$ for $(\bar c,\kappa)$, with the same $q$;
5. **uncertain keys:** in the state after the last commit of $h$, $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$ iff $h$ has a commit introducing $\mathsf{intent}(q)$ for $(\bar c,\kappa)$ and none introducing $\mathsf{done}$.

Since $h$ is the retained history, the statement holds after restores: a restore keeps a prefix of $h$, and later commits extend it. *Proof plan:* `retained_linked` (each commit starts from the previous one's final data) and induction over $h$ with T0 and T2.

**SEL-4 Call correspondence (proposed theorem, Lean).** Let $c$ be an endpoint, $\bar c$ its dual, and $t$ a trace index. Assume:
- (C1) **read:** some commit in $J_t$ reads an occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $c$;
- (C2) **conforming replier:** every commit in $J_t$ that writes an occurrence of a $\mathsf{reply}(\kappa,\cdot)$ through $\bar c$ is a commit of an executor $S$ whose retained history $\mathcal H_S(t)$ satisfies $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc}_S,\operatorname{RS}_S,\cdot)$;
- (C3) **key uniqueness:** every write occurrence through $c$ in $J_t$ of a call with key $\kappa$ is an occurrence of $\mathsf{call}(\kappa,q)$.

Then $\mathcal H_S(t)$ contains a commit $h_k$ writing a $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $\bar c$, a read occurrence of $\mathsf{call}(\kappa,q)$ through $\bar c$ at or before $h_k$ accepted by $\operatorname{Acc}_S$, and $\operatorname{RS}_S(\kappa,q,r,h_k)$.
- **For a Tool** ($S$ satisfies T0–T3): $\operatorname{RS}_T$ says only that the final record of $h_k$ has $\mathsf{done}(q,r)$. The external function was applied in the commit $h_d$ that **introduced** that result, which may be earlier than $h_k$ when $h_k$ repeats a recorded result. By SEL-3, $h_d\le h_k$ is unique in $\mathcal H_S(t)$, and by T2 its state change satisfies $(s,q,s',r)\in\mathcal F_T$.
- **For an Agent:** $h_k$ is advancing, and the reply is an output of its $\mathcal F_A$ step.
- **Request content and caller, not occurrence.** (C3) determines the request content $q$ of the call $S$ read. If moreover (C3′) every call occurrence with key $\kappa$ written through $c$ in $J_t$ is written by $A$, the call occurrence $S$ read was written by $A$. When several write occurrences carry $\mathsf{call}(\kappa,q)$, the statement does not say which of them $S$ read; nothing needs it.

What the hypotheses exclude:
- **Restore-dropped history:** everything is over $J_t$. G5 is a statement about the replayed history, so an occurrence written or read only in an abandoned branch plays no part.
- **Earlier messages and key reuse:** (C3) ranges over all writers of $c$ in $J_t$, including holders of $c$ before $A$. A key reused across a restore is unique in $J_t$ when the earlier call was dropped.
- **Replier changes:** (C2) covers every writer of $\bar c$ in $J_t$.

Holding $c$ throughout is not needed; it is one way to ensure (C3′). *Proof plan:* G5 (`message_provenance`, `journal_provenance`): the reply occurrence read through $c$ was written through $\bar c$ by a commit in $J_t$, retained in its writer's history (`originFrom_of_run`); (C2) and $\operatorname{KeyedGrounded}$ give the read of $\mathsf{call}(\kappa,q')$ through $\bar c$; G5 again gives its write through $c$ in $J_t$; (C3) gives $q'=q$.

**SEL-5 Agent work state (derived).** Let $b$ be an Agent whose commits in $h=\mathcal H_b(t)=\mathit{cm}_1\dots\mathit{cm}_n$ satisfy A1, created with $h_0$. Then there are $h_1,\dots,h_n$ such that, for each $i$: if $\mathit{cm}_i$ is advancing, $(h_{i-1},\iota_i,h_i,o_i)\in\mathcal F_A$ with $\iota_i,o_i$ as in A1; otherwise $h_i=h_{i-1}$. If $b$ exists in the state at $t$ (it is in the state's executor domain), its work state there is $h_n$, or $h_0$ if $n=0$; after a restore, it is the work state of the last retained advancing commit, or $h_0$. If $b$ does not exist at $t$ (not yet created in the retained journal, or ended), the sequence statement still holds of $h$ and nothing is said about a current state. *Derivation:* `retained_linked` with C9 P-2 (`state_follows_graph`, with the projection to $H_A$ and the stutter edges); applied in run S2.

**SEL-6 Scope attenuation (proposed theorem, Lean).** Let $W$ be a Workspace service whose commits in $h=\mathcal H_W(t)$ satisfy T0–T3 and W0–W3, created with initial scopes $\Sigma_0$ (the scope record of $\operatorname{Init}$), with canonical names (H2 of SEL-1's shape). For every commit of $h$ with final scope record $\mathit{scope}$:
1. **origin:** every entry $\mathit{scope}(e)=\sigma$ is an initial entry, or was set by the unique commit of $h$ that allocated $e$ by a narrowing dup across a service end $\bar b$, with $\mathit{scope}(\bar b)$ defined in that commit's view and $\sigma\sqsubseteq\mathit{scope}(\bar b)$;
2. **attenuation:** every recorded scope is $\sqsubseteq$ some $\sigma_0\in\Sigma_0$;
3. **credentials:** every credential introduced for $\mathsf{attach}(\sigma')$ read through $\bar c$ has $\sigma'\sqsubseteq\mathit{scope}(\bar c)$, hence $\sqsubseteq$ some $\sigma_0\in\Sigma_0$;
4. **operations:** every operation $o$ whose result is introduced for a call read through $\bar c$ has $\operatorname{within}(o,\mathit{scope}(\bar c))$; an end with no recorded scope has none.

Over the retained history, so after restores. Not claimed: anything about ends $W$ did not make (they have no scope and get nothing), revocation, the resource's enforcement ($H_W$). *Proof plan:* `retained_linked` and induction over $h$ with W0 (entries kept, set only for allocated ends), W1 and transitivity of $\sqsubseteq$; canonical names make an allocated name fresh, so "set once" speaks of one channel.

**SEL-7 Listing (derived).** Let $r$ be a describing registry whose retained history $h=\mathcal H_r(t)$ satisfies D1 on $\bar c$. Every write occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(L))$ through $\bar c$ in a commit $h_k$ is grounded in an accepted read of $\mathsf{call}(\kappa,\mathsf{list}(\varphi))$ through $\bar c$ at or before $h_k$, and $L$, as a set of names, is exactly the set of $n\in\operatorname{dom}\Delta'$ with $\varphi(n,\Delta'(n))$, each with its description, for the table at the end of $h_k$. With SEL-4's hypotheses (C1)–(C3) for a client reading the reply through $c$, the same holds of the reply it read. **For a Session** $s$ created by a commit satisfying SEL-1's hypotheses, whose retained history satisfies contract R with $\operatorname{Allow}_{\mathrm{Session}}$: its table gains no entry (R2 admits additions only for accepted requests, and $\operatorname{Allow}_{\mathrm{Session}}$ accepts none that add), so every listed name is in $A(u,c,\Lambda_i)$ of its creation (SEL-1 item 4). *Derivation:* definition of $\operatorname{KeyedGrounded}$ with $\operatorname{RS}_{\mathrm{list}}$; SEL-4; `additions_accepted`; SEL-1. Not claimed: that a lookup of a listed name is accepted, executed or connects to a given service (S1 F6; R-5, R-5′ say what an executed lookup does).

**SEL-8 Workspace binding (derived; external part recorded).** Let $b$ commit a read of $\mathsf{reply}(\kappa,\mathsf{ok}(k))$ for $\mathsf{attach}(\sigma')$ through $c$ in $J_t$, and let SEL-4's (C2)–(C3) hold with the replier $S$ a Workspace service meeting T0–T3 and W0–W3 for $w$ from $\Sigma_0$. Then $S$'s retained history introduced $k$ as a credential for $(w,\sigma')$ in a commit whose view has $\sigma'\sqsubseteq\mathit{scope}(\bar c)\sqsubseteq\sigma_0$ for some $\sigma_0\in\Sigma_0$ (SEL-4, W3, SEL-6). *Recorded derivation:* under $H_K$ every credential $b$'s Workers configure is of this kind; under $H_W$ and $H_S$, $b$'s direct access to $w$ stays within $\sigma'$. Not claimed: that a credential is not leaked, that the resource enforces it, revocation.

**SEL-9 Configured provisioning (derived).** Let $p$ be a provider whose role has $\operatorname{Prov}_{\mathrm{cfg}}[\mathcal T,\operatorname{init},\operatorname{Ok}]$, and $\mathit{cm}$ its commit spawning $b$ for $m=\mathsf{prov}(\tau,\mathit{def})$, under (H0)–(H3) of SEL-1 with $\operatorname{Prov}_{\mathrm{cfg}}$ in (H1) (with a handover when $m$ came through a channel). Then $\tau\in\mathcal T$, $\operatorname{Ok}(\Lambda_i,\tau,\mathit{def},G)$, $b$'s data is $\operatorname{init}_\tau(\mathit{def})$ and typed (V-1), $O_b$ is exactly V-2's (spawn end and the child's ends of $G$), and the requester receives the handover end (V-2′, under its no-later-move hypothesis). **Environment:** if, in addition, the requester delivers $d$ under X4.1's hypotheses (the delivery commit, no move of $\bar g$ in it) and $b$ accepts it (H2), then $b$'s RegistryRef is $\mathsf{Endpoint}(d)$ from its acceptance commit on, and with retention (H3) it has persistent access (X4.2). Provisioning (V-1/V-2) and readiness (acceptance) are separate commits and separate conclusions. *Derivation:* `provisioning_correctness`, `child_counterparts`, `environment_delivery_correctness`, `persistent_access_of_retention`; as SEL-1.

**SEL-10 Resumption from committed state (derived, over the DEM run; S1 F7, F8).** Let $a$ be an Agent meeting A1.
1. **Interaction boundary.** Suppose a commit $j_3$ of $a$ reads an occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $c$, its writer (G5) is a commit $j_2$ of an executor $S\neq a$ whose retained history satisfies $\operatorname{KeyedGrounded}$ on $\bar c$ ((C2)), and every call occurrence with key $\kappa$ written through $c$ in $J_{j_3}$ carries the same request and is written by $a$ ((C3), (C3′)). Then some commit $j_1<j_2$ of $a$ wrote the call $S$ read, and $j_3$ belongs to an activation of $a$ acquired after $j_2$; so the call and the read of its reply are in different activations. *Derivation:* SEL-4 gives the call read by $S$ at or before $j_2$ and its write by $a$ at $j_1<j_2$; the reply is an arrival after $j_2$, which an activation acquired before $j_2$ never observes (D-V1, D-V2).
2. **State and outstanding calls after failure or restore.** After a revoke of $a$'s right (Worker failure) or a restore, $a$'s work state is SEL-5's. Its outstanding calls are a fact of its retained history: write occurrences of $\mathsf{call}(\kappa,q)$ through its ends with no committed read of a $\mathsf{reply}(\kappa,\cdot)$ through the same end. A reply committed later changes $a$'s context, so if $a$ had declared rest it is executable again (D-W), for any Worker to acquire. Nothing is said about $h$ beyond SEL-5, and no progress is claimed (that some Worker acquires $a$ is E12's fairness condition).
3. **Loss bound.** Under $H_A^{\mathrm{step}}$, a Worker failure loses at most the current step's computation (recorded derivation, from the hypothesis).
4. **Tools.** For a Tool following SEL10's asynchronous pattern, an $\mathsf{intent}$ with a committed reference can be completed by a later activation of any Worker; an $\mathsf{intent}$ with neither reference nor result is uncertain (SEL-3 item 5, T3).

**Recorded derivations, no Lean** (effects are hypotheses, not modelled):
- read-only, idempotent: repetition after Worker failure or restore is harmless, by $H_{\mathcal F_T}$;
- deduplicated: at most one effect per key, if the key given to the implementation is $(\bar c,\kappa)$ (with the creation identity), committed before the invocation and retained (SEL-3), by $H_{\mathcal F_T}$;
- non-repeatable: under $H_{\mathrm{NR}}$, at most one invocation per introducing commit, so at most one per key while the introducing commit is retained (SEL-3 item 1). A restore that drops the intent commit puts the call back, and a new intent and invocation may follow. No guarantee then.
- Workspace writes follow the same classes; their order on $w$ is $H_W$'s (SEL7).

**Limits.** No exactly-once effect; no correctness of $\mathcal F$; no revocation of authorization, scopes or credentials; no isolation theorem in general (computed in runs S1, S3); name-level authorization constrains the Session table, not use of a granted endpoint; listing gives no access; no restore of external resources; no progress.

| | Statement | Status |
|---|---|---|
| SEL-1 | Authorized Session provisioning | derived (`provisioning_correctness`, effect hypothesis) |
| SEL-2 | Authorized answers | derived (`answer_accepted`; definition of KeyedGrounded) |
| SEL-3 | Tool record | Lean |
| SEL-4 | Call correspondence | Lean |
| SEL-5 | Agent work state | derived (`retained_linked`, P-2) |
| SEL-6 | Scope attenuation | Lean |
| SEL-7 | Listing | derived (D1, SEL-4, `additions_accepted`, SEL-1) |
| SEL-8 | Workspace binding | derived (SEL-4, W3, SEL-6); external part recorded |
| SEL-9 | Configured provisioning | derived (`provisioning_correctness`, `child_counterparts`, X4.1, X4.2) |
| SEL-10 | Resumption from committed state | derived (G5, SEL-4, D-V1, D-V2, D-W, SEL-5, SEL-3); item 3 under $H_A^{\mathrm{step}}$ |

## SEL13. Formalization and acceptance (after approval)

| Stage | Work |
|---|---|
| L1 | Done for SEL1–SEL5 (below). Extension after approval: descriptions and $\Delta_{SP}$ (SEL6, SEL2.1), the listing relation $\operatorname{RS}_{\mathrm{list}}$ (D1), the Workspace state, requests and contract W0–W3 (SEL7), $\operatorname{Prov}_{\mathrm{cfg}}$ (SEL9). $H_K$, $H_S$, $H_W$, $H_A^{\mathrm{step}}$ and $H_{\mathrm{NR}}$ are hypotheses about Workers or the outside world and get no definition, like VerifiedAuth. |
| L2 | SEL-3, SEL-4, SEL-6 (general theorems, `Proofs/`). |
| L3 | Witnesses, only what the runs need: the Session Provider (Generic Provider witness with $\operatorname{Prov}_{\mathrm{Session}}$ and `TableGranted`, $D_{SP}$ and $\Delta_{SP}$ in its creation data agreeing with the policy parameters); a Session (Generic Registry witness, $\operatorname{Allow}_{\mathrm{Session}}$, listing, requester part, external-input obligation); a Generic Tool; a Workspace service (W0–W3); a Sandbox service; a Generic Agent (step-local by construction); a configured provider ($\operatorname{Prov}_{\mathrm{cfg}}$). Each: SEM well-formedness, typed creation, Core contract conformance where it has a role, its SEL contract, proved from the program's definition. |
| L4 | Runs S1–S3 as CEM transition sequences; the general theorems applied with every hypothesis checked on the run. |
| L5 | Closing review; the four gates (`lake build`, `#print axioms` in `Checks.lean` showing only `propext` and `Quot.sound`, `lake env leanchecker Entelia`, no `sorry`/`admit`/`axiom`); README, correspondence and records in step. |

**L1 done (2026-12-08), approved 2026-12-08 with Decision 1 and precision corrections** (pending-input selection with multiplicity: `pend ++ rest` a permutation of the pending inputs; advancing and stuttering not exclusive; SEL2.1 policy/effect wording; L3 obligations: $D_{SP}$ in creation data agrees with the policy parameter, the Session's external-input obligation demonstrated, SEL-3 with the empty initial record, retained-history linkage and final-state conclusions qualified by existence). `lean/Entelia/SEL/` (namespace `Entelia.SEL`), definitions only:

| Specification | Lean |
|---|---|
| SEL1 $\operatorname{Auth}$, $\operatorname{Allow}$; $\operatorname{Authorized}$ | `ExternalAuthorization` (`auth`, `allow`); `Authorized`; `not_authorized_of_invalid` |
| SEL2.1 Session Provider, $A(u,c,\Lambda)$, $\operatorname{Prov}_{\mathrm{Session}}$ | `SessionProvider`, `SessionProvider.AllowedName`, `SessionProvider.prov`, `SessionProvider.role` |
| SEL2.1 effect obligation | `SessionProvider.ProvisioningEffect` (`Provider.ProvisioningEffect` with no handover and `N = []`, and `SessionProvider.TableGranted`) |
| SEL2.2 $\operatorname{Allow}_{\mathrm{Session}}$ | `Session.allow` |
| SEL3 call classes; $\operatorname{Acc}$, $\operatorname{RS}$; $\operatorname{KeyedGrounded}$ | `Call.Protocol` (`call`, `reply`), `Call.Outcome`; `Call.AcceptancePolicy`, `Call.ResultRelation`; `KeyedGrounded` |
| SEL4 effect classes, record, state | `Tool.EffectClass`, `Tool.Entry`, `Tool.State`, `Tool` |
| SEL4 T0–T3 | `Tool.RecordMonotone`, `Tool.RepliesGrounded` (with `Tool.RecordedResult` $=\operatorname{RS}_T$), `Tool.ResultIntroduced`, `Tool.UncertainJustified`; `Tool.Contract` (with `Tool.StatesDecode`) |
| SEL5 A1–A2 | `Agent`, `Agent.Advancing`, `Agent.Stuttering`, `Agent.AdvanceOrStutter`, `Agent.TaskReply` $=\operatorname{RS}_A$, `Agent.TaskRepliesGrounded`; `Agent.Contract` |

Formalization choices (approved): (1) SEL2.1 clause 3's link $T(n)=f_{D_{SP}(n)}$ is stated on the commit (`TableGranted`, in the effect obligation), because Core's $\operatorname{Prov}(\Lambda,\rho,m,v,G)$ does not see the names allocated for the child's ends; the policy keeps the rest of clause 3. (2) $D_{SP}$ is a parameter of the policy. (3) The Tool and Agent states are read from data by a decoder; the Tool contract requires the states to exist (`StatesDecode`). (4) $I_A$ is the commit's reads with a sub-multiset of the pending inputs committed in $x$, $O_A$ its writes. (5) A commit that ends the Agent leaves no work state and is not constrained by A1. For L2: the Tool record is keyed by the service end's name, so SEL-3 and SEL-6 assume canonical names (S1 §1).

**Run S1 (authorization, standard environment, discovery).**
1. From the bootstrap, a Session Provider is created with $D_{SP}=\{\mathit{tool}\mapsto t,\ \mathit{tool}'\mapsto t,\ \mathit{agents}\mapsto a\}$ ($\mathit{tool}'$ an alias) and descriptions.
2. Session requests from $u_1$ (allowed $\mathit{tool}$ and $\mathit{agents}$, not $\mathit{tool}'$), from $u_2$ (allowed $\mathit{agents}$ only), and one with an invalid credential, refused.
3. Session 1 provisions an Agent and delivers itself (E3, Self); the Agent accepts.
4. The Agent lists its environment, looks up $\mathit{tool}$, calls the Tool, reads the reply and answers its task.

Applied: SEL-1 for both Sessions, SEL-2, SEL-7, SEL-4, Core P, R and EnvironmentAccess. Computed: Session 1's table has $\mathit{tool}$ and not $\mathit{tool}'$; the listing shows exactly the allowed names; Session 2 never holds an endpoint to the Tool in the run (a fact of this run, not a general isolation theorem).

**Run S2 (recovery and independent service execution).**
1. A Session gives the Agent a task; the Agent writes a call to an asynchronous read-only Model Tool, commits its pending state, declares rest and releases.
2. The Model Tool commits the intent, starts the operation, commits the reference; its Worker is revoked; another Worker observes completion, commits $\mathsf{done}$ and replies. Meanwhile the Agent advances on a second Session input.
3. An Agent activation is revoked before committing; another Worker resumes from the committed state.
4. The Agent reads the model reply and calls a non-repeatable Sandbox, whose Worker is revoked after the intent and before a reference; a new activation answers $\mathsf{uncertain}$.
5. A restore past an Agent commit; the Agent's work state is that of the last retained advancing commit.

Applied: SEL-3, SEL-4, SEL-5, SEL-10 items 1, 2 and 4. Computed: no Agent activation contains both a call and the read of its reply; the work state after each failure. The external operations are relations and hypotheses; Lean verifies no external service.

**Run S3 (Workspace, Sandbox and composition).**
1. A user's Session provisions a Workflow (E3), which for its agentic node asks a configured provider for a Coding Agent ($\operatorname{Prov}_{\mathrm{cfg}}$: harness type, skill reference, service names).
2. The Agent lists its environment, looks up the Workspace service and a Sandbox provider, narrows its Workspace endpoint to read-write on the project scope, provisions a Sandbox and transfers the narrowed endpoint; the Sandbox attaches.
3. The Agent calls the Sandbox to run tests, replies to the Workflow, which advances; a reviewer Agent gets a read-only narrowed endpoint.
4. Negative cases, as commits the witnesses refuse or as checked non-conforming alternatives: a request through an end with no recorded scope (made by the Agent's own dup across its Workspace endpoint); a narrowing wider than the scope; an attachment beyond scope; a reply with a key the caller never used; a second invocation for an uncertain non-repeatable entry.

Applied: SEL-1, SEL-4, SEL-6, SEL-7, SEL-8 (committed part), SEL-9, Core P, R, X4.1. Computed: the reviewer's credentials are read-only; the Sandbox holds no endpoint beyond its grants and transfers; the unscoped end got nothing.

## SEL14. Example System

The Example System is designed in [`example-system.md`](example-system.md). It is the target application built from Core, SEL and developer programs, outside SEL's completion. Runs S1–S3 are slices of it.

## SEL15. Records

**Revision 2 (2026-12-07), review corrections.**

| | Correction | Where |
|---|---|---|
| ① | $\operatorname{Authorized}$ requires a defined $\operatorname{Auth}$ and an $\operatorname{Allow}$ decision; acceptance policy, authorized answers (X1 or keyed) and authorized effects separated | SEL1, SEL-2, SEL2.1 effect obligation |
| ② | association defined by SEL (keyed grounding over the retained history), not by Core's stateless $\operatorname{ans}$; SEL-4 hypotheses C1–C3 over the journal, covering restores, earlier messages, key reuse and replier changes | SEL3, SEL-4 |
| ③ | T0 monotone record; SEL-3 over the retained history, distinguished from the current map | SEL4, SEL-3 |
| ④ | $H_{\mathrm{NR}}$: invocation only in the activation that committed the intent; others never invoke | SEL4 |
| ⑤ | per-name allowed set $A$ and table $T$; aliases; SEL-1 from the effect obligation, not contract P | SEL2.1, SEL-1 |
| ⑥ | initial work state, advancing and stuttering commits, retained advancing steps | SEL5 A1, SEL-5 |

**Revision 3 (2026-12-07), precision corrections; substance approved.** SEL-1 states the SEM conformance and typed-children premises (H0, H3) of `provisioning_correctness`; SEL-4 separates the commit introducing a Tool result from later commits repeating it, and says that (C3)/(C3′) fix request content and caller, not a unique write occurrence; $H_{\mathrm{NR}}$ refers to the activation of the commit introducing the intent, and SEL-3 item 1 adds the uniqueness of that introduction (a consequence of T0); SEL-5's conclusion on the current state requires that the Agent exists then.

Theorem labels: revision 1's SEL-3 (grounded replies) is now the definition $\operatorname{KeyedGrounded}$ in T1/A2; its SEL-4 (Tool record) is SEL-3, its SEL-5 (call correspondence) is SEL-4, and its SEL-6 (Agent recovery) is SEL-5.

**Correspondence with the draft of 2026-12-06/07** (revision 1): SEL3.1 → SEL1 and SEL2.1; Session Provider as a registry → a Provider; Session lifecycle extension → removed; SEL3.2 → SEL-1; SEL3.3 → SEL1, SEL-2; SEL4 Agent → SEL5; SEL5 Tool → SEL4 with SEL3; SEL5.2 Workspace, Sandbox, Model → Tool instances or Example System executors; SEL6 → runs; SEL8 → SEL7.

**Removed under design rule 0.** Entelia's own authentication, roles, policy language, Auth executor; a Session type; Session lifecycle and configuration in SEL; Workspace, Sandbox, Model, MCP, human interaction, Workflow as standard types; a generic Environment type; a Subagent type; an external-effect framework; exactly-once.

**Revision 4 draft (2026-12-08).** Scope extended per the revision 4 proposal (Q1–Q12) and corrected by the SEL-S1 review: listing sound and complete (F5); SEL-7 claims nothing about later lookups (F6); Workspace scopes fail-closed, since any endpoint owner may dup across it (F1–F3); external effect order is $H_W$'s, not commit order (F4); contract K is the hypothesis $H_K$ (F9); Sandbox runtimes after restore (F10); asynchronous Tools and polling (F11); SEL-9 with X4.1's hypotheses (F12); SEL-10 outstanding calls from the history and the interaction boundary under $S\ne a$, (C2), (C3), (C3′) (F7, F8); no Session configuration contract and no profiles (F13, F15). Removed from revision 3's exclusions: Workspace and Sandbox (now Tools with SEL7–SEL8 contracts, not types).

**Section map, revision 3 → revision 4:** SEL0–SEL5 unchanged; SEL6 (theorems) → SEL12; SEL7 (formalization) → SEL13; SEL8 (Example System) → SEL14; SEL9 (records) → SEL15. New: SEL6 Discovery, SEL7 Workspace, SEL8 Attachment and Sandbox, SEL9 Configured provisioning, SEL10 Execution discipline, SEL11 Standard configuration and derived functionality.
