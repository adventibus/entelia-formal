# Entelia-SEL (Standard Executor Library)

**Not part of v0.1.0. Proposal 2026-12-07, revision 3 (review corrections ①–⑥ and four precision corrections, SEL9); **approved 2026-12-07**, scope fixed; Lean formalization starts only after the naming refactor is verified and integrated (done: v0.1.0 of 2026-12-08, whose Lean names this document uses); developed on `docs/sel-spec` for a later version.** The minimal direction (revision 1) is approved; this revision corrects its definitions and theorem statements. This is SEL's specification phase: no Lean before approval. Standard functionality over Entelia-Core ([`core.md`](core.md), v0.1.0) and CEM ([`cem.md`](cem.md)), both used unchanged, and through them over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md). The broader Example System is a separate design document, [`example-system.md`](example-system.md), outside SEL's completion.

Items marked **(derived)** add no definition: they show how Core and CEM semantics give the result. Items marked **(proposed)** add a definition, a program contract or an assumption, each with the four answers (why necessary, why SEL, why not derived, what it excludes). Core's definitions, contracts and theorem statements are fixed (v0.1.0); nothing here changes them.

## SEL0. Purpose, scope and completion criterion

**Purpose (approved in direction).** Core makes arbitrary executors interoperable and composable; it knows no users and no external functionality beyond the general form $\mathcal B_\tau[\mathcal F]$ (`core.md` C3.7). **SEL fixes the few common meanings by which independently developed external functionality (identity providers, agent harnesses, tools) becomes part of an Entelia system and interoperates there:**
- which external user a set of executors acts for, and with which access;
- how a caller asks an executor backed by external functionality for a result, and what a reply it reads means;
- what such an executor guarantees about its committed state and its external effects under Worker failure and restore.

SEL standardizes contracts, not implementations. Reasoning, tool algorithms, protocols such as MCP, authentication protocols, storage and models are external (C3.7).

**Criterion for a standard executor or contract.** It belongs to SEL only if independently developed programs must agree on it to interoperate and Core does not already give it. Otherwise it belongs to the Example System or to a developer. Overview §1.2's executor test applies to standard executors. Not being an SEL type says nothing about how a feature is implemented: a Workspace or a Workflow may be an ordinary executor with its own state and lifecycle.

**Completion criterion (approved in direction).**
- **Definitions:** SEL1–SEL5.
- **Theorems:** SEL6, each under its stated hypotheses. Properties following directly from Core, CEM or the lower models are recorded with their derivations, with no new Lean.
- **Realizability:** conforming programs exist, and runs S1 and S2 (SEL7) meet the hypotheses of the general theorems.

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

**SEL2.1 Session Provider.** A Generic Provider (`core.md` C4.1) whose role has the policy $\operatorname{Prov}_{\mathrm{Session}}$, with a name map $D_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ in its data, fixed at its creation (its initial capabilities and data, by V-1/V-2, as in Core Run B). Distinct names may map to the same endpoint (aliases).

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
- **What it excludes.** A Session type with its own contract; a Session Provider that is a registry; mandatory reconfiguration, lifecycle or revocation; name-level control over an endpoint once granted (authority is the endpoint: an executor holding $f_g$ reaches the service whatever name it used, see Limits in SEL6).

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
- **What it excludes.** An effect log or external-world model; retries, timeouts, compensation; pruning of records (pruning a key voids SEL-3 for it); Workspace, Sandbox, Model, MCP and human interaction as standard types.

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

## SEL6. Theorems (exact statements)

Common setting of SEL0. Each statement names its Lean status. "Derived" means no new general Lean: the result is an application of existing theorems, made in the runs.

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

**Recorded derivations, no Lean** (effects are hypotheses, not modelled):
- read-only, idempotent: repetition after Worker failure or restore is harmless, by $H_{\mathcal F_T}$;
- deduplicated: at most one effect per key, if the key given to the implementation is $(\bar c,\kappa)$, committed before the invocation and retained (SEL-3), by $H_{\mathcal F_T}$;
- non-repeatable: under $H_{\mathrm{NR}}$, at most one invocation per introducing commit, so at most one per key while the introducing commit is retained: by SEL-3 item 1, a retained history has at most one commit introducing an entry for $(\bar c,\kappa)$. A restore that drops the intent commit puts the call back (the reading commit is dropped), and a new intent and invocation may follow. No guarantee then.

**Limits.** No exactly-once effect; no correctness of $\mathcal F$; no revocation; no isolation theorem in general (computed in run S1); name-level authorization constrains the Session table, not use of a granted endpoint.

| | Statement | Status |
|---|---|---|
| SEL-1 | Authorized Session provisioning | derived (`provisioning_correctness`, effect hypothesis) |
| SEL-2 | Authorized answers | derived (`answer_accepted`; definition of KeyedGrounded) |
| SEL-3 | Tool record | Lean |
| SEL-4 | Call correspondence | Lean |
| SEL-5 | Agent work state | derived (`retained_linked`, P-2) |

## SEL7. Formalization and acceptance (after approval)

| Stage | Work |
|---|---|
| L1 | Definitions: $\operatorname{Auth}$, $\operatorname{Allow}$, $\operatorname{Authorized}$; $\operatorname{Prov}_{\mathrm{Session}}$; call classes; $\operatorname{KeyedGrounded}$; Tool contract T0–T3; Agent contract A1–A2. |
| L2 | SEL-3, SEL-4. |
| L3 | Minimal witnesses: the Session Provider as the Generic Provider witness with $\operatorname{Prov}_{\mathrm{Session}}$; a Session program; one Tool and one Agent with concrete $\mathcal F$. Only what the runs need. |
| L4 | Runs S1, S2; closing review; four gates. |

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

Formalization choices (approved): (1) SEL2.1 clause 3's link $T(n)=f_{D_{SP}(n)}$ is stated on the commit (`TableGranted`, in the effect obligation), because Core's $\operatorname{Prov}(\Lambda,\rho,m,v,G)$ does not see the names allocated for the child's ends; the policy keeps the rest of clause 3. (2) $D_{SP}$ is a parameter of the policy. (3) The Tool and Agent states are read from data by a decoder; the Tool contract requires the states to exist (`StatesDecode`). (4) $I_A$ is the commit's reads with a sub-multiset of the pending inputs committed in $x$, $O_A$ its writes. (5) A commit that ends the Agent leaves no work state and is not constrained by A1.

**Run S1 (authorization and composition).**
1. From the bootstrap, a Session Provider is created with $D_{SP}=\{\mathit{tool}\mapsto t,\ \mathit{tool}'\mapsto t,\ \mathit{agents}\mapsto a\}$, where $\mathit{tool}'$ is an alias.
2. External session requests from $u_1$ (allowed $\mathit{tool}$ and $\mathit{agents}$, not $\mathit{tool}'$), from $u_2$ (allowed $\mathit{agents}$ only), and one with an invalid credential, which is refused.
3. Session 1 provisions an Agent and delivers itself (E3, Self).
4. The Agent looks up $\mathit{tool}$, calls the Tool, reads the reply and answers its task.

Applied: SEL-1 for both Sessions (Session 1's table has $\mathit{tool}$ and not $\mathit{tool}'$), SEL-2, SEL-4 for the call, Core P, R and EnvironmentAccess. Computed: Session 2 never holds an endpoint to the Tool in the run.

**Run S2 (recovery).**
1. A non-repeatable Tool commits an intent; its activation is revoked.
2. A new activation finds the intent with no result and answers $\mathsf{uncertain}$.
3. A restore past an Agent commit; the Agent's work state is that of the last retained advancing commit.

Applied: SEL-3, SEL-5, Core recovery. $H_{\mathrm{NR}}$ is a hypothesis about invocations outside the model; the run shows the committed side.

## SEL8. Example System

The Example System is designed in [`example-system.md`](example-system.md). It is the target application built from Core, SEL and developer programs, outside SEL's completion. Runs S1 and S2 are slices of it.

## SEL9. Records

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
