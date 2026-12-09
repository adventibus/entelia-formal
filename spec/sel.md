# Entelia-SEL (Standard Executor Library)

**Revision 5, approved 2026-12-09.** The reviewed draft, with every review round, the L1 correspondence, the proofs, the witness staging and the final verification, is kept as [`../reports/2026-12-08-sel-revision-5-draft.md`](../reports/2026-12-08-sel-revision-5-draft.md) (cited below as "record D*n*"); the interface audit and the eighteenth review's decisions are [`../reports/2026-12-09-sel-interface-audit.md`](../reports/2026-12-09-sel-interface-audit.md). Revision 5 replaces revision 4's SEL2 (Session Provider and Session) by the Session of a standard registry and a User executor, amends SEL0, SEL1, SEL5, SEL6 and SEL7, and adds SEL16–SEL23 (interfaces, the standard environment, Auth Service, User Interaction, the pure standard Agent, external functionality and the file interface, Model and Tool patterns, confinement), the theorems SEL-11–SEL-21 (SEL12) and the revision 5 formalization and acceptance (SEL13.5–SEL13.7). New section numbers continue after SEL15 so that revision 4's references stay valid; the map is in SEL15. Revision 4's other definitions, theorem statements and Lean are unchanged.

**Revision 4, approved 2026-12-08** (after the SEL-S1 and SEL-S2 reviews and their final corrections; the reviewed draft is kept as [`../reports/2026-12-08-sel-revision-4-draft.md`](../reports/2026-12-08-sel-revision-4-draft.md)). It replaced revision 3 (approved 2026-12-07; L1 approved 2026-12-08), integrating the revision 4 scope proposal ([`../reports/2026-12-08-sel-revision-4-proposal.md`](../reports/2026-12-08-sel-revision-4-proposal.md)) with the corrections of the SEL-S1 review ([`../reports/2026-12-08-sel-s1-review.md`](../reports/2026-12-08-sel-s1-review.md), findings F1–F15) and of the SEL-S2 review ([`../reports/2026-12-08-sel-s2-review.md`](../reports/2026-12-08-sel-s2-review.md), findings F16–F27, final corrections F28–F36).

Not part of v0.1.0; developed on `docs/sel-spec`. Standard functionality over Entelia-Core ([`core.md`](core.md), v0.1.0) and CEM ([`cem.md`](cem.md)), both used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md). The Example System is a separate design document, [`example-system.md`](example-system.md), outside SEL's completion.

Items marked **(derived)** add no definition: they show how Core and CEM semantics give the result. Items marked **(proposed)** add a definition, a program contract or an assumption, each with the four answers (why necessary, why SEL, why not derived, what it excludes; for revision 5, record D12 and the interface audit §12). Core's definitions, contracts and theorem statements are fixed (v0.1.0); nothing here changes them.

## SEL0. Purpose, scope and completion criterion

**Purpose (approved in direction).** Core makes arbitrary executors interoperable and composable; it knows no users and no external functionality beyond the general form $\mathcal B_\tau[\mathcal F]$ (`core.md` C3.7). **SEL fixes the few common meanings by which independently developed external functionality (identity providers, agent harnesses, tools) becomes part of an Entelia system and interoperates there:**
- which external user a set of executors acts for, and with which access;
- how a caller asks an executor backed by external functionality for a result, and what a reply it reads means;
- how a client finds what its environment offers, and how shared external resources (workspaces, sandboxes) are reached within a scope;
- how standard executors are created with their initial state and environment, and how their work survives the loss of an activation;
- what such an executor guarantees about its committed state and its external effects under Worker failure and restore.

SEL standardizes contracts, not implementations. Reasoning, tool algorithms, protocols such as MCP, authentication protocols, storage and models are external (C3.7).

**Criterion for a standard executor or contract.** It belongs to SEL only if independently developed programs must agree on it to interoperate and Core does not already give it. Otherwise it belongs to the Example System or to a developer. Overview §1.2's executor test applies to standard executors. Not being an SEL type says nothing about how a feature is implemented: a Workspace or a Workflow may be an ordinary executor with its own state and lifecycle.

**Completion criterion (revision 5).**
- **Definitions:** SEL1, SEL2–SEL10 and SEL16–SEL23 (SEL11 and SEL22 are derived).
- **Theorems:** SEL12, each under its stated hypotheses. Properties following directly from Core, CEM or the lower models are recorded with their derivations, with no new Lean.
- **Realizability:** conforming programs exist (SEL13.7.1), and runs S1–S3 and S5-A–S5-H (SEL13, SEL13.6–SEL13.7) meet the hypotheses of the general theorems.

Completeness of SEL is not completeness of the Example System. What the contracts permit (session ending, reconfiguration, further services) is general semantics, not witness functionality.

**What SEL adds.** No machine state, operation, transition, right, executor kind, authority model, external-world model or effect framework. Every SEL executor is an ordinary executor a developer could write with the SDK.

**Fundamental boundary (2026-12-08).** The execution model and execution contract of Entelia are complete through Entelia-Core. SEL is a library of ordinary programs and interoperability contracts, realizable entirely through the existing Worker interfaces and legal executions. SEL does not extend the machine state; add operations or transitions; change execution rights, acquisition, release, revocation or commit applicability; change journal, replay, restore, identity, ownership or communication; require the Engine to recognize SEL types, messages, roles or policies; restrict the execution of any Core-conforming program; or impose a scheduling or activation strategy or an Agent architecture without an established interoperability requirement. Formally, an SEL program relation selects among legal executions, $\mathcal B_\tau^{\mathrm{SEL}}\subseteq\mathcal L_\tau^{\mathrm{Core}}$, and the Engine's legal executions are the same with SEL installed, partly used, replaced or absent. **SEL conformance is a condition for a standard program's guarantees, never for execution.** Optional execution patterns (step-local computation, independent service execution, release when idle, SEL10) are described and used under their own hypotheses; they are not requirements. Every SEL theorem uses the unchanged definitions and results of Core and the models below it.

### Revision 5 amendments to SEL0

**Principle.** The Execution Machine defines how programs execute safely; Core defines how general programs compose; SEL defines which standard programs and interoperability contracts a real system is built from. For each standard program SEL fixes:
- its initial data;
- its accepted requests, $\operatorname{Acc}(\Lambda,m)$;
- its committed effect, $\operatorname{Effect}(\Lambda,m,\mathit{cm})$;
- the meaning of its results, $\operatorname{Result}(\mathit{cm},r)$;
- the capabilities it supplies;
- its external-implementation hypotheses.

Serialization, transport, SDKs, Worker placement and Worker strategy are not fixed. SEL defines only what Core does not derive and independent programs need to agree on (minimality). SEL does not become another Core: no new composition relation where Core's suffices.

**Completion criterion (the revision 5 statement).** SEL is complete when:
- the standard programs are defined and individually correct;
- the meaning of inputs, acceptance, state change, outputs and authority is fixed for the compositions users make of them, from authenticated ingress to observed result;
- representative compositional runs exercise those compositions, including the negative cases of SEL13.6.

The runs are minimal non-vacuity witnesses, not tests of every implementation.

**Scope.** Standard environment (SEL17), Session (SEL2), Auth (SEL18), User Interaction (SEL19), pure standard Agent (SEL20), external functionality with MCP as the first adapter and the Workspace file interface (SEL21), Model and Tool patterns (SEL22), confinement (SEL23).

**Excluded:**
- A2A, ACP and other external protocols;
- registry migration (deferred);
- a universal acyclicity invariant;
- global hierarchy management;
- revocation of distributed capabilities;
- exactly-once guarantees across abandoned histories;
- Engine state, primitives, execution restrictions, mandatory activation strategies and control-plane mechanisms.

**Common setting of every statement below.** A CEM run $tr$ (Core's `RunHypotheses`) with canonical names (`CanonicalNamesAll`) and empty payloads in $M_0$ (G5's hypothesis). $J_t$ is the journal at trace index $t$; $\mathcal H_x(t)$ is the retained history of executor $x$ at $t$ (`retainedHistory`), restores included. Retained histories are linked from creation data (`retained_linked`). A program **conforms** when the commits of its retained history are in its program relation $\mathcal B_\tau[\mathcal F]$ (SEM S3), which for external functionality is a hypothesis on its Worker (C3.7).

## SEL1. External authorization (proposed; corrected ①)

*Revision 5:* the Auth Service and credential mediation (SEL18) build on these relations, unchanged; the User executor's principal binding is SEL2.3.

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

## SEL2. Session (revision 5; replaces revision 4's Session Provider and Session)

### SEL2.1 Configuration

$$\mathsf{Session}=(R,U,\mathcal P)$$

- $R$ is a standard registry with $\operatorname{RInit}$: table $T$ and $\Delta_T$ for the user's allowed services, and initial admin ends $\mathit{Mgmt}_0$ (SEL2.2).
- $U$ is a User executor bound to principal $u_0$ (SEL2.3), with $\operatorname{parent}(U)=R$, holding an admin end of $R$.
- $\mathcal P$ is the authorization policy: $\operatorname{Auth}$, $\operatorname{Allow}$, and $R$'s $\operatorname{Allow}$ and $\operatorname{Fwd}$.

There is no Session program, kind or proxy. A registry need not have a User executor: internal environments have none.

### SEL2.2 Session Provider and a realizable initialization

A configured provider (SEL9). A session request $m$ carries $\operatorname{cred}(m)=k$ and $\operatorname{dec}(m)=\mathsf{createSession}$. It arrives in one of two ways:
- as **external input** on the provider's External API (SEL2.1);
- as a **channel request** through $\rho$, for example from a User executor that found the provider by `resolve` in any registry. This is the established requirement of discovering and binding a Session Provider from an arbitrary registry; the third round's removal of this path is withdrawn (eighth review). The credential is the principal's, carried by the requester under its own principal binding (SEL2.3) and $H_{\mathrm{cred}}$.

Either way, the provider acts only if

$$\operatorname{Auth}(k)=(u,c)\ \land\ \operatorname{Allow}(u,c,\mathsf{createSession}).$$

Authentication alone does not grant session creation.

**Initialization, a sequence of ordinary commits of the Session Provider $SP$:**
1. **Provision $R$** (Core C4.1: external provisioning in Run E's shape, or ordinary provisioning with a handover).
   - Spawn $R$ over a spawn channel $e$: $SP$ keeps $e^+$, $R$ owns $e^-$.
   - $R$'s environment:
     - E0 ($\mathsf{Self}$; then $\operatorname{Fwd}$ never applies);
     - E2 (an endpoint among the provider's granted ends into a registry it holds);
     - for a channel request only, E3: $\mathsf{Pending}(h)$ on $R$'s handover end. The requester then delivers by inheritance (its own parent) or substitution.

     An external request has no requester to deliver E3 (C6.1).
   - For a channel request, the handover gives the requester $\bar h$, an ordinary (non-admin) endpoint to $R$, with the ok-answer (P).
   - $\operatorname{RInit}$:
     - $T(n)$ is the granted endpoint for $D_{SP}(n)$, for exactly the allowed names $A(u,c,\Lambda)$ (SEL2.1 clause 3 and `TableGranted`, carried over);
     - $\Delta_T=\Delta_{SP}|_{A}$;
     - the forwarding policy $\operatorname{Fwd}_{u,c}$ fixed by the provider's configuration;
     - **$\mathit{Mgmt}_0=\{e^-\}$: the initial admin end is $R$'s own end of the spawn channel.** This is ordinary initial capability supply: the end exists by Rule 5.4, and its far end $e^+$ is the provider's.
2. **Request a User executor** over the provider's configured User Provider endpoint. This is an ordinary channel provisioning request by $SP$, with initial data naming $u_0:=u$ and RegistryRef $\mathsf{Pending}$ (E3). The User Provider hands $U$'s end $g$ to $SP$ (P).
3. **Deliver $U$'s environment** by substitution (E3): $SP$ dups across $e^+$, creating $f$ with $f^+$ at $SP$ and $f^-$ at $R$ (Rule 5.5). It transfers $f^+$ over $g$ to $U$ and writes `env(f⁺)`. Then $\operatorname{reg}(U)=o(f^-)=R$.
4. **Supply the initial admin authority to $U$:** $SP$ transfers $e^+$ over $g$ to $U$. Admin authority **moves**; it is not duplicated. $SP$ keeps no admin end of $R$.
5. **Leave:** $SP$ keeps nothing of the session.
   - **External request:** $SP$ transfers $g$ over itself to $U$ ($p=q$, Remark 5.6a). $U$ then owns both ends and may reduce the channel.
   - **Channel request:** $SP$ transfers $g$ over $\rho$ to the requester, which thereby holds a connection to $U$ (and $\bar h$ to $R$): an authenticated registry and User executor.
6. $U$ accepts its environment.

**Ready:** $U$ is accepted, so $\operatorname{parent}(U)=R$, and owns $e^+$, whose far end $e^-\in\mathit{Mgmt}_R$.

**First authority versus later delegation.** The first admin end is supplied at creation ($\mathit{Mgmt}_0$, SEL-14's first case) and handed on by transfer. `grantAdmin` exists only for later delegation through an existing admin end. The initialization uses neither $\operatorname{Fwd}$ nor $T$, so it is available with $\operatorname{Fwd}=\bot$ and a table without a User Provider. Steps 2–5 may share commits; each commit is legal under Core's step rules, since $SP$ owns $e^+$, $g$ and $f^+$ where it uses them.

**SEL-1 (restated).** In the provisioning commit of $R$:
- $\operatorname{dom}T=A(u,c,\Lambda)$;
- each $T(n)$ is owned by $R$ with far end $o(\overline{D_{SP}(n)})$;
- $R$'s data decodes to the standard registry with this $\operatorname{RInit}$.

The hypotheses are SEL2.1's H1–H4, with the Session type replaced by the standard registry type, including H1's $\operatorname{Allow}(u,c,\mathsf{createSession})$ for the request served. In addition, $\mathit{Mgmt}_0=\{e^-\}$, with $e^+$ owned by $SP$ at that commit.

**What $\operatorname{Fwd}$ bounds.** SEL-1 bounds the *initial table*. $\operatorname{Fwd}_{u,c}$ bounds what `resolve` at $R$ obtains upstream (SEL-11 (c)). In particular, with $\operatorname{Fwd}=\bot$, the names resolvable through $R$ at a state are those in $D_R$ at that state. $\operatorname{Fwd}$ does **not** bound the environment's whole capability reach. Executors may also hold endpoints by:
- initial capabilities;
- provisioning grants;
- capabilities received from other executors;
- later authorized `register` requests.

Bounding all of that is a confinement statement under SEL-21's hypotheses, not a consequence of $\operatorname{Fwd}$.

### SEL2.3 User executor (new Leaf)

The interface through which one external principal uses the system. It is distinct from the User Interaction service (SEL19), which Agents call to ask a person something.

**Principal binding (the gap the existential `Authorized` leaves).** $U$'s data records its principal $u_0$ and recorded delegations $\mathit{Del}$: pairs $(u,\sigma)$, meaning that $u$ may act for $u_0$ within scope $\sigma$. An external input $m$ with $\operatorname{dec}(m)=(s,a,r)$, credential $k=\operatorname{cred}(m)$ and request $q=\operatorname{req}(m)$ is admitted by

$$\operatorname{BoundAuthorized}_{u_0,\mathit{Del}}(m):\iff \exists c,u.\ \operatorname{Auth}(k)=(u,c)\land\operatorname{Allow}(u,c,q)\land\big(u=u_0\lor\exists\sigma.\,(u,\sigma)\in\mathit{Del}\land q\in\sigma\big).$$

It implies SEL1's `Authorized(m)`. Contract:
- **Ingress:** external input $m$ is committed only with $\operatorname{BoundAuthorized}$.
- **Effect correspondence:** the commit's effects are those of action $a$ on target $r$, and on no other target. $r$ is resolved through endpoints $U$ holds, or through `lookup`/`resolve`/admin requests to $R$. Never by name alone.
- **Ingress record (acceptance is not dispatch).** Finding the target may need lookups or resolves, which take several commits. So $U$ keeps a record per key $\kappa$ in scope $(u,U)$, with the discipline of SEL4's record:
  - $\mathsf{Accepted}(q)$: the input was admitted and committed;
  - $\mathsf{Dispatched}(q,\mathit{receipt})$: its dispatch write was made.

  Rules:
  - (I0) **Monotone.** Entries are never removed. $\mathsf{Accepted}(q)$ stays or becomes $\mathsf{Dispatched}(q,\cdot)$ for the same $q$, and $\mathsf{Dispatched}$ is never changed. A new entry requires the admitted input in that commit.
  - (I1) **Dispatch from acceptance.** A commit writes a dispatch for $\kappa$ only if it changes $\mathsf{Accepted}(q)$ in its view to $\mathsf{Dispatched}(q,\mathit{receipt})$, and its writes for $\kappa$ are that dispatch. Acceptance and dispatch may be the same commit or different ones.
  - (I2) **Retries.** An input with a recorded key and an equal request writes no dispatch; $U$ exposes the recorded status (accepted, or the receipt). An input with a recorded key and a different request is a conflict and writes nothing. Unkeyed requests are not deduplicated.
  - (I3) **Lookups and resolves** that $U$ needs for a dispatch are keyed calls under SEL3's caller discipline, so delayed answers are matched to their call (SEL-4).
  - (I4) **Principal, delegations, routes.** No commit changes $u_0$. A delegation is added only by an input admitted in that commit whose decision is $\mathsf{delegate}(u,q)$. A route $(r,p)$ is added only from a binding answer, read in that commit, to an outstanding I3 call made for $r$. That the route still reaches $r$'s executor is a composition consequence under retention (record D16, ninth review), not a contract clause.
  - An entry dropped by a restore is outside the guarantee.
- **Egress:** results and events (task results, User Interaction prompts, authorization prompts) are exposed from committed data (an outbox), never from a Worker's memory. Observation through the External API is authorized by the same binding.

Theorems:
- **SEL-2 (restated).** Every committed external input of $U$ satisfies $\operatorname{BoundAuthorized}_{u_0,\mathit{Del}}$. Hence an input with a valid credential of a different principal, without a covering delegation, is never committed. Derived from the contract.
- **SEL-15 (delivery, conditional on a read).** A dispatch for target $r$ is a write $w$ through the endpoint $p$ that $U$ resolved for $r$. Let $b=o(\bar p)$ at $w$. If $b$ owns $\bar p$ from $w$ until some commit that reads $w$'s message occurrence, then that commit is $b$'s (G5 occurrence, F2). Neither that a read happens nor delivery without retention is claimed.
- **SEL-16 (keyed ingress).** In every retained history of $U$ whose commits satisfy I0–I2, starting from the empty record, for every key $\kappa$:
  - (i) **monotonicity:** once $\mathsf{Accepted}(q)$ is recorded, every later record for $\kappa$ is $\mathsf{Accepted}(q)$ or $\mathsf{Dispatched}(q,\cdot)$, and a recorded receipt is never changed;
  - (ii) **at most one dispatch:** at most one commit writes a dispatch for $\kappa$, namely the commit introducing $\mathsf{Dispatched}$;
  - (iii) **dispatch grounded in acceptance:** that commit's view, or an earlier commit, has $\mathsf{Accepted}(q)$, introduced by a commit that admitted the input;
  - (iv) **retry and conflict:** commits after the introduction write no further dispatch for $\kappa$.

  This is the analogue of SEL-3 for the ingress record. The proof pattern is the same: linkage, I0, and a backward search.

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

A Tool has one effect class (L1, `Tool.effectClass`). A service whose operations differ in class takes the most demanding one: a Workspace service with non-repeatable writes records an intent before each read too, and a read interrupted by a Worker failure is answered $\mathsf{uncertain}$ and repeated by the caller under a new key. This costs commits, not a guarantee; per-request classes are not required (S2 F27).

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

*Revision 5:* the pure standard Agent (SEL20) adds purity as a separate predicate; A1–A3 are unchanged.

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

**What A1 does not claim (S2 F21).** A1 tracks the work state only. A stuttering commit may write calls, provisioning requests and transfers, and change $x$; nothing says these outputs come from $\mathcal F_A$. Only task replies are tied to the harness (A2). No SEL guarantee needs more: SEL-4 for the Agent's calls uses the caller discipline (A3), not the origin of the call.

**Limits.** Correct reasoning, goal achievement, termination of the implementation, recovery of uncommitted harness state, and that an Agent resumes at all are not guaranteed. Resumption needs a Worker (E12 progress conditions) and, for harness state, $H_{\mathcal F_A}$.

- **Why necessary.** Harnesses change independently of Entelia; any harness plugs in through one adapter contract, and callers rely on its replies.
- **Why SEL.** Agent-specific (`core.md` C3.7).
- **Why not derived.** Core gives only the form $\mathcal B_\tau[\mathcal F]$.
- **What it excludes.** Agent algorithms, memory models, a Subagent type, orchestration patterns as contracts.

## SEL6. Discovery: descriptions and listing (proposed; S1 F5, F6)

*Revision 5:* operation descriptions and description soundness are added in SEL21; the standard registry's listing is SEL17.2.

**Requirement (Q6).** Core's lookup needs a known name (`core.md` C5.1). A client must be able to find what a registry offers, with enough description to choose, before it binds.

**Definitions.**
- A **description** $\delta\in\mathrm{Desc}$ is data attached to a registry entry: kind, interface identifier, text. SEL fixes no schema; interface identifiers and schemas are the SDK's.
- A **describing registry** has, besides its table $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, a description map $\Delta:\mathrm{Name}\rightharpoonup\mathrm{Desc}$, both read from its data. An entry with no description is listed with $\bot$; $\Delta$ outside $\operatorname{dom}D$ is never read. No invariant relates $\operatorname{dom}\Delta$ to $\operatorname{dom}D$ (S2 F18).
- **Listing** is a call (SEL3): $\mathsf{call}(\kappa,\mathsf{list}(\varphi))$ with a filter $\varphi\subseteq\mathrm{Name}\times\mathrm{Desc}_\bot$ (a predicate fixed by the protocol), answered by $\mathsf{reply}(\kappa,\mathsf{ok}(L))$ with $L$ a finite list of pairs $(n,\delta)$, $\delta\in\mathrm{Desc}_\bot=\mathrm{Desc}\cup\{\bot\}$. Write $\Delta_\bot(n)$ for $\Delta(n)$ if defined and $\bot$ otherwise.
- **Listing contract (D1).** $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS}_{\mathrm{list}},h)$ for the registry's service ends, where $\operatorname{RS}_{\mathrm{list}}(\kappa,\mathsf{list}(\varphi),L,\mathit{cm})$ holds iff, for the table $D'$ and descriptions $\Delta'$ at the end of $\mathit{cm}$:
  - *sound:* every $(n,\delta)\in L$ has $n\in\operatorname{dom}D'$, $\delta=\Delta'_\bot(n)$ and $\varphi(n,\delta)$;
  - *complete:* every $n\in\operatorname{dom}D'$ with $\varphi(n,\Delta'_\bot(n))$ occurs in $L$.

  The filter ranges over $\mathrm{Name}\times\mathrm{Desc}_\bot$. Completeness is over the table, not over the described names: an undescribed entry is still listed, so a client concludes absence from the table itself.
- **Session extension of SEL2.1.** The Session Provider has $\Delta_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Desc}$ besides $D_{SP}$, fixed at its creation; policy clause 3 says that $v$ decodes to $\operatorname{init}(u,c,T,\Delta_T)$ with $\Delta_T=\Delta_{SP}|_{A(u,c,\Lambda)}$: the description of each allowed name, nothing for other names. $A$, the grants and `TableGranted` are unchanged. The Session's acceptance for listing is $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$ (SEL2.2).

Discovery is not authorization: a listed name gives no endpoint. Access is the lookup, accepted by the registry's policy, with R-5's effect if it is executed. Listing reveals the matching part of one committed table; a registry that must hide entries from some clients does so by authority structure (separate registries, such as per-user Sessions), not by partial listings.

- **Why necessary.** Q6; with soundness alone the empty list conforms and no client can conclude absence.
- **Why SEL.** Registries and clients written independently must agree on it.
- **Why not derived.** Core entries have no descriptions and Core has no enumeration; contract R leaves other messages free, so listing adds to R without changing it.
- **What it excludes.** Search semantics, ranking, schemas, a global directory, freshness across registries, any claim that a listed name can be bound (F6), any requirement that every entry be described.

## SEL7. Workspace: resource, service and scopes (proposed; S1 F1–F4, S2 F16, F17)

*Revision 5:* the file interface is an operation instance of a Workspace (SEL21).

**Requirement (Q3).** Agents, Tools and Sandboxes share a persistent workspace, each within its own scope, through a service (pattern A) or directly with a credential (pattern B).

**Three things kept apart.**
- The **Workspace resource** is external: an identifier $w$, a resource state, operations $\mathcal F_W$, assumptions $H_W$. Its content is not in the journal; persistence, consistency and isolation are $H_W$'s.
- The **Workspace service** is an ordinary executor exposing $w$: a Tool (SEL4) whose operations are Tool calls, with a scope record.
- **Access.** A **service connection** is an endpoint $c$ whose dual $\bar c$ the service owns. **Scoped access** is a service connection whose dual has a recorded scope. Registry lookups (R-5) and provisioning grants (V-2) make service connections by a dup across an existing endpoint, so the service end they create has no scope (S2 F16); scoped access is created by the service itself (initial scopes, W0; narrowing, W1) and moves only by transfer.

**Scopes.** A preorder $(\mathrm{Scope},\sqsubseteq)$, a parameter (for example path prefixes $\times$ {read, read-write}). SEL fixes no structure beyond **scope compatibility** with $\operatorname{within}$ (below).

**State.** The Tool state $(s,\mathit{rec})$ and a partial scope record $\mathit{scope}:\mathrm{Endpoint}\rightharpoonup\mathrm{Scope}$. $\operatorname{Init}$ gives scopes for initial ends only; under configured provisioning (SEL9) the initial record is $\{h\mapsto\sigma_0\}$ for the child's handover end $h$, linked to the allocated name by `InitLinked`, so the requester's handover end $g=\bar h$ is the first scoped access.

**Requests.** Operations $\mathsf{op}(o)$ (Tool calls with $\mathcal F_T=\mathcal F_W$), $\mathsf{narrow}(\sigma')$ and $\mathsf{attach}(\sigma')$, each in a $\mathsf{call}$ (SEL3); a predicate $\operatorname{within}(o,\sigma)$ says that operation $o$ lies in scope $\sigma$ (a parameter of $\mathcal F_W$).

**Scope compatibility (S2-final F28).** The parameters of a Workspace service satisfy
$$\forall o\,\sigma'\,\sigma.\quad \sigma'\sqsubseteq\sigma\ \wedge\ \operatorname{within}(o,\sigma')\ \Rightarrow\ \operatorname{within}(o,\sigma).$$
Without it, $\sqsubseteq$ is an arbitrary order and "narrowing" may permit operations the parent scope excluded. It is a condition on the instance's parameters, not on executions; that a credential for $(w,\sigma)$ permits exactly the operations within $\sigma$ is $H_W$'s.

**Narrowing as a Tool result (S2-final F32).** $\mathsf{narrow}(\sigma')$ is a Tool call like the others: $\mathcal F_W$ contains $(s,\mathsf{narrow}(\sigma'),s,\bar e)$ for every endpoint $\bar e$ (the resource is unchanged; the result names an endpoint), and W1 says which $\bar e$. Its record entry is $\mathsf{done}(\mathsf{narrow}(\sigma'),\bar e)$. W1 requires the result to be introduced in the commit that performs the dup and sets the scope, so record, channel and scope are atomic. Narrowing starts no external operation, so it is not an invocation in $H_{\mathrm{NR}}$'s sense: under a non-repeatable class an open $\mathsf{intent}(\mathsf{narrow}(\sigma'))$ may be completed by any later activation. T0–T2 make the narrowing for $(\bar c,\kappa)$ unique; a repeated reply carries the recorded $\bar e$ (T1). Three facts are kept apart: the narrowing happened and gave $\bar e$ to the owner of $c$ at that step (W1, Rule 5.5); a reply names that result (T1, SEL-4); who owns $\bar e$ now is Core ownership (it may have been transferred), established only by a retention hypothesis such as `HoldsDuring`.

**Contract W** (on every commit of the service's retained history, besides T0–T3; each clause constrains committed results, not invocations):
- **(W0) Scope record.** An entry $\mathit{scope}(e)$, once set, is kept unchanged. A commit sets a new entry only for an end it allocates in that commit by a narrowing dup (W1).
- **(W1) Narrowing.** A commit introduces $\mathsf{done}(\mathsf{narrow}(\sigma'),\bar e)$ for $(\bar c,\kappa)$ exactly when it dups across its end $\bar c$, allocating the new service end $e$ for itself and $\bar e$ for the owner of $c$, and sets $\mathit{scope}(e)=\sigma'$; such a commit reads an accepted $\mathsf{call}(\kappa,\mathsf{narrow}(\sigma'))$ through $\bar c$ (in it or earlier in the retained history), with $\mathit{scope}(\bar c)$ defined in its view and $\sigma'\sqsubseteq\mathit{scope}(\bar c)$. The dup gives the other end $\bar e$ to the owner of $c$ at that step (Foundations Rule 5.5); an ok-reply names $\bar e$ (meaningful under canonical names) and is grounded by $\operatorname{KeyedGrounded}$ with this relation.
- **(W2) Operations within scope; fail-closed.** A commit introduces $\mathsf{done}$ for an operation $o$ read through $\bar c$ (T2) only if $\mathit{scope}(\bar c)$ is defined in its view and $\operatorname{within}(o,\mathit{scope}(\bar c))$. An end with no recorded scope gets no operation result, no narrowing (W1) and no credential (W3).
- **(W3) Attachment credentials.** Issuing a credential is an operation of $\mathcal F_W$ (a Tool result, T0–T2). A commit introduces $\mathsf{done}(\mathsf{attach}(\sigma'),k)$ for an attach read through $\bar c$ only if $\mathit{scope}(\bar c)$ is defined in its view, $\sigma'\sqsubseteq\mathit{scope}(\bar c)$, and $k$ is a credential for $(w,\sigma')$. Replies carry recorded results (T1).

**$H_{\mathrm{scope}}$, scope-checked invocation** (hypothesis on the service's Workers, like $H_{\mathrm{NR}}$; S2 F17). W0–W3 constrain what is committed; an operation runs in Compute before its commit, and a credential can be issued and never recorded. $H_{\mathrm{scope}}$: a Worker of the service starts an operation $o$ for a call read through $\bar c$, or issues a credential for $\mathsf{attach}(\sigma')$, only in a local execution whose view has $\mathit{scope}(\bar c)$ defined and $\operatorname{within}(o,\mathit{scope}(\bar c))$, respectively $\sigma'\sqsubseteq\mathit{scope}(\bar c)$. Claims about actual effects on $w$ and actually issued credentials rest on $H_{\mathrm{scope}}$ and $H_W$; SEL-6 is about committed results.

**Why fail-closed (S1 F1).** Any owner of an endpoint may dup across it, and the other end goes to the complementary owner (Rule 5.5); an endpoint can also be transferred to the service (Rule 5.6). So a service may own ends it never created. W0–W2 constrain only the service's own commits, which is all a contract can constrain; ends it did not make give nothing. Core's topology rules are unchanged. A scope belongs to the service end, so it follows the capability: a holder that transfers its end $c$ delegates exactly that scope. A dup does not inherit a scope: the service does not observe it, and inheriting would let any connection holder mint access the service never granted.

**The access path (S2 F16).** Scoped access reaches an executor by composition of existing operations, with no new program or contract:
1. a requester asks a configured provider (SEL9), found by lookup in its environment, for a Workspace service on $w$ with root scope $\sigma_0$; the provider's $\operatorname{Ok}$ admits $(w,\sigma_0)$;
2. the service starts with $\mathit{scope}(h)=\sigma_0$ and the requester receives the handover end $g=\bar h$ (V-2′): scoped access;
3. a holder of scoped access narrows it (W1) and receives the narrowed end; it transfers that end to an executor it holds a channel to, for example a child after its handover (Core C4.2), whose dual it holds.

Lookup and grants of a Workspace service give service connections only, which W2 makes useless; a registry may still list and bind the *provider*. A Workspace service created before a Session cannot be scoped into it by SEL2.1 (its grants are dups); a deployment that shares a resource across Sessions gives them a provider whose children are services on the same $w$ (several services on one $w$ are $H_W$'s). **Resource separation (S2-final F29).** Distinct provider names alone do not separate resources: names are not authority. If $D_{SP}(\mathit{ws.alice})$ and $D_{SP}(\mathit{ws.bob})$ both reach one provider $P$ whose $\operatorname{Ok}$ admits both resources, Alice's Session, allowed only $\mathit{ws.alice}$, can still ask $P$ for Bob's workspace. What holds is:

| Guarantee | Basis |
|---|---|
| a Session's allowed names | SEL-1 |
| which providers an executor can reach | the endpoints it holds (Core ownership; SEL-1's exact initial set) |
| which resources a provider will create services for | its $\operatorname{Ok}$ |
| separation of resources outside Entelia | $H_W$ |
| per-user separation of a whole environment | a configuration condition on the system, computed per run |

Per-user resource separation therefore requires configuration: per-user provider instances whose $\operatorname{Ok}$ admits only that user's resources, reachable only through names that only that user is allowed. Recognizing users through one shared provider would need it to see the user, and $\operatorname{Ok}$ does not; no new authorization mechanism is added.

**Concurrency and consistency (S1 F4).** The service's commits are totally ordered in the journal, so its *records* are ordered. The order in which operations take effect on $w$ is not commit order: an operation runs in Compute before its commit, and an invocation under way when an activation is revoked continues ($H_{\mathrm{NR}}$ item 3) while a replacement may start another. Effect order, direct access (pattern B) and several services on one $w$ are $H_W$'s. The minimum $H_W$ for a shared workspace, assumed by the guarantees that need it: an acknowledged write is durable and visible to later operations on the same object through any attachment of $w$ (per-object linearizability). Conditional writes, versions and snapshots are operations an implementation may offer in $\mathcal F_W$.

**Restore.** Entelia restore drops commits; it does not revert $w$. The service has one effect class (SEL4), non-repeatable or deduplicated when the storage accepts the key; SEL12's recorded derivations apply. A restore that drops a narrowing commit drops its record and its channel; a credential already issued and used externally is not withdrawn (SEL8).

- **Why necessary.** Q3: endpoints alone give all-or-nothing access to a service; every access path must respect one scope. $H_{\mathrm{scope}}$: without it, a read-only scope bounds the records, not the workspace (S2 F17).
- **Why SEL.** Agents, Tools and Sandboxes from different developers must agree on narrowing and attachment.
- **Why not derived.** Core has no sub-capability of a service; SEL4 has no scopes; W0–W3 cannot constrain an invocation that is never committed.
- **What it excludes.** Storage technology, formats, mount paths; revocation of scopes or credentials; any coupling of Entelia restore to the resource; any claim on effect order beyond $H_W$; requiring that every service end have a scope; scope inheritance by dup; scoped access through lookup or provisioning grants.

## SEL8. Attachment and Sandbox (proposed; S1 F9, F10, S2 F24)

**Requirement (Q4, Q3 pattern B).** A Sandbox, or a Tool that touches storage directly, configures its external implementation with workspace access, which must stay within what it was given in Entelia.

**$H_K$ attachment hypothesis** (on the Workers of an executor $b$ whose implementation uses direct access; an implementation hypothesis like $H_{\mathrm{NR}}$, F9): every credential with which a Worker of $b$ configures the implementation was read by $b$ in an ok-reply to $\mathsf{attach}$ through an endpoint $c$ that $b$ owned at that read, in a commit applied at some trace index $t'$ (so in $J_{t'}$). A later restore may drop that commit; $H_K$ is about the historical read, not about the retained journal (S2 F24).

**Three provenance notions kept apart (S2 F24).**

| Notion | Basis | What SEL says |
|---|---|---|
| historical issuance | a commit applied at some $t'$, possibly dropped later | SEL-8 at $t'$: the credential was issued within the scope of the end it was obtained through, in the service's history retained at $t'$ |
| retained issuance | the read and the issuing commit are in $J_t$ | SEL-8 at $t$ |
| active attachment | the external implementation is configured with the credential now | only through $H_K$ (it was historically issued), $H_W$, $H_S$; after a restore it may have no retained basis, and nothing removes or re-validates it |

Removing or re-validating attachments after a restore would be a further implementation contract; no established requirement asks for it, and SEL adds none.

Authority stays on endpoints: a credential is obtained only through a held Workspace endpoint, and its scope is bounded by W3. That a credential is not leaked or forged and that the resource enforces its scope are $H_W$.

**Sandbox.** A Tool (SEL4) whose $\mathcal F_S$ runs commands in an external runtime, with:
- a **runtime configuration** in its initial data (runtime, network policy, resource limits, lifecycle policy), decided by its provider's policy (SEL9); SEL treats it as opaque;
- $H_K$ for its attachments; it receives scoped Workspace access only by transfer after its handover (SEL7, the access path). A provisioning grant (V-2, a dup) gives it at most a service connection, which has no scope;
- a **runtime identity**: the runtime is created and removed as external effects keyed by the Sandbox's creation identity, which is unique across restores (CEM G3), so creation is create-if-absent under $H_S$.

**$H_S$** (the runtime's assumption): its effects on workspaces lie within its attached credentials' scopes, its network and resources within its configuration, and it has no other access.

**Restore and lifecycle (F10).** A restore that drops the Sandbox's creation leaves its runtime in place; a later Sandbox has another identity and never adopts it. Removing orphaned runtimes is the implementation's, under $H_S$. Runtime creation and removal are not atomic with commits.

- **Why necessary.** Q4: callers must know what a Sandbox can touch; without $H_K$ nothing in Entelia bounds direct access.
- **Why SEL.** Agents, Sandboxes and Workspace services from different developers interoperate through it.
- **Why not derived.** Configuring an external implementation is outside the model; a Sandbox is otherwise SEL4.
- **What it excludes.** Container technology, images, mount paths; credentials from initial data or Skills (a deployment that wants pre-configured access grants a Workspace endpoint instead); guarantees about the runtime beyond $H_S$.

## SEL9. Configured provisioning (proposed; S1 F12, S2 F25, F26)

**Requirement (Q7).** Every standard executor is created with its initial state and resources; one provider may create several types.

**Policy shape.** For the Generic Provider (`core.md` C4.1), one shape, not a provider kind per executor:

$$\operatorname{Prov}_{\mathrm{cfg}}[\mathcal T,\operatorname{init},\operatorname{Ok}](\Lambda,\rho,m,v,G)\iff \exists\,\tau\in\mathcal T,\ \mathit{def},\ N.\ m=\mathsf{prov}(\tau,\mathit{def})\ \wedge\ \operatorname{Ok}(\Lambda,\tau,\mathit{def},G)\ \wedge\ v=\operatorname{init}_\tau(\mathit{def},N).$$

$N=(\bar e,\vec f,h)$ stands for the child's own initial ends: its spawn end, its access ends (one per $k\in G$, in order) and its handover end if any, the arguments Core's environment clause receives (`EnvironmentClause`). $\operatorname{init}_\tau(\mathit{def},N)$ is a typed initial state of $\tau$ that may name these ends: $\mathsf{Pending}(h)$ under E3, a Workspace service's initial scope $\{h\mapsto\sigma_0\}$ (SEL7). $\operatorname{Prov}(\Lambda,\rho,m,v,G)$ sees the view at the spawn, not the names allocated later in the commit, so it can only require *some* $N$ (S2 F26).

**Effect obligation `InitLinked`** (on the configured provider's commits, like `TableGranted` for the Session Provider): every commit that spawns a child for a request $m=\mathsf{prov}(\tau,\mathit{def})$ has `Provider.ProvisioningEffect` with $\operatorname{Prov}_{\mathrm{cfg}}$, and $v=\operatorname{init}_\tau(\mathit{def},N)$ for the child's actual ends: $N=(\bar q,\ (a.\mathrm{childEnd})_{a\in\mathit{acc}},\ \mathit{hand}.\mathrm{childEnd})$. For the environment field under E3 Core's clause already gives the link ($\mathsf{Pending}(h)$ with the actual $h$); `InitLinked` extends it to the rest of the initial state. A configured provider witness checks $\operatorname{Prov}_{\mathrm{cfg}}$ at execution and builds $v$ from the names it allocates, so the existing effect lemmas apply.

$\mathit{def}$ is the requester's definition, $\operatorname{Ok}$ the provider's admission (allowed types and configurations, which of its own endpoints it grants; $G\subseteq O^\Lambda$ by V-2). The environment clause is E3 by default for children that use an environment (Agents, Workflows): the child starts with $\mathsf{Pending}(h)$ and accepts the registry its requester delivers (`core.md` C6.1). A service that needs none (a Workspace service, a Sandbox) has no RegistryRef, which Core's clause allows.

**Agent definition** (what SEL fixes; the rest is $h_0$):

| Field | Where it goes |
|---|---|
| harness | the child's type $\tau$ (one Agent program per harness adapter) |
| instructions, skills, memory | references in $h_0$ (Workspace locations, descriptions); data, no authority |
| model, tools, sandbox, delegation targets | names in its data, looked up or listed in the environment; or endpoints the provider holds and grants (service connections) |
| workspace | scoped access transferred by the requester after the handover (SEL7, the access path); never by grant, which gives only an unscoped connection |
| policy | the environment registry's table and acceptance policy; the provider's $\operatorname{Ok}$ |

A requester's own endpoint reaches the child only by a transfer after the handover (Core C4.2); a provider never grants an endpoint it does not hold. Provisioning (the spawn commit) and environment readiness (the child's acceptance commit) are separate.

- **Why necessary.** Q7: requesters and providers written independently must agree on what a definition produces. `InitLinked`: without it, SEL-9 can say only that the child's data is $\operatorname{init}_\tau(\mathit{def},N)$ for *some* $N$, so not that a Workspace service's root scope is on the end the requester received (S2 F26).
- **Why SEL.** Core leaves $\operatorname{Prov}$ free; the standard definition shape for SEL executors is SEL's.
- **Why not derived.** $\operatorname{Prov}$ is a parameter in Core; `Prov` cannot see allocated names, and Core's environment clause links only the RegistryRef.
- **What it excludes.** Provider kinds per executor; configuration languages; provisioning of external resources atomically with the commit; initial data naming endpoints other than the child's own initial ends.

## SEL10. Execution patterns: interaction boundaries (optional; S2 F19, F20, S2-final F31)

**Status.** Nothing in this section is a condition for being an Agent, a standard executor or an executable program. A standard Agent is any program meeting A1–A3; its harness may run loops inside an activation, call models and tools directly, and hold its right for as long as the DEM lets it (SEL0, boundary). The section describes two **optional Worker patterns** that favour light execution and recovery, and states what holds under them, as hypotheses of SEL-10 item 3 only. A deployment, an SDK or the Example System may choose them; SEL does not require them.

**What Core and the DEM already give, for every program.** An executor's committed state does not depend on uncommitted worker state; worker failure is not a transition, and the failed worker's right ends by revoke; observation is at acquisition, and arrivals after it are not seen under the same right (D-V1, D-V2); an executor waiting for a channel arrival may declare rest by an empty commit and becomes executable again when its context changes, with no lost wakeup (D-W); an executor waiting for external input does not declare rest, so it stays executable on its unchanged context (CEM K4, E12.3).

**$P_{\mathrm{step}}$, step-local harness** (an optional pattern; a hypothesis on an Agent's Workers):
1. the $\mathcal F_A$ step of an advancing commit is computed from the view's $h$ and the commit's $\iota$; the Worker neither invokes nor waits for an external service while computing it, except the read-only operations of item 3;
2. model inference, tool and sandbox operations and subagent work are requested as calls in $o$ (SEL3), and their results enter a later step's $\iota$ as replies;
3. the step has no direct external effect: writes go through a Workspace service or Sandbox; direct reads of an attached workspace under $H_K$ are the one exception to item 1, and have no effect.

Under $P_{\mathrm{step}}$ the adapter is resumable, $(h,\iota)\mapsto(h',o)$, and the only harness state not in $h$ is the current step's computation, so $H_{\mathcal F_A}$ holds with nothing to reconstruct.

**$P_{\mathrm{act}}$, release when idle** (an optional pattern; a hypothesis on an Agent's Workers). At any point of an activation, including right after acquisition before any commit, if the harness can take no step from the committed $h$ and $x$ and the view's arrivals (every step it could take needs a reply, a message or an input not yet observed), the Worker takes no further local step under that right and ends the activation:
- **waiting only for channel arrivals** (replies or messages through ends it owns): it commits the empty execution, declaring rest on its context (E12), unless its last commit already did, then releases. An arrival changes the context and makes it executable again (D-W);
- **able to take external input directly** (an External API input, CEM K4): it releases **without** declaring rest, so it stays executable on its unchanged context; how often it is reacquired is implementation policy. A boundary executor that turns external input into channel messages is the alternative (K4).

Several commits in one activation are allowed while the harness has steps to take; release after every commit is not part of the pattern. Holding outstanding calls is not idleness: an Agent with outstanding calls and other work keeps working.

**$H_{\mathrm{NR}}$ precision and the asynchronous pattern.** *Invocation* means starting the external operation; observing or completing it through a reference committed in $s$ is not an invocation, provided observation has no effect and returns the operation's outcome (part of $H_{\mathcal F_T}$). For Tools, Model Tools and Sandboxes with durable references: (1) a commit introduces $\mathsf{intent}(q)$; (2) in that activation, after it, the Worker starts the operation, passing (creation identity, $\bar c$, $\kappa$) as an idempotency key where accepted; (3) a commit records the reference in $s$, and the Worker releases; (4) a later activation, by any Worker, observes completion by the reference and commits $\mathsf{done}(q,r)$ with $(s,q,s',r)\in\mathcal F_T$, then replies. While operations are outstanding the Tool does not declare rest, so it stays executable; how often it is acquired is implementation policy, and a boundary executor turning completion notices into messages is an alternative (F11). This pattern is also optional; T0–T3 and $H_{\mathrm{NR}}$ are the Tool's contract.

| Loss | What it is | After a Worker failure |
|---|---|---|
| uncommitted computation | work in an activation not yet committed | lost; recomputed from committed state by any Worker |
| recoverable operation state | $\mathsf{intent}(q)$ with a committed reference | completed by a later activation through the reference |
| uncertain external effect | $\mathsf{intent}(q)$ with no reference and no $\mathsf{done}$ | non-repeatable: $\mathsf{uncertain}$ (T3); deduplicated: start again with the same key, under the service's contract |

- **Why necessary.** Q12 asks that a logical task's lifetime be independent of an activation's; the interaction boundary (SEL-10 item 1) gives that for every Agent. The patterns are needed only to *state* the loss bound and idle release of SEL-10 item 3; they are hypotheses of that item, not contracts.
- **Why SEL.** They are about the Agent's external implementation (`core.md` C3.7).
- **Why not derived.** A1 is the same for a step-local step and for an in-activation loop; the DEM lets a Worker hold a right until revoked.
- **What it excludes.** Nothing from standard Agents or from execution: no in-activation loop, direct model call or long-held right is excluded. SEL-10 item 3 simply does not apply to Workers outside the patterns. No duration limit, no scheduling rule, no exactly-once execution, no atomicity of an external start with a commit.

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
9. Scoped workspace access: an executor obtains a Workspace service through a configured provider and holds its root-scoped handover end, then narrows and transfers ends to the executors it works with (SEL7, the access path).

The relations kept apart: creation (spawn), registration (a registry entry), provisioning and handover (a provider's effect), environment delivery and acceptance (E3), discovery (listing), capability ownership (endpoints held), service connection versus scoped access (SEL7), external resource access (credentials under $H_K$, $H_W$, $H_{\mathrm{scope}}$).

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

## SEL16. Interfaces (revision 5)

| Interface | Users | Role | Status |
|---|---|---|---|
| External API (engine side) | external users and applications | authenticated input to a logical executor, observation of committed results | CEM K4: addresses executors, never Workers; the outside world owns no endpoint |
| Engine Control API | Workers, legitimate operators | acquire, observe, commit, release, revoke, restore | CEM K4, unchanged |
| Worker Effect Interface | Worker implementations | external APIs, models, files, runtimes | outside the model (SEM S6) |
| Worker Observation API | operations tools | telemetry, diagnostics | outside the model |

**Implementation hypotheses** ($H_{\mathrm{if}}$): the Worker Effect and Observation interfaces change no logical state outside a commit, give application users no activation control, and bypass no logical authorization.

**External input path.** All steps are existing mechanisms:
1. external request $(\text{target},\text{operation},\text{key},\text{input},\text{credential})$ to a **User executor** (SEL2.3) through the External API;
2. authentication, authorization and binding to the executor's principal (SEL2.3);
3. the input is committed by the User executor's Worker (K4 ingress);
4. target resolution through endpoints the User executor holds, or through `lookup` and `resolve` (SEL17);
5. an ordinary channel write;
6. the target reads it, if it runs.

Delivery is stated in SEL-15.

## SEL17. The standard environment (revision 5)

### SEL17.1 Parent and membership are Core's environment relation

For an executor $a$ at state $t$, $\operatorname{parent}_t(a)$ is defined when:
- (i) $a$'s committed data records RegistryRef $\mathsf{Endpoint}(d_a)$;
- (ii) $a$ owns $d_a$;

Then

$$\operatorname{parent}_t(a):=o_t(\bar d_a).$$

This is the structural, endpoint-based environment relation of Core. Where $a$'s RegistryRef is $\mathsf{Endpoint}(d_a)$ and $a$ owns $d_a$, $\operatorname{parent}_t(a)=\mathsf{reg}_t(a)$. Otherwise $\operatorname{parent}$ is undefined, and there it differs from $\mathsf{reg}$:
- $\mathsf{Self}$: Core has $\mathsf{reg}(r)=r$ for an independent registry, but $\operatorname{parent}(r)$ is undefined;
- $\mathsf{Pending}$ (before acceptance), no RegistryRef, or $d_a$ not owned.

By M4 it is a partial function.

No registry role is part of the relation (`ParentAt`). The composition results that need the parent's behaviour assume its contract as a hypothesis: SEL-11, SEL-12's soundness, SEL-13 (d). The structural results assume none, for example SEL-13 (a) (`MigrationTransfer`).

**Stability is a hypothesis, not a consequence.** Core's acceptance clause fixes what an accepted executor does on reading another `env` message. It does not make RegistryRef invariant under every commit. Keeping the environment is a composition hypothesis (C6.2). SEL uses the same hypothesis by name:

$$\operatorname{EnvKept}(a,d_a,[t_1,t_2]):\iff \forall t\in[t_1,t_2],\ \operatorname{RegistryRef}_t(a)=\mathsf{Endpoint}(d_a)\land o_t(d_a)=a.$$

On an interval with $\operatorname{EnvKept}$, $\operatorname{parent}$ changes exactly when the owner of $\bar d_a$ changes. The standard programs of this section keep their environment by their own contracts. Other programs may not.

- **Adoption** is E3 delivery followed by acceptance:
  - inheritance gives the requester's parent;
  - framing makes the delivering registry the parent;
  - substitution gives another registry the requester holds an endpoint into.
- **Membership is not registration.** Entries may name members or non-members (Core's general table). Membership is never recorded as "direct members only".
- **Binding is not membership.** A lookup or resolve result changes no RegistryRef.
- **Root's initial User.** Core's User data records no RegistryRef (C11.1), so $\operatorname{parent}(u)$ is undefined. $e_0^+$ is $u$'s administrative endpoint to Root, used as such; SEL does not claim it is an environment.

### SEL17.2 The standard registry program

One program: Core's Generic Registry, which is also describing (SEL6), with the following parameters and protocols. No other registry type exists.

**State (in data).**
- $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, with Core's R-1 and R-3; several names may map to one endpoint (aliases);
- descriptions $\Delta$ with $\operatorname{dom}\Delta\subseteq\operatorname{dom}D$;
- admin ends $\mathit{Mgmt}\subseteq O_r$;
- member records $M_r\subseteq O_r$ (SEL17.4);
- outstanding forwards $F$ (SEL17.3);
- migration offers and consents (SEL17.5).

**Policies (parameters).**
- $\operatorname{Allow}$ for lookup, resolve and list;
- the forwarding policy $\operatorname{Fwd}(\Lambda,\rho,n)$, the delegation condition (SEL17.3);
- the migration policy $\operatorname{MigAllow}(\Lambda,q)$: through which ends offers are made and accepted;
- the admin policy (membership of $\mathit{Mgmt}$);
- the maintenance effects (below).

**Requests.** Each line gives Acc / Effect / Result; $\rho$ is the end the request is read through.

| Request | Accepted through | Effect (same commit) | Result |
|---|---|---|---|
| `register(n, f, δ)` | $\rho\in\mathit{Mgmt}$ | Core register ($f$ owned by $r$, R-1; $n\notin\operatorname{dom}D$); $\Delta(n):=\delta$ | ok / refused |
| `unregister(n)` | $\rho\in\mathit{Mgmt}$ | remove $D(n)$ and $\Delta(n)$. The endpoint stays owned: unregister is not Stop and not revocation | ok / refused |
| `create(n, τ, d, δ)` | $\rho\in\mathit{Mgmt}$ | Core Create (E0/E1), entry, $\Delta(n):=\delta$ | ok / refused |
| `lookup(n)` | per $\operatorname{Allow}$ | Core R-5 fresh binding | endpoint / refused / not found |
| `resolve(n, k)` | per $\operatorname{Allow}$ | SEL17.3 | endpoint / refused / not found |
| `list(φ)` | per $\operatorname{Allow}$ | none | listing sound and complete over $D$, $\Delta$ (SEL6 SEL0) |
| `members` | $\rho\in\mathit{Mgmt}$ | none | $M_r$ |
| `grantAdmin` | $\rho\in\mathit{Mgmt}$ | dup across $\rho$: a new channel with $e$ to $o(\bar\rho)$ and $\bar e$ to $r$ (Rule 5.5); $\bar e$ added to $\mathit{Mgmt}$ | ok, naming $e$ |
| `migrateOut(a, …)` | $\rho\in\mathit{Mgmt}$ | starts SEL17.5 | SEL17.5 |
| `offer`, `consent`, `moved` | per $\operatorname{MigAllow}$ (SEL17.5) | SEL17.5 | SEL17.5 |

**Admin ends are the registry's own ends.** The requester holds $e$ with $o(e)=a$ and $o(\bar e)=r$; the registry records $\bar e\in\mathit{Mgmt}_r$. Requests $a$ writes through $e$ are read by $r$ through $\bar e$, so the test is "read through an end in $\mathit{Mgmt}$".

**Admin authority is a policy, not a reserved-endpoint test.** Reserved endpoints ($\mathrm{Res}$, R-3) may not be table entries, but requests may arrive through them. For example, Root's administrator resolves through $e_0^-$ if Root's $\operatorname{Allow}$ admits it. $\mathit{Mgmt}$ decides management; $\operatorname{Allow}$ decides access. **A connection between two registries confers no migration authority:** only $\operatorname{MigAllow}$ does.

**Effect obligation.** Every change of $D$, $\Delta$, $\mathit{Mgmt}$ or $M_r$ is one of:
- the effect of an accepted request in the same commit;
- an enumerated **maintenance effect**:
  - (m1) removing an entry, record or admin end whose endpoint the registry does not own at the end of the commit;
  - (m2) removing a member record whose member's `leave` notice it read through that record's end (SEL17.4);
  - (m3) the removals of a migration's Detach (SEL17.5).

No other change is allowed, so maintenance cannot bypass the admin policy.

**SEL-14 (admin authority provenance).** For a conforming registry $r$, every end in $\mathit{Mgmt}_r$ at every state of a retained history is either:
- an initial admin end; or
- the registry's end $\bar e$ of a channel created by `grantAdmin` in a commit that read that request through an end then in $\mathit{Mgmt}_r$.

Ends $r$ hands out by lookup, resolve, provisioning grants or `grantAdmin`'s requester side are never added to $\mathit{Mgmt}_r$ by any other effect.

### SEL17.3 Hierarchical resolution

A registry $r$ reads `resolve(n, k)` with key $\kappa$ through an end $\rho$; the requester is the writer, $o(\bar\rho)$ at the write (F2).

1. **Local first:** if $n\in\operatorname{dom}D_r$, answer as `lookup(n)` by $\operatorname{Allow}$: a fresh binding, or refused. **A local refusal is final and is never forwarded.**
2. **Forward:** if $n\notin\operatorname{dom}D_r$, $k>0$, $\operatorname{RegistryRef}(r)=\mathsf{Endpoint}(d_r)$ with $d_r$ owned, and the **delegation condition** $\operatorname{Fwd}(\Lambda,\rho,n)$ holds, then $r$:
   - writes `resolve(n, k-1)` with a key $\kappa'$ through $d_r$, under **SEL3's caller discipline** on that channel: $r$ never reuses a key on $d_r$, so every write occurrence with key $\kappa'$ through $d_r$ in the journal carries the same request. The witness takes keys from a counter in its data. A restore rolls the counter back together with the writes it numbered, so the discipline, which is about the journal, still holds;
   - records $F(\kappa')=(\rho,\kappa)$.

   **Each read request is forwarded at most once (non-branching).** A request read once leads to at most one forward, and only in the commit that reads it.
3. **Otherwise:** not found. In particular $k=0$ still answers locally (step 1) and only stops forwarding.
4. **Answer passing:** on reading, through $d_r$, an upstream answer for a key $\kappa'\in\operatorname{dom}F$:
   - **ok, naming $g$:** if $g\in O^\Lambda$, then $r$ passes $g$ to the requester by transferring it over $\rho$ (minimal witness), or by duplicating across $g$ and transferring the new end;
   - **refused or not found:** $r$ passes it on;
   - either way, $\kappa'$ is removed from $F$.

   Answers for keys not in $F$ are ignored. That covers late or repeated answers to a forward already passed on: since keys are never reused, such an answer cannot be taken for a later forward.

**Provenance comes from the upstream registry's contract, not from a local test.** Being newly owned and named by an answer does not show that an endpoint was supplied for *that* forward. Two forwards may be outstanding, and a wrong answer could name the endpoint supplied for the other. Grounding instead rests on three facts:
- **(Pv1) Writer.** By F2, an answer read through $d_r$ was written by $o(\bar d_r)$ at its write. With $\operatorname{EnvKept}(r)$ and the parent keeping $\bar d_r$, that writer is $\operatorname{parent}(r)$.
- **(Pv2) Upstream conformance.** A conforming standard registry writes `ok(κ', g)` only for a forward it read with key $\kappa'$. It writes it in the commit in which:
  - it obtains $g$ as the fresh binding for that request (R-5), or passes it on by step 4 of its own forward;
  - it transfers $g$ across its end $\bar d_r$, which by Rule 5.6 moves $g$ to $o(d_r)=r$.

  Its keys are those it read (the requester's and each forward's). No uniqueness of the endpoint across answers is assumed: provenance is keyed (record D17.10, removal approved).
- **(Pv3) Retention.** The requester keeps $\bar\rho$ from its request until the answer is passed, and $r$ keeps $\rho$ and $d_r$ over the same interval.

Under these and the caller discipline, the $g$ that $r$ passes for $\kappa'$ is the binding the parent produced for exactly the request $r$ forwarded under $\kappa'$. This is SEL-4's call correspondence, with the parent as replier, plus Pv2 for the transferred endpoint. Pv2 is a theorem hypothesis about the parent, as Core's composition theorems assume conformance of the roles, so a non-conforming parent's answers carry no guarantee. Names are not reused (G3).

**Binding provenance is not persistent access.** SEL-11 says which commit produced the binding and what it connected to *at that commit* (R-5's meaning). That the far end still belongs to the registered service later, or that the requester still holds the end, is Core ownership. It holds only under a retention hypothesis on both ends (persistent access, C6.2).

Two further points:
- **Delegation, not mere access.** $\operatorname{Fwd}$ is $r$'s decision that its requester may receive, through $r$, a binding $r$ obtains upstream. The upstream registry judges $r$ by its own $\operatorname{Allow}$.
- **Caching** of bindings is an implementation choice of a registry. A cached endpoint is then an ordinary owned endpoint, and the minimal witness has none.

**SEL-11 (resolution).** Let $r_0$ read a request `resolve(n, k)`, and let the registries reached by its forwards be conforming standard registries.

- (a) **Bounded forwarding (safety, no liveness).**
  - Each forward carries a strictly smaller budget, so the chain of forwards caused by the request has length at most $k$.
  - By non-branching, the request causes at most $k$ forward occurrences in total, even on a cyclic parent graph.
  - **No completion is claimed:** a registry or Worker that never runs leaves the request pending. Liveness needs a separate fairness hypothesis, as in E12.
- (b) **Final local refusal:** no forward is caused by reading a request for a name in the local table.
- (c) **Attenuation and provenance.** Under Pv1–Pv3 and the caller discipline along the chain, an endpoint the requester receives in answer to its request is a fresh binding produced by some $r_j$ (with $j\le k$) such that:
  - $n\in\operatorname{dom}D_{r_j}$ at its answering commit;
  - $r_j$'s $\operatorname{Allow}$ admitted the request as read from $r_{j-1}$;
  - each $r_i$ with $i<j$ had $n\notin\operatorname{dom}D_{r_i}$ and $\operatorname{Fwd}$ admitting its requester at its forwarding commit;
  - the endpoint was passed down by each $r_i$ (with $i<j$) in the commit that read $r_{i+1}$'s answer to $r_i$'s forward.
- (d) **Static nearest binding.** Additional hypotheses:
  - $\operatorname{EnvKept}$ and parent retention along the path $r_0,r_1,\dots$ during the resolution;
  - each table's membership of $n$ unchanged during it;
  - $k\geq j$, where $r_j$ is the first on the path with $n\in\operatorname{dom}D_{r_j}$;
  - $\operatorname{Fwd}$ holds at $r_0,\dots,r_{j-1}$ and $\operatorname{Allow}$ at $r_j$;
  - the request is answered.

  Then the answer is a binding by $r_j$, with R-5's meaning: it connects to $o(\overline{D_{r_j}(n)})$ at $r_j$'s answering commit. It is still connected to that executor at a later state only if the executor keeps its end and every holder on the way keeps the passed end until the next transfer (retention).
- (e) **Dynamic resolution:** without (d)'s stability hypotheses, (a)–(c) still hold. Each forward and each answer is justified at its own commit; no claim is made against a global snapshot.

### SEL17.4 Member record

The registry's committed representation of members, **not** a definition of membership (SEL17.1).

- **Member side** (contract of the standard programs that use a registry, under their own $\operatorname{EnvKept}$):
  - after acceptance, a member writes `member` notices only through its environment endpoint $d_a$;
  - it writes `leave` before it gives up $d_a$ or changes its RegistryRef.
- **Registry side:** $\bar d\in M_r$ is added only:
  - (i) in a commit that reads a `member` notice through $\bar d$; or
  - (ii) in an Attach grounded in a migration (SEL17.5).

  $\bar d$ is removed by (m1), by (m2), or by Detach (m3).

**SEL-12 (record soundness).** Let $\bar d\in M_r$ at $t$, added by (i) at $t_0\le t$, with writer $w$ of the notice. Hypotheses:
- $w$ conforms;
- $\operatorname{EnvKept}(w,d,[t_0,t])$;
- $r$ owns $\bar d$ throughout $[t_0,t]$;
- $w$ wrote no `leave` that $r$ read in $[t_0,t]$.

Then $\operatorname{parent}_t(w)=r$. Proof sketch:
- by F2, $w$ owned $d$ at the notice;
- by $w$'s contract, $w$'s RegistryRef was $\mathsf{Endpoint}(d)$;
- the hypotheses keep both until $t$, so $\operatorname{parent}_t(w)=r$ (structural, SEL17.1).

For records added by (ii), SEL-13 (d) gives the same conclusion. In Lean, `MemberRecordGrounding` states the grounding: the record was added by an Attach, or by a `member` notice whose writer, under the hypotheses above, has $r$ as parent. The soundness for both cases is the derivation above, with SEL-13 (d) and the source's soundness for the Attach case.

Without these hypotheses the record may be stale. That is stated, not excluded.

### SEL17.5 Member migration (registry migration deferred)

Member $a$ moves from $R_1$ to $R_2$ by transfer of $\bar e:=\bar d_a$, owned by $R_1$. $a$'s endpoint, data and other channels are not touched. **$a$ is an executor that does not run the standard registry:** registry migration is deferred (SEL0), and $R_1$ refuses `migrateOut` for an end whose description or record marks it as a registry's.

| Step | By | Content |
|---|---|---|
| Request | an admin of $R_1$ | `migrateOut(ē, …)` through an end in $\mathit{Mgmt}_{R_1}$ |
| Offer | $R_1$ | over an end $q$ with $\operatorname{MigAllow}_{R_1}(q)$: `offer(μ, ē)`. μ is a fresh migration id (the name of a channel allocated in this commit, unique by G3) |
| Consent | $R_2$ | reads the offer through $\bar q$ with $\operatorname{MigAllow}_{R_2}(\bar q)$. Writes `consent(μ, ē)` through $\bar q$ and records $(\mu,\bar e,\bar q)$ as consented. The consent binds the migration id, the endpoint, the source (the writer of the offer, F2) and itself as target |
| Detach + Transfer | $R_1$, one commit | requires a `consent(μ, ē)` read through $q$ for its own offer $(\mu,\bar e,q)$, and that $R_1$ has no accepted-but-unanswered request of $a$. It answers or refuses each one in this commit or earlier. Then it removes every alias $n$ with $D(n)=\bar e$ together with $\Delta(n)$, $\bar e$ from $M_{R_1}$ and $\mathit{Mgmt}_{R_1}$, and the forwards whose requester end is $\bar e$ (answering those not found). It transfers $\bar e$ over $q$ and writes `moved(μ, ē)` through $q$ |
| Attach | $R_2$, a later commit | reads `moved(μ, ē)` through $\bar q$ for a recorded consent $(\mu,\bar e,\bar q)$ and owns $\bar e$. It adds $\bar e$ to $M_{R_2}$ and drops the consent record |

**SEL-13 (member migration).** Hypotheses:
- $R_1$ and $R_2$ conform;
- $o(q)=R_1$ and $o(\bar q)=R_2$ from the offer to the Attach (retention of $q$'s channel);
- $\operatorname{EnvKept}(a,d_a)$ over the migration.

Let $t$ be the state after the Detach+Transfer commit.

- (a) **Structural:**
  - the transfer step moves $\bar e$ to $R_2$ and changes no other owner (Rule 5.6);
  - over the whole commit, every endpoint $R_1$ did not own before it keeps its owner (F1), in particular $d_a$ (since $R_1\ne a$);
  - hence $\operatorname{parent}_t(a)=R_2$.

  **The commit may change other ownership** among $R_1$'s own endpoints, for example when answering already-read requests; no claim about those is made.
- (b) **Detach:** at $t$, no alias, description, member record, admin end or outstanding forward of $R_1$ contains $\bar e$.
- (c) **Requests:**
  - every request of $a$ that $R_1$ had read before or in this commit was answered or refused by $R_1$;
  - requests on $\bar e$'s channel not yet read stay in the channel's payload (Rule 5.6: payloads are not copied or erased) and become accessible to $R_2$ as the owner of $\bar e$.

  That $R_2$ runs and reads them is a separate progress hypothesis and is not claimed.
- (d) **Record after Attach:** if $\bar e\in M_{R_1}$ was sound in SEL-12's sense at the Detach, then $R_2$'s record of $\bar e$ added by the Attach is sound. That is, $\operatorname{parent}(a)=R_2$ while $R_2$ keeps $\bar e$ and $\operatorname{EnvKept}(a,d_a)$ holds. Grounding:
  - `moved(μ, ē)` read through $\bar q$ was written by $o(q)=R_1$ (F2);
  - a conforming $R_1$ writes it only in the Detach+Transfer commit for a consent to $(\mu,\bar e)$;
  - and by (a).
- (e) **No revocation by the migration:** the migration's transfer step moves only $\bar e$ (Rule 5.6). Every other binding, in particular every channel into or out of $a$, is unaffected *by that step*. Detach's stated removals (b) change only $R_1$'s records. Other legal operations in the same commit, such as answering already-read requests, are bounded only by (a), and this item makes no claim about them.
- (f) **Restore:** after a restore the parent, records and consents are those of the prefix's state; SEL-13 applies to the migrations in the retained history.

Core's environment guarantees (X4.1, persistent access) assume the registry keeps $\bar d$ (C6.2). They hold until the migration, and SEL-13 gives the guarantee after it. The member's participation is not required; a notice to it is optional.

### SEL17.6 Acyclicity (optional composition property)

Not a universal invariant. **SEL-A (optional).** Over a run segment $[t_0,t_1]$, assume:
- the parent relation is acyclic at $t_0$;
- at every commit that changes it, the new edge $a\to R$ is created by acceptance (adoption) or by a migration Detach+Transfer, and $R\notin\{a\}\cup\operatorname{Desc}_t(a)$ at that commit;
- no other step in the segment changes a parent edge. That includes giving up $d_a$, changing ownership of $\bar d_a$ outside a migration, and restore to a state outside the segment.

Then the parent relation is acyclic at every state of the segment.

Serialization of migrations alone does not give the hypothesis. Pending executors may act before acceptance (C6.1), so adoption is covered by the same hypothesis and is not exempt. Resolution is safe without SEL-A (SEL-11 (a)).

## SEL18. Auth Service and credential mediation (amends SEL1; relations unchanged) (revision 5)

- **Auth Provider:** a configured provider of Auth Services.
- **Auth Service:** a Tool (T0–T3) whose external function is an IdP, policy engine or credential manager (outside the model).

**Protocol and result relations.** These are keyed grounding with $\operatorname{RS}$ given by SEL1's relations:

| Request | ok-result holds only if |
|---|---|
| `authenticate(k)` | $\operatorname{Auth}(k)=(u,c)$, and the result is $(u,c)$ |
| `authorize(u, c, q)` | $\operatorname{Allow}(u,c,q)$ |
| `validateDelegation(ctx, q)` | $q$ within the scope of the delegation recorded for $ctx$ |
| `acquireCredential(u, r, σ)` | both: (i) the requester presented a credential or delegation context that the service authenticated as $u$ (with claims $c$), or as acting for $u$ within a scope covering $\mathsf{access}(r,\sigma)$; and (ii) $\operatorname{Allow}(u,c,\mathsf{access}(r,\sigma))$, SEL1's relation with $\mathcal Q$'s access decision. The result is a **reference** $\iota$ with $\operatorname{CredentialFor}(\iota,u,r,\sigma)$. An authenticated user has no credential for a resource without (ii) |
| `resolveAuthorization(…)`, `refreshCredential(ι)` | the external flow's completion for the recorded request, and the same $(u,r,\sigma)$ |

**Answers are evidence of relations, not identity.** An ok-answer to `authorize(u, c, q)` says that $\operatorname{Allow}(u,c,q)$ holds; it does not say that the requester is $u$. A consumer acting on a request links the answer to that request itself:
- it takes the credential $k$ or delegation context *carried in the request it is serving*;
- it obtains `authenticate(k)` (or `validateDelegation`) for exactly that $k$ or context;
- it uses the returned $(u,c)$ in `authorize`.

**Basis of trust ($H_{\mathrm{auth}}$).** A consumer relies on an Auth answer only if:
- it read the answer through an endpoint whose far end, at the write, was owned by an Auth Service (F2);
- it obtained that endpoint legitimately: initial capabilities, lookup or resolve in a registry it trusts, or delivery;
- the service conforms and keeps its end until the answer.

Answers on other channels and identities claimed in messages carry no authority. Every consumer keeps its own acceptance policy and effect obligations.

**Credentials ($H_{\mathrm{cred}}$).**
- Committed data, **message payloads in the journal included**, contains references and request state only, never secret material.
- A credential $k\in\mathcal K$ carried in a request (SEL1, SEL3) is therefore an **opaque reference** or a token whose appearance in committed data the deployment accepts: for example a short-lived signed token, or a handle only the Auth Service can resolve outside the model. $\operatorname{Auth}$ interprets it. Long-lived secrets and external access tokens stay outside committed data, behind references $\iota$.
- This is a hypothesis about what the deployment puts into $\mathcal K$. The model's relations are unchanged.
- A restore drops references from retained histories but does not revoke external grants.
- An Entelia credential confers no authority on external resources.

**SEL-17 (Auth answer soundness),** derived from SEL-4 under $H_{\mathrm{auth}}$. An ok-answer received in reply to a keyed call to a conforming Auth Service corresponds to the relation of its request kind, for exactly the arguments of that call. Combined with the linking discipline above, the consumer's authorization decision concerns the principal of the credential in the request it serves. This is not a proof that the network peer is that principal.

## SEL19. User Interaction service (revision 5)

- **User Provider:** a configured provider of User Interaction executors (and of User executors, SEL2.2).
- **User Interaction executor:** a Tool. Its record per request identity $\iota$ has:
  - the call $(\bar c,\kappa)$, the question $q$, the allowed responders $A$ and the allowed observers $\mathit{Obs}\supseteq A$;
  - a status: $\mathsf{Pending}$ or $\mathsf{Resolved}(u,r)$.

  The identity $\iota$ is the same in both statuses.

**Request identity.**
- $\iota$ is the name of a channel allocated in the commit that introduces the intent.
- Each intent has its own allocation occurrence: no name serves two intents.
- Under **CanonicalNames** (CEM K3.2; a hypothesis of the theorems that use $\iota$) the name the program records is the allocated name.
- By CEM G3 (`allocated_name_never_reallocated`, `restore_allocates_nothing`) it is never allocated again, restores included, and whether or not the channel is live at the end of the commit.
- The witness allocates and reduces the channel in the same commit (both ends owned, empty; Rule 4.14), so no channel is left to clean up.
- Journal positions and generations are not visible to programs and are not used.

**Responses.** A response $(\iota,r)$ resolves the request only if all of the following hold:
- it arrives either:
  - directly as external input with $\operatorname{BoundAuthorized}$ for a responder $u\in A$; or
  - delegated, through an end the service recorded as a delegation end for a User executor, carrying a response that User executor committed with $\operatorname{BoundAuthorized}$ for $u\in A$;
- the record for $\iota$ is $\mathsf{Pending}$.

A response for a $\mathsf{Resolved}$ $\iota$:
- from a $u\in A$, gets the recorded resolution and changes nothing;
- from anyone else, is refused and reveals nothing.

A response whose $\iota$ is not in the record, for example one introduced in a commit a restore dropped, is refused.

**Observation.** A pending request and a recorded resolution are visible through the External API only to authorized users in $\mathit{Obs}$, and repeated retrieval checks the same authorization. What is observed is committed state.

**Waiting.** The pending request is durable. No particular Worker must be alive, and a Worker may hold or release its right while waiting (strategy). Executability is as in K4:
- the direct path awaits external input (no empty rest for it);
- the delegated path awaits a channel input.

**Delivery to the Agent:** an ordinary keyed reply (SEL3).

**Compatibility with T0–T3 (how the service is a Tool).** The human decision is **an input the service accepts**, not an external invocation its Worker performs.

| Tool notion | User Interaction |
|---|---|
| record entry for $(\bar c,\kappa)$ | $\mathsf{intent}(\mathsf{ask}(q,A,\mathit{Obs}))$ while Pending (the record keeps $\iota$); $\mathsf{done}(\mathsf{ask}(\dots),r)$ once Resolved |
| effect class | non-repeatable: T2 then requires the intent in the view before the result |
| $\mathcal F_{UI}(s,\mathsf{ask}(q,A,\mathit{Obs}),s',r)$ | $s'$ records $\mathsf{Resolved}(u,r)$ for $\iota$ with $u\in A$, and $s$ records $\iota$ as Pending. The response read in that commit, admitted by $\operatorname{BoundAuthorized}$ (direct) or read through a recorded delegation end (delegated), is what $s'$ records |
| $H_{\mathrm{NR}}$ (one invocation, in the introducing activation) | **vacuous:** the Worker starts no external operation. The prompt is committed data exposed through the External API, and the response is a later committed input. As with narrowing (SEL7), an open intent may be completed by any later activation |
| T3 (`uncertain`) | never needed. The service may leave the entry pending |
| T0, T1 | unchanged: the resolution is kept, and replies repeat it |

A commit may admit the response and introduce the result together. $\mathcal F_{UI}$ relates the view state and the final state, and the admission check belongs to the ingress clause. No new execution-right rule is used.

**SEL-18 (response correctness, per retained history).** Under CanonicalNames and the conformance of the User Interaction executor and of the delegating User executors, in every retained history of the User Interaction executor:
- (a) every resolution is of an $\iota$ that was pending in that history;
- (b) its responder is in $A$ with $\operatorname{BoundAuthorized}$: directly, or delegated, with the User executor's authorized commit identified by F2;
- (c) each $\iota$ is resolved at most once in that history.

**Not claimed:** uniqueness across abandoned histories. If a restore drops a resolution but keeps the intent, the request is pending again in the retained history and may be resolved again; the dropped resolution may already have been observed. Exactly-once over the physical execution is not derived from Core.

## SEL20. Pure standard Agent (amends SEL5; the general Agent unchanged) (revision 5)

**Standard Agent** = SEL5 Agent (A1–A3, unchanged) + **purity**:
- **(Pu1)** it commits no external input (SEM S6 / K4 ingress is not used by the Agent);
- **(Pu2)** model inference, Workspace access, command execution, authentication and user interaction are obtained by calls to the corresponding service executors (Model, Workspace, Sandbox, Auth, User Interaction, Tool, MCP). On the Worker side this is $H_{\mathrm{pure}}$ below.

**Purity is a contract about the boundary of external domain interaction, not about the Agent's internal algorithm.** In particular it keeps A1–A3 as they are:
- stuttering commits, environment acceptance and Stop handling;
- committed pending inputs in $x$ (`pend ++ rest`);
- calls, provisioning requests and transfers written by stuttering commits that do not come from $\mathcal F_A$ (SEL5, "what A1 does not claim");
- registry messages and other bookkeeping.

None of these needs to pass through a harness transition. Purity is not determinism, and requires neither one commit per step, nor release, nor any architecture.

**$H_{\mathrm{pure}}$ (Worker hypothesis).** The Agent's Worker obtains no external domain input and performs no external domain effect at all, **including inside the computation of $\mathcal F_A$**. That excludes direct model calls, file access, command execution and user prompts. Its only interactions are with the Engine Control API (acquire, observe, commit, release) and, outside the domain, with the Worker Observation API. The journal cannot show $H_{\mathrm{pure}}$.

**SEL-19 (purity).**
- (a) **On the journal:** no commit of a standard Agent contains external input (Pu1).
- (b) **Attribution:** under $H_{\mathrm{pure}}$ for the Agents, no external domain interaction in a run is performed by an Agent's Worker.
- (c) **Attribution to services:** if moreover every non-Agent executor whose Worker performs external domain interaction is a service executor satisfying its service contract ($H_{\mathrm{svc}}$), then every external domain interaction is performed by a conforming service executor's Worker. Agent purity alone says nothing about other Core programs; (c) needs $H_{\mathrm{svc}}$.

**Not claimed:** that every external effect corresponds to a successful service commit. A service Worker may invoke an external API and then fail or have its commit rejected; the external effect has happened without a commit. The existing distinctions stand:

| Area | Guarantee |
|---|---|
| Pure Agent | no direct external domain input or effect ($H_{\mathrm{pure}}$) |
| Service executor | the only place external functionality is performed |
| Committed Tool result | justified by T0–T3 and the result relation (SEL-4) |
| Uncommitted external effect | may have happened externally |
| Restore | does not undo external effects |

## SEL21. External functionality and the Workspace file interface (extends SEL6, SEL7) (revision 5)

**Operation descriptions** (an extension of SEL6 Desc, in a new module): a description may declare operations $o$ with an input contract $\mathrm{In}_o$ and a result contract $\mathrm{Out}_o$.

**Description soundness** of a Tool:
- (i) every call it accepts is of a declared operation $o$, and its input satisfies $\mathrm{In}_o$;
- (ii) every ok-result it answers for a call of $o$ satisfies $\mathrm{Out}_o$ for that input.

**External hypothesis $H_{\mathrm{ops}}$** (a Worker property, not part of description soundness): the Tool's Worker performs no undeclared operation. What a Worker does outside the Engine is not visible in committed executions, so $H_{\mathrm{ops}}$ is assumed by the composition, like $H_{\mathcal F_T}$ and $H_{\mathrm{MCP}}$, and is not a Lean predicate (`Operations.Sound` states (i) and (ii); final verification, SEL13.7).

Satisfying $\mathrm{In}_o$ does not oblige the Tool to accept: acceptance remains subject to its policy (authentication, authorization, resource availability). Completion is not claimed.

- **Discovery, Binding, Invocation, Result, Recovery** are SEL6 listing, R-5/SEL17.3, SEL3, SEL-4 and SEL-3 respectively.
- **SEL-20 (derived from SEL-4).** For a caller of a description-sound Tool, every ok-result it receives for a call of a declared $o$ satisfies $\mathrm{Out}_o$ for that call's input. No result and no acceptance are promised.
- **MCP adapter:** a description-sound Tool whose declared operations are the MCP server's advertised tools and whose answers are the server's results ($H_{\mathrm{MCP}}$), with credentials by SEL18. MCP, OAuth and transport are outside the model. It is a **witness**, not a kind.

**File interface** (an optional predicate on a SEL7 instance; `Workspace.lean` unchanged). Operations `list`, `stat`, `read`, `write` and `delete`, within the scope.
- **Consistency assumption ($H_W^{\mathrm{file}}$, external).** All operations that actually reach the resource $w$ have a linearization $\prec$ by the storage. These include:
  - operations performed for committed calls;
  - operations whose commits failed or were rejected (a Worker wrote and then failed);
  - operations of attempts dropped by a restore;
  - authorized direct access, such as a Sandbox attached under $H_K$, and any other access the deployment permits.

  Each **committed** result agrees with $\prec$: a read returns the content of the $\prec$-last write or delete before it, and list and stat agree with the same prefix of $\prec$.
- **Neither journal order nor the sequence of committed calls determines the storage state.** A committed read may return a write whose commit never applied. The model claims nothing about which operations reached $w$; that is $H_W^{\mathrm{file}}$'s matter and the deployment's. A stronger statement, such as "a read returns the last committed write", needs an extra stated hypothesis, for example:
  - one Workspace executor;
  - no failed operation with effects;
  - no direct access;
  - no restore in the interval.
- Out-of-scope operations are refused (W2).
- **Skills** are content read through the file interface. A Skill's declared requirements grant nothing.

## SEL22. Model and Tool patterns (optional; derived) (revision 5)

- **Provider reuse.** An Agent binds a Model or Tool Provider once and keeps the endpoint (persistent access, with retention). Two patterns are standard and are not the same thing: **provisioning** per inference or invocation, a one-shot executor created each time (P, V-1/V-2; the executors run independently), or **invocation** of a long-lived service over the kept binding, each a keyed SEL3 call with its result under T0–T3. An invocation is not a provisioning. One-shot executors are an optional pattern; the realization run S5-G (SEL13.7) uses the long-lived service.
- **Ending.** An executor ends only by its own `terminate`, which requires a view that owns nothing, at count 0 from a closed observed view (DEM D3, K7). Before that, the executor may:
  - close (reduce) channels whose two ends it owns, when empty;
  - transfer endpoints, for example return them to the requester;
  - keep none by construction.

  The combination is the program's lifecycle policy; returning endpoints is one strategy, not a requirement. Returning a result does not end an executor.

## SEL23. Confinement (revision 5)

**Protected channels and permitted holders, as functions of the state.**
- $K_t$, the protected channels:
  - $K_{t_0}$ is given;
  - a channel created at a step joins $K$ if it is created by dup across an end of a $K$-channel (Rule 5.5), or by a spawn whose parent is in $H$ and which the composition declares protected;
  - channels reduced by Rule 4.14 leave $K$.
- $H_t$, the permitted holders:
  - $H_{t_0}$ is given;
  - an executor joins $H$ when spawned by an executor in $H$ (Rule 5.4), since the spawn channel connects them.
- **Restore:** a restore to the state at $t'$ resets $K$ and $H$ to $K_{t'}$ and $H_{t'}$.

**SEL-21 (conditional capability flow).** Over a run segment from $t_0$, assume:
- the initial state has initial names (CEM's `InitialNames`, the condition of G3: no allocation name is an initial name);
- every end of every $K_{t_0}$-channel is owned by an executor in $H_{t_0}$;
- no step in the segment transfers an end of a $K$-channel to an executor outside $H$ at that step;
- every restore in the segment goes to a state at or after $t_0$.

Then at every state $t$ of the segment, every end of every $K_t$-channel is owned by an executor in $H_t$.

Remarks:
- **Dup:** by Rule 5.5 the new channel's ends go to the owners of the original ends, both in $H$.
- **Spawn:** new members of $H$ are only children of $H$-executors.
- **Intermediaries:** an intermediary in $H$ is bound by the transfer hypothesis, and one outside $H$ never receives a $K$-end, so passing a capability through intermediaries is covered.
- **Restore:** a restore to a segment state returns a state the invariant already held at.

This is a conditional theorem about capability flow. It does not show that a registry's policy achieves confinement, and claims no physical isolation, secrecy or control of channels outside the Engine.

## SEL12. Theorems (exact statements)

Common setting of SEL0. Each statement names its Lean status. SEL-1–SEL-5 are revision 3's, unchanged. "Derived" means no new general Lean: the result is an application of existing theorems, made in the runs.

**SEL-1 Authorized Session provisioning (derived).** Let $\mathit{sp}$ be a Session Provider, $\mathit{cm}\in\mathcal H_{\mathit{sp}}(t)$ the commit at journal position $j$ that spawns $b$ at step index $i$ for the external request $m$, with $\operatorname{cred}(m)=k$. Assume:
- (H0) **run:** `RunHypotheses` for $tr$, and $\mathit{cm}$ is the commit of $\mathit{sp}$ at journal position $j$ (`CommitsAt`);
- (H1) **effect:** the steps of $\mathit{cm}$ satisfy `SessionProvider.ProvisioningEffect`: `Provider.ProvisioningEffect` with $\rho=\mathsf{ext}$, no handover, $N=[]$, $\operatorname{Prov}_{\mathrm{Session}}$ on the view at index $i$, **and `TableGranted`** (the effect obligation of SEL2.1; VerifiedAuth for its Worker);
- (H2) **canonical names** for $\mathit{sp}$ (`CanonicalNamesFor`);
- (H3) **SEM conformance and typed children:** $\mathit{cm}$ conforms to the SEM program of $\mathit{sp}$'s type, which lies in a set $\mathcal T'$ of types (`ConformingCommitIn` $I$ $\mathcal T'$), and every type in $\mathcal T'$ satisfies SEM clause 4, children typed (`ChildrenTypedFor` $I$ $\mathcal T'$);
- (H4) **Session type:** `SessionTyped` $I$ $t_S$: data that decodes to a Session initial state decodes in $I$ to the Session type $t_S$ with an `Init` state (the link between $\operatorname{init}$ and the SEM type, L1 closure).

Then there are $u,c$ with:
1. $\operatorname{Auth}(k)=(u,c)$ and $\operatorname{Allow}(u,c,\mathsf{createSession})$;
2. $b$ is new, its data in the state after $\mathit{cm}$ is $v$, and $v$ is a typed initial state (`TypedInitialData`, V-1, from H3) of the Session type $t_S$ (H4) that decodes to $\langle\mathrm{Session},\operatorname{init}(u,c,T,\Delta_T)\rangle$ with $T$ per name as in SEL2.1 (policy clause 3) and $\Delta_T=\Delta_{SP}|_{A(u,c,\Lambda_i)}$ (SEL6);
3. $O_b=\{\bar q\}\cup\{f_{D_{SP}(n)}:n\in A(u,c,\Lambda_i)\}$ exactly, with $\bar q$ the child's end of the spawn channel (V-2);
4. every name in $T$ is allowed: $(n,f)\in T\Rightarrow\operatorname{Allow}(u,c,\mathsf{access}(n))$, and $f$ is an actual endpoint of $b$, by canonical names.

*Derivation:* (H0)–(H3) are exactly the premises of `provisioning_correctness` (`ProvisioningCorrectness`) with the role's policy $\operatorname{Prov}_{\mathrm{Session}}$. Its first conclusion gives the policy at the spawn, hence item 1 (clause 1) and the decoding in item 2 (clause 3); its `TypedInitialData` conclusion and its ownership conclusion give items 2 and 3, with (H4) for the type $t_S$; item 4 is policy clause 3 for the names and `TableGranted` for the endpoints, with canonical names. Contract P is not used. Applied in run S1 to both users.

**SEL-2 Authorized answers (derived).** For a program whose retained history $h$ satisfies Core's `AnswersGrounded` $\pi$ $\mathit{cls}$ $\operatorname{Acc}$ $\operatorname{RO}$ $h$, or SEL3's $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS},h)$, with $\operatorname{Acc}(\Lambda,\bar c,m)=\operatorname{Authorized}(m)$: every ok-answer (ok-reply) in $h$ to a request $m$ through $\bar c$ comes from a read occurrence of a request $m$ through $\bar c$ no later in $h$ with $\operatorname{Authorized}(m)$, so $\operatorname{Auth}(\operatorname{cred}(m))$ is defined and allows $\operatorname{dec}(m)$. *Derivation:* `answer_accepted`, or the definition of $\operatorname{KeyedGrounded}$. Nothing is claimed about internal acceptance or about unanswered effects (SEL1 table).

**SEL-3 Tool record (proposed theorem, Lean).** Let $b$ be a Tool whose every commit in $h=\mathcal H_b(t)$ satisfies T0–T3, starting from the empty record. For every end $\bar c$ and key $\kappa$:
1. **at most one introduction:** at most one commit of $h$ introduces an entry for $(\bar c,\kappa)$ (its view has none, its final record has one), and at most one commit of $h$ changes $\mathit{rec}(\bar c,\kappa)$ to a $\mathsf{done}$ entry; call the latter $h_d$, with entry $\mathsf{done}(q,r)$;
2. **stable result:** in every commit of $h$ from $h_d$ on that does not end $b$, $\mathit{rec}(\bar c,\kappa)=\mathsf{done}(q,r)$ at the end;
3. **replies agree:** every write occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r'))$ through $\bar c$ in $h$ is in $h_d$ or later and has $r'=r$;
4. **intent first:** for the non-repeatable class, some commit of $h$ before $h_d$ introduces $\mathsf{intent}(q)$ for $(\bar c,\kappa)$, with the same $q$;
5. **uncertain keys:** if $h$ is non-empty and its last commit does not end $b$, then in the state after that commit $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$ iff $h$ has a commit introducing $\mathsf{intent}(q)$ for $(\bar c,\kappa)$ and none introducing $\mathsf{done}$.

For empty $h$ items 1–4 hold vacuously and item 5 says nothing; the current record is then $\operatorname{Init}$'s, empty. Since $h$ is the retained history, the statement holds after restores: a restore keeps a prefix of $h$, and later commits extend it. *Proof plan:* `retained_linked` (each commit starts from the previous one's final data) and induction over $h$ with T0 and T2.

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

**SEL-5 Agent work state (derived).** Let $b$ be an Agent whose commits in $h=\mathcal H_b(t)=\mathit{cm}_1\dots\mathit{cm}_n$ satisfy A1, created with $h_0$. Only the last commit can end $b$ (nothing of $b$ follows it). Let $n'=n-1$ if $\mathit{cm}_n$ ends $b$, else $n'=n$. Then there are $h_1,\dots,h_{n'}$ such that, for each $i\le n'$: if $\mathit{cm}_i$ is advancing, $(h_{i-1},\iota_i,h_i,o_i)\in\mathcal F_A$ with $\iota_i,o_i$ as in A1; otherwise $h_i=h_{i-1}$. If $b$ exists in the state at $t$ (it is in the state's executor domain), then $\mathit{cm}_n$ does not end it, and its work state there is $h_n$, or $h_0$ if $n=0$; after a restore, it is the work state of the last retained advancing commit, or $h_0$. If $b$ does not exist at $t$ (not yet created in the retained journal, or ended), the sequence statement still holds of $h$ and nothing is said about a current state. *Derivation:* `retained_linked` with C9 P-2 (`state_follows_graph`, with the projection to $H_A$ and the stutter edges); applied in run S2.

**SEL-6 Scope attenuation (proposed theorem, Lean).** Let $W$ be a Workspace service for $w$ whose commits in $h=\mathcal H_W(t)$ satisfy T0–T3 and W0–W3, and let $\Sigma_0=\operatorname{ran}\mathit{scope}_0$ for the scope record $\mathit{scope}_0$ of its initial data. For every commit of $h$ that does not end $W$, with view record $\mathit{scope}$ and final record $\mathit{scope}'$:
1. **origin:** every entry $\mathit{scope}'(e)=\sigma$ is an entry of $\mathit{scope}_0$, or was set by the unique commit of $h$ that sets $\mathit{scope}(e)$, through a narrowing link (below) whose dup allocates $e$ across a service end $\bar b$ with $\mathit{scope}(\bar b)$ defined in that commit's view and $\sigma\sqsubseteq\mathit{scope}(\bar b)$;
2. **attenuation:** every recorded scope is $\sqsubseteq$ some $\sigma_0\in\Sigma_0$;
3. **credentials:** every credential $k$ whose result $\mathsf{done}(\mathsf{attach}(\sigma'),k)$ the commit introduces for an attach read through $\bar c$ is for $(w,\sigma')$ with $\sigma'\sqsubseteq\mathit{scope}(\bar c)$, hence $\sqsubseteq$ some $\sigma_0\in\Sigma_0$;
4. **operations:** every operation $o$ whose result the commit introduces for a call read through $\bar c$ has $\operatorname{within}(o,\mathit{scope}(\bar c))$; a service end with no recorded scope gets no introduced result;
5. **operation-level attenuation** (with scope compatibility): for every such $o$ there is a narrowing chain from an initial entry $(e_0,\sigma_0)$, $\mathit{scope}_0(e_0)=\sigma_0$, to $(\bar c,\mathit{scope}(\bar c))$, and $o$ is within every scope on every narrowing chain ending at $(\bar c,\mathit{scope}(\bar c))$, $\sigma_0$ included; an operation permitted through a narrowed end is permitted by the scope it was narrowed from. A **narrowing link** $(e,\sigma)\to(e',\sigma')$ of $h$ is a commit of $h$ that introduces the narrowing result $\mathsf{done}(\mathsf{narrow}(\sigma'),\bar e')$ for the parent end $e$, sets $\mathit{scope}(e')=\sigma'$ by a dup across $e$ allocating $e'$, and has $\mathit{scope}(e)=\sigma$ in its view: the narrowing of W0 and W1 (`Workspace.NarrowsIn`, `Workspace.Narrows`, read from committed records and steps, no Engine relation). A dup that only reuses the name $e'$, possible without canonical names, makes no link. $\sigma'\sqsubseteq\sigma$ is not part of a link; it follows from W1. A chain is a sequence of links.

**Channel allocation (derived, CEM).** Item 1's uniqueness is about the scope record's name $e$ in $h$ and needs no canonical names. Under canonical names (`CanonicalNamesAll`), the commit that sets $\mathit{scope}(e)$ allocates $e$'s channel name (W0), and no other commit of the run allocates that name (CEM G3, `allocated_name_never_reallocated`, `commit_at_most_once`), so a scoped name in a run is one channel.

Over the retained history, so after restores. The statement is about **committed results** (introductions in the record), not about invocations. *Recorded derivation:* under $H_{\mathrm{scope}}$ every operation the service's Workers actually start, and every credential they actually issue, satisfies items 3–4 on the view of its local execution, whether or not it is committed; under $H_W$ the resource enforces credentials' scopes. Not claimed: anything about ends $W$ did not make (they have no scope and get nothing), revocation, the resource's enforcement. *Proof plan:* `retained_linked` and induction over $h$ with W0 (entries kept, set only for allocated ends), W1 and transitivity of $\sqsubseteq$; item 5 from items 2 and 4 by scope compatibility. "Set once" follows from W0 (entries kept) with linkage, without canonical names; canonical names (CEM G3) are needed only to read a scoped name as one channel in a run (L1 closure, choice (15)).

**SEL-7 Listing (derived).** Let $r$ be a describing registry whose retained history $h=\mathcal H_r(t)$ satisfies D1 on $\bar c$ with acceptance $\operatorname{Acc}$. Every write occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(L))$ through $\bar c$ in a commit $h_k$ is grounded in a read of $\mathsf{call}(\kappa,\mathsf{list}(\varphi))$ through $\bar c$ at or before $h_k$ accepted by $\operatorname{Acc}$, and, for the table $D'$ and descriptions $\Delta'$ at the end of $h_k$, the set of names in $L$ is exactly $\{n\in\operatorname{dom}D':\varphi(n,\Delta'_\bot(n))\}$, each with $\Delta'_\bot(n)$. With SEL-4's hypotheses (C1)–(C3) for a client reading the reply through $c$, the same holds of the reply it read.

**For a Session** $s$ created by a commit $\mathit{cm}$ satisfying SEL-1's hypotheses, whose retained history satisfies contract R with $\operatorname{Allow}_{\mathrm{Session}}$ and D1 with $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$, and whose describing table is its registry table (`TableAgrees`): the read the reply rests on came through an end $s$ held that is not a table entry; the table gains no entry after creation (R2 admits additions only for accepted register or Create requests, and $\operatorname{Allow}_{\mathrm{Session}}$ accepts none), so $\operatorname{dom}D'\subseteq\operatorname{dom}T\subseteq A(u,c,\Lambda_i)$ and every listed name is allowed (SEL-1 item 4). Removals are free in contract R, so equality with $A$ is not claimed in general; a Session whose commits remove no entry lists exactly the allowed names matching $\varphi$ (computed for the witness in run S1).

*Derivation:* definition of $\operatorname{KeyedGrounded}$ with $\operatorname{RS}_{\mathrm{list}}$; SEL-4; `additions_accepted`; SEL-1; `TableAgrees` to read $D'$ as contract R's table. Not claimed: that a lookup of a listed name is accepted, executed or connects to a given service (S1 F6; R-5, R-5′ say what an executed lookup does); that descriptions are still $\Delta_{SP}$'s (data the Session could change; computed for the witness).

**SEL-8 Workspace binding (derived; external part recorded; S2 F24).** Let $b$ read an occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(k))$ through $c$ in a commit applied at trace index $t'$ (so in $J_{t'}$), for a call $\mathsf{call}(\kappa,\mathsf{attach}(\sigma'))$, and let SEL-4's (C2)–(C3) hold at $t'$ with the replier $S$ a Workspace service for $w$ meeting T0–T3 and W0–W3 from $\Sigma_0$. Then $\mathcal H_S(t')$ contains the commit that introduced $\mathsf{done}(\mathsf{attach}(\sigma'),k)$ for $(\bar c,\kappa)$; $k$ is a credential for $(w,\sigma')$, and that commit's view has $\sigma'\sqsubseteq\mathit{scope}(\bar c)\sqsubseteq\sigma_0$ for some $\sigma_0\in\Sigma_0$ (SEL-4, SEL-3, W3, SEL-6). The conclusion is about $J_{t'}$ and $\mathcal H_S(t')$; it remains true of the trace if a later restore drops these commits, but $J_t$ for $t>t'$ may then contain neither (historical, not retained, issuance). *Recorded derivation (S2-final F33).* $H_K$ alone gives only that each credential $b$'s Workers configure was read by $b$ at some $t'$ in an attach-shaped ok-reply through an end $b$ owned; any executor holding $\bar c$ can write a message of that shape. The chain is: $H_K$ (a historical read at $t'$) **and** SEL-4's (C2)–(C3) at $t'$ for that read **and** a replier conforming to T0–T3 and W0–W3 $\Rightarrow$ historical credential provenance (this statement, at $t'$); **then** $H_W$ (the resource enforces $\sigma'$) and $H_S$ (the runtime has no other access) $\Rightarrow$ $b$'s direct access to $w$ stays within $\sigma'$, including after a restore that dropped the read (the attachment is then active with no retained basis). Each link is a stated hypothesis; none follows from another. Not claimed: that a credential is not leaked, that the resource enforces it, revocation, removal or re-validation of attachments after restore.

**SEL-9 Configured provisioning (derived; S2 F25, F26).** Let $p$ be a provider whose role $P$ has $P.\operatorname{prov}=\operatorname{Prov}_{\mathrm{cfg}}[\mathcal T,\operatorname{init},\operatorname{Ok}]$, and $\rho E$ the environment interpretation. Each part lists the hypotheses of the Core statement it applies, in the Lean form.

*Provisioning.* Assume:
- (P0) `RunHypotheses` $\ell$ $M_0$ $tr$ and `CommitsAt` $tr$ $j$ $p$ $\Lambda$ $\mathit{lw}$;
- (P1) `Provider.ProvisioningEffect` (`ProvisioningEnvironment` $\rho E$) $P$ $m$ $\rho$ $N_s$ $\Lambda$ $\mathit{lw}$ $S$ $i$ $q$ $v$ $\mathit{acc}$ $\mathit{hand}$, with $m=\mathsf{prov}(\tau,\mathit{def})$, and `InitLinked`: $v=\operatorname{init}_\tau(\mathit{def},(\bar q,(a.\mathrm{childEnd})_{a\in\mathit{acc}},\mathit{hand}.\mathrm{childEnd}))$;
- (P2) `CanonicalNamesFor` $p$ $tr$;
- (P3) `ChildrenTypedFor` $I$ $\mathcal T'$ and `ConformingCommitIn` $I$ $\mathcal T'$ (stateAt $j$) $p$ $\mathit{lw}$;
- (P6) `InitTyped` $I$ $\mathit{sem}$: for every admitted configuration ($\operatorname{Ok}$ holds), $\operatorname{init}_\tau(\mathit{def},N)$ decodes to the SEM type $\mathit{sem}(\tau)$ with an `Init` state; definitions $\operatorname{Ok}$ never admits are unconstrained.

Then (`provisioning_correctness`): $\tau\in\mathcal T$ and $\operatorname{Ok}(\Lambda_i,\tau,\mathit{def},G)$ for $\Lambda_i$ the view at the spawn and $G=\mathit{acc}.\mathrm{map}\ k$; `TypedInitialData` $I$ $v$, of the type $\mathit{sem}(\tau)$ (P6); the owner $b$ of $\bar q$ at $j+1$ is new at $j$, its data at $j+1$ is $v=\operatorname{init}_\tau(\mathit{def},N)$ for its actual initial ends $N$ (`InitLinked`), and it owns exactly $\bar q$, the access ends and, for a channel request, the handover end $h$. For a Workspace child whose data satisfies `InitialScopes` for $N$, its scope record decodes and names only its actual initial ends; with $\{h\mapsto\sigma_0\}$, the root scope is on the end whose dual $g$ is handed to the requester.

*Counterparts.* If moreover (P4) `NoOtherMove` $\mathit{lw}$ $S$ (`providerEnds` $q$ $\mathit{acc}$ $\mathit{hand}$ ++ the duals $\bar k$ ++ $[\bar\rho]$ for $\rho=\mathsf{some}\ \mathit{cb}$), then (`child_counterparts`) $p$ owns $q$ at $j+1$; the owner of $\bar k$ at $j$ owns the far end of the access end for $k$ at $j+1$; and if (P5) `NoMoveAfter` $\mathit{lw}$ $\mathit{hd}.\mathrm{transferIndex}$ $[g]$ for $\mathit{hand}=\mathsf{some}\ \mathit{hd}$, $g=\mathit{hd}.\mathrm{requesterEnd}$, then the owner $A$ of $\overline{\mathit{cb}}$ at $j$ (the requester) owns $g$ at $j+1$.

*Delivery (E3).* With $\rho E.\mathrm{registryRef}\ v=\mathsf{pending}(h)$, $h=\bar g$, let $A$ commit at $j_4>j$ with:
- (D0) `CanonicalNamesFor` $A$ $tr$, `CommitsAt` $tr$ $j_4$ $A$ $\Lambda_4$ $\mathit{lw}_4$;
- (D1) `EnvironmentDelivery` $\pi$ $g$ $r$ $d$ $\mathit{lw}_4$ (one $\mathsf{env}(d)$ on $g$; inheritance or substitution through $r$, or Self or framing for $r=\mathsf{none}$);
- (D2) `DeliveryUndisturbed` $\mathit{lw}_4$ $g$ $r$ $d$;
- (D3) $R$ owns $\bar r_0$ at $j_4$ if $r=\mathsf{some}\ r_0$, and $R=A$ if $r=\mathsf{none}$;
- (D4) $b$ owns $\bar g=h$ at $j_4$.

Then (`environment_delivery_correctness`) $R$ owns $\bar d$ at $j_4+1$, and if no step of $\mathit{lw}_4$ moves $\bar g$, $b$ owns $d$ at $j_4+1$.

*Readiness and persistent access (X4.2).* If $b$'s retained history satisfies `EnvironmentAcceptanceContract` $\pi$ $\rho E$ and $b$ has a commit at $j_a>j_4$ ending in $\mathsf{Endpoint}(d)$, and for some $j>\max(j_4,j_a)$:
- (A1) `HoldsDuring` $R$ $\bar d$ $(j_4+1)$ $j$ and `HoldsDuring` $b$ $d$ $(j_4+1)$ $j$ (retention of both ends from the delivery);
- (A2) $b$'s RegistryRef is $\mathsf{Endpoint}(d)$ at every $j'$ with $j_a<j'\le j$ (the theorem's premise; with the acceptance at $j_a$ it follows from `RegistryRefKept` $M_0$ $\rho E$ $tr$ $b$ $j_a$ $j$);
- (A3) $b$ exists at $j$;

then (`persistent_access_of_retention`) `PersistentAccess` $M_0$ $\rho E$ (stateAt $j$) $b$ $R$ $d$. Provisioning (V-1/V-2, at $j$) and readiness (acceptance, at $j_a$) are separate commits and separate conclusions; nothing says $b$ ever accepts. *Derivation:* the four Core theorems, as named; `InitLinked` for the data. The whole chain is `system_composition`'s, which applies when the requester also found $p$ by a lookup (as in Core Run C).

**SEL-10 Resumption from committed state (derived, over the DEM run; S1 F7, F8, S2 F22).** Let $a$ be an Agent meeting A1. Over a retained history $h=\mathcal H_a(t)$:
- the **logical calls** of $a$ are the pairs $(c,\kappa)$ such that some commit of $h$ writes an occurrence of $\mathsf{call}(\kappa,\cdot)$ through $c$; repeated write occurrences with one key are one logical call (under (C3) they carry the same request);
- $(c,\kappa)$ is **resolved** in $h$ if some commit of $h$ reads an occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $c$; it is **reported uncertain** if some commit of $h$ reads $\mathsf{reply}(\kappa,\mathsf{uncertain})$ through $c$ and none reads an ok-reply. $\mathsf{uncertain}$ does not resolve a call: T3 allows it while an intent is open, and a later activation of the Tool may still introduce and reply the result (SEL10 asynchronous pattern);
- $\operatorname{Outstanding}_a(h)$ is the set of logical calls not resolved in $h$; $\operatorname{Awaitable}_a(h,t)=\{(c,\kappa)\in\operatorname{Outstanding}_a(h): a\text{ owns }c\text{ at }t\}$. A call whose end $a$ has transferred is outstanding but not awaitable: its reply, if any, is read by the end's holder. An end $a$ received may carry replies to calls of its earlier holders; those are not $a$'s logical calls.

These are notations of this statement, not contracts. Then:
1. **Interaction boundary (proposed theorem, Lean; S2-final F34, closing note).** Payloads are multisets, so G5 accounts for message *values* (reads plus what remains equal writes), not for which of several equal write occurrences a read consumed; the statement uses no occurrence identity, and none is added to the Engine (no message identifier, FIFO queue or occurrence tracking). Let a commit $j_3$ of $a$, under a right acquired at trace index $\alpha\le j_3$, read a message $\mu$ through $c$, and suppose no commit of $a$ in $J_{j_3}$, and not the commit $j_3$ itself, writes $\mu$ through $\bar c$ (an activation reads its own writes).
   - *(a) Observable write.* Some commit of another executor in $J_{j_3}$, at an index before $\alpha$, writes $\mu$ through $\bar c$.
   - *(b) Earliest write.* Hence, if $j_2$ is the earliest commit in $J_{j_3}$ writing $\mu$ through $\bar c$, then $j_2<\alpha$: the activation of $j_3$ was acquired after $j_2$.
   - *(c) Call and reply.* If moreover $\mu=\mathsf{reply}(\kappa,\mathsf{ok}(r))$, the commit $j_2$ is by an executor $S\neq a$ whose retained history satisfies $\operatorname{KeyedGrounded}$ on $\bar c$ with its own $\operatorname{Acc}_S,\operatorname{RS}_S$ ((C2)), and every call occurrence with key $\kappa$ written through $c$ in $J_{j_3}$ carries the same request and is written by $a$ ((C3), (C3′)), then some commit $j_1<j_2$ of $a$ wrote the call that $S$ read at or before $j_2$, so $j_1<\alpha$: the call and the read of its reply are in different activations.

   (a) and (b) need neither (C2) nor (C3) and hold for every program, whatever its Worker pattern: they are facts of the CEM run. They concern channel interaction only: they do not say that an Agent's work is separated from its activations in general; an Agent whose harness calls an external API directly inside an activation does that work within the activation. *Proof plan:* the DEM correspondence (the Acquire case, D-V1 for other executors' commits, D-V2 for the activation's own) gives that a commit's reads are covered by its view at acquisition plus the activation's own writes; G5's accounting (`journal_provenance`, `payload_from_prefix`) turns a value in the view at $\alpha$ into a write of that value before $\alpha$; (b) from (a); (c) by $\operatorname{KeyedGrounded}$ at the earliest ok-write $j_2$ and G5 with (C3′) for the call.
2. **State and outstanding calls after failure or restore.** After a revoke of $a$'s right (Worker failure) or a restore, $a$'s work state is SEL-5's, and its outstanding and awaitable calls are those of its retained history at that point. If $a$ declared rest and a commit of another executor then writes a reply through $\bar c$ for $(c,\kappa)\in\operatorname{Awaitable}_a(h,t)$ while $a$ still owns $c$, $a$'s context changes and $a$ is executable again (D-W), for any Worker to acquire. Nothing is said about $h$ beyond SEL-5, and no progress is claimed (that some Worker acquires $a$ is E12's fairness condition; that the service replies at all is not claimed).
3. **Under the optional patterns (SEL10).** Under $P_{\mathrm{step}}$, a Worker failure loses at most the current step's computation; under $P_{\mathrm{act}}$, an idle Agent holds no right, and one waiting only for channel arrivals is at rest and woken by D-W, while one that may take external input stays executable without rest (K4) (recorded derivations, from the hypotheses). For Workers outside the patterns nothing is claimed beyond items 1, 2 and 4.
4. **Tools.** For a Tool following SEL10's asynchronous pattern, an $\mathsf{intent}$ with a committed reference can be completed by a later activation of any Worker; an $\mathsf{intent}$ with neither reference nor result is uncertain (SEL-3 item 5, T3).

**Recorded derivations, no Lean** (effects are hypotheses, not modelled):
- read-only, idempotent: repetition after Worker failure or restore is harmless, by $H_{\mathcal F_T}$;
- deduplicated: at most one effect per key, if the key given to the implementation is $(\bar c,\kappa)$ (with the creation identity), committed before the invocation and retained (SEL-3), by $H_{\mathcal F_T}$;
- non-repeatable: under $H_{\mathrm{NR}}$, at most one invocation per introducing commit, so at most one per key while the introducing commit is retained (SEL-3 item 1). A restore that drops the introducing commit permits a new intent and invocation for the key, and no guarantee then holds. Whether the call itself is pending again depends on its read, not on the intent (S2 F23): T0 lets the read and the intent be in different commits, so a restore that drops the intent commit but keeps the read does not put the call back; a restore that drops the commit reading the call, while the commit writing it is retained, makes that occurrence pending again. For a witness that reads the call and introduces the intent in one commit, dropping that commit does both;
- Workspace writes follow the service's class; their order on $w$ is $H_W$'s (SEL7); actual effects within scope rest on $H_{\mathrm{scope}}$.

**Limits.** No exactly-once effect; no correctness of $\mathcal F$; no revocation of authorization, scopes or credentials; no isolation theorem in general (computed in runs S1, S3); name-level authorization constrains the Session table, not use of a granted endpoint; listing gives no access; no restore of external resources and no removal of attachments after restore; scoped access does not come from lookup or grants; A1 ties only the work state and task replies to the harness; no progress.

| | Statement | Status |
|---|---|---|
| SEL-1 | Authorized Session provisioning | derived (`provisioning_correctness`, effect hypothesis with `TableGranted`) |
| SEL-2 | Authorized answers | derived (`answer_accepted`; definition of KeyedGrounded) |
| SEL-3 | Tool record | Lean |
| SEL-4 | Call correspondence | Lean |
| SEL-5 | Agent work state | derived (`retained_linked`, P-2) |
| SEL-6 | Scope attenuation (committed results) | Lean; actual effects recorded under $H_{\mathrm{scope}}$, $H_W$ |
| SEL-7 | Listing | derived (D1, SEL-4, `additions_accepted`, SEL-1) |
| SEL-8 | Workspace binding | derived (SEL-4, SEL-3, W3, SEL-6) at the read's index; external part recorded |
| SEL-9 | Configured provisioning | derived (`provisioning_correctness`, `child_counterparts`, `environment_delivery_correctness`, `persistent_access_of_retention`; `InitLinked`) |
| SEL-10 | Resumption from committed state | item 1 (interaction boundary) Lean; items 2, 4 derived (D-W, SEL-5, SEL-3); item 3 recorded under the optional $P_{\mathrm{step}}$, $P_{\mathrm{act}}$ |

### Revision 5 theorems (SEL-11–SEL-21)

| Label | Statement | Kind |
|---|---|---|
| SEL-1 | restated on the registry's initial table (SEL2.2) | derived (as in revision 4), from the Session Provider's effect obligation with V-1/V-2 |
| SEL-2 | principal-bound authorized ingress (SEL2.3) | derived |
| SEL-11 | resolution (a)–(e): bounded forwarding, final local refusal, attenuation with provenance (Pv1–Pv3, caller discipline on $d_r$), static nearest binding, dynamic (SEL17.3) | derived (L1 finding): SEL-4 with the upstream registry as replier and `ResolveResult` as its result relation; (a), (b) from `ForwardRule`; the chain by induction |
| SEL-12 | member record grounding (Lean); soundness under EnvKept and retention derived with SEL-13 (d) (SEL17.4) | Lean, derived |
| SEL-13 | member migration (a)–(f): transfer step vs commit, Detach, accessible unread requests, record after Attach, no revocation, restore (SEL17.5) | Lean: (a), (e) `MigrationTransfer`; (d) `AttachGrounding`; (b) is `DetachTransfer`; (c) from (a) and Rule 5.6; (f) by retained histories |
| SEL-14 | admin authority provenance, registry-side ends (SEL17.2) | Lean |
| SEL-15 | delivery conditional on a read and retention (SEL2.3) | Lean |
| SEL-16 | keyed ingress: monotone record, at most one dispatch, dispatch grounded in acceptance (possibly a later commit), retries (SEL2.3) | Lean |
| SEL-17 | Auth answer soundness for the call's arguments (SEL18) | derived from SEL-4 |
| SEL-18 | User Interaction response correctness per retained history (SEL19) | derived (L1 finding): SEL-3 with the User Interaction clauses |
| SEL-19 | purity on the journal; no Agent Worker interaction; attribution to services under $H_{\mathrm{svc}}$ (SEL20) | no Lean (L1 finding): external input is nondeterminism (SEM S6) and is not visible in a committed execution, so Pu1, $H_{\mathrm{pure}}$ and $H_{\mathrm{svc}}$ are hypotheses |
| SEL-20 | description soundness for ok-results (SEL21) | derived from SEL-4 |
| SEL-21 | conditional capability flow with dynamic $K$, $H$ (SEL23) | Lean |
| SEL-A | optional acyclicity over a segment (SEL17.6) | optional, not stated in L1 |

Where each theorem is proved, which witnesses satisfy which contracts and which runs exercise them: record D16, record D17 and SEL13.7.

## SEL13. Formalization and acceptance (after approval)

| Stage | Work |
|---|---|
| L1 | Done for SEL1–SEL5 (below). Extension after approval: descriptions and $\Delta_{SP}$ with $\Delta_T$ in the Session's initial state (SEL6, SEL2.1), the listing relation $\operatorname{RS}_{\mathrm{list}}$ over $\mathrm{Desc}_\bot$ (D1), $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$ (SEL2.2), the Workspace state, requests, scope compatibility (a condition on the instance) and contract W0–W3 with narrowing as a Tool result (SEL7), $\operatorname{Prov}_{\mathrm{cfg}}$ with the name argument $N$ and the effect obligation `InitLinked` (SEL9). $H_K$, $H_S$, $H_W$, $H_{\mathrm{scope}}$, $H_{\mathrm{NR}}$ and the optional patterns $P_{\mathrm{step}}$, $P_{\mathrm{act}}$ are hypotheses about Workers or the outside world and get no definition, like VerifiedAuth. |
| L2 | SEL-3, SEL-4, SEL-6, and SEL-10 item 1 (the interaction boundary: a general CEM property over CEM runs with D-V1, D-V2 and G5, independent of Agent or Tool) (general theorems, `Proofs/`). External effects are not modelled for any proof, and no Worker or external hypothesis ($H_{\mathrm{scope}}$, $H_K$, $H_W$, $H_S$, $H_{\mathrm{NR}}$, the patterns) becomes Engine state, a transition or a check. |
| L3 | Witnesses, only what the runs need: the Session Provider (Generic Provider witness with $\operatorname{Prov}_{\mathrm{Session}}$ and `TableGranted`, $D_{SP}$ and $\Delta_{SP}$ in its creation data agreeing with the policy parameters); a Session (Generic Registry witness, $\operatorname{Allow}_{\mathrm{Session}}$, listing with $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$, requester part, external-input obligation, no removals); a Generic Tool (reading a call and introducing its intent in one commit); a Workspace service (W0–W3, initial scope on its handover end); a Sandbox service; a Generic Agent (a scripted harness; its runs happen to follow the optional patterns, which are not part of its contract); a small loop Agent that makes several advancing commits in one activation without releasing, shown to meet A1–A3 as well (no new theorem: the patterns are not part of the Agent contract). W1's Lean predicate separates the introducing commit (dup, scope record and $\mathsf{done}$ together) from later commits that only repeat the recorded reply, which perform no dup; current ownership of the returned end is not part of it; a configured provider ($\operatorname{Prov}_{\mathrm{cfg}}$ checked at execution, $v$ built from the allocated names, so `InitLinked`). Each: SEM well-formedness, typed creation, Core contract conformance where it has a role, its SEL contract, proved from the program's definition. |
| L4 | Runs S1–S3 as CEM transition sequences; the general theorems applied with every model-internal hypothesis established on the run. |
| L5 | Closing review; the four gates (`lake build`, `#print axioms` in `Checks.lean` showing only `propext` and `Quot.sound`, `lake env leanchecker Entelia`, no `sorry`/`admit`/`axiom`); README, correspondence and records in step; and three completion checks: **non-interference** (no Foundations, EM, DEM, SEM, CEM or Core file changed since v0.1.0, by file comparison), **realizability** (every standard SEL program built from existing operations as a witness), **optionality** (programs using no SEL contract, or only part of SEL, run under the unchanged execution contract; a loop Agent and an Agent using independent Tool executors both meet A1–A3). |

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

**L1 extension (revision 4, 2026-12-08)**, definitions only, with three sanity lemmas:

| Specification | Lean |
|---|---|
| SEL2.1 $\Delta_{SP}$, $\Delta_T$ in policy clause 3 | `SessionProvider.descriptions`, `SessionProvider.sessionDescriptions`, clause in `SessionProvider.prov` |
| SEL2.2 $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$ | `Session.listAccepts` |
| SEL6 describing registry, $\mathrm{Desc}_\bot$, filters, listings | `Describing` (`entry`, `description`, `listRequest`, `selects`, `listing`) |
| SEL6 D1 sound, complete, $\operatorname{RS}_{\mathrm{list}}$, D1 | `Describing.Sound`, `Describing.Complete`, `Describing.ListingResult`, `Describing.ListingContract`; `Describing.empty_listing_of_no_entry` |
| SEL7 scopes, $\operatorname{within}$, scope compatibility | `Workspace.Scopes`, `Workspace.Scopes.Compatible`; `Workspace.Scopes.within_of_le` |
| SEL7 requests, results, $\mathcal F_W$ (narrowing a pure result) | `Workspace.Request`, `Workspace.Result`, `Workspace.F`; `Workspace.F_narrow` |
| SEL7 service, scope record, as a Tool | `Workspace`, `Workspace.tool`, `Workspace.viewScopes`, `Workspace.finalScopes`, `Workspace.ScopesDecode` |
| SEL7 introduction of a result (T2's notion) | `Workspace.Introduces` |
| SEL7 W0–W3; contract W | `Workspace.ScopeRecordKept`, `Workspace.NarrowingIntroduced`, `Workspace.OperationsWithinScope`, `Workspace.AttachmentWithinScope`; `Workspace.Contract` |
| SEL9 $\operatorname{Prov}_{\mathrm{cfg}}$ with $N$, role, `InitLinked`, effect obligation | `ConfiguredProvider`, `ConfiguredProvider.prov`, `ConfiguredProvider.role`, `ConfiguredProvider.InitLinked`, `ConfiguredProvider.ProvisioningEffect` |
| SEL6 D1 for the listing class; one table | `Describing.listingProtocol`, `Describing.TableAgrees` |
| SEL7 "`Init` gives scopes for initial ends only" | `Workspace.InitialScopes` |
| SEL9 "`init_τ(def, N)` a typed initial state of τ" | `ConfiguredProvider.InitTyped` |
| SEL-1 item 2 "decodes to ⟨Session, init⟩" | `SessionProvider.SessionTyped` |
| SEL-6 narrowing link (in a commit, in a history) and chain | `Workspace.NarrowsIn`, `Workspace.Narrows`, `ReflTransGen` (Core) |
| SEL-10 item 1, a journal record writing $\mu$ through an end | `WritesAt` |

L1 closure: theorem statements (`SEL/Statements.lean`, propositions only, proofs in L2):

| Theorem | Lean proposition |
|---|---|
| SEL-3 Tool record, items 1–5 | `ToolRecordCorrectness` (with `Tool.IntroducesEntry`, `Tool.IntroducesResult`) |
| SEL-4 call correspondence, (C1)–(C3) | `CallCorrespondence` |
| SEL-6 scope attenuation, items 1–5 (compatibility a hypothesis of item 5) | `ScopeAttenuation` (with `Workspace.SetsScope`) |
| SEL-10 item 1 (a), (b) observable and earliest write | `ObservableWrite` |
| SEL-10 item 1 (c) call and reply in different activations | `CallReplyBoundary` |

**L2 done (2026-12-08):** the five approved propositions are proved unchanged, in `SEL/Proofs/`. No definition, statement or hypothesis changed, and Foundations through Core are unchanged. All five are in `Checks.lean`; only `propext` and `Quot.sound` are used.

| Proposition | Theorem | File | Uses |
|---|---|---|---|
| `ToolRecordCorrectness` (SEL-3) | `tool_record_correctness` | `Proofs/ToolRecord.lean` | `Linked` (final state of a commit = view of the next); T0 keeps entries and `done`; a backward search finds the introducing commit |
| `ScopeAttenuation` (SEL-6) | `scope_attenuation` | `Proofs/ScopeAttenuation.lean` | `Linked`; W0 keeps entries; W1 gives $\sigma'\sqsubseteq\sigma$ on each link (`narrows_le`, `chain_le`); the invariant `Origin` (every entry has a chain from an initial scope); `within_of_le` under compatibility |
| `CallCorrespondence` (SEL-4) | `call_correspondence` | `Proofs/CallCorrespondence.lean` | `retained_prefix` (a retained commit's record stays in the journal at $t$); G5 `payload_provenance`; `originFrom_of_run`; realization under canonical names (`coreRun_commit_realization`); `read_written` |
| `ObservableWrite` (SEL-10.1 (a), (b)) | `observable_write` | `Proofs/ObservableWrite.lean` | `viewIncomingWritten_run`: a message in a held view's incoming payload was written through the peer below `observedAt` (at acquire, by G5) or by the right's own executor (own commits, by the local-path lemma `incomingFrom_path`, with renaming the identity under canonical names, `rpath_id_of_canonical`); `commit_reads_view`; (b) follows from (a) |
| `CallReplyBoundary` (SEL-10.1 (c)) | `call_reply_boundary` | `Proofs/ObservableWrite.lean` | `observable_write`; the earliest write (`exists_first_write`); `originFrom_of_run`; keyed grounding (C2); journal order of retained histories (`retained_journal_order`, from Core's `linkedInvariantAt_step`); G5 on the journal just after the read; (C3′) |

Auxiliary definitions: three proof invariants, local to `Proofs/` and used by no statement: `Workspace.Origin`, `IncomingFrom` and `ViewIncomingWritten`. D-4 (`held_views_related`) is not needed: SEL-10.1 uses only the positivity of incoming payloads, not their exact accounting.

Formalization choices of the extension: (6) W0–W3 speak of the commit that **introduces** a result (`Workspace.Introduces`, T2's notion), so commits that only repeat a recorded reply, narrowing included, need no dup; current ownership of a narrowed end is not part of W1. (7) W0's "set only by a narrowing dup" is stated as: a new scope entry is the service's new end $\langle f,\mathit{sg}\rangle$ of a dup across one of its ends in that commit, which introduces the matching narrowing result; with W1 this gives "exactly when". (8) The Workspace's credential relation is `credentialFor : Cred → Scope → Prop` for its one resource $w$. (9) `SessionProvider` gains the type parameter `Dsc` and two fields; clause 3 adds the descriptions, nothing else changes. (10) $H_{\mathrm{scope}}$, $H_W$, $H_K$, $H_S$ and the optional patterns get no definition.

Formalization choices of the L1 closure (`reports/2026-12-08-sel-l1-closure.md`): (11) D1 applies to the listing class only: ok-replies whose result is a listing (`listingProtocol`). (12) Where one program has both the registry and the describing role, the two tables are one (`TableAgrees`). (13) `InitialScopes` (which includes decoding of the initial scope record), `InitTyped` (for admitted configurations only) and `SessionTyped` state, as conditions on parameters, the existing text on initial scopes, typed initial states and the Session's type. Narrowings answered in one commit may share one dup; across commits a dup allocates a fresh name; no injectivity is required. (14) SEL-3 and SEL-6 are stated over every history linked from creation data (`Linked`), which every retained history is (`retained_linked`). SEL-4 and SEL-10.1 are stated over a run at a trace index with `RunHypotheses` and `CanonicalNamesAll`; "acquired after the write" is a journal position below the right's `observedAt`. (15) SEL-3 and SEL-6 need no canonical-names hypothesis: W0 and T0 keep entries, and linkage makes the setting commit unique. Canonical names are needed only to read a key or a scoped name as one channel in a run; that reading is SEL-6's derived channel-allocation statement (CEM G3). (16) SEL-4 and SEL-10.1 (c) take acceptance and result relations per replier (`Acc`, `RS` functions of the executor), so a reply end may change owner. (17) SEL-6 items 1 and 5 use narrowing links tied to the parent's narrowing result (`Workspace.NarrowsIn`: `Introduces` for the parent end, as in W0 and W1); chains are `ReflTransGen` of `Workspace.Narrows`. SEL-10.1's hypotheses and conclusions are stated on the journal at $j$ (`WritesAt`), with (b) and (c)'s $j_1<j_2<\alpha$ explicit.

Formalization choices (approved): (1) SEL2.1 clause 3's link $T(n)=f_{D_{SP}(n)}$ is stated on the commit (`TableGranted`, in the effect obligation), because Core's $\operatorname{Prov}(\Lambda,\rho,m,v,G)$ does not see the names allocated for the child's ends; the policy keeps the rest of clause 3. (2) $D_{SP}$ is a parameter of the policy. (3) The Tool and Agent states are read from data by a decoder; the Tool contract requires the states to exist (`StatesDecode`). (4) $I_A$ is the commit's reads with a sub-multiset of the pending inputs committed in $x$, $O_A$ its writes. (5) A commit that ends the Agent leaves no work state and is not constrained by A1. For L2: the Tool record is keyed by the service end's name; SEL-3 and SEL-6 are stated on the record without canonical names, which are needed only to read a key as one channel in a run (choice (15)).

**Run S1 (authorization, standard environment, discovery).**
1. From the bootstrap, a Session Provider is created with $D_{SP}=\{\mathit{tool}\mapsto t,\ \mathit{tool}'\mapsto t,\ \mathit{agents}\mapsto a\}$ ($\mathit{tool}'$ an alias) and descriptions.
2. Session requests from $u_1$ (allowed $\mathit{tool}$ and $\mathit{agents}$, not $\mathit{tool}'$), from $u_2$ (allowed $\mathit{agents}$ only), and one with an invalid credential, refused.
3. Session 1 provisions an Agent and delivers itself (E3, Self); the Agent accepts.
4. The Agent lists its environment, looks up $\mathit{tool}$, calls the Tool, reads the reply and answers its task.

Applied: SEL-1 for both Sessions, SEL-2, SEL-7, SEL-4, Core P, R and EnvironmentAccess. Computed: Session 1's table has $\mathit{tool}$ and not $\mathit{tool}'$; the listing, through the Agent's delivered end (not a table entry, so accepted by $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$), shows exactly the allowed names, with their descriptions; Session 2 never holds an endpoint to the Tool in the run (a fact of this run, not a general isolation theorem).

**Run S2 (recovery and independent service execution).**
1. A Session gives the Agent a task; the Agent writes a call to an asynchronous read-only Model Tool, commits its pending state, and, having no step without the reply and no external input of its own, commits the empty execution (rest) and releases (the optional $P_{\mathrm{act}}$, shown, not required).
2. The Model Tool commits the intent, starts the operation, commits the reference; its Worker is revoked; another Worker observes completion, commits $\mathsf{done}$ and replies. Meanwhile the Agent advances on a second Session input.
3. An Agent activation is revoked before committing; another Worker resumes from the committed state.
4. The Agent reads the model reply and calls a non-repeatable Sandbox, whose Worker is revoked after the intent and before a reference; a new activation answers $\mathsf{uncertain}$.
5. A restore past an Agent commit; the Agent's work state is that of the last retained advancing commit.

Applied: SEL-3, SEL-4, SEL-5, SEL-10 items 1, 2 and 4. Computed: no Agent activation contains both a call and the read of its reply; the Agent keeps working on the second Session input while its Model call is outstanding and awaitable, and releases only when it has no step left; the reply makes it executable again; the outstanding and awaitable calls and the work state after each failure; the uncertain Sandbox call stays outstanding. The external operations are relations and hypotheses; Lean verifies no external service.

**Run S3 (Workspace, Sandbox and composition).** The access path of SEL7, with no Workspace service in any registry table.
1. A Session Provider with $\mathit{cfg}\mapsto$ (an end to a configured provider $p$) in $D_{SP}$; a user's Session, allowed $\mathit{cfg}$, provisions a Workflow through $p$ (E3, delivering itself).
2. The Workflow looks up $\mathit{cfg}$ in its environment and asks $p$ for a Workspace service on $w$ with root scope $\sigma_0$; $p$ spawns it with $\mathit{scope}=\{h\mapsto\sigma_0\}$ (`InitLinked`) and hands $g=\bar h$ to the Workflow (V-2′).
3. For its agentic node the Workflow asks $p$ for a Coding Agent ($\operatorname{Prov}_{\mathrm{cfg}}$: harness type, skill reference, service names; E3), delivers its environment, narrows $g$ to read-write on the project scope (W1) and transfers the narrowed end to the Agent over its handover end.
4. The Agent lists its environment, looks up $\mathit{cfg}$, asks $p$ for a Sandbox, narrows its Workspace end further (W1) and transfers the result to the Sandbox; the Sandbox attaches ($\mathsf{attach}$, W3, $H_K$).
5. The Agent calls the Sandbox to run tests and replies to the Workflow, which advances; the Workflow narrows $g$ to read-only and gives it to a reviewer Agent it provisions.
6. Negative cases, as commits the witnesses refuse or as checked non-conforming alternatives: a request through a service connection with no recorded scope (made by the Agent's own dup across its Workspace end, the shape of every lookup and grant); a narrowing wider than the scope; an attachment beyond scope; a reply with a key the caller never used; a second invocation for an uncertain non-repeatable entry.

Applied: SEL-1, SEL-4, SEL-6, SEL-7, SEL-8 (committed part), SEL-9 (provisioning, counterparts, delivery), Core P, R, X4.1. Computed: the Workflow's handover end is the only end with the root scope; the reviewer's credentials are read-only; the Sandbox holds no endpoint beyond its grants and transfers; the unscoped connection got nothing.

**Acceptance criteria for S1–S3 (S2-final F35).** S1–S3 are not yet verified; no run code exists. They are acceptance criteria for L3–L4:
- each run is one CEM transition sequence from the bootstrap, and each theorem applied in it has every **model-internal** hypothesis established on that run, not assumed: canonical names (the witnesses allocate $(x,n,i)$); (C2), (C3), (C3′) (each key used once per channel by one writer); `TableGranted` and `InitLinked` (the provider witnesses build data from the names they allocate); X4.1's no-move conditions and X4.2's retention ranges, by evaluation; $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$ (listing through delivered ends); program conformance and retained histories;
- every theorem is to be applied in some run with its hypotheses established (planned: SEL-1, SEL-2, SEL-7 in S1; SEL-3, SEL-4, SEL-5, SEL-10 in S2; SEL-6, SEL-8, SEL-9 in S3), so that none is vacuous;
- **Worker hypotheses are not established by a run.** $H_{\mathrm{NR}}$, $H_{\mathrm{scope}}$, $H_K$, $H_W$, $H_S$ and the optional patterns are about what a Worker does outside the model; two Workers with the same DEM trace may have different external effects. A run can only be consistent with them, its acquire, commit and release sequence being one they permit. That an implementation meeting them can perform the run is an argument outside Lean.

### SEL13.5 Revision 5: formalization plan (as built)

Corrected in the final verification (SEL13.7; interface audit §10.7). The modules as built:

- **Unchanged since revision 4** (the L2 closure, record D0): `Authorization`, `Call`, `Tool`, `Workspace`, `Statements`, `Discovery`, `Provisioning`, `Agent` and the revision 4 proofs.
- **Rewritten:** `Session.lean`: the Session Provider policy, the User executor contract with `BoundAuthorized`, SEL-1, and the egress relation `Visible` with task results (`TaskResults`, `ResultsGrounded`).
- **Definitions and statements (L1):**
  - `Registry.lean`: the standard registry, admin, maintenance, resolve, records, migration, `MembersResult`;
  - `Auth.lean`;
  - `UserInteraction.lean`, with its observation relation;
  - `Operations.lean` (descriptions; SEL21 (i), (ii));
  - `CompositionStatements.lean` (the revision 5 statements; the draft's `Statements5.lean`).
- **Not separate modules** (the draft's names):
  - `Purity.lean`: Pu1 is a property of the Agent witness (no external input type); SEL-19 has no Lean statement (record D16 finding 2);
  - `FileInterface.lean`: the file interface is an `Op` instance of a Workspace (SEL21), with $H_W^{\mathrm{file}}$ external;
  - `Confinement.lean`: SEL-21 is `CapabilityFlow` (`CompositionStatements.lean`) and `capability_flow` (`Proofs/CapabilityFlow.lean`).
- **Proofs (L2):** `Proofs/` (record D16 tables, record D17.8–record D17.12).
- **Witnesses (L3):** `Witness/StandardRegistry.lean`, `StandardRegistryCore.lean`, `StandardRegistryService.lean`, `SessionProvider.lean`, `SessionInitialization.lean`, `UserExecutor.lean`, `UserInteraction.lean`, `Tool.lean`, `ToolInstances.lean` (Auth Service, Model, native Tool, MCP adapter and Sandbox as instances), `Workspace.lean`, `ConfiguredProvider.lean`, `Agent.lean`.
- **Runs (L4):** `Runs/` (SEL13.7.2).
- **The four gates** at every stage, with the full build re-confirming record D0.

### SEL13.6 Revision 5: acceptance criteria

| Criterion | Checked |
|---|---|
| S5-A Bootstrap | standard providers created and registered in Root |
| S5-B Environments | a Session $(R,U)$ initialized by SEL2.2 from an external `createSession` with E0 or E2, $\operatorname{Fwd}=\bot$ and no User Provider in $T$; **the initial admin end $e^-\in\mathit{Mgmt}_0$ moves to $U$, and $SP$ keeps none**; **a `createSession` with a valid credential but without $\operatorname{Allow}(u,c,\mathsf{createSession})$ is dropped**; **a `grantAdmin` through a non-admin end refused**; a nested registry; a private provider registered with a description |
| S5-C Resolution | resolve finds the Model Provider upstream; a locally denied name is not forwarded; budget 0 answers locally only; $\operatorname{Fwd}=\bot$ blocks upstream resolution; **two outstanding forwards whose answers arrive in either order, each request getting its own binding**; **a delayed answer to a forward already passed on is ignored, and a later forward uses a new key**; **a cyclic parent graph in which forwarding stops after $k$ forwards** |
| S5-D Authorization and routing | an authorized task reaches its target; **deferred dispatch: an input accepted in one commit, the target resolved through $R$ over later commits, and the dispatch in a later commit; a retry while accepted dispatches nothing, and a retry after dispatch gets the receipt**; a wrong target or action is refused; a lookup end cannot register; **another principal's valid credential refused by $U$**; delivery not claimed when the far end moves (retention variant) |
| S5-E Migration | a member migrated with consent; an unread request accessible to $R_2$ and read by it; an already-read request answered by $R_1$ before the transfer; existing bindings still usable; **an offer through an end outside $\operatorname{MigAllow}$, and a `moved` for an id without consent, not acted on** |
| S5-F User Interaction | a question pending across several activations, resolved by a later activation (the Tool record T0–T3 on the run); a direct and a delegated response; a wrong responder refused; a duplicate gets the recorded resolution; **an unauthorized user cannot obtain a resolved result**; a response for a request dropped by a restore refused |
| S5-G Agentic and external | a pure Agent binds the Model Provider once and makes three inferences (keyed invocations of the long-lived Model service over the binding; provisioning per inference is the optional one-shot pattern, SEL22); it **reads a Skill** through the file interface and uses Workspace, Sandbox, **a native Tool and MCP**; an external authorization with consent through the External API; a wrong-resource credential refused; **an authenticated user without $\operatorname{Allow}(u,c,\mathsf{access}(r,\sigma))$ gets no credential**; Worker replacement. **A non-pure Agent (one that commits external input) fails the purity predicate** |
| S5-H Recovery and confinement | keyed retry returns the receipt; same key with a different request conflicts; a restore; **a Tool commit that fails after its external call: no committed result, and the run records no claim about the external effect**; a second Session holds no protected end; **an attempt to pass a protected end through an intermediary outside $H$ falsifies SEL-21's hypothesis, and the run shows where** |

### SEL13.7 Revision 5: completion and final verification

After the eighteenth review (interface audit, `reports/2026-12-09-sel-interface-audit.md` §12), SEL was completed as one task: Phase B (B1–B7), then the final verification (S5 runs, correspondence, naming, the four gates). No contract definition of Core v0.1.0 or a lower model changed; no new general definition beyond the three approved in §12 (`MembersResult`, `Visible`, the task-result grounding).

#### SEL13.7.1 Phase B: the library's witnesses

| Item | Lean | Contract proved for the witness |
|---|---|---|
| B1 Registry: `create` (Core Create with the description, E0; at most one per commit), `register`, `unregister`, `lookup`, `list`, `members` answered; `leave` (m2); Detach removes aliases; `CoreSilent` narrowed to `CoreAnswers` | `Witness/StandardRegistry.lean`, `StandardRegistryCore.lean`, `StandardRegistryService.lean` | `satisfies_contract` and `satisfies_contract_throughout` (SEL17.2–SEL17.5); `joint_contract`, `joint_contract_throughout` (with Core's `Registry.Contract`); `listing_contract` (sound and complete over the Core table, `TableAgrees`); `members_listed` (`MembersResult`) |
| B2 Configured Provider | `Witness/ConfiguredProvider.lean` | Core contract P (`satisfies_contract`, `..._throughout`); SEL9's effect obligation with `InitLinked` and `InitTyped` (`provisioning_obligation`) |
| B3 Auth Service | `Witness/ToolInstances.lean` (`ToolWitness.authorized`) | T0–T3 (the generic Tool witness's); `Auth.Sound` (`authorized_sound`) |
| B4 Workspace | `Witness/Workspace.lean` | T0–T3 from Tool summaries (`contract_of_summaries`); W0–W3 with narrowing by dup across the caller's end (`satisfies_contract`) |
| B5 Model, native Tool, MCP adapter, Sandbox | `Witness/ToolInstances.lean` (`ToolWitness.described`) | T0–T3; description soundness SEL21 (i)–(ii) (`described_sound`); $H_{\mathrm{ops}}$, $H_{\mathcal F_T}$, $H_{\mathrm{MCP}}$ external |
| B6 User executor task results; egress | `Session.lean` (`TaskResults`, `ResultsGrounded`, `Item`, `Visible`), `UserInteraction.lean` (observation), `Witness/UserExecutor.lean` | I0–I4, `ResponsesAuthorized` (`satisfies_contract_throughout`); `results_grounded` (a result only from a reply read through the endpoint of the original dispatch) |
| B7 Agent: transfer outputs, E3 acceptance, program-managed keys | `Witness/Agent.lean` | A1–A2 (statements unchanged), `accepts_environment` (Core C6.1), `calls_keyed` (A3) |

#### SEL13.7.1a Authorized observation (SEL2.3 egress, SEL19 `Obs`)

The user-facing guarantee is stated on the approved egress relations, with no new definition (`Proofs/Visibility.lean`). On any User executor history linked from creation data with an empty record and satisfying I0–I4:
- `visible_status_authorized`, `visible_result_authorized`: an item visible to `u` (a key's status or its recorded task result) is about an input admitted, by the commit introducing its record entry, as `BoundAuthorized` for the executor's creation principal $u_0$ and that commit's delegations, and $u = u_0$ or the observer policy admits $u$ for that input (from I0, I4, SEL-16's `record_introduced` and `principal_constant`; `entry_authorized` is the shared step);
- with `visible_result_grounded`, a visible new task result was read as a reply through the endpoint of the original dispatch;
- for User Interaction, `Visible` admits only the question's observers $\mathit{Obs}$ (by definition), and SEL-18 grounds every resolution in an authorized response.

Observation is a read of committed data through the External API (CEM K4), not a commit; the runs therefore check visibility on committed data (S5-D `receipt_visible`, S5-F `observer_visible`, `non_observer_not_visible`). That a deployment's External API reveals only `Visible` items is its interface obligation, as the eighteenth review decided (no observation journal or Engine operation).

#### SEL13.7.2 Runs (SEL13.6)

Every run is a concrete CEM run from a stated initial configuration. On each run the four general theorems are applied: P-1 (`programs`), S-1 (`typed_run`), `RunHypotheses`, and each witness's contract on its retained history at every prefix (`…_satisfies_contract_throughout`). Facts computed on a run (`by decide`) are kept apart from these applications.

| Criterion | Lean | Transitions | Covered | Not covered, and why |
|---|---|---|---|---|
| S5-A Bootstrap | `Runs/Bootstrap.lean` | Core run C (20), unchanged | a standard provider registered in Root (`registered`) and provisioning by configuration (`configured_effect`, `provisioning_obligation`: `InitLinked`); contract P throughout for the configured provider, contract R for Root | — |
| S5-B Environments | `Runs/Environments.lean`, `Runs/EnvironmentsAdmin.lean` | 14; 22 | a Session $(R,U)$ initialized by SEL2.2 from an external `createSession` with E0, $\operatorname{Fwd}=\bot$ and no User Provider in $R$'s table; the initial admin end $e^-\in\mathit{Mgmt}_0$, $e^+$ moved to $U$ and $SP$ keeping none of the ends it handed over (`ready`, `sp_keeps_none`; `session_handover`, `session_ready` applied); a valid credential without $\operatorname{Allow}(u,c,\mathsf{createSession})$ dropped and never provisioned; contract P and the effect obligations for the Session Provider and the User Provider, I0–I4 for $U$; a `grantAdmin` through a non-admin end refused ($\mathit{Mgmt}$ unchanged); a private provider registered with a description through an admin end; a nested registry resolving it through its parent | E2 for the Session (SEL13.6 asks for E0 **or** E2; E0 is shown); the admin run starts from a given configuration (provisioning by configuration is S5-A, Session initialization the Environments run) |
| S5-C Resolution | `Runs/Resolution.lean`, `Runs/Forwarding.lean` | 29; `Cycle` 27, `Delayed` 24 | upstream binding of the Model Provider; two outstanding forwards answered in reverse order, each request with its own binding; a locally denied name refused and not forwarded; budget 0 answered locally; `Fwd = ⊥` answers locally, and its contract excludes every forward (`no_forward_of_contract`, `fwd_bot_never_forwards`); a cyclic parent graph stopping after 3 forwards (`cycle_stops`); a delayed answer ignored and a later forward with a new key | — |
| S5-D Authorization and routing | `Runs/Routing.lean` | 39 | deferred dispatch: accepted, target resolved through `R` over later commits, dispatched later, task result grounded in the original dispatch (`results_grounded` throughout); a retry while accepted dispatches nothing; a retry after dispatch keeps the receipt, `Visible` to the principal; another principal's valid credential not admitted (`BoundAuthorized`); an unregistered target never dispatched; a register through a non-admin end dropped; the far end moved before the read, so SEL-15's retention hypothesis fails and the reply comes from the new owner | a wrong *action* refused by the target (SEL13.6 asks for a wrong target **or** action; the target is shown); the register uses a non-admin client end, not an end a lookup returned (an end a lookup returns connects to the service, never to the registry, so it cannot reach `R` at all); SEL-15 shown by computation, not applied as a theorem |
| S5-E Migration | `Runs/Migration.lean` | 31 | migration with consent (member notice, `migrateOut`, offer with a dup-allocated id, consent, Detach + Transfer, `moved`, Attach); an already-read request answered by `R₁` before the transfer; an unread request kept in the payload, accessible to and answered by `R₂`; an existing binding still usable; an offer through an end outside `MigAllow` and a `moved` without consent not acted on | the negative cases are shown as "no consent or Attach possible, state unchanged" (ignoring is always permitted); `migrateOut` refused for a registry member is not exercised (no member is a registry) |
| S5-F User Interaction | `Runs/UserInteraction.lean` | 27 | a question pending over several activations and resolved later; a direct and a delegated response; a wrong responder refused; a duplicate answered with the recorded resolution; an unauthorized user cannot see a resolved result (`non_observer_not_visible`); a response for a request a restore dropped refused | `Visible` is computed on committed data (observation is an External API read, not a commit) |
| S5-G Agentic and external | `Runs/Agentic.lean`, `Runs/ExternalAuthorization.lean`, `Runs/AgenticResources.lean`, `Runs/AgenticFiles.lean` | 26; 34; 24 | a pure Agent with keyed inferences to a Model Provider and a call to a native Tool, a second inference on the results, Worker replacement; A1–A2, A3 key uniqueness, Pu1, T0–T3 throughout; a non-pure Agent fails Pu1; external authorization (consent flow, incomplete flow, wrong resource, authenticated user without `Allow`, invalid credential) on a concrete Auth Service instance, `Auth.Sound`; the Agent binds the Model Provider once through a standard registry (`resolved_once`) and makes three inferences over the binding, each on the previous result (invocations of one long-lived Model service, not provisionings); it reads a Skill through the Workspace file interface within scope (W0–W3 throughout) and uses a Sandbox and an MCP adapter (described instances, `described_sound`) | the binding, files and native Tool parts are three runs from separate configurations, not one chained run; in the files run the Agent reaches the services through initial ends; the Auth Service is checked on its SEL18 relations, not as an executor in a run (its T0–T3 are the generic Tool witness's, exercised on S5-G and S5-H); Workspace refusal, narrowing and attach are not exercised (W0–W3 hold throughout); $H_{\mathrm{MCP}}$, $H_{\mathrm{ops}}$ and Sandbox isolation are external |
| S5-H Recovery and confinement | `Runs/Recovery.lean`, `Runs/Confinement.lean` | 24; 9 | a Tool commit that fails after its external call (no committed result, no claim about the external effect); a keyed retry returns the receipt; same key with a different request ignored; a restore and declared uncertainty (T3); SEL-21 applied to a segment with every hypothesis checked: the second Session holds no protected end; a transfer to an intermediary outside `H` falsifies the transfer hypothesis exactly at its commit (`transfer_hypothesis_fails`, `step_clauses_hold_elsewhere`, `protected_end_leaves`) | the confinement run's executors run no program (SEL-21 does not depend on programs); Sessions are represented by their executors |


#### SEL13.7.2a Interface realization (after the approval of revision 5)

Closing the interface realization gaps named in the approval review, with existing witnesses, contracts and proofs; no new SEL definition, no general proof, no concrete external implementation:

| Gap | Lean | Realized | Not covered |
|---|---|---|---|
| Registry `create` (SEL17.2) | `Witness/StandardRegistry.lean` (`CreateTransition`, `slotFill_create`), `StandardRegistryCore.lean` (`create_effect` through Core's `GenericRegistry.create_effect`; the addition assignment gives a Create its spawn; X1 for the Create answer); `Runs/RegistryCreate.lean` (7 transitions) | an admin client's `create(svc, model)` spawns the child with typed initial data, registers `svc` with its spawn end and description, answers `ok`; a second `create(svc, ·)` is refused, nothing spawned, table unchanged (`created`, `duplicate_refused`); P-1, S-1 including the created child, and Core's contract R with the standard registry contract throughout (`registry_joint_contract_throughout`, the first run applying `joint_contract_throughout`) | E1 Create (with an environment); a Create with grants; a later lookup of the created child (lookup is shown in S5-B) |
| Auth → MCP credential flow (SEL18, SEL21) | `Runs/CredentialFlow.lean` (27 transitions), the Auth Service and MCP adapter as the Tool witness instances | `acquireCredential` gives `pending(7)`; `resolveAuthorization(7)` gives the credential reference after the external completion; the client calls the MCP adapter with it and records the result; the same reference for another resource is not accepted, nothing recorded or written (`pending_then_credential`, `credential_used`, `mcp_result_received`, `wrong_resource_not_accepted`, `wrong_resource_not_recorded`); T0–T3 for both throughout, `Auth.Sound`, description soundness | $H_{\mathrm{cred}}$, $H_{\mathrm{MCP}}$, $H_{\mathcal F_T}$, $H_{\mathrm{auth}}$ external; the adapter's acceptance reads the deployment relation, not the Auth Service's record; no OAuth, MCP server or transport modelled |
| Workspace narrowing and attachment (SEL7, W0–W3) | `Runs/WorkspaceScopes.lean` (21 transitions), the Workspace witness | narrowing `{1,2}` to `{1}` by dup across the caller's end; the narrowed end transferred to another executor; a read within `{1}` completes, a read outside stays an intent with no reply; `attach({2})` issues a credential for a scope below the caller's; a narrowing to `{3} ⋢ {1,2}` stays an intent, scope record unchanged; SEL-6 `scope_attenuation` applied with its hypotheses checked (`attenuation_hypotheses`); T0–T3, W0–W3, P-1, S-1 | what a Sandbox reaches with the credential ($H_K$, isolation external); the witness writes no refusal message; the fail-closed case of an end with no scope |
| Model invocation versus provisioning (SEL22) | `Runs/AgenticResources.lean` (comment only) | the specification and the record distinguish keyed invocation of a long-lived service from provisioning per inference; S5-G uses invocation | — |

The registry witness's `wellFormed` takes one more hypothesis, `Prov` admits only typed initial data, and `Observable` a `prov` field (`Prov` agrees on agreeing views): conditions on this witness only, as in Core's Generic Registry, discharged trivially in the runs whose `Prov` is empty. Contract and theorem statements are unchanged.


#### SEL13.7.3 Correspondence corrections made in the final verification

- **SEL13.5** module list corrected to the modules as built (audit finding 7).
- **SEL21 (iii)** is the external Worker hypothesis $H_{\mathrm{ops}}$, not part of description soundness (audit finding 8); `Operations.lean`'s doc comment says the same. `Operations.Sound` is unchanged.
- **SEL12:** SEL-17 is also exercised by the Auth Service instance (`authorized_sound`), SEL-20 by the described instances (`described_sound`); SEL-21 is applied on run S5-H (`Runs/Confinement.lean`). No kind changes.
- **record D16:** the correspondence table stands; Phase B adds `MembersResult` (SEL17.2 `members`), `CoreAnswers` (replacing `CoreSilent`), `TaskResults`/`ResultsGrounded`/`Visible` (SEL2.3 egress) and the User Interaction observation relation (SEL19 `Obs`), as approved in the eighteenth review.

#### SEL13.7.4 Naming

New identifiers in Phase B and the runs follow CLAUDE.md's conventions: predicates and types `UpperCamelCase`, functions `lowerCamelCase`, theorems `snake_case` with `lowerCamelCase` identifiers kept inside. Run-local witness values keep the specification's one-letter symbols (`W`, `WT`, `I`), as local symbols do. The glossary terms are kept (retained history vs trace, restore vs recovery, Worker, commit vs execution). No rename was needed.

#### SEL13.7.5 Limitations

- **External hypotheses** stay hypotheses: $H_{\mathcal F_T}$, $H_{\mathrm{NR}}$, $H_{\mathrm{ops}}$, $H_{\mathrm{MCP}}$, $H_W^{\mathrm{file}}$, $H_{\mathrm{auth}}$, $H_{\mathrm{cred}}$, $H_K$, $H_{\mathrm{pure}}$, $H_{\mathrm{svc}}$ and External API observation. No external service, storage, model, MCP server or human is modelled; SEL-19 has no Lean statement (record D16 finding 2).
- **Composition hypotheses** (retention, EnvKept, the requester's caller discipline, CanonicalNames, InitialNames) are hypotheses of the theorems, discharged on the runs where a theorem is applied, never execution restrictions.
- **Witnesses are representative, not exhaustive** (completion minimality): each standard executor has one witness meeting its contracts; the witnesses' own choices (one transition per commit, FIFO intake, ignoring as the form of refusal, scripted clients and targets in runs) are recorded in their headers and are not SEL requirements.
- **Runs are representative**: one or a few runs per S5 row, from stated configurations; the cases not covered are listed per row in SEL13.7.2 with their reasons.
- **Not proved:** liveness and progress (a read, an answer or a completion happening), physical isolation or secrecy, SEL-A (optional), registry migration (deferred, SEL17.5).


#### SEL13.7.6 Gates

On `docs/sel-spec` after the last run: build succeeds (160 jobs); `Checks.lean` elaborates with 755 axiom reports, none naming an axiom other than `propext` and `Quot.sound`; no `sorry`, `admit` or `axiom`; `leanchecker` exits 0. `git diff v0.1.0` on Foundation, EM, DEM, SEM, CEM and Core (Lean and specifications) is empty. After the interface realization (SEL13.7.2a), on `feature/sel-interface-realization`: build succeeds (163 jobs), 790 axiom reports, none other than `propext` and `Quot.sound`, no gaps, `leanchecker` exits 0; lower models unchanged. The gate script is unchanged. Lean wraps an axiom report over two lines when a name is longer than about 77 characters, which the gate reads line by line; the run of the cycle, `Fwd = ⊥` and delayed-answer cases is therefore named `Runs/Forwarding.lean` (first called `ResolutionLimits`), so every report fits on one line.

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

**Revision 4 draft, second review (SEL-S2, 2026-12-08).** Scoped access comes from the service (initial scope on the handover end, narrowing) and moves by transfer; lookups and grants give service connections only (F16); W2–W3 constrain committed results, $H_{\mathrm{scope}}$ the invocations (F17); listing complete over the table with optional descriptions, and the Session's listing acceptance (F18); $H_A^{\mathrm{act}}$ (F19); $H_A^{\mathrm{step}}$'s read exception (F20); what A1 does not claim (F21); logical, resolved, outstanding and awaitable calls (F22); restore and the call's read (F23); historical, retained and active provenance (F24); SEL-9 with the Core statements' exact hypotheses (F25); $\operatorname{init}_\tau(\mathit{def},N)$ and `InitLinked` (F26); one effect class per Tool kept (F27). SEL-1, SEL-3, SEL-5 statements made precise (`TableGranted` in H1; ending commits; empty histories).

**Revision 4 draft, final corrections (SEL-S2 final, 2026-12-08).** Fundamental boundary in SEL0; scope compatibility of $\sqsubseteq$ with $\operatorname{within}$ and operation-level attenuation, SEL-6 item 5 (F28); resource separation by provider configuration, not names (F29); SEL10's Worker disciplines made optional patterns $P_{\mathrm{step}}$, $P_{\mathrm{act}}$, release when idle, including before the first commit and without rest for external input (CEM K4) (F30, F31); S2 no longer claims no right while calls are awaitable (F31); narrowing as a Tool result, atomic with its dup, repeated replies versus current ownership (F32); SEL-8's external chain $H_K$ + SEL-4 + Workspace conformance, then $H_W$, $H_S$ (F33); SEL-10 item 1 as a Lean theorem (F34); S1–S3 as acceptance criteria (F35); scoped Workspace access never by grant (F36).

**Approval (2026-12-08).** Revision 4 approved by the user with the final corrections F28–F36, after a check that no Foundations, EM, DEM, SEM, CEM or Core source changed since v0.1.0. Notes for the formalization: SEL-10 item 1 is a general CEM property and is not read as separating all Agent work from activations; external and Worker hypotheses never become Engine state or transitions; the optional patterns are not conditions of any Agent witness, and a loop Agent witness shows it.

**Closing notes (2026-12-08, review of `8f58133`).** SEL-10 item 1 restated in multiset terms (observable write, earliest write) since G5 does not identify which equal write a read consumed; W1's predicate distinguishes introduction from repeated replies; L5 adds non-interference, realizability and optionality checks. No further Markdown revision unless a proof finds a counterexample.

**Section map, revision 3 → revision 4:** SEL0–SEL5 unchanged; SEL6 (theorems) → SEL12; SEL7 (formalization) → SEL13; SEL8 (Example System) → SEL14; SEL9 (records) → SEL15. New: SEL6 Discovery, SEL7 Workspace, SEL8 Attachment and Sandbox, SEL9 Configured provisioning, SEL10 Execution discipline, SEL11 Standard configuration and derived functionality.

**Revision 5 (approved 2026-12-09).** Proposal revisions 1–4 and the draft's three rounds after the fifth to seventh reviews; L1 definitions and statements (eighth and ninth reviews), L2 proofs (tenth and eleventh reviews), L3 witnesses and stage 7 proof closure (twelfth to sixteenth reviews), the interface audit and Phase B (seventeenth and eighteenth reviews), and the final verification (S5-A–S5-H, correspondence, naming, gates). Every correction and decision is recorded in the draft (record D15–D18) and the interface audit (§12). Approved by the user on 2026-12-09, after a check that no Foundations, EM, DEM, SEM, CEM or Core source changed since v0.1.0.

**Section map, revision 5 draft → this document:** D1 → SEL0 (revision 5 amendments); D2 → SEL16; D3 → SEL17; D4 → SEL2; D5 → SEL18; D6 → SEL19; D7 → SEL20; D8 → SEL21; D9 → SEL22; D10 → SEL23; D11 → SEL12 (revision 5 theorems); D13 → SEL13.5; D14 → SEL13.6; D18 → SEL13.7. D0, D12, D15, D16 and D17 stay in the draft as the record. Lean comments citing "revision 5 draft D*n*" refer to the draft's numbering.
