# Entelia-SEL (Standard Executor Library)

Standard functionality over Entelia-Core ([`core.md`](core.md)) and the CEM ([`cem.md`](cem.md)), both used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md). The Example System is a separate design document, [`example-system.md`](example-system.md), outside SEL's completion. Lean: `lean/Entelia/SEL/` (namespace `Entelia.SEL`).

Items marked **(derived)** add no definition: they show how Core and CEM semantics give the result. Core's definitions, contracts and theorem statements are used unchanged; nothing here changes them. A definition that SEL adds ends with four answers: why it is necessary, why it belongs to SEL, why it is not derived, and what it excludes.

## SEL0. Purpose, scope and boundary

**Purpose.** Core makes arbitrary executors interoperable and composable; it knows no users and no external functionality beyond the general form $\mathcal B_\tau[\mathcal F]$ (`core.md` C3.7). **SEL fixes the few common meanings by which independently developed external functionality (identity providers, agent harnesses, tools) becomes part of an Entelia system and interoperates there:**
- which external user a set of executors acts for, and with which access;
- how a caller asks an executor backed by external functionality for a result, and what a reply it reads means;
- how a client finds what its environment offers, and how shared external resources (workspaces, sandboxes) are reached within a scope;
- how standard executors are created with their initial state and environment, and how their work survives the loss of an activation;
- what such an executor guarantees about its committed state and its external effects under Worker failure and restore.

SEL standardizes contracts, not implementations. Reasoning, tool algorithms, protocols such as MCP, authentication protocols, storage and models are external (C3.7).

**Principle.** The Execution Machine defines how programs execute safely; Core defines how general programs compose; SEL defines which standard programs and interoperability contracts a real system is built from. For each standard program SEL fixes:
- its initial data;
- its accepted requests, $\operatorname{Acc}(\Lambda,m)$;
- its committed effect, $\operatorname{Effect}(\Lambda,m,\mathit{cm})$;
- the meaning of its results, $\operatorname{Result}(\mathit{cm},r)$;
- the capabilities it supplies;
- its external-implementation hypotheses.

Serialization, transport, SDKs, Worker placement and Worker strategy are not fixed. SEL defines only what Core does not derive and independent programs need to agree on (minimality). SEL does not become another Core: no new composition relation where Core's suffices.

**Criterion for a standard executor or contract.** It belongs to SEL only if independently developed programs must agree on it to interoperate and Core does not already give it. Otherwise it belongs to the Example System or to a developer. Overview §1.2's executor test applies to standard executors. Not being an SEL type says nothing about how a feature is implemented: a Workspace or a Workflow may be an ordinary executor with its own state and lifecycle.

**Fundamental boundary.** The execution model and execution contract of Entelia are complete through Entelia-Core. SEL is a library of ordinary programs and interoperability contracts, realizable entirely through the existing Worker interfaces and legal executions. SEL does not extend the machine state; add operations or transitions; change execution rights, acquisition, release, revocation or commit applicability; change journal, replay, restore, identity, ownership or communication; require the Engine to recognize SEL types, messages, roles or policies; restrict the execution of any Core-conforming program; or impose a scheduling or activation strategy or an Agent architecture without an established interoperability requirement. Formally, an SEL program relation selects among legal executions, $\mathcal B_\tau^{\mathrm{SEL}}\subseteq\mathcal L_\tau^{\mathrm{Core}}$, and the Engine's legal executions are the same with SEL installed, partly used, replaced or absent. **SEL conformance is a condition for a standard program's guarantees, never for execution.** Optional execution patterns (step-local computation, independent service execution, release when idle, SEL17) are described and used under their own hypotheses; they are not requirements. Every SEL theorem uses the unchanged definitions and results of Core and the models below it.

**What SEL adds.** No machine state, operation, transition, right, executor kind, authority model, external-world model or effect framework. Every SEL executor is an ordinary executor a developer could write with the SDK.

**Scope.** Interfaces (SEL1); external authorization (SEL2); the call protocol (SEL3); Tool (SEL4); the standard environment (SEL5); configured provisioning (SEL6); Session and the User executor (SEL7); discovery (SEL8); Auth Service (SEL9); User Interaction (SEL10); Workspace (SEL11) and attachment and Sandbox (SEL12); Agent (SEL13) and the pure standard Agent (SEL14); external functionality with MCP as the first adapter and the Workspace file interface (SEL15); Model and Tool patterns (SEL16); optional execution patterns (SEL17); the standard configuration (SEL18); confinement (SEL19).

**Excluded:**
- A2A, ACP and other external protocols;
- registry migration: outside the scope of SEL. SEL does not standardize it; the execution machine does not forbid it, and the standard member migration contract (SEL5.5) still excludes registries;
- a universal acyclicity invariant;
- global hierarchy management;
- revocation of distributed capabilities;
- exactly-once guarantees across abandoned histories;
- Engine state, primitives, execution restrictions, mandatory activation strategies and control-plane mechanisms.

**Completion criterion.** SEL is complete when:
- **definitions:** the standard programs and contracts of SEL1–SEL19 are defined (SEL16 and SEL18 are derived) and individually correct and realizable;
- **theorems:** SEL20, each under its stated hypotheses; properties following directly from Core, CEM or the lower models are recorded with their derivations, with no new Lean;
- **realizability:** conforming programs exist (witnesses, SEL21.3), and representative compositional runs (SEL22) exercise the compositions users make of them, from authenticated ingress to observed result, including the negative cases of SEL22.1, with the witnesses' contracts, the program hypotheses of the general theorems, holding throughout.

The runs are minimal non-vacuity witnesses, not tests of every implementation. Completeness of SEL is not completeness of the Example System. What the contracts permit (session ending, reconfiguration, further services) is general semantics, not witness functionality.

**Common setting of every statement below.** A CEM run $tr$ (Core's `RunHypotheses`) with canonical names (`CanonicalNamesAll`) and empty payloads in $M_0$ (G5's hypothesis). $J_t$ is the journal at trace index $t$; $\mathcal H_x(t)$ is the retained history of executor $x$ at $t$ (`retainedHistory`), restores included. Retained histories are linked from creation data (`retained_linked`). A program **conforms** when the commits of its retained history are in its program relation $\mathcal B_\tau[\mathcal F]$ (SEM S3), which for external functionality is a hypothesis on its Worker (C3.7). $o_t$ is endpoint ownership at state $t$; $\mathsf{reg}$, `RegistryRef`, E0–E3, R-1–R-5, X1, X2, P, V-1/V-2, G3 and G5 are Core's and the CEM's (`core.md` C4–C7, `cem.md`).

**Two Foundation facts used throughout.**
- **(F1)** In one step, only endpoints the acting executor owns change owner. Transfer (Rule 5.6) moves one owned endpoint; spawn and dup (Rules 5.4, 5.5) create new channels; reduction (Rule 4.14) removes a channel whose two ends one executor owns.
- **(F2)** By G5 (`write_owner`), the writer through $p$ is $p$'s owner at the write, so a message read through $q$ was written by the owner of $\bar q$ at its write.

## SEL1. Interfaces

| Interface | Users | Role | Status |
|---|---|---|---|
| External API (engine side) | external users and applications | authenticated input to a logical executor, observation of committed results | CEM K4: addresses executors, never Workers; the outside world owns no endpoint |
| Engine Control API | Workers, legitimate operators | acquire, observe, commit, release, revoke, restore | CEM K4, unchanged |
| Worker Effect Interface | Worker implementations | external APIs, models, files, runtimes | outside the model (SEM S6) |
| Worker Observation API | operations tools | telemetry, diagnostics | outside the model |

**Implementation hypotheses** ($H_{\mathrm{if}}$): the Worker Effect and Observation interfaces change no logical state outside a commit, give application users no activation control, and bypass no logical authorization.

**External input path.** All steps are existing mechanisms:
1. external request $(\text{target},\text{operation},\text{key},\text{input},\text{credential})$ to a **User executor** (SEL7.3) through the External API;
2. authentication, authorization and binding to the executor's principal (SEL7.3);
3. the input is committed by the User executor's Worker (K4 ingress);
4. target resolution through endpoints the User executor holds, or through `lookup` and `resolve` (SEL5);
5. an ordinary channel write;
6. the target reads it, if it runs.

Delivery is stated in SEL-15.

## SEL2. External authorization

The Auth Service and credential mediation (SEL9) build on these relations, unchanged; the User executor's principal binding is SEL7.3.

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

- **Why necessary.** Per-user environments of different authority are the established goal (`core.md` C0 levels table); authority decided outside Entelia must reach executors checkably. The predicate makes an invalid credential unacceptable, and separates what X1 gives (answers) from what must be a program obligation (unanswered effects).
- **Why SEL.** Core knows no users; `core.md` C3.4 assigns identity, credentials and access control to SEL.
- **Why not derived.** $\operatorname{Auth}$, $\operatorname{Allow}$ are external inputs; the effect contract is a new program obligation.
- **What it excludes.** An Entelia authentication system, role model, policy language or Auth executor; authority attached to messages rather than to verified credentials or held endpoints; time-varying policies inside the model (a policy change is outside a run's fixed relations; revocation is not claimed); a general isolation theorem (isolation is computed on runs, SEL22.2).

## SEL3. The call protocol and keyed grounding

**Requirement.** Agents, tools and their callers are developed independently. A caller must be able to ask a service for a result and know which of its calls a reply answers. Payloads are unordered (`core.md` C3.2).

**Why not Core's answer function.** Core's $\operatorname{ans}:\mathrm{Msg}\rightharpoonup\mathrm{Msg}\times\mathrm{Outcome}$ is stateless, and its outcome carries endpoints. A reply carrying only a key and a result determines its call only relative to a history. SEL therefore defines the association itself, relative to the retained history of the service end, and does not instantiate $\operatorname{ans}$.

**Messages.** One shared pair of classes, fixed once by the protocol (like $\mathsf{Stop}$, `core.md` C3.5):
- $\mathsf{call}(\kappa,q)$, written through the caller's end $c$;
- $\mathsf{reply}(\kappa,\mathit{out})$, written through the service's end $\bar c$, with $\mathit{out}\in\{\mathsf{ok}(r),\mathsf{uncertain}\}$.

$\kappa$ is the caller's key. A request $q$ may carry a credential, with $\operatorname{cred}$ and $\operatorname{dec}$ as in SEL2.

**Keyed grounding** (the service-side contract, parameterized by an acceptance policy $\operatorname{Acc}$ and a result relation $\operatorname{RS}(\kappa,q,r,\mathit{cm})$ on a key, a request, a result and a committed execution). $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS},h)$ holds of a retained history $h$ iff for every write occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $\bar c$ in commit $h_k$:

$$\exists\,q,\ \text{a read occurrence of }\mathsf{call}(\kappa,q)\text{ through }\bar c\text{ in }h_{k'},\ k'\le k,\ \text{with }\operatorname{Acc}(\Lambda,\bar c,q)\text{ on the view }\Lambda\text{ at that read},\ \text{and}\ \operatorname{RS}(\kappa,q,r,h_k).$$

It constrains ok-replies only, like X1; $\mathsf{uncertain}$ is constrained by T3 (SEL4). Occurrences are message occurrences (`MessageOccurrence`).

**Release.** A caller may release a key: a message the protocol classes as releasing $\kappa$ (Lean `Call.Release`), written through $c$, says that the caller needs no further answer for $\kappa$. A service that honours releases keeps the released keys of each end; it may then remove a released key's settled result, and it never records a released key as a new request: a delayed or duplicate call with that key starts no new invocation (SEL4 T0, SEL-3 item 6), and a key has at most one result, never changed, only removed (SEL-3 items 1–2). An $\mathsf{intent}$ recorded before the release may still complete: that ends an existing invocation, not a new one. Whether an external effect is performed again is not a consequence of release; it is the external hypotheses' ($H_{\mathcal F_T}$, $H_{\mathrm{NR}}$). Keys are general. With ordered keys, a realization may keep the released keys of each end as one bound, every key below it released (`Tool.ReleaseBound`); T0 then makes the bound nondecreasing while the end's channel is open (`releaseBound_monotone`), and it passes a key only in a commit that reads a release of that key (`releaseBound_grounded`). A User executor's retired keys likewise (`UserExecutor.RetireBound`, `retireBound_monotone`). A service is not obliged to honour releases.

**Caller discipline (key uniqueness).** The hypothesis SEL-4 uses is about the journal, not about the caller's intentions: every write occurrence of a call with key $\kappa$ through $c$ in the journal carries the same request $q$. A caller ensures it by never reusing a key on a channel; one channel per call (by $\mathsf{dup}$) is the special case of one key.

- **Why necessary.** Without a shared encoding and a stated association, independently written callers and services cannot pair replies with calls.
- **Why SEL.** Core removed request–result association (`core.md` C3.4) because its own roles do not need it.
- **Why not derived.** Core fixes only X1's stateless shape and $\mathsf{Stop}$.
- **What it excludes.** Ordering, sessions, streaming or schemas in the protocol; a global request identifier; any obligation to answer; tool or model APIs (adapters inside implementations).

## SEL4. Tool

**Purpose.** An executor offering a function supplied by an external implementation: a library, an HTTP API, a shell command, an MCP server, a model, a sandbox, a human. These are Tool instances with different $\mathcal F_T$, not types.

**External semantics.** $\mathcal F_T\subseteq S_T\times Q_T\times S_T\times R_T$, and an effect class with its assumption $H_{\mathcal F_T}$:

| Class | $H_{\mathcal F_T}$ |
|---|---|
| read-only | an invocation has no external effect |
| idempotent | repeating an invocation gives the same effect as once |
| deduplicated | the implementation performs at most one effect per key it is given |
| non-repeatable | none |

A Tool has one effect class (`Tool.effectClass`). A service whose operations differ in class takes the most demanding one: a Workspace service with non-repeatable writes records an intent before each read too, and a read interrupted by a Worker failure is answered $\mathsf{uncertain}$ and repeated by the caller under a new key. This costs commits, not a guarantee; per-request classes are not required.

**State.** $s\in S_T$, a record $\mathit{rec}:P_E\times\kappa\rightharpoonup\{\mathsf{intent}(q),\mathsf{done}(q,r)\}$, empty in $\operatorname{Init}$, and the released keys $\mathit{rel}\subseteq P_E\times\kappa$ (SEL3), all read from committed data.

**Normal path.** Read $\mathsf{call}(\kappa,q)$ through $\bar c$; invoke the implementation in Compute; commit $s'$ and $\mathit{rec}(\bar c,\kappa)=\mathsf{done}(q,r)$ with $(s,q,s',r)\in\mathcal F_T$, and write $\mathsf{reply}(\kappa,\mathsf{ok}(r))$, in one commit. For the non-repeatable class, a separate earlier commit records $\mathsf{intent}(q)$ first.

**Contract** (on every commit of the Tool, with view state $(s,\mathit{rec})$ and final state $(s',\mathit{rec}')$):
- **(T0) Record retention.** An entry $\mathsf{done}(q,r)$ is kept unchanged, or removed when $(\bar c,\kappa)\in\mathit{rel}'$ or once $\bar c$'s channel is closed, by this commit or an earlier one of the retained history (`ClosedBy`, from `ClosesChannel`: one of its local steps is $\mathsf{close}$ of that channel's name, and no earlier step of the commit allocates that name, so the realized close is of $\bar c$'s actual channel, `close_realized_actual`; no program is required to use canonical names); when the removal happens after the close is the Tool's choice; an entry $\mathsf{intent}(q)$ is kept or becomes $\mathsf{done}(q,r)$ for the same $q$, and is never removed: neither a release nor a close ends the responsibility for an unsettled invocation. A released key stays released while $\bar c$'s channel is open; once it is closed, the released keys of $\bar c$ may be dropped. A key becomes released only in a commit that reads a release of $\kappa$ through $\bar c$. A new entry for $(\bar c,\kappa)$ with request $q$ requires that no earlier commit of the retained history closed $\bar c$'s channel, $(\bar c,\kappa)$ unreleased in the view and at the end, and a read of $\mathsf{call}(\kappa,q)$ through $\bar c$ in that commit or an earlier one of the retained history. The first requirement is what makes reclaiming a closed end safe: T0 lets a call read in one commit be recorded in a later one, so without it a call read before the close could be recorded after its released keys were dropped, and run again. A Tool that honours no release and closes no channel keeps every entry.
- **(T1) Grounded replies.** $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS}_T,h)$ for every service end $\bar c$, with $\operatorname{RS}_T(\kappa,q,r,\mathit{cm})$: the final record of $\mathit{cm}$ has $\mathit{rec}(\bar c,\kappa)=\mathsf{done}(q,r)$. A reply may be repeated in a later commit, always with the recorded $r$.
- **(T2) Result introduction.** A commit changes $\mathit{rec}(\bar c,\kappa)$ to $\mathsf{done}(q,r)$ only if $\mathit{rec}(\bar c,\kappa)$ is not $\mathsf{done}$ in its view, $(s,q,s',r)\in\mathcal F_T$ for its state change, and, for the non-repeatable class, $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$ in its view.
- **(T3) Uncertain only when uncertain.** $\mathsf{reply}(\kappa,\mathsf{uncertain})$ through $\bar c$ only if, in the view, $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$ for some $q$.

T0 is what T2 alone lacked: without it, $\mathsf{intent};\mathsf{done}(r_1);\text{delete};\mathsf{done}(r_2)$ would conform. A removal is allowed only for a released key or a closed end, which take no new entry, so the sequence still does not conform. Uniqueness of the current map's entry is a fact about one state; SEL-3 is uniqueness over the retained history, which needs T0.

**Non-repeatable invocation (implementation hypothesis $H_{\mathrm{NR}}$).** A view with $\mathsf{intent}(q)$ and no $\mathsf{done}$ arises both on the normal path, right after the intent commit, and in recovery by a replacement Worker. The state cannot tell them apart, and SEL does not make it: the distinction is the Worker's own knowledge of its activation (DEM: $\mathsf{acquire};\mathsf{commit}_1;\dots;\mathsf{commit}_n$, ended by release, terminating commit, revoke or restore). $H_{\mathrm{NR}}$, a hypothesis on the Tool's Workers:
1. A Worker invokes the implementation for $(\bar c,\kappa)$ only in the activation whose commit **introduced** the entry: the commit whose view has no entry for $(\bar c,\kappa)$ and whose final record has $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$. It invokes in a local execution of that activation after that commit. A commit that only keeps an existing intent does not qualify its activation.
2. It does so at most once per introducing commit.
3. A Worker whose activation has ended starts no invocation. An invocation already under way when the activation ends is the one of item 2.
4. Any other execution that finds $\mathsf{intent}$ without $\mathsf{done}$ does not invoke. It may answer $\mathsf{uncertain}$ (T3) or leave the entry.

The DEM gives what the done commit needs: a commit under a held right is applicable (D-T at the DEM). If the right was revoked after the invocation, the done commit is rejected and the replacement finds the intent. No new operation, right, lease or external-world model is added: $H_{\mathrm{NR}}$ is about when a Worker calls out, like VerifiedAuth.

- **Why necessary.** The established requirement (overview §1.2, Tool) is the relation between a tool's external effects and its logical execution under Worker failure and restore; callers can rely on it only as a contract with stated hypotheses. A long-lived Tool's record grows with every key; the release lets it remove settled results its callers no longer need without executing their keys again.
- **Why SEL.** Tool-specific (`core.md` C3.7).
- **Why not derived.** Core gives atomic commits and replayed state, not a record discipline tying an external call to committed state.
- **What it excludes.** An effect log or external-world model; retries, timeouts, compensation; removing an $\mathsf{intent}$, or a result whose key is not released and whose end is not closed (either voids SEL-3 for the key); Model, MCP and human interaction as standard types (they are Tool instances, SEL18). Workspace services and Sandboxes are Tools with the additional contracts of SEL11 and SEL12, not types.

## SEL5. The standard environment

### SEL5.1 Parent and membership are Core's environment relation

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

### SEL5.2 The standard registry program

One program: Core's Generic Registry, which is also describing (SEL8), with the following parameters and protocols. No other registry type exists.

**State (in data).**
- $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, with Core's R-1 and R-3; several names may map to one endpoint (aliases);
- descriptions $\Delta$ with $\operatorname{dom}\Delta\subseteq\operatorname{dom}D$;
- admin ends $\mathit{Mgmt}\subseteq O_r$;
- member records $M_r\subseteq O_r$ (SEL5.4);
- outstanding forwards $F$ (SEL5.3);
- migration offers and consents (SEL5.5).

**Policies (parameters).**
- $\operatorname{Allow}$ for lookup, resolve and list;
- the forwarding policy $\operatorname{Fwd}(\Lambda,\rho,n)$, the delegation condition (SEL5.3);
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
| `resolve(n, k)` | per $\operatorname{Allow}$ | SEL5.3 | endpoint / refused / not found |
| `list(φ)` | per $\operatorname{Allow}$ | none | listing sound and complete over $D$, $\Delta$ (SEL8, listing contract D1) |
| `members` | $\rho\in\mathit{Mgmt}$ | none | $M_r$ |
| `grantAdmin` | $\rho\in\mathit{Mgmt}$ | dup across $\rho$: a new channel with $e$ to $o(\bar\rho)$ and $\bar e$ to $r$ (Rule 5.5); $\bar e$ added to $\mathit{Mgmt}$ | ok, naming $e$ |
| `migrateOut(a, …)` | $\rho\in\mathit{Mgmt}$ | starts SEL5.5 | SEL5.5 |
| `offer`, `consent`, `moved` | per $\operatorname{MigAllow}$ (SEL5.5) | SEL5.5 | SEL5.5 |

**Admin ends are the registry's own ends.** The requester holds $e$ with $o(e)=a$ and $o(\bar e)=r$; the registry records $\bar e\in\mathit{Mgmt}_r$. Requests $a$ writes through $e$ are read by $r$ through $\bar e$, so the test is "read through an end in $\mathit{Mgmt}$".

**Admin authority is a policy, not a reserved-endpoint test.** Reserved endpoints ($\mathrm{Res}$, R-3) may not be table entries, but requests may arrive through them. For example, Root's administrator resolves through $e_0^-$ if Root's $\operatorname{Allow}$ admits it. $\mathit{Mgmt}$ decides management; $\operatorname{Allow}$ decides access. **A connection between two registries confers no migration authority:** only $\operatorname{MigAllow}$ does.

**Effect obligation.** Every change of $D$, $\Delta$, $\mathit{Mgmt}$ or $M_r$ is one of:
- the effect of an accepted request in the same commit;
- an enumerated **maintenance effect**:
  - (m1) removing an entry, record or admin end whose endpoint the registry does not own at the end of the commit;
  - (m2) removing a member record whose member's `leave` notice it read through that record's end (SEL5.4);
  - (m3) the removals of a migration's Detach (SEL5.5).

No other change is allowed, so maintenance cannot bypass the admin policy.

**SEL-14 (admin authority provenance).** For a conforming registry $r$, every end in $\mathit{Mgmt}_r$ at every state of a retained history is either:
- an initial admin end; or
- the registry's end $\bar e$ of a channel created by `grantAdmin` in a commit that read that request through an end then in $\mathit{Mgmt}_r$.

Ends $r$ hands out by lookup, resolve, provisioning grants or `grantAdmin`'s requester side are never added to $\mathit{Mgmt}_r$ by any other effect.

### SEL5.3 Hierarchical resolution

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

  Its keys are those it read (the requester's and each forward's). No uniqueness of the endpoint across answers is assumed: provenance is keyed.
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

### SEL5.4 Member record

The registry's committed representation of members, **not** a definition of membership (SEL5.1).

- **Member side** (contract of the standard programs that use a registry, under their own $\operatorname{EnvKept}$):
  - after acceptance, a member writes `member` notices only through its environment endpoint $d_a$;
  - it writes `leave` before it gives up $d_a$ or changes its RegistryRef.
- **Registry side:** $\bar d\in M_r$ is added only:
  - (i) in a commit that reads a `member` notice through $\bar d$; or
  - (ii) in an Attach grounded in a migration (SEL5.5).

  $\bar d$ is removed by (m1), by (m2), or by Detach (m3).

**SEL-12 (record soundness).** Let $\bar d\in M_r$ at $t$, added by (i) at $t_0\le t$, with writer $w$ of the notice. Hypotheses:
- $w$ conforms;
- $\operatorname{EnvKept}(w,d,[t_0,t])$;
- $r$ owns $\bar d$ throughout $[t_0,t]$;
- $w$ wrote no `leave` that $r$ read in $[t_0,t]$.

Then $\operatorname{parent}_t(w)=r$. Proof sketch:
- by F2, $w$ owned $d$ at the notice;
- by $w$'s contract, $w$'s RegistryRef was $\mathsf{Endpoint}(d)$;
- the hypotheses keep both until $t$, so $\operatorname{parent}_t(w)=r$ (structural, SEL5.1).

For records added by (ii), SEL-13 (d) gives the same conclusion. In Lean, `MemberRecordGrounding` states the grounding: the record was added by an Attach, or by a `member` notice whose writer, under the hypotheses above, has $r$ as parent. The soundness for both cases is the derivation above, with SEL-13 (d) and the source's soundness for the Attach case.

Without these hypotheses the record may be stale. That is stated, not excluded.

### SEL5.5 Member migration (registry migration outside the scope of SEL)

Member $a$ moves from $R_1$ to $R_2$ by transfer of $\bar e:=\bar d_a$, owned by $R_1$. $a$'s endpoint, data and other channels are not touched. **$a$ is an executor that does not run the standard registry:** registry migration is outside the scope of SEL (SEL0), and in this standard contract $R_1$ refuses `migrateOut` for an end whose description or record marks it as a registry's.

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

### SEL5.6 Acyclicity (optional composition property)

Not a universal invariant. **SEL-A (optional).** Over a run segment $[t_0,t_1]$, assume:
- the parent relation is acyclic at $t_0$;
- at every commit that changes it, the new edge $a\to R$ is created by acceptance (adoption) or by a migration Detach+Transfer, and $R\notin\{a\}\cup\operatorname{Desc}_t(a)$ at that commit;
- no other step in the segment changes a parent edge. That includes giving up $d_a$, changing ownership of $\bar d_a$ outside a migration, and restore to a state outside the segment.

Then the parent relation is acyclic at every state of the segment.

Serialization of migrations alone does not give the hypothesis. Pending executors may act before acceptance (C6.1), so adoption is covered by the same hypothesis and is not exempt. Resolution is safe without SEL-A (SEL-11 (a)).

## SEL6. Configured provisioning

**Requirement.** Every standard executor is created with its initial state and resources; one provider may create several types.

**Policy shape.** For the Generic Provider (`core.md` C4.1), one shape, not a provider kind per executor:

$$\operatorname{Prov}_{\mathrm{cfg}}[\mathcal T,\operatorname{init},\operatorname{Ok}](\Lambda,\rho,m,v,G)\iff \exists\,\tau\in\mathcal T,\ \mathit{def},\ N.\ m=\mathsf{prov}(\tau,\mathit{def})\ \wedge\ \operatorname{Ok}(\Lambda,\tau,\mathit{def},G)\ \wedge\ v=\operatorname{init}_\tau(\mathit{def},N).$$

$N=(\bar e,\vec f,h)$ stands for the child's own initial ends: its spawn end, its access ends (one per $k\in G$, in order) and its handover end if any, the arguments Core's environment clause receives (`EnvironmentClause`). $\operatorname{init}_\tau(\mathit{def},N)$ is a typed initial state of $\tau$ that may name these ends: $\mathsf{Pending}(h)$ under E3, a Workspace service's initial scope $\{h\mapsto\sigma_0\}$ (SEL11). $\operatorname{Prov}(\Lambda,\rho,m,v,G)$ sees the view at the spawn, not the names allocated later in the commit, so it can only require *some* $N$.

**Effect obligation `InitLinked`** (on the configured provider's commits, like `TableGranted` for the Session Provider): every commit that spawns a child for a request $m=\mathsf{prov}(\tau,\mathit{def})$ has `Provider.ProvisioningEffect` with $\operatorname{Prov}_{\mathrm{cfg}}$, and $v=\operatorname{init}_\tau(\mathit{def},N)$ for the child's actual ends: $N=(\bar q,\ (a.\mathrm{childEnd})_{a\in\mathit{acc}},\ \mathit{hand}.\mathrm{childEnd})$. For the environment field under E3 Core's clause already gives the link ($\mathsf{Pending}(h)$ with the actual $h$); `InitLinked` extends it to the rest of the initial state. A configured provider witness checks $\operatorname{Prov}_{\mathrm{cfg}}$ at execution and builds $v$ from the names it allocates, so the existing effect lemmas apply.

$\mathit{def}$ is the requester's definition, $\operatorname{Ok}$ the provider's admission (allowed types and configurations, which of its own endpoints it grants; $G\subseteq O^\Lambda$ by V-2). The environment clause is E3 by default for children that use an environment (Agents, Workflows): the child starts with $\mathsf{Pending}(h)$ and accepts the registry its requester delivers (`core.md` C6.1). A service that needs none (a Workspace service, a Sandbox) has no RegistryRef, which Core's clause allows.

**Agent definition** (what SEL fixes; the rest is $h_0$):

| Field | Where it goes |
|---|---|
| harness | the child's type $\tau$ (one Agent program per harness adapter) |
| instructions, skills, memory | references in $h_0$ (Workspace locations, descriptions); data, no authority |
| model, tools, sandbox, delegation targets | names in its data, looked up or listed in the environment; or endpoints the provider holds and grants (service connections) |
| workspace | scoped access transferred by the requester after the handover (SEL11, the access path); never by grant, which gives only an unscoped connection |
| policy | the environment registry's table and acceptance policy; the provider's $\operatorname{Ok}$ |

A requester's own endpoint reaches the child only by a transfer after the handover (Core C4.2); a provider never grants an endpoint it does not hold. Provisioning (the spawn commit) and environment readiness (the child's acceptance commit) are separate.

- **Why necessary.** Requesters and providers written independently must agree on what a definition produces. `InitLinked`: without it, SEL-9 can say only that the child's data is $\operatorname{init}_\tau(\mathit{def},N)$ for *some* $N$, so not that a Workspace service's root scope is on the end the requester received.
- **Why SEL.** Core leaves $\operatorname{Prov}$ free; the standard definition shape for SEL executors is SEL's.
- **Why not derived.** $\operatorname{Prov}$ is a parameter in Core; `Prov` cannot see allocated names, and Core's environment clause links only the RegistryRef.
- **What it excludes.** Provider kinds per executor; configuration languages; provisioning of external resources atomically with the commit; initial data naming endpoints other than the child's own initial ends.

## SEL7. Session and the User executor

### SEL7.1 Configuration

$$\mathsf{Session}=(R,U,\mathcal P)$$

- $R$ is a standard registry with $\operatorname{RInit}$: table $T$ and $\Delta_T$ for the user's allowed services, and initial admin ends $\mathit{Mgmt}_0$ (SEL7.2).
- $U$ is a User executor bound to principal $u_0$ (SEL7.3), with $\operatorname{parent}(U)=R$, holding an admin end of $R$.
- $\mathcal P$ is the authorization policy: $\operatorname{Auth}$, $\operatorname{Allow}$, and $R$'s $\operatorname{Allow}$ and $\operatorname{Fwd}$.

There is no Session program, kind or proxy. A registry need not have a User executor: internal environments have none.
### SEL7.2 Session Provider and a realizable initialization

A configured provider (SEL6) of standard registries, with a name map $D_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$ and descriptions $\Delta_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Desc}$ (SEL8) in its data, fixed at its creation (its initial capabilities and data, by V-1/V-2, as in Core Run B). Distinct names may map to the same endpoint (aliases).

**Entry.** A session request $m$ carries $\operatorname{cred}(m)=k$ and $\operatorname{dec}(m)=\mathsf{createSession}$. It arrives in one of two ways:
- as **external input** ($\rho=\mathsf{ext}$) on the provider's External API, which the deployment exposes (`cem.md` K4);
- as a **channel request** through $\rho$, for example from a User executor that found the provider by `resolve` in any registry; discovering and binding a Session Provider from an arbitrary registry is the established requirement this path serves. The credential is the principal's, carried by the requester under its own principal binding (SEL7.3) and $H_{\mathrm{cred}}$.

**Allowed names.** For $\operatorname{Auth}(k)=(u,c)$ and a view $\Lambda$:
$$A(u,c,\Lambda)=\{n\in\operatorname{dom}D_{SP}:\ \operatorname{Allow}(u,c,\mathsf{access}(n))\ \wedge\ D_{SP}(n)\in O^{\Lambda}\}.$$

**Policy.** $\operatorname{Prov}_{\mathrm{Session}}(\Lambda,\rho,m,v,G)$ holds iff there are $u,c$ with $\operatorname{Auth}(k)=(u,c)$ and
1. $\operatorname{Allow}(u,c,\mathsf{createSession})$: authentication alone does not grant session creation;
2. $G=\{D_{SP}(n):n\in A(u,c,\Lambda)\}$, as a list without repetition: one grant per distinct endpoint;
3. $v$ decodes to the registry's initial table $T$ with **exactly the names of $A(u,c,\Lambda)$**, each once, and descriptions $\Delta_T=\Delta_{SP}|_{A(u,c,\Lambda)}$. The value of each entry is fixed by the effect obligation below: the table is built per name, $T=\{(n,\ f_{D_{SP}(n)}):\ n\in A(u,c,\Lambda)\}$, where $f_g$ is the child's end of the grant across $g$, under its canonical name;
4. the child is registry data whose environment is E0 ($\mathsf{Self}$), E2 (an endpoint among the provider's granted ends into a registry it holds) or, for a channel request only, E3 ($\mathsf{Pending}(h)$ on the handover end); which endpoint is allowed is Core's environment clause (`ProvisioningEnvironment`). An external request has no requester to deliver E3 (C6.1).

An alias $n'$ with $D_{SP}(n')=D_{SP}(n)$, $n\in A$ and $n'\notin A$ is not in $T$, although the endpoint is granted. Two allowed aliases share one end of the registry.

**Effect obligation (authorized effects).** Every commit of the Session Provider that spawns a child for a session request $m$ has:
- the provisioning effect of C4.2 with $\operatorname{Prov}_{\mathrm{Session}}$ on the view at the spawn (`Provider.ProvisioningEffect`; a handover for a channel request, none for an external request);
- its table linked to the grants: each entry $(n,f)$ has $f=f_{D_{SP}(n)}$, the child's end of the grant across $D_{SP}(n)$ (`TableGranted`). $\operatorname{Prov}(\Lambda,\rho,m,v,G)$ (`core.md` C4.1) sees the view at the spawn, the child's data and the granted endpoints, not the names allocated for the child's ends later in the same commit, so this link is a condition on the commit, not on the policy;
- its first admin authority: the child's initial admin ends are exactly its spawn end, $\mathit{Mgmt}_0=\{e^-\}$ (`AdminInitial`).

The policy decides what may be provisioned; the effect obligation ties the registry's initial table and admin ends to the endpoints actually allocated. Contract P alone does not give this: it constrains only answered requests, and external requests have no answer (`core.md` C4.1). A refused request (invalid credential, not allowed) is dropped.

**Initialization, a sequence of ordinary commits of the Session Provider $SP$:**
1. **Provision $R$** (Core C4.1: external provisioning in Run E's shape, or ordinary provisioning with a handover).
   - Spawn $R$ over a spawn channel $e$: $SP$ keeps $e^+$, $R$ owns $e^-$.
   - $R$'s environment: E0 (then $\operatorname{Fwd}$ never applies), E2, or for a channel request E3, which the requester then delivers by inheritance (its own parent) or substitution.
   - For a channel request, the handover gives the requester $\bar h$, an ordinary (non-admin) endpoint to $R$, with the ok-answer (P).
   - $\operatorname{RInit}$: the table $T$ and $\Delta_T$ of the policy; the forwarding policy $\operatorname{Fwd}_{u,c}$ fixed by the provider's configuration; **$\mathit{Mgmt}_0=\{e^-\}$: the initial admin end is $R$'s own end of the spawn channel.** This is ordinary initial capability supply: the end exists by Rule 5.4, and its far end $e^+$ is the provider's.
2. **Request a User executor** over the provider's configured User Provider endpoint. This is an ordinary channel provisioning request by $SP$, with initial data naming $u_0:=u$ and RegistryRef $\mathsf{Pending}$ (E3). The User Provider hands $U$'s end $g$ to $SP$ (P).
3. **Deliver $U$'s environment** by substitution (E3): $SP$ dups across $e^+$, creating $f$ with $f^+$ at $SP$ and $f^-$ at $R$ (Rule 5.5). It transfers $f^+$ over $g$ to $U$ and writes `env(f⁺)`. Then $\operatorname{reg}(U)=o(f^-)=R$.
4. **Supply the initial admin authority to $U$:** $SP$ transfers $e^+$ over $g$ to $U$. Admin authority **moves**; it is not duplicated. $SP$ keeps no admin end of $R$.
5. **Leave:** $SP$ keeps nothing of the session.
   - **External request:** $SP$ transfers $g$ over itself to $U$ ($p=q$, Remark 5.6a). $U$ then owns both ends and may reduce the channel.
   - **Channel request:** $SP$ transfers $g$ over $\rho$ to the requester, which thereby holds a connection to $U$ (and $\bar h$ to $R$): an authenticated registry and User executor.
6. $U$ accepts its environment.

**Ready:** $U$ is accepted, so $\operatorname{parent}(U)=R$, and owns $e^+$, whose far end $e^-\in\mathit{Mgmt}_R$.

**First authority versus later delegation.** The first admin end is supplied at creation ($\mathit{Mgmt}_0$, SEL-14's first case) and handed on by transfer. `grantAdmin` exists only for later delegation through an existing admin end. The initialization uses neither $\operatorname{Fwd}$ nor $T$, so it is available with $\operatorname{Fwd}=\bot$ and a table without a User Provider. Steps 2–5 may share commits; each commit is legal under Core's step rules, since $SP$ owns $e^+$, $g$ and $f^+$ where it uses them.

**What $\operatorname{Fwd}$ bounds.** SEL-1 bounds the *initial table*. $\operatorname{Fwd}_{u,c}$ bounds what `resolve` at $R$ obtains upstream (SEL-11 (c)). In particular, with $\operatorname{Fwd}=\bot$, the names resolvable through $R$ at a state are those in $D_R$ at that state. $\operatorname{Fwd}$ does **not** bound the environment's whole capability reach. Executors may also hold endpoints by:
- initial capabilities;
- provisioning grants;
- capabilities received from other executors;
- later authorized `register` requests.

Bounding all of that is a confinement statement under SEL-21's hypotheses, not a consequence of $\operatorname{Fwd}$.

- **What it excludes.** A Session type or program with its own contract; a Session Provider that is a registry; mandatory reconfiguration, lifecycle or revocation; name-level control over an endpoint once granted (authority is the endpoint: an executor holding $f_g$ reaches the service whatever name it used; see the limits in SEL20).

### SEL7.3 User executor

The interface through which one external principal uses the system. It is distinct from the User Interaction service (SEL10), which Agents call to ask a person something.

**Principal binding (the gap the existential `Authorized` leaves).** $U$'s data records its principal $u_0$ and recorded delegations $\mathit{Del}$: pairs $(u,\sigma)$, meaning that $u$ may act for $u_0$ within scope $\sigma$. An external input $m$ with $\operatorname{dec}(m)=(s,a,r)$, credential $k=\operatorname{cred}(m)$ and request $q=\operatorname{req}(m)$ is admitted by

$$\operatorname{BoundAuthorized}_{u_0,\mathit{Del}}(m):\iff \exists c,u.\ \operatorname{Auth}(k)=(u,c)\land\operatorname{Allow}(u,c,q)\land\big(u=u_0\lor\exists\sigma.\,(u,\sigma)\in\mathit{Del}\land q\in\sigma\big).$$

It implies SEL2's `Authorized(m)`. Contract:
- **Ingress:** external input $m$ is committed only with $\operatorname{BoundAuthorized}$.
- **Effect correspondence:** the commit's effects are those of action $a$ on target $r$, and on no other target. $r$ is resolved through endpoints $U$ holds, or through `lookup`/`resolve`/admin requests to $R$. Never by name alone.
- **Ingress record (acceptance is not dispatch).** Finding the target may need lookups or resolves, which take several commits. So $U$ keeps a record per key $\kappa$ in scope $(u,U)$, with the discipline of SEL4's record:
  - $\mathsf{Accepted}(q)$: the input was admitted and committed;
  - $\mathsf{Dispatched}(q,\mathit{receipt})$: its dispatch write was made.

  Rules:
  - (I0) **Retention.** $\mathsf{Accepted}(q)$ stays, becomes $\mathsf{Dispatched}(q,\cdot)$ for the same $q$ with its key not retired, or is removed with its key retired: the principal cancelled it. $\mathsf{Dispatched}$ is never changed; it is removed only with its key retired at the end of the commit. A retired key stays retired and takes no new entry. **Retirement is the principal's:** a key becomes retired only in a commit that records an acknowledgement input not recorded in its view (`acknowledged`, the acknowledgements recorded in data; a commit may record several) that acknowledges it (`acknowledges`) and is authorized for the principal, with its delegations, like every admitted input. Which acknowledgements a program keeps (all, the last one, none after use) is its representation. A retired key is never dispatched (`retired_never_dispatched`), so a cancelled request is not executed. Like every admitted input, the acknowledgement's provenance is its authorization: the contract does not trace it to a particular read. A new entry requires the admitted input in that commit. Authorization, the principal, routes and provenance are clauses on admission and dispatch (I1, I4), unaffected by retirement.
  - (I1) **Dispatch from acceptance.** A commit writes a dispatch for $\kappa$ only if it changes $\mathsf{Accepted}(q)$ in its view to $\mathsf{Dispatched}(q,\mathit{receipt})$, and its writes for $\kappa$ are that dispatch. Acceptance and dispatch may be the same commit or different ones.
  - (I2) **Retries.** An input with a recorded key and an equal request writes no dispatch; $U$ exposes the recorded status (accepted, or the receipt). An input with a recorded key and a different request is a conflict and writes nothing. Unkeyed requests are not deduplicated.
  - (I3) **Lookups and resolves** that $U$ needs for a dispatch are keyed calls under SEL3's caller discipline, so delayed answers are matched to their call (SEL-4).
  - (I4) **Principal, delegations, routes.** No commit changes $u_0$. A delegation is added only by an input admitted in that commit whose decision is $\mathsf{delegate}(u,q)$. A route $(r,p)$ is added only from a binding answer, read in that commit, to an outstanding I3 call made for $r$. That the route still reaches $r$'s executor is a composition consequence under retention, not a contract clause.
  - An entry dropped by a restore is outside the guarantee.
- **Egress:** results and events (task results, User Interaction prompts, authorization prompts) are exposed from committed data (an outbox), never from a Worker's memory. A recorded task result is kept, or removed with its key retired; a retired key takes no new result (`ResultsGrounded`, which I0–I4 do not include). Observation through the External API is authorized by the same binding.

Theorems:
- **SEL-2 (restated).** Every committed external input of $U$ satisfies $\operatorname{BoundAuthorized}_{u_0,\mathit{Del}}$. Hence an input with a valid credential of a different principal, without a covering delegation, is never committed. Derived from the contract.
- **SEL-15 (delivery, conditional on a read).** A dispatch for target $r$ is a write $w$ through the endpoint $p$ that $U$ resolved for $r$. Let $b=o(\bar p)$ at $w$. If $b$ owns $\bar p$ from $w$ until some commit that reads $w$'s message occurrence, then that commit is $b$'s (G5 occurrence, F2). Neither that a read happens nor delivery without retention is claimed.
- **SEL-16 (keyed ingress).** In every retained history of $U$ whose commits satisfy I0–I2, starting from the empty record, for every key $\kappa$:
  - (i) **retention:** once $\mathsf{Accepted}(q)$ is recorded, every later record for $\kappa$ is $\mathsf{Accepted}(q)$ or $\mathsf{Dispatched}(q,\cdot)$, or none with $\kappa$ retired; a recorded receipt is never changed, only removed with $\kappa$ retired; an accepted input is dropped only with $\kappa$ retired by the principal's acknowledgement;
  - (ii) **at most one dispatch:** at most one commit writes a dispatch for $\kappa$, namely the commit introducing $\mathsf{Dispatched}$;
  - (iii) **dispatch grounded in acceptance:** that commit's view, or an earlier commit, has $\mathsf{Accepted}(q)$, introduced by a commit that admitted the input;
  - (iv) **retry and conflict:** commits after the introduction write no further dispatch for $\kappa$.

  This is the analogue of SEL-3 for the ingress record. The proof pattern is the same: linkage, I0, and a backward search. A retired key takes no new entry, so (ii) holds across the removal: a dispatch for it would introduce an entry.

## SEL8. Discovery: descriptions and listing

Operation descriptions and description soundness are SEL15; the standard registry's listing is SEL5.2.

**Requirement.** Core's lookup needs a known name (`core.md` C5.1). A client must be able to find what a registry offers, with enough description to choose, before it binds.

**Definitions.**
- A **description** $\delta\in\mathrm{Desc}$ is data attached to a registry entry: kind, interface identifier, text. SEL fixes no schema; interface identifiers and schemas are the SDK's.
- A **describing registry** has, besides its table $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, a description map $\Delta:\mathrm{Name}\rightharpoonup\mathrm{Desc}$, both read from its data. An entry with no description is listed with $\bot$; $\Delta$ outside $\operatorname{dom}D$ is never read. No invariant relates $\operatorname{dom}\Delta$ to $\operatorname{dom}D$.
- **Listing** is a call (SEL3): $\mathsf{call}(\kappa,\mathsf{list}(\varphi))$ with a filter $\varphi\subseteq\mathrm{Name}\times\mathrm{Desc}_\bot$ (a predicate fixed by the protocol), answered by $\mathsf{reply}(\kappa,\mathsf{ok}(L))$ with $L$ a finite list of pairs $(n,\delta)$, $\delta\in\mathrm{Desc}_\bot=\mathrm{Desc}\cup\{\bot\}$. Write $\Delta_\bot(n)$ for $\Delta(n)$ if defined and $\bot$ otherwise.
- **Listing contract (D1).** $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS}_{\mathrm{list}},h)$ for the registry's service ends, where $\operatorname{RS}_{\mathrm{list}}(\kappa,\mathsf{list}(\varphi),L,\mathit{cm})$ holds iff, for the table $D'$ and descriptions $\Delta'$ at the end of $\mathit{cm}$:
  - *sound:* every $(n,\delta)\in L$ has $n\in\operatorname{dom}D'$, $\delta=\Delta'_\bot(n)$ and $\varphi(n,\delta)$;
  - *complete:* every $n\in\operatorname{dom}D'$ with $\varphi(n,\Delta'_\bot(n))$ occurs in $L$.

  The filter ranges over $\mathrm{Name}\times\mathrm{Desc}_\bot$. Completeness is over the table, not over the described names: an undescribed entry is still listed, so a client concludes absence from the table itself.

Discovery is not authorization: a listed name gives no endpoint. Access is the lookup, accepted by the registry's policy, with R-5's effect if it is executed. Listing reveals the matching part of one committed table; a registry that must hide entries from some clients does so by authority structure (separate registries, such as per-user Sessions), not by partial listings.

- **Why necessary.** A client must be able to conclude absence; with soundness alone the empty list conforms and no client can conclude absence.
- **Why SEL.** Registries and clients written independently must agree on it.
- **Why not derived.** Core entries have no descriptions and Core has no enumeration; contract R leaves other messages free, so listing adds to R without changing it.
- **What it excludes.** Search semantics, ranking, schemas, a global directory, freshness across registries, any claim that a listed name can be bound, any requirement that every entry be described.

## SEL9. Auth Service and credential mediation

- **Auth Provider:** a configured provider of Auth Services.
- **Auth Service:** a Tool (T0–T3) whose external function is an IdP, policy engine or credential manager (outside the model).

**Protocol and result relations.** These are keyed grounding with $\operatorname{RS}$ given by SEL2's relations:

| Request | ok-result holds only if |
|---|---|
| `authenticate(k)` | $\operatorname{Auth}(k)=(u,c)$, and the result is $(u,c)$ |
| `authorize(u, c, q)` | $\operatorname{Allow}(u,c,q)$ |
| `validateDelegation(ctx, q)` | $q$ within the scope of the delegation recorded for $ctx$ |
| `acquireCredential(u, r, σ)` | both: (i) the requester presented a credential or delegation context that the service authenticated as $u$ (with claims $c$), or as acting for $u$ within a scope covering $\mathsf{access}(r,\sigma)$; and (ii) $\operatorname{Allow}(u,c,\mathsf{access}(r,\sigma))$, SEL2's relation with $\mathcal Q$'s access decision. The result is a **reference** $\iota$ with $\operatorname{CredentialFor}(\iota,u,r,\sigma)$. An authenticated user has no credential for a resource without (ii) |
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
- A credential $k\in\mathcal K$ carried in a request (SEL2, SEL3) is therefore an **opaque reference** or a token whose appearance in committed data the deployment accepts: for example a short-lived signed token, or a handle only the Auth Service can resolve outside the model. $\operatorname{Auth}$ interprets it. Long-lived secrets and external access tokens stay outside committed data, behind references $\iota$.
- This is a hypothesis about what the deployment puts into $\mathcal K$. The model's relations are unchanged.
- A restore drops references from retained histories but does not revoke external grants.
- An Entelia credential confers no authority on external resources.

**SEL-17 (Auth answer soundness),** derived from SEL-4 under $H_{\mathrm{auth}}$. An ok-answer received in reply to a keyed call to a conforming Auth Service corresponds to the relation of its request kind, for exactly the arguments of that call. Combined with the linking discipline above, the consumer's authorization decision concerns the principal of the credential in the request it serves. This is not a proof that the network peer is that principal.

## SEL10. User Interaction service

- **User Provider:** a configured provider of User Interaction executors (and of User executors, SEL7.2).
- **User Interaction executor:** a Tool of the non-repeatable class whose requests are questions $q$. A question says who may answer, $\operatorname{mayRespond}(q,u)$, and who may observe, $\operatorname{mayObserve}(q,u)$; below, $A$ and $\mathit{Obs}$ are these sets of users, not necessarily finite. They are the asker's restriction; the authorization of a response is required besides.
- **The Tool record is the only state of a request.** A call $(\bar c,\kappa)$ is **pending** while its entry is $\mathsf{intent}(q)$, **resolved** once it is $\mathsf{done}(q,r)$, and not recorded once T0 lets the result go. With the entry the service records the request identity $\iota$ and, once resolved, the responder $u$. While the entry is recorded $\iota$ does not change, and while the result is recorded $u$ does not. How long the entry is recorded is T0's alone: a pending request is never removed.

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
- the call recorded under $\iota$ is pending.

A response for an $\iota$ whose call is recorded as resolved:
- from a $u\in A$, gets the recorded resolution and changes nothing;
- from anyone else, is refused and reveals nothing.

A response whose $\iota$ is not in the record, for example one whose result was released or one introduced in a commit a restore dropped, is refused.

**Observation.** A pending request and a recorded resolution are visible through the External API only to authorized users in $\mathit{Obs}$, and repeated retrieval checks the same authorization. What is observed is committed state. Four things are kept apart:
- a **historical fact**: a retained commit made the resolution;
- the **current authoritative state**: what the service's data record now, which may no longer include it;
- the **observed state**: what another executor, such as a User executor, records because it read a message that tells it. It may lag, and it may outlast the service's record;
- **external visibility**: what a principal may be shown, which needs the question to admit that principal.

An observer $\operatorname{Observed}$ records a fact only as a message it read tells it, and a writer $\operatorname{Announced}$ tells a fact only in a commit where it holds. Under these two obligations a fact in an observer's data held in a strictly earlier retained commit of another executor (`ObservedFactHeld`). Nothing says that it still holds.

**Waiting.** The pending request is durable. No particular Worker must be alive, and a Worker may hold or release its right while waiting (strategy). Executability is as in K4:
- the direct path awaits external input (no empty rest for it);
- the delegated path awaits a channel input.

**Delivery to the Agent:** an ordinary keyed reply (SEL3).

**Compatibility with T0–T3 (how the service is a Tool).** The human decision is **an input the service accepts**, not an external invocation its Worker performs.

| Tool notion | User Interaction |
|---|---|
| record entry for $(\bar c,\kappa)$ | $\mathsf{intent}(q)$ while pending, $\mathsf{done}(q,r)$ once resolved, with $\iota$ and, once resolved, $u$ recorded beside it |
| effect class | non-repeatable: T2 then requires the intent in the view before the result |
| introducing $\mathsf{done}(q,r)$ | only for a call with identity $\iota$ in the view, with a recorded responder $u\in A$, in a commit that admits the response $(\iota,u,r)$: by $\operatorname{BoundAuthorized}$ (direct), or read through a recorded delegation end (delegated) |
| $H_{\mathrm{NR}}$ (one invocation, in the introducing activation) | **vacuous:** the Worker starts no external operation. The prompt is committed data exposed through the External API, and the response is a later committed input. As with narrowing (SEL11), an open intent may be completed by any later activation |
| T3 (`uncertain`) | never needed. The service may leave the entry pending |
| T0, T1 | unchanged: the recorded resolution is kept until its key is released or its end closed, and replies repeat it; the identity and the responder go with it |

A commit may admit the response and introduce the result together. No new execution-right rule is used.

**SEL-18 (response correctness, per retained history).** Under CanonicalNames and the conformance of the User Interaction executor and of the delegating User executors, in every retained history of the User Interaction executor:
- (a) every resolution is of a call that an earlier commit of that history asked, with the same question, under the same $\iota$, allocating $\iota$;
- (b) its responder is in $A$ and the resolving commit admits the response. A direct response is the stored input, with a credential verifying to $u$ that is allowed the response. For a delegated response there is a User executor $U'$, other than the service, with:
  - a retained commit, strictly before the read, that wrote the response; every executor that owned the writing end at that commit is $U'$, so when a Session's User executor keeps the end it was given, $U'$ is that Session's;
  - a retained admission commit, at or before that write, that recorded the input: it submitted $(\iota,r)$, decides $\mathsf{respond}(\iota)$ and has a credential verifying to $u$, allowed that decision; and $u$ is the principal of $U'$ or held a delegation for $\mathsf{respond}(\iota)$ in the view of that commit;
- (c) each $\iota$, and each call, is resolved at most once in that history.

All three speak of the **whole retained history**, also after T0 removed the entry with its identity: an identity is an allocated channel name, so it belongs to one call of one executor, and a removed one is never asked or resolved again (`identity_unique`). No record of removed identities is needed.

**Observed resolutions.** Let an executor record resolutions as above, from messages of conforming User Interaction services. Then a resolution in its data was made by such a service in a strictly earlier retained commit, and two resolutions of one $\iota$ in the data of any two observers are equal. If $\operatorname{mayObserve}(q,w)$, the resolution was visible to $w$ in the service's data at the commit that made it.

**A question nobody answers.** T0 removes no intent while the service runs, and SEL defines no cancellation of a question. Two ordinary compositions end one (`Runs/InteractionLifetime.lean`):
- *an answer:* a principal in $A$ whom the external authorization allows submits an answer that means the question is withdrawn. It is admitted, recorded, told, released and removed like every answer. Who may withdraw is the question's $A$ and the authorization; which answers mean it is the asker's and the service's vocabulary;
- *the end of the service:* T0 constrains the record at the end of a commit, and a commit that ends the executor has none. The service hands its ends to their peers, closes the channels it alone holds and, holding no end, ends with the intent recorded; a new service is an ordinary spawn, and the asker asks it anew. The old intent is not carried over: that a question has no external invocation ($H_{\mathrm{NR}}$ is vacuous here) is what makes this harmless, so the same is not claimed for a Tool with external effects.

A service that does neither keeps the intent for its life.

**Not claimed:** uniqueness across abandoned histories. If a restore drops a resolution but keeps the intent, the request is pending again in the retained history and may be resolved again; the dropped resolution may already have been observed. Exactly-once over the physical execution is not derived from Core.

## SEL11. Workspace: resource, service and scopes

The file interface is an operation instance of a Workspace (SEL15).

**Requirement.** Agents, Tools and Sandboxes share a persistent workspace, each within its own scope, through a service (pattern A) or directly with a credential (pattern B).

**Three things kept apart.**
- The **Workspace resource** is external: an identifier $w$, a resource state, operations $\mathcal F_W$, assumptions $H_W$. Its content is not in the journal; persistence, consistency and isolation are $H_W$'s.
- The **Workspace service** is an ordinary executor exposing $w$: a Tool (SEL4) whose operations are Tool calls, with a scope record.
- **Access.** A **service connection** is an endpoint $c$ whose dual $\bar c$ the service owns. **Scoped access** is a service connection whose dual has a recorded scope. Registry lookups (R-5) and provisioning grants (V-2) make service connections by a dup across an existing endpoint, so the service end they create has no scope; scoped access is created by the service itself (initial scopes, W0; narrowing, W1) and moves only by transfer.

**Scopes.** A preorder $(\mathrm{Scope},\sqsubseteq)$, a parameter (for example path prefixes $\times$ {read, read-write}). SEL fixes no structure beyond **scope compatibility** with $\operatorname{within}$ (below).

**State.** The Tool state $(s,\mathit{rec})$ and a partial scope record $\mathit{scope}:\mathrm{Endpoint}\rightharpoonup\mathrm{Scope}$. $\operatorname{Init}$ gives scopes for initial ends only; under configured provisioning (SEL6) the initial record is $\{h\mapsto\sigma_0\}$ for the child's handover end $h$, linked to the allocated name by `InitLinked`, so the requester's handover end $g=\bar h$ is the first scoped access.

**Requests.** Operations $\mathsf{op}(o)$ (Tool calls with $\mathcal F_T=\mathcal F_W$), $\mathsf{narrow}(\sigma')$ and $\mathsf{attach}(\sigma')$, each in a $\mathsf{call}$ (SEL3); a predicate $\operatorname{within}(o,\sigma)$ says that operation $o$ lies in scope $\sigma$ (a parameter of $\mathcal F_W$).

**Scope compatibility.** The parameters of a Workspace service satisfy
$$\forall o\,\sigma'\,\sigma.\quad \sigma'\sqsubseteq\sigma\ \wedge\ \operatorname{within}(o,\sigma')\ \Rightarrow\ \operatorname{within}(o,\sigma).$$
Without it, $\sqsubseteq$ is an arbitrary order and "narrowing" may permit operations the parent scope excluded. It is a condition on the instance's parameters, not on executions; that a credential for $(w,\sigma)$ permits exactly the operations within $\sigma$ is $H_W$'s.

**Narrowing as a Tool result.** $\mathsf{narrow}(\sigma')$ is a Tool call like the others: $\mathcal F_W$ contains $(s,\mathsf{narrow}(\sigma'),s,\bar e)$ for every endpoint $\bar e$ (the resource is unchanged; the result names an endpoint), and W1 says which $\bar e$. Its record entry is $\mathsf{done}(\mathsf{narrow}(\sigma'),\bar e)$. W1 requires the result to be introduced in the commit that performs the dup and sets the scope, so record, channel and scope are atomic. Narrowing starts no external operation, so it is not an invocation in $H_{\mathrm{NR}}$'s sense: under a non-repeatable class an open $\mathsf{intent}(\mathsf{narrow}(\sigma'))$ may be completed by any later activation. T0–T2 make the narrowing for $(\bar c,\kappa)$ unique; a repeated reply carries the recorded $\bar e$ (T1). Three facts are kept apart: the narrowing happened and gave $\bar e$ to the owner of $c$ at that step (W1, Rule 5.5); a reply names that result (T1, SEL-4); who owns $\bar e$ now is Core ownership (it may have been transferred), established only by a retention hypothesis such as `HoldsDuring`.

**Contract W** (on every commit of the service's retained history, besides T0–T3; each clause constrains committed results, not invocations):
- **(W0) Scope record.** An entry $\mathit{scope}(e)$ is kept unchanged, or removed once $e$'s channel is closed, by that commit or an earlier one (T0's condition for a closed end: nothing can arrive through it). A commit sets a new entry only for an end whose channel no earlier commit closed, which it allocates in that commit by a narrowing dup (W1).
- **(W1) Narrowing.** A commit introduces $\mathsf{done}(\mathsf{narrow}(\sigma'),\bar e)$ for $(\bar c,\kappa)$ exactly when it dups across its end $\bar c$, allocating the new service end $e$ for itself and $\bar e$ for the owner of $c$, and sets $\mathit{scope}(e)=\sigma'$; such a commit reads an accepted $\mathsf{call}(\kappa,\mathsf{narrow}(\sigma'))$ through $\bar c$ (in it or earlier in the retained history), with $\mathit{scope}(\bar c)$ defined in its view and $\sigma'\sqsubseteq\mathit{scope}(\bar c)$. The dup gives the other end $\bar e$ to the owner of $c$ at that step (Foundations Rule 5.5); an ok-reply names $\bar e$ (meaningful under canonical names) and is grounded by $\operatorname{KeyedGrounded}$ with this relation.
- **(W2) Operations within scope; fail-closed.** A commit introduces $\mathsf{done}$ for an operation $o$ read through $\bar c$ (T2) only if $\mathit{scope}(\bar c)$ is defined in its view and $\operatorname{within}(o,\mathit{scope}(\bar c))$. An end with no recorded scope gets no operation result, no narrowing (W1) and no credential (W3).
- **(W3) Attachment credentials.** Issuing a credential is an operation of $\mathcal F_W$ (a Tool result, T0–T2). A commit introduces $\mathsf{done}(\mathsf{attach}(\sigma'),k)$ for an attach read through $\bar c$ only if $\mathit{scope}(\bar c)$ is defined in its view, $\sigma'\sqsubseteq\mathit{scope}(\bar c)$, and $k$ is a credential for $(w,\sigma')$. Replies carry recorded results (T1).

**$H_{\mathrm{scope}}$, scope-checked invocation** (hypothesis on the service's Workers, like $H_{\mathrm{NR}}$). W0–W3 constrain what is committed; an operation runs in Compute before its commit, and a credential can be issued and never recorded. $H_{\mathrm{scope}}$: a Worker of the service starts an operation $o$ for a call read through $\bar c$, or issues a credential for $\mathsf{attach}(\sigma')$, only in a local execution whose view has $\mathit{scope}(\bar c)$ defined and $\operatorname{within}(o,\mathit{scope}(\bar c))$, respectively $\sigma'\sqsubseteq\mathit{scope}(\bar c)$. Claims about actual effects on $w$ and actually issued credentials rest on $H_{\mathrm{scope}}$ and $H_W$; SEL-6 is about committed results.

**Why fail-closed.** Any owner of an endpoint may dup across it, and the other end goes to the complementary owner (Rule 5.5); an endpoint can also be transferred to the service (Rule 5.6). So a service may own ends it never created. W0–W2 constrain only the service's own commits, which is all a contract can constrain; ends it did not make give nothing. Core's topology rules are unchanged. A scope belongs to the service end, so it follows the capability: a holder that transfers its end $c$ delegates exactly that scope. A dup does not inherit a scope: the service does not observe it, and inheriting would let any connection holder mint access the service never granted.

**The access path.** Scoped access reaches an executor by composition of existing operations, with no new program or contract:
1. a requester asks a configured provider (SEL6), found by lookup in its environment, for a Workspace service on $w$ with root scope $\sigma_0$; the provider's $\operatorname{Ok}$ admits $(w,\sigma_0)$;
2. the service starts with $\mathit{scope}(h)=\sigma_0$ and the requester receives the handover end $g=\bar h$ (V-2′): scoped access;
3. a holder of scoped access narrows it (W1) and receives the narrowed end; it transfers that end to an executor it holds a channel to, for example a child after its handover (Core C4.2), whose dual it holds.

Lookup and grants of a Workspace service give service connections only, which W2 makes useless; a registry may still list and bind the *provider*. A Workspace service created before a Session cannot be scoped into it by SEL7.2 (its grants are dups); a deployment that shares a resource across Sessions gives them a provider whose children are services on the same $w$ (several services on one $w$ are $H_W$'s). **Resource separation.** Distinct provider names alone do not separate resources: names are not authority. If $D_{SP}(\mathit{ws.alice})$ and $D_{SP}(\mathit{ws.bob})$ both reach one provider $P$ whose $\operatorname{Ok}$ admits both resources, Alice's Session, allowed only $\mathit{ws.alice}$, can still ask $P$ for Bob's workspace. What holds is:

| Guarantee | Basis |
|---|---|
| a Session's allowed names | SEL-1 |
| which providers an executor can reach | the endpoints it holds (Core ownership; SEL-1's exact initial set) |
| which resources a provider will create services for | its $\operatorname{Ok}$ |
| separation of resources outside Entelia | $H_W$ |
| per-user separation of a whole environment | a configuration condition on the system, computed per run |

Per-user resource separation therefore requires configuration: per-user provider instances whose $\operatorname{Ok}$ admits only that user's resources, reachable only through names that only that user is allowed. Recognizing users through one shared provider would need it to see the user, and $\operatorname{Ok}$ does not; no new authorization mechanism is added.

**Concurrency and consistency.** The service's commits are totally ordered in the journal, so its *records* are ordered. The order in which operations take effect on $w$ is not commit order: an operation runs in Compute before its commit, and an invocation under way when an activation is revoked continues ($H_{\mathrm{NR}}$ item 3) while a replacement may start another. Effect order, direct access (pattern B) and several services on one $w$ are $H_W$'s. The minimum $H_W$ for a shared workspace, assumed by the guarantees that need it: an acknowledged write is durable and visible to later operations on the same object through any attachment of $w$ (per-object linearizability). Conditional writes, versions and snapshots are operations an implementation may offer in $\mathcal F_W$.

**Restore.** Entelia restore drops commits; it does not revert $w$. The service has one effect class (SEL4), non-repeatable or deduplicated when the storage accepts the key; SEL20's recorded derivations apply. A restore that drops a narrowing commit drops its record and its channel; a credential already issued and used externally is not withdrawn (SEL12).

- **Why necessary.** Endpoints alone give all-or-nothing access to a service; every access path must respect one scope. $H_{\mathrm{scope}}$: without it, a read-only scope bounds the records, not the workspace .
- **Why SEL.** Agents, Tools and Sandboxes from different developers must agree on narrowing and attachment.
- **Why not derived.** Core has no sub-capability of a service; SEL4 has no scopes; W0–W3 cannot constrain an invocation that is never committed.
- **What it excludes.** Storage technology, formats, mount paths; revocation of scopes or credentials; any coupling of Entelia restore to the resource; any claim on effect order beyond $H_W$; requiring that every service end have a scope; scope inheritance by dup; scoped access through lookup or provisioning grants.

## SEL12. Attachment and Sandbox

**Requirement.** A Sandbox, or a Tool that touches storage directly, configures its external implementation with workspace access, which must stay within what it was given in Entelia.

**$H_K$ attachment hypothesis** (on the Workers of an executor $b$ whose implementation uses direct access; an implementation hypothesis like $H_{\mathrm{NR}}$): every credential with which a Worker of $b$ configures the implementation was read by $b$ in an ok-reply to $\mathsf{attach}$ through an endpoint $c$ that $b$ owned at that read, in a commit applied at some trace index $t'$ (so in $J_{t'}$). A later restore may drop that commit; $H_K$ is about the historical read, not about the retained journal.

**Three provenance notions kept apart.**

| Notion | Basis | What SEL says |
|---|---|---|
| historical issuance | a commit applied at some $t'$, possibly dropped later | SEL-8 at $t'$: the credential was issued within the scope of the end it was obtained through, in the service's history retained at $t'$ |
| retained issuance | the read and the issuing commit are in $J_t$ | SEL-8 at $t$ |
| active attachment | the external implementation is configured with the credential now | only through $H_K$ (it was historically issued), $H_W$, $H_S$; after a restore it may have no retained basis, and nothing removes or re-validates it |

Removing or re-validating attachments after a restore would be a further implementation contract; no established requirement asks for it, and SEL adds none.

Authority stays on endpoints: a credential is obtained only through a held Workspace endpoint, and its scope is bounded by W3. That a credential is not leaked or forged and that the resource enforces its scope are $H_W$.

**Sandbox.** A Tool (SEL4) whose $\mathcal F_S$ runs commands in an external runtime, with:
- a **runtime configuration** in its initial data (runtime, network policy, resource limits, lifecycle policy), decided by its provider's policy (SEL6); SEL treats it as opaque;
- $H_K$ for its attachments; it receives scoped Workspace access only by transfer after its handover (SEL11, the access path). A provisioning grant (V-2, a dup) gives it at most a service connection, which has no scope;
- a **runtime identity**: the runtime is created and removed as external effects keyed by the Sandbox's creation identity, which is unique across restores (CEM G3), so creation is create-if-absent under $H_S$.

**$H_S$** (the runtime's assumption): its effects on workspaces lie within its attached credentials' scopes, its network and resources within its configuration, and it has no other access.

**Restore and lifecycle.** A restore that drops the Sandbox's creation leaves its runtime in place; a later Sandbox has another identity and never adopts it. Removing orphaned runtimes is the implementation's, under $H_S$. Runtime creation and removal are not atomic with commits.

- **Why necessary.** Callers must know what a Sandbox can touch; without $H_K$ nothing in Entelia bounds direct access.
- **Why SEL.** Agents, Sandboxes and Workspace services from different developers interoperate through it.
- **Why not derived.** Configuring an external implementation is outside the model; a Sandbox is otherwise SEL4.
- **What it excludes.** Container technology, images, mount paths; credentials from initial data or Skills (a deployment that wants pre-configured access grants a Workspace endpoint instead); guarantees about the runtime beyond $H_S$.

## SEL13. Agent

The pure standard Agent (SEL14) adds purity as a separate predicate; A1–A3 are unchanged.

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

**What A1 does not claim.** A1 tracks the work state only. A stuttering commit may write calls, provisioning requests and transfers, and change $x$; nothing says these outputs come from $\mathcal F_A$. Only task replies are tied to the harness (A2). No SEL guarantee needs more: SEL-4 for the Agent's calls uses the caller discipline (A3), not the origin of the call.

**State restoration.** An Agent that returns to a work state saved in its committed data does so by an ordinary commit, not by the DEM's restore. That commit changes $h$, so under A1 it is advancing: it conforms only when $\mathcal F_A$ contains the step from the current work state to the restored one. A1 is not relaxed for it; a harness that allows restoration includes those steps in $\mathcal F_A$, and the Agent witness, which holds for any $\mathcal F_A$, covers it.

**Limits.** Correct reasoning, goal achievement, termination of the implementation, recovery of uncommitted harness state, and that an Agent resumes at all are not guaranteed. Resumption needs a Worker (E12 progress conditions) and, for harness state, $H_{\mathcal F_A}$.

- **Why necessary.** Harnesses change independently of Entelia; any harness plugs in through one adapter contract, and callers rely on its replies.
- **Why SEL.** Agent-specific (`core.md` C3.7).
- **Why not derived.** Core gives only the form $\mathcal B_\tau[\mathcal F]$.
- **What it excludes.** Agent algorithms, memory models, a Subagent type, orchestration patterns as contracts.

## SEL14. Pure standard Agent

**Standard Agent** = SEL13 Agent (A1–A3, unchanged) + **purity**:
- **(Pu1)** it commits no external input (SEM S6 / K4 ingress is not used by the Agent);
- **(Pu2)** model inference, Workspace access, command execution, authentication and user interaction are obtained by calls to the corresponding service executors (Model, Workspace, Sandbox, Auth, User Interaction, Tool, MCP). On the Worker side this is $H_{\mathrm{pure}}$ below.

**Purity is a contract about the boundary of external domain interaction, not about the Agent's internal algorithm.** In particular it keeps A1–A3 as they are:
- stuttering commits, environment acceptance and Stop handling;
- committed pending inputs in $x$ (`pend ++ rest`);
- calls, provisioning requests and transfers written by stuttering commits that do not come from $\mathcal F_A$ (SEL13, "what A1 does not claim");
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

## SEL15. External functionality and the Workspace file interface

**Operation descriptions** (an extension of SEL8's descriptions, module `Operations`): a description may declare operations $o$ with an input contract $\mathrm{In}_o$ and a result contract $\mathrm{Out}_o$.

**Description soundness** of a Tool:
- (i) every call it accepts is of a declared operation $o$, and its input satisfies $\mathrm{In}_o$;
- (ii) every ok-result it answers for a call of $o$ satisfies $\mathrm{Out}_o$ for that input.

**External hypothesis $H_{\mathrm{ops}}$** (a Worker property, not part of description soundness): the Tool's Worker performs no undeclared operation. What a Worker does outside the Engine is not visible in committed executions, so $H_{\mathrm{ops}}$ is assumed by the composition, like $H_{\mathcal F_T}$ and $H_{\mathrm{MCP}}$, and is not a Lean predicate (`Operations.Sound` states (i) and (ii)).

Satisfying $\mathrm{In}_o$ does not oblige the Tool to accept: acceptance remains subject to its policy (authentication, authorization, resource availability). Completion is not claimed.

- **Discovery, Binding, Invocation, Result, Recovery** are SEL8 listing, R-5/SEL5.3, SEL3, SEL-4 and SEL-3 respectively.
- **SEL-20 (derived from SEL-4).** For a caller of a description-sound Tool, every ok-result it receives for a call of a declared $o$ satisfies $\mathrm{Out}_o$ for that call's input. No result and no acceptance are promised.
- **MCP adapter:** a description-sound Tool whose declared operations are the MCP server's advertised tools and whose answers are the server's results ($H_{\mathrm{MCP}}$), with credentials by SEL9. MCP, OAuth and transport are outside the model. It is a **witness**, not a kind.

**File interface** (an optional predicate on a SEL11 instance). Operations `list`, `stat`, `read`, `write` and `delete`, within the scope.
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

## SEL16. Model and Tool patterns (optional; derived)

- **Provider reuse.** An Agent binds a Model or Tool Provider once and keeps the endpoint (persistent access, with retention). Two patterns are standard and are not the same thing: **provisioning** per inference or invocation, a one-shot executor created each time (P, V-1/V-2; the executors run independently), or **invocation** of a long-lived service over the kept binding, each a keyed SEL3 call with its result under T0–T3. An invocation is not a provisioning. One-shot executors are an optional pattern; the acceptance run S5-G (SEL22.2) uses the long-lived service.
- **Ending.** An executor ends only by its own `terminate`, which requires a view that owns nothing, at count 0 from a closed observed view (DEM D3, K7). Before that, the executor may:
  - close (reduce) channels whose two ends it owns, when empty;
  - transfer endpoints, for example return them to the requester;
  - keep none by construction.

  The combination is the program's lifecycle policy; returning endpoints is one strategy, not a requirement. Returning a result does not end an executor.

## SEL17. Execution patterns: interaction boundaries (optional)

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

**$H_{\mathrm{NR}}$ precision and the asynchronous pattern.** *Invocation* means starting the external operation; observing or completing it through a reference committed in $s$ is not an invocation, provided observation has no effect and returns the operation's outcome (part of $H_{\mathcal F_T}$). For Tools, Model Tools and Sandboxes with durable references: (1) a commit introduces $\mathsf{intent}(q)$; (2) in that activation, after it, the Worker starts the operation, passing (creation identity, $\bar c$, $\kappa$) as an idempotency key where accepted; (3) a commit records the reference in $s$, and the Worker releases; (4) a later activation, by any Worker, observes completion by the reference and commits $\mathsf{done}(q,r)$ with $(s,q,s',r)\in\mathcal F_T$, then replies. While operations are outstanding the Tool does not declare rest, so it stays executable; how often it is acquired is implementation policy, and a boundary executor turning completion notices into messages is an alternative. This pattern is also optional; T0–T3 and $H_{\mathrm{NR}}$ are the Tool's contract.

| Loss | What it is | After a Worker failure |
|---|---|---|
| uncommitted computation | work in an activation not yet committed | lost; recomputed from committed state by any Worker |
| recoverable operation state | $\mathsf{intent}(q)$ with a committed reference | completed by a later activation through the reference |
| uncertain external effect | $\mathsf{intent}(q)$ with no reference and no $\mathsf{done}$ | non-repeatable: $\mathsf{uncertain}$ (T3); deduplicated: start again with the same key, under the service's contract |

- **Why necessary.** A logical task's lifetime must be independent of an activation's; the interaction boundary (SEL-10 item 1) gives that for every Agent. The patterns are needed only to *state* the loss bound and idle release of SEL-10 item 3; they are hypotheses of that item, not contracts.
- **Why SEL.** They are about the Agent's external implementation (`core.md` C3.7).
- **Why not derived.** A1 is the same for a step-local step and for an in-activation loop; the DEM lets a Worker hold a right until revoked.
- **What it excludes.** Nothing from standard Agents or from execution: no in-activation loop, direct model call or long-held right is excluded. SEL-10 item 3 simply does not apply to Workers outside the patterns. No duration limit, no scheduling rule, no exactly-once execution, no atomicity of an external start with a commit.

## SEL18. Standard configuration and derived functionality (derived)

**Standard configuration from the bootstrap** (no new initialization or transition; every step is an ordinary commit of a Core or SEL program):

1. $M_0=\{u,r\}$ with one channel (`core.md` C7); the administrator acts through $u$.
2. Through Root, the administrator creates providers and registers services (Core C5, C11.2).
3. A provider creates the Session Provider with $D_{SP}$, $\Delta_{SP}$ and the endpoints it grants (V-1/V-2, as Core Run B).
4. An external user's session request reaches the Session Provider through its External API (`cem.md` K4).
5. The Session Provider computes $A(u,c,\Lambda)$ and initializes a Session $(R,U)$ whose registry $R$ has exactly those grants (SEL-1, SEL7.2).
6. $R$ is a describing standard registry (E0, $\mathsf{Self}$, or E2, or E3 for a channel request, SEL7.2 clause 4), and $U$, bound to the user, is its member.
7. On its user's input, $U$ dispatches through $R$; executors provisioned for the user receive $R$ as their environment (E3).
8. Those executors list, look up, resolve and call services through $R$.
9. Scoped workspace access: an executor obtains a Workspace service through a configured provider and holds its root-scoped handover end, then narrows and transfers ends to the executors it works with (SEL11, the access path).

The relations kept apart: creation (spawn), registration (a registry entry), provisioning and handover (a provider's effect), environment delivery and acceptance (E3), discovery (listing), capability ownership (endpoints held), service connection versus scoped access (SEL11), external resource access (credentials under $H_K$, $H_W$, $H_{\mathrm{scope}}$).

**Derived functionality, no new definition.**

| Feature | How it is obtained |
|---|---|
| Model | a Tool, read-only class; the recorded result (SEL-3) makes a nondeterministic answer stable in the retained history |
| MCP import | a Tool whose $\mathcal F_T$ is the MCP server; its tool list maps to descriptions (SEL8) |
| MCP export | the External API exposing a Session; request ids map to keys, credentials to $\operatorname{cred}$; the User executor's ingress contract applies (SEL7.3) |
| Subagent, delegation | configured provisioning with E3 (SEL6) and calls (SEL3); `system_composition`, SEL-4 |
| Workflow, agentic workflow | a Standard Program (C9): a deterministic node is a transition, a Tool or Agent node a call, an agentic node a provisioning then a call, a human node external input, a sub-workflow a call; parallel nodes are distinguished by keys |
| Human interaction | external input through a Session, or a Tool whose $\mathcal F_T$ is a person |
| Skills, instructions, memory | data: Workspace content or initial data. Authority is held endpoints, which change only by spawn, dup, xfer and close; data gives none. A credential written in data is a bearer secret outside the model ($H_K$ excludes using it) |
| Dynamic environment construction | provision a registry (Create, R-1 at run time) and frame children with it (E3 framing), or grant endpoints by transfer; a Session's own table does not change |
| Graph engineering | control-flow graphs are program state graphs; capability graphs are ownership graphs; reconfiguration is committed executions |
| Custom programs | registration is of an endpoint; provisioning needs an installed type (CEM open types); installing code is the implementation's |

**Deployments.** A deployment has the executors it creates. Every SEL contract is a hypothesis of the theorems that use it, so a system with no Sandbox or no Agent needs no SEL definition to say so.

## SEL19. Confinement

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

## SEL20. Theorems (exact statements)

Common setting of SEL0. Each statement names its status, with the categories of SEL21.2: **mechanized** (a Lean statement and proof), **derived** (an application of mechanized theorems recorded in this specification, with no new general Lean statement), **definitional** (true by a definition), **external hypothesis** (an assumption about Workers or the outside world, with no Lean definition) and **optional** (a property of an optional pattern, not part of the library's guarantees). A theorem with several items gives the status of each item; where only some items are mechanized, the others are named.

**SEL-1 Authorized Session provisioning (derived).** Let $\mathit{sp}$ be a Session Provider (SEL7.2), $\mathit{cm}\in\mathcal H_{\mathit{sp}}(t)$ the commit at journal position $j$ that spawns $R$ at step index $i$ over the spawn channel $e$ for the session request $m$ (external input or a channel request through $\rho$), with $\operatorname{cred}(m)=k$. Assume:
- (H0) **run:** `RunHypotheses` for $tr$, and $\mathit{cm}$ is the commit of $\mathit{sp}$ at journal position $j$ (`CommitsAt`);
- (H1) **effect:** the steps of $\mathit{cm}$ satisfy `SessionProvider.ProvisioningEffect`: `Provider.ProvisioningEffect` with $\rho$, $N$ and the handover of the request, $\operatorname{Prov}_{\mathrm{Session}}$ on the view at index $i$, **`TableGranted` and `AdminInitial`** (the effect obligation of SEL7.2; VerifiedAuth for its Worker);
- (H2) **canonical names** for $\mathit{sp}$ (`CanonicalNamesFor`);
- (H3) **SEM conformance and typed children:** $\mathit{cm}$ conforms to the SEM program of $\mathit{sp}$'s type, which lies in a set $\mathcal T'$ of types (`ConformingCommitIn` $I$ $\mathcal T'$), and every type in $\mathcal T'$ satisfies SEM clause 4, children typed (`ChildrenTypedFor` $I$ $\mathcal T'$);
- (H4) **registry type:** `SessionProvider.RegistryTyped` $I$ $t_R$: data that decodes to a session registry's initial state decodes in $I$ to the standard registry type $t_R$ with an `Init` state;
- (H5) **no later move**, only for the counterpart facts of items 3 and 5: the no-later-move condition of V-2′ on $\mathit{cm}$ (`NoOtherMove` for `ChildCounterparts`): no step of $\mathit{cm}$ outside the effect steps moves $e^+$, the far ends of the grants, the ends $\overline{D_{SP}(n)}$, or $\bar\rho$ for a channel request.

Then there are $u,c$ with:
1. $\operatorname{Auth}(k)=(u,c)$ and $\operatorname{Allow}(u,c,\mathsf{createSession})$;
2. $R$ is new, its data in the state after $\mathit{cm}$ is $v$, and $v$ is a typed initial state (`TypedInitialData`, V-1, from H3) of $t_R$ (H4) that decodes to the initial table $T$ with $\operatorname{dom}T=A(u,c,\Lambda_i)$, $T(n)=f_{D_{SP}(n)}$ for each such $n$ (`TableGranted`), and $\Delta_T=\Delta_{SP}|_{A(u,c,\Lambda_i)}$ (SEL7.2 policy clause 3);
3. **initial endpoints:** $O_R=\{e^-\}\cup\{f_{D_{SP}(n)}:n\in A(u,c,\Lambda_i)\}$, together with the handover end $h$ for a channel request, exactly, at the end of $\mathit{cm}$ (V-2); so each $T(n)$ is owned by $R$. **Counterparts at the end of $\mathit{cm}$, under (H5):** the far end of each $T(n)$ is owned by the owner of $\overline{D_{SP}(n)}$ in the state before $\mathit{cm}$ (V-2′). **Later:** whether these counterparts stay in place after $\mathit{cm}$ is not claimed; it is a retention hypothesis on the executors that hold them (Core C4.2, retention after the commit);
4. every name in $T$ is allowed: $(n,f)\in T\Rightarrow\operatorname{Allow}(u,c,\mathsf{access}(n))$, and $f$ is an actual endpoint of $R$, by canonical names;
5. $\mathit{Mgmt}_0=\{e^-\}$ (`AdminInitial`); under (H5), $e^+$ is owned by $\mathit{sp}$ at the end of $\mathit{cm}$ (V-2′). Whether $\mathit{sp}$ keeps $e^+$ later is again a retention hypothesis, not a conclusion.

*Derivation:* (H0)–(H3) are exactly the premises of `provisioning_correctness` (`ProvisioningCorrectness`) with the role's policy $\operatorname{Prov}_{\mathrm{Session}}$. Its first conclusion gives the policy at the spawn, hence item 1 (clause 1) and the decoding in item 2 (clause 3); its `TypedInitialData` conclusion and its ownership conclusion give item 2 and the exact initial set of item 3, with (H4) for the type $t_R$; (H0)–(H2) with (H5) are the premises of `child_counterparts` (`ChildCounterparts`), whose first two conclusions give the counterparts of $e^-$ and of the $T(n)$ at the end of $\mathit{cm}$ (items 5 and 3); item 4 is policy clause 3 for the names and `TableGranted` for the endpoints, with canonical names; $\mathit{Mgmt}_0$ in item 5 is `AdminInitial`. Nothing is claimed after $\mathit{cm}$. Contract P is not used. The Session Provider witness meets (H1) at every spawning commit (`SessionProviderWitness.provisioning_obligation`), and run S5-B computes the conclusions on its Session.

**SEL-2 Authorized answers (derived).** For a program whose retained history $h$ satisfies Core's `AnswersGrounded` $\pi$ $\mathit{cls}$ $\operatorname{Acc}$ $\operatorname{RO}$ $h$, or SEL3's $\operatorname{KeyedGrounded}(\bar c,\operatorname{Acc},\operatorname{RS},h)$, with $\operatorname{Acc}(\Lambda,\bar c,m)=\operatorname{Authorized}(m)$: every ok-answer (ok-reply) in $h$ to a request $m$ through $\bar c$ comes from a read occurrence of a request $m$ through $\bar c$ no later in $h$ with $\operatorname{Authorized}(m)$, so $\operatorname{Auth}(\operatorname{cred}(m))$ is defined and allows $\operatorname{dec}(m)$. *Derivation:* `answer_accepted`, or the definition of $\operatorname{KeyedGrounded}$. Nothing is claimed about internal acceptance or about unanswered effects (SEL2 table).

**SEL-3 Tool record (mechanized).** Let $b$ be a Tool whose every commit in $h=\mathcal H_b(t)$ satisfies T0–T3, starting from the empty record. For every end $\bar c$ and key $\kappa$:
1. **at most one introduction:** at most one commit of $h$ introduces an entry for $(\bar c,\kappa)$ (its view has none, its final record has one), and at most one commit of $h$ changes $\mathit{rec}(\bar c,\kappa)$ to a $\mathsf{done}$ entry; call the latter $h_d$, with entry $\mathsf{done}(q,r)$;
2. **stable result:** in every commit of $h$ from $h_d$ on that does not end $b$, $\mathit{rec}(\bar c,\kappa)=\mathsf{done}(q,r)$ at the end, unless $(\bar c,\kappa)$ is released at the end or $\bar c$'s channel was closed by that commit or an earlier one;
3. **replies agree:** every write occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r'))$ through $\bar c$ in $h$ is in $h_d$ or later and has $r'=r$;
4. **intent first:** for the non-repeatable class, some commit of $h$ before $h_d$ introduces $\mathsf{intent}(q)$ for $(\bar c,\kappa)$, with the same $q$;
5. **uncertain keys:** if $h$ is non-empty and its last commit does not end $b$, then in the state after that commit $\mathit{rec}(\bar c,\kappa)=\mathsf{intent}(q)$ iff $h$ has a commit introducing $\mathsf{intent}(q)$ for $(\bar c,\kappa)$ and none introducing $\mathsf{done}$;
6. **released keys take no new invocation:** after a commit at whose end $(\bar c,\kappa)$ is released, no commit of $h$ introduces an entry for $(\bar c,\kappa)$, even after $\bar c$'s channel is closed and its released keys are dropped; a delayed or duplicate call with $\kappa$ is not recorded as a new request (an intent recorded before the release may still complete; external effects are the external hypotheses');
7. **closed ends take nothing:** after a commit that closes $\bar c$'s channel, no commit of $h$ introduces an entry for $\bar c$.

Since $h$ is the retained history, items 6 and 7 hold after restores: a restore that drops the closing commit drops the close with it.

For empty $h$ items 1–4 hold vacuously and item 5 says nothing; the current record is then $\operatorname{Init}$'s, empty. Since $h$ is the retained history, the statement holds after restores: a restore keeps a prefix of $h$, and later commits extend it. *Proof plan:* `retained_linked` (each commit starts from the previous one's final data) and induction over $h$ with T0 and T2; items 2 and 6 carry a blocked key forward: released in the view, or the channel closed by an earlier commit (`Tool.Blocked`, `blocked_forward`, `removed_next`); item 7 is T0's first requirement.

**SEL-4 Call correspondence (mechanized).** Let $c$ be an endpoint, $\bar c$ its dual, and $t$ a trace index. Assume:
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

**SEL-5 Agent work state (derived).** Let $b$ be an Agent whose commits in $h=\mathcal H_b(t)=\mathit{cm}_1\dots\mathit{cm}_n$ satisfy A1, created with $h_0$. Only the last commit can end $b$ (nothing of $b$ follows it). Let $n'=n-1$ if $\mathit{cm}_n$ ends $b$, else $n'=n$. Then there are $h_1,\dots,h_{n'}$ such that, for each $i\le n'$: if $\mathit{cm}_i$ is advancing, $(h_{i-1},\iota_i,h_i,o_i)\in\mathcal F_A$ with $\iota_i,o_i$ as in A1; otherwise $h_i=h_{i-1}$. If $b$ exists in the state at $t$ (it is in the state's executor domain), then $\mathit{cm}_n$ does not end it, and its work state there is $h_n$, or $h_0$ if $n=0$; after a restore, it is the work state of the last retained advancing commit, or $h_0$. If $b$ does not exist at $t$ (not yet created in the retained journal, or ended), the sequence statement still holds of $h$ and nothing is said about a current state. *Derivation:* `retained_linked` with C9 P-2 (`state_follows_graph`, with the projection to $H_A$ and the stutter edges).

**SEL-6 Scope attenuation (mechanized for committed results; actual effects under external hypotheses).** Let $W$ be a Workspace service for $w$ whose commits in $h=\mathcal H_W(t)$ satisfy T0–T3 and W0–W3, and let $\Sigma_0=\operatorname{ran}\mathit{scope}_0$ for the scope record $\mathit{scope}_0$ of its initial data. For every commit of $h$ that does not end $W$, with view record $\mathit{scope}$ and final record $\mathit{scope}'$:
1. **origin:** every entry $\mathit{scope}'(e)=\sigma$ is an entry of $\mathit{scope}_0$, or was set by the unique commit of $h$ that sets $\mathit{scope}(e)$, through a narrowing link (below) whose dup allocates $e$ across a service end $\bar b$ with $\mathit{scope}(\bar b)$ defined in that commit's view and $\sigma\sqsubseteq\mathit{scope}(\bar b)$;
2. **attenuation:** every recorded scope is $\sqsubseteq$ some $\sigma_0\in\Sigma_0$;
3. **credentials:** every credential $k$ whose result $\mathsf{done}(\mathsf{attach}(\sigma'),k)$ the commit introduces for an attach read through $\bar c$ is for $(w,\sigma')$ with $\sigma'\sqsubseteq\mathit{scope}(\bar c)$, hence $\sqsubseteq$ some $\sigma_0\in\Sigma_0$;
4. **operations:** every operation $o$ whose result the commit introduces for a call read through $\bar c$ has $\operatorname{within}(o,\mathit{scope}(\bar c))$; a service end with no recorded scope gets no introduced result;
5. **operation-level attenuation** (with scope compatibility): for every such $o$ there is a narrowing chain from an initial entry $(e_0,\sigma_0)$, $\mathit{scope}_0(e_0)=\sigma_0$, to $(\bar c,\mathit{scope}(\bar c))$, and $o$ is within every scope on every narrowing chain ending at $(\bar c,\mathit{scope}(\bar c))$, $\sigma_0$ included; an operation permitted through a narrowed end is permitted by the scope it was narrowed from. A **narrowing link** $(e,\sigma)\to(e',\sigma')$ of $h$ is a commit of $h$ that introduces the narrowing result $\mathsf{done}(\mathsf{narrow}(\sigma'),\bar e')$ for the parent end $e$, sets $\mathit{scope}(e')=\sigma'$ by a dup across $e$ allocating $e'$, and has $\mathit{scope}(e)=\sigma$ in its view: the narrowing of W0 and W1 (`Workspace.NarrowsIn`, `Workspace.Narrows`, read from committed records and steps, no Engine relation). A dup that only reuses the name $e'$, possible without canonical names, makes no link. $\sigma'\sqsubseteq\sigma$ is not part of a link; it follows from W1. A chain is a sequence of links.

**Channel allocation (derived, CEM).** Item 1's uniqueness is about the scope record's name $e$ in $h$ and needs no canonical names. Under canonical names (`CanonicalNamesAll`), the commit that sets $\mathit{scope}(e)$ allocates $e$'s channel name (W0), and no other commit of the run allocates that name (CEM G3, `allocated_name_never_reallocated`, `commit_at_most_once`), so a scoped name in a run is one channel.

Over the retained history, so after restores. The statement is about **committed results** (introductions in the record), not about invocations. *Recorded derivation:* under $H_{\mathrm{scope}}$ every operation the service's Workers actually start, and every credential they actually issue, satisfies items 3–4 on the view of its local execution, whether or not it is committed; under $H_W$ the resource enforces credentials' scopes. Not claimed: anything about ends $W$ did not make (they have no scope and get nothing), revocation, the resource's enforcement. *Proof plan:* `retained_linked` and induction over $h$ with W0 (entries kept, set only for allocated ends), W1 and transitivity of $\sqsubseteq$; item 5 from items 2 and 4 by scope compatibility. "Set once" follows from W0 (entries kept) with linkage, without canonical names; canonical names (CEM G3) are needed only to read a scoped name as one channel in a run (SEL21.5 item 8).

**SEL-7 Listing (derived).** Let $r$ be a describing registry whose retained history $h=\mathcal H_r(t)$ satisfies D1 on $\bar c$ with acceptance $\operatorname{Acc}$. Every write occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(L))$ through $\bar c$ in a commit $h_k$ is grounded in a read of $\mathsf{call}(\kappa,\mathsf{list}(\varphi))$ through $\bar c$ at or before $h_k$ accepted by $\operatorname{Acc}$, and, for the table $D'$ and descriptions $\Delta'$ at the end of $h_k$, the set of names in $L$ is exactly $\{n\in\operatorname{dom}D':\varphi(n,\Delta'_\bot(n))\}$, each with $\Delta'_\bot(n)$. With SEL-4's hypotheses (C1)–(C3) for a client reading the reply through $c$, the same holds of the reply it read.

*Derivation:* definition of $\operatorname{KeyedGrounded}$ with $\operatorname{RS}_{\mathrm{list}}$; SEL-4; `TableAgrees` to read $D'$ as contract R's table where the registry is also a describing registry. Not claimed: that a lookup of a listed name is accepted, executed or connects to a given service (R-5, R-5′ say what an executed lookup does).

**SEL-8 Workspace binding (derived; the external part under external hypotheses).** Let $b$ read an occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(k))$ through $c$ in a commit applied at trace index $t'$ (so in $J_{t'}$), for a call $\mathsf{call}(\kappa,\mathsf{attach}(\sigma'))$, and let SEL-4's (C2)–(C3) hold at $t'$ with the replier $S$ a Workspace service for $w$ meeting T0–T3 and W0–W3 from $\Sigma_0$. Then $\mathcal H_S(t')$ contains the commit that introduced $\mathsf{done}(\mathsf{attach}(\sigma'),k)$ for $(\bar c,\kappa)$; $k$ is a credential for $(w,\sigma')$, and that commit's view has $\sigma'\sqsubseteq\mathit{scope}(\bar c)\sqsubseteq\sigma_0$ for some $\sigma_0\in\Sigma_0$ (SEL-4, SEL-3, W3, SEL-6). The conclusion is about $J_{t'}$ and $\mathcal H_S(t')$; it remains true of the trace if a later restore drops these commits, but $J_t$ for $t>t'$ may then contain neither (historical, not retained, issuance). *Recorded derivation.* $H_K$ alone gives only that each credential $b$'s Workers configure was read by $b$ at some $t'$ in an attach-shaped ok-reply through an end $b$ owned; any executor holding $\bar c$ can write a message of that shape. The chain is: $H_K$ (a historical read at $t'$) **and** SEL-4's (C2)–(C3) at $t'$ for that read **and** a replier conforming to T0–T3 and W0–W3 $\Rightarrow$ historical credential provenance (this statement, at $t'$); **then** $H_W$ (the resource enforces $\sigma'$) and $H_S$ (the runtime has no other access) $\Rightarrow$ $b$'s direct access to $w$ stays within $\sigma'$, including after a restore that dropped the read (the attachment is then active with no retained basis). Each link is a stated hypothesis; none follows from another. Not claimed: that a credential is not leaked, that the resource enforces it, revocation, removal or re-validation of attachments after restore.

**SEL-9 Configured provisioning (derived).** Let $p$ be a provider whose role $P$ has $P.\operatorname{prov}=\operatorname{Prov}_{\mathrm{cfg}}[\mathcal T,\operatorname{init},\operatorname{Ok}]$, and $\rho E$ the environment interpretation. Each part lists the hypotheses of the Core statement it applies, in the Lean form.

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

**SEL-10 Resumption from committed state (derived, over the DEM run).** Let $a$ be an Agent meeting A1. Over a retained history $h=\mathcal H_a(t)$:
- the **logical calls** of $a$ are the pairs $(c,\kappa)$ such that some commit of $h$ writes an occurrence of $\mathsf{call}(\kappa,\cdot)$ through $c$; repeated write occurrences with one key are one logical call (under (C3) they carry the same request);
- $(c,\kappa)$ is **resolved** in $h$ if some commit of $h$ reads an occurrence of $\mathsf{reply}(\kappa,\mathsf{ok}(r))$ through $c$; it is **reported uncertain** if some commit of $h$ reads $\mathsf{reply}(\kappa,\mathsf{uncertain})$ through $c$ and none reads an ok-reply. $\mathsf{uncertain}$ does not resolve a call: T3 allows it while an intent is open, and a later activation of the Tool may still introduce and reply the result (SEL17 asynchronous pattern);
- $\operatorname{Outstanding}_a(h)$ is the set of logical calls not resolved in $h$; $\operatorname{Awaitable}_a(h,t)=\{(c,\kappa)\in\operatorname{Outstanding}_a(h): a\text{ owns }c\text{ at }t\}$. A call whose end $a$ has transferred is outstanding but not awaitable: its reply, if any, is read by the end's holder. An end $a$ received may carry replies to calls of its earlier holders; those are not $a$'s logical calls.

These are notations of this statement, not contracts. Then:
1. **Interaction boundary (mechanized).** Payloads are multisets, so G5 accounts for message *values* (reads plus what remains equal writes), not for which of several equal write occurrences a read consumed; the statement uses no occurrence identity, and none is added to the Engine (no message identifier, FIFO queue or occurrence tracking). Let a commit $j_3$ of $a$, under a right acquired at trace index $\alpha\le j_3$, read a message $\mu$ through $c$, and suppose no commit of $a$ in $J_{j_3}$, and not the commit $j_3$ itself, writes $\mu$ through $\bar c$ (an activation reads its own writes).
   - *(a) Observable write.* Some commit of another executor in $J_{j_3}$, at an index before $\alpha$, writes $\mu$ through $\bar c$.
   - *(b) Earliest write.* Hence, if $j_2$ is the earliest commit in $J_{j_3}$ writing $\mu$ through $\bar c$, then $j_2<\alpha$: the activation of $j_3$ was acquired after $j_2$.
   - *(c) Call and reply.* If moreover $\mu=\mathsf{reply}(\kappa,\mathsf{ok}(r))$, the commit $j_2$ is by an executor $S\neq a$ whose retained history satisfies $\operatorname{KeyedGrounded}$ on $\bar c$ with its own $\operatorname{Acc}_S,\operatorname{RS}_S$ ((C2)), and every call occurrence with key $\kappa$ written through $c$ in $J_{j_3}$ carries the same request and is written by $a$ ((C3), (C3′)), then some commit $j_1<j_2$ of $a$ wrote the call that $S$ read at or before $j_2$, so $j_1<\alpha$: the call and the read of its reply are in different activations.

   (a) and (b) need neither (C2) nor (C3) and hold for every program, whatever its Worker pattern: they are facts of the CEM run. They concern channel interaction only: they do not say that an Agent's work is separated from its activations in general; an Agent whose harness calls an external API directly inside an activation does that work within the activation. *Proof plan:* the DEM correspondence (the Acquire case, D-V1 for other executors' commits, D-V2 for the activation's own) gives that a commit's reads are covered by its view at acquisition plus the activation's own writes; G5's accounting (`journal_provenance`, `payload_from_prefix`) turns a value in the view at $\alpha$ into a write of that value before $\alpha$; (b) from (a); (c) by $\operatorname{KeyedGrounded}$ at the earliest ok-write $j_2$ and G5 with (C3′) for the call.
2. **State and outstanding calls after failure or restore.** After a revoke of $a$'s right (Worker failure) or a restore, $a$'s work state is SEL-5's, and its outstanding and awaitable calls are those of its retained history at that point. If $a$ declared rest and a commit of another executor then writes a reply through $\bar c$ for $(c,\kappa)\in\operatorname{Awaitable}_a(h,t)$ while $a$ still owns $c$, $a$'s context changes and $a$ is executable again (D-W), for any Worker to acquire. Nothing is said about $h$ beyond SEL-5, and no progress is claimed (that some Worker acquires $a$ is E12's fairness condition; that the service replies at all is not claimed).
3. **Under the optional patterns (SEL17).** Under $P_{\mathrm{step}}$, a Worker failure loses at most the current step's computation; under $P_{\mathrm{act}}$, an idle Agent holds no right, and one waiting only for channel arrivals is at rest and woken by D-W, while one that may take external input stays executable without rest (K4) (recorded derivations, from the hypotheses). For Workers outside the patterns nothing is claimed beyond items 1, 2 and 4.
4. **Tools.** For a Tool following SEL17's asynchronous pattern, an $\mathsf{intent}$ with a committed reference can be completed by a later activation of any Worker; an $\mathsf{intent}$ with neither reference nor result is uncertain (SEL-3 item 5, T3).

**Recorded derivations under external hypotheses** (effects are hypotheses, not modelled):
- read-only, idempotent: repetition after Worker failure or restore is harmless, by $H_{\mathcal F_T}$;
- deduplicated: at most one effect per key, if the key given to the implementation is $(\bar c,\kappa)$ (with the creation identity), committed before the invocation and retained (SEL-3), by $H_{\mathcal F_T}$;
- non-repeatable: under $H_{\mathrm{NR}}$, at most one invocation per introducing commit, so at most one per key while the introducing commit is retained (SEL-3 item 1). A restore that drops the introducing commit permits a new intent and invocation for the key, and no guarantee then holds. Whether the call itself is pending again depends on its read, not on the intent: T0 lets the read and the intent be in different commits, so a restore that drops the intent commit but keeps the read does not put the call back; a restore that drops the commit reading the call, while the commit writing it is retained, makes that occurrence pending again. For a witness that reads the call and introduces the intent in one commit, dropping that commit does both;
- Workspace writes follow the service's class; their order on $w$ is $H_W$'s (SEL11); actual effects within scope rest on $H_{\mathrm{scope}}$.

**Limits.** No exactly-once effect; no correctness of $\mathcal F$; no revocation of authorization, scopes or credentials; no isolation theorem in general (computed on runs, SEL22.2); name-level authorization constrains the Session table, not use of a granted endpoint; listing gives no access; no restore of external resources and no removal of attachments after restore; scoped access does not come from lookup or grants; A1 ties only the work state and task replies to the harness; no progress.

| | Statement | Status |
|---|---|---|
| SEL-1 | Authorized Session provisioning | derived: `provisioning_correctness` with the effect hypothesis (`TableGranted`, `AdminInitial`); counterparts at the end of the commit from `child_counterparts` under the no-later-move condition; nothing after the commit |
| SEL-2 | Authorized answers | derived: `answer_accepted`; the definition of `KeyedGrounded` |
| SEL-3 | Tool record | mechanized |
| SEL-4 | Call correspondence | mechanized |
| SEL-5 | Agent work state | derived: `retained_linked`, P-2 |
| SEL-6 | Scope attenuation | mechanized for committed results; actual effects: external hypotheses $H_{\mathrm{scope}}$, $H_W$ |
| SEL-7 | Listing | derived: D1, SEL-4, `TableAgrees` |
| SEL-8 | Workspace binding | derived (SEL-4, SEL-3, W3, SEL-6) at the read's index; the external part: external hypotheses |
| SEL-9 | Configured provisioning | derived: `provisioning_correctness`, `child_counterparts`, `environment_delivery_correctness`, `persistent_access_of_retention`; `InitLinked` |
| SEL-10 | Resumption from committed state | item 1 (interaction boundary) mechanized; items 2, 4 derived (D-W, SEL-5, SEL-3); item 3 optional, under $P_{\mathrm{step}}$, $P_{\mathrm{act}}$ |

### Summary of SEL-11–SEL-21

| Label | Statement | Status |
|---|---|---|
| SEL-2 for $U$ | principal-bound authorized ingress (SEL7.3) | derived |
| SEL-11 | resolution (a)–(e): bounded forwarding, final local refusal, attenuation with provenance (Pv1–Pv3, caller discipline on $d_r$), static nearest binding, dynamic (SEL5.3) | mechanized: (a)–(c); derived: (d), (e), by SEL-4 with the upstream registry as replier and `ResolveResult` as its result relation, the chain by induction |
| SEL-12 | member record grounding; soundness under EnvKept and retention (SEL5.4) | mechanized: grounding; derived: soundness, with SEL-13 (d) |
| SEL-13 | member migration (a)–(f): transfer step vs commit, Detach, accessible unread requests, record after Attach, no revocation, restore (SEL5.5) | mechanized: (a), (e) `MigrationTransfer`, (d) `AttachGrounding`; definitional: (b) `DetachTransfer`; derived: (c) from (a) and Rule 5.6, (f) by retained histories |
| SEL-14 | admin authority provenance, registry-side ends (SEL5.2) | mechanized |
| SEL-15 | delivery conditional on a read and retention (SEL7.3) | mechanized |
| SEL-16 | keyed ingress: record retention, at most one dispatch, dispatch grounded in acceptance (possibly a later commit), retries (SEL7.3) | mechanized |
| SEL-17 | Auth answer soundness for the call's arguments (SEL9) | derived from SEL-4, under the external hypothesis $H_{\mathrm{auth}}$ |
| SEL-18 | User Interaction response correctness over the whole retained history (SEL10) | mechanized: (a), (b) at the service, (c) `interaction_correctness`; (b) delegated `delegated_response_grounding`, `delegated_response_authorized`; observed resolutions `observed_resolution`, `observed_resolutions_agree`, `observed_visible` |
| SEL-19 | purity on the journal; no Agent Worker interaction; attribution to services under $H_{\mathrm{svc}}$ (SEL14) | external hypotheses: Pu1, $H_{\mathrm{pure}}$, $H_{\mathrm{svc}}$; no Lean statement, since external input is nondeterminism (SEM S6) and is not visible in a committed execution |
| SEL-20 | description soundness for ok-results (SEL15) | derived from SEL-4 |
| SEL-21 | conditional capability flow with dynamic $K$, $H$ (SEL19) | mechanized |
| SEL-A | optional acyclicity over a segment (SEL5.6) | optional; not stated in Lean |

Where each theorem is proved, which witnesses satisfy which contracts and which runs exercise them: SEL21 (formalization) and SEL22 (runs).

## SEL21. Formalization and correspondence

### SEL21.1 Structure

The Lean formalization is in `lean/Entelia/SEL/` (namespace `Entelia.SEL`). It imports Core and the CEM unchanged; no Foundations, EM, DEM, SEM, CEM or Core file is changed by it.

| Part | Modules | Content |
|---|---|---|
| Definitions | `Authorization`, `Call`, `Tool`, `Agent`, `Discovery`, `Workspace`, `Provisioning`, `Registry`, `Session`, `Auth`, `UserInteraction`, `Operations` | the relations, programs' parameters and contracts of SEL2–SEL15 |
| Statements | `Statements`, `CompositionStatements` | the propositions of the Lean theorems of SEL20 |
| Proofs | `Proofs/` | the general theorems, over every history linked from creation data or over every CEM run |
| Witnesses | `Witness/` | one conforming program per standard executor (SEL21.3) |
| Runs | `Runs/` | the acceptance runs (SEL22); three of them are computed by the executable transition function of `Entelia/Reference/`, which is proved sound (`next_sound`, `run_sound`) and is no part of the semantics |

The external and Worker hypotheses ($H_{\mathcal F_T}$, $H_{\mathrm{NR}}$, $H_{\mathrm{scope}}$, $H_K$, $H_W$, $H_W^{\mathrm{file}}$, $H_S$, $H_{\mathrm{ops}}$, $H_{\mathrm{MCP}}$, $H_{\mathrm{auth}}$, $H_{\mathrm{cred}}$, $H_{\mathrm{pure}}$, $H_{\mathrm{svc}}$, VerifiedAuth and the optional patterns $P_{\mathrm{step}}$, $P_{\mathrm{act}}$) are about what a Worker or the outside world does and get no definition. No external effect is modelled in any proof, and no such hypothesis becomes Engine state, a transition or a check. File modules not listed separately: Pu1 is a property of the Agent witness (no external input type), and SEL-19 has no Lean statement (external input is not visible in a committed execution); the file interface is an operation instance of a Workspace (SEL15); confinement is `CapabilityFlow` in `CompositionStatements` with its proof in `Proofs/CapabilityFlow.lean`.

### SEL21.2 Correspondence

**Definitions.**

| Specification | Lean |
|---|---|
| SEL2 $\operatorname{Auth}$, $\operatorname{Allow}$; $\operatorname{Authorized}$ | `ExternalAuthorization` (`auth`, `allow`); `Authorized`; `not_authorized_of_invalid` |
| SEL3 call classes; release; $\operatorname{Acc}$, $\operatorname{RS}$; $\operatorname{KeyedGrounded}$ | `Call.Protocol` (`call`, `reply`), `Call.Outcome`; `Call.Release`; `Call.AcceptancePolicy`, `Call.ResultRelation`; `KeyedGrounded` |
| SEL4 effect classes, record, state, released keys, closed ends | `Tool.EffectClass`, `Tool.Entry`, `Tool.State`, `Tool` (`releases`, `released`), `Tool.FinalReleased`, `Tool.ClosesChannel`, `Tool.ClosedBy`; on every CEM run a closed channel's ends are held in no later retained view (`closed_not_held_run`); witnesses close no channel (`close_not_mem_translation`) |
| SEL4 T0–T3 | `Tool.RecordMonotone` (`recordMonotone_of_unreleased` for a Tool that honours no release and closes no channel), `Tool.RepliesGrounded` (with `Tool.RecordedResult` $=\operatorname{RS}_T$), `Tool.ResultIntroduced`, `Tool.UncertainJustified`; `Tool.Contract` (with `Tool.StatesDecode`) |
| SEL5.1 parent, $\operatorname{EnvKept}$ | `RegistryRefAt`, `ParentAt` (Core's `reg`), `EnvKept` |
| SEL5.2 the standard registry and its contract | `StandardRegistry` (Core `Registry.Role` plus SEL parameters), `StandardRegistry.Contract` |
| SEL5.2 `grantAdmin`, admin ends registry-side, effect obligation for $\mathit{Mgmt}$; `members` | `GrantsAdmin`, `AdminAdded`; `MembersResult` |
| SEL5.3 `resolve` as an SEL3 call, results, Pv2 | `Resolution`, `protocol`, `resolve`, `resolveAccepts`; `ResolveResult`, `ResolveGrounded` |
| SEL5.3 step 2: non-branching over message occurrences, fresh keys, the record $F$ | `WriteIn`, `ReadIn` (Core's `MessageOccurrence`), `ForwardWrite`, `ResolveRead`, `ForwardRuleIn`, `ForwardKeysFresh`, `ForwardRecordIn`, `ForwardRule`, `ForwardEmpty` |
| SEL5.4 member record | `Attaches`, `MemberRecord`, `MemberNotices` |
| SEL5.5 offer, consent, Detach + Transfer, `moved` | `OfferRule`, `ConsentRule`, `DetachTransfer`, `MovedInDetach`; fields `registryMember`, `pendingFrom`, `described` |
| SEL6 $\operatorname{Prov}_{\mathrm{cfg}}$ with $N$, role, `InitLinked`, effect obligation; typed initial states | `ConfiguredProvider`, `ConfiguredProvider.prov`, `ConfiguredProvider.role`, `ConfiguredProvider.InitLinked`, `ConfiguredProvider.ProvisioningEffect`; `ConfiguredProvider.InitTyped` |
| SEL7.2 Session Provider: $A(u,c,\Lambda)$, $\operatorname{Prov}_{\mathrm{Session}}$, effect obligation, registry type | `SessionProvider`, `SessionProvider.AllowedName`, `SessionProvider.prov`, `SessionProvider.role`, `SessionProvider.TableGranted`, `SessionProvider.AdminInitial`, `SessionProvider.ProvisioningEffect`, `SessionProvider.RegistryTyped`, `SessionProvider.descriptions`, `SessionProvider.sessionDescriptions` |
| SEL7.3 principal binding | `BoundAuthorized`, `authorized_of_boundAuthorized` |
| SEL7.3 ingress record I0–I4, effect correspondence | `Ingress.Entry`, `UserExecutor` (`action`, `target`, `retired`, `acknowledged`, `acknowledges`, `route`, `dispatch`), `retired_never_dispatched`, `DispatchIn`, `RecordMonotone`, `DispatchFromAcceptance`, `PrincipalStable`, `DelegationsGranted`, `RoutesFromBindings`, `UserExecutor.Contract`; delegated responses `UserExecutor.ResponsesAuthorized` |
| SEL7.3 egress | `TaskResults`, `ResultsGrounded`, `Item`, `Visible` |
| SEL8 describing registry, $\mathrm{Desc}_\bot$, filters, listings | `Describing` (`entry`, `description`, `listRequest`, `selects`, `listing`); `Describing.empty_listing_of_no_entry` |
| SEL8 listing contract D1, $\operatorname{RS}_{\mathrm{list}}$; one table | `Describing.Sound`, `Describing.Complete`, `Describing.ListingResult`, `Describing.ListingContract`, `Describing.listingProtocol`; `Describing.TableAgrees` |
| SEL9 Auth requests, results, relations | `Auth.Request`, `Auth.Result`, `Auth.Relations` (`flowFor`, `completed`), `Auth.Entitled`, `Auth.AuthRelation`, `Auth.Sound` |
| SEL10 User Interaction as a Tool; request identity; responses; observation | `UserInteractionService` (`mayRespond`, `mayObserve`, `identity`, `responder`, `responseOf`), `IdentityAllocated`, `IdentityInjective`, `KeptWithEntry`, `Admits`, `ResponseAdmitted`, `Contract`; `Observation`, `Records`, `Visible`; `Announced`, `Observed` (`CompositionStatements.lean`) |
| SEL11 scopes, $\operatorname{within}$, scope compatibility | `Workspace.Scopes`, `Workspace.Scopes.Compatible`; `Workspace.Scopes.within_of_le` |
| SEL11 requests, results, $\mathcal F_W$ (narrowing a pure result) | `Workspace.Request`, `Workspace.Result`, `Workspace.F`; `Workspace.F_narrow` |
| SEL11 service, scope record, as a Tool; initial scopes | `Workspace`, `Workspace.tool`, `Workspace.viewScopes`, `Workspace.finalScopes`, `Workspace.ScopesDecode`; `Workspace.InitialScopes` |
| SEL11 introduction of a result (T2's notion); W0–W3 | `Workspace.Introduces`; `Workspace.ScopeRecordKept`, `Workspace.NarrowingIntroduced`, `Workspace.OperationsWithinScope`, `Workspace.AttachmentWithinScope`; `Workspace.Contract` |
| SEL13 A1–A2 | `Agent`, `Agent.Advancing`, `Agent.Stuttering`, `Agent.AdvanceOrStutter`, `Agent.TaskReply` $=\operatorname{RS}_A$, `Agent.TaskRepliesGrounded`; `Agent.Contract` |
| SEL15 operation descriptions, description soundness (i)–(ii) | `Operations`, `Operations.Sound` |
| SEL19 protected channels and permitted holders | inside `CapabilityFlow` |

**Theorems.**

| Theorem | Status | Lean or derivation |
|---|---|---|
| SEL-1 Authorized Session provisioning | derived | `provisioning_correctness` with `SessionProvider.ProvisioningEffect`; `child_counterparts` for items 3 and 5 under `NoOtherMove` |
| SEL-2 Authorized answers | derived | `answer_accepted`; the definition of `KeyedGrounded` |
| SEL-3 Tool record | mechanized | `ToolRecordCorrectness` (with `Tool.IntroducesEntry`, `Tool.IntroducesResult`), `tool_record_correctness` (`Proofs/ToolRecord.lean`) |
| SEL-4 Call correspondence | mechanized | `CallCorrespondence`, `call_correspondence` (`Proofs/CallCorrespondence.lean`) |
| SEL-5 Agent work state | derived | `retained_linked`, C9 P-2 |
| SEL-6 Scope attenuation | mechanized | `ScopeAttenuation` (with `Workspace.SetsScope`, links `Workspace.NarrowsIn`, `Workspace.Narrows`, chains `ReflTransGen`), `scope_attenuation` (`Proofs/ScopeAttenuation.lean`) |
| SEL-7 Listing | derived | D1, SEL-4, `TableAgrees` |
| SEL-8 Workspace binding | derived | SEL-4, SEL-3, W3, SEL-6; the external part recorded |
| SEL-9 Configured provisioning | derived | `provisioning_correctness`, `child_counterparts`, `environment_delivery_correctness`, `persistent_access_of_retention`; `InitLinked` |
| SEL-10 item 1 Interaction boundary | mechanized | `ObservableWrite`, `observable_write`; `CallReplyBoundary`, `call_reply_boundary` (`Proofs/ObservableWrite.lean`); items 2 and 4 derived (D-W, SEL-5, SEL-3), item 3 optional, under the optional patterns |
| SEL-11 Resolution | mechanized in part, derived in part | (a), (b) `forward_nonbranching`, `forward_copies`, `forwarding_chain_bounded` (`Proofs/Resolution.lean`); (c) one hop `resolve_answer_provenance` (`Proofs/BindingProvenance.lean`), the chain `resolve_provenance` (`Proofs/ResolutionChain.lean`, with `Proofs/ResolutionAccounting.lean`); (d), (e) derived |
| SEL-12 Member record | mechanized in part, derived in part | `MemberRecordGrounding`, `member_record_grounding` (`Proofs/Grounding.lean`); soundness derived with SEL-13 (d) |
| SEL-13 Member migration | mechanized in part, derived in part | (a), (e) `MigrationTransfer`, `migration_transfer` (`Proofs/Delivery.lean`); (d) `AttachGrounding`, `attach_grounding`; (b) definitional, `DetachTransfer`; (c) from (a) and Rule 5.6; (f) by retained histories |
| SEL-14 Admin authority provenance | mechanized | `AdminAuthorityProvenance`, `admin_authority_provenance` |
| SEL-15 Delivery conditional on a read | mechanized | `ConditionalDelivery`, `conditional_delivery` |
| SEL-16 Keyed ingress | mechanized | `IngressRecordCorrectness`, `ingress_record_correctness` (`Proofs/IngressRecord.lean`) |
| SEL-17 Auth answer soundness | derived | SEL-4; the Auth Service instance meets `Auth.Sound` (`ToolWitness.authorized_sound`) |
| SEL-18 Response correctness | mechanized | `InteractionCorrectness`, `interaction_correctness`; `identity_unique`; `DelegatedResponseGrounding`, `delegated_response_grounding` (`Proofs/Grounding.lean`); `ResponseProvenance`, `DelegatedResponseAuthorized`, `delegated_response_authorized`, `resolution_authorized` (`Proofs/InteractionCorrectness.lean`) |
| SEL10 Observation through another executor | mechanized | `ObservedFactHeld`, `observed_fact_held` (`Proofs/Observation.lean`); `observed_resolution`, `observed_resolutions_agree`, `observed_visible` (`Proofs/InteractionCorrectness.lean`) |
| SEL-19 Purity | external hypothesis | Pu1, $H_{\mathrm{pure}}$, $H_{\mathrm{svc}}$ are hypotheses: external input is nondeterminism (SEM S6), not visible in a committed execution |
| SEL-20 Description soundness for results | derived | SEL-4; the described instances meet `Operations.Sound` (`ToolWitness.described_sound`) |
| SEL-21 Conditional capability flow | mechanized | `CapabilityFlow`, `capability_flow` (`Proofs/CapabilityFlow.lean`) |
| SEL-A Acyclicity | optional | not stated |
| Session readiness (SEL7.2) | mechanized | `session_handover`, `session_ready`, `principal_constant` (`Proofs/SessionReady.lean`) |
| Authorized observation (SEL21.4) | mechanized | `visible_status_authorized`, `visible_result_authorized` (`Proofs/Visibility.lean`) |

Auxiliary proof invariants, local to `Proofs/` and used by no statement: `Workspace.Origin`, `IncomingFrom`, `ViewIncomingWritten`, `ForwardRecorded`, `ForwardOf`.

### SEL21.3 Witnesses

Each witness is a Standard Program (`core.md` C9) proved SEM well-formed (`wellFormed`), with typed creation, Core's contract for its role where it has one, and its SEL contract on every history linked from creation data and along every Core run, restores included (`…_satisfies_contract_throughout`). The Workspace witness states its contract on linked histories (`satisfies_contract`, with `ProtocolReplies`) and is applied along a run in `Runs/WorkspaceScopes.lean` (`workspace_satisfies_contract_throughout`); the described Tool instances inherit the Tool witness's form.

| Executor | Lean | Contract proved |
|---|---|---|
| Standard registry: `create` (Core Create with the description), `register`, `unregister`, `lookup`, `resolve`, `list`, `members`, `grantAdmin`, member records, migration (Detach removes aliases), `leave` | `Witness/StandardRegistry.lean`, `StandardRegistryCore.lean`, `StandardRegistryService.lean` | `satisfies_contract`, `satisfies_contract_throughout` (SEL5.2–SEL5.5); `joint_contract`, `joint_contract_throughout` (with Core's `Registry.Contract`, ok-answers per `CoreAnswers`); `listing_contract` (sound and complete over the Core table, `TableAgrees`); `members_listed` (`MembersResult`) |
| Configured provider | `Witness/ConfiguredProvider.lean` | Core contract P (`satisfies_contract`, `ConfiguredProviderWitness.satisfies_contract_throughout`); SEL6's effect obligation with `InitLinked` and `InitTyped` (`provisioning_obligation`) |
| Session Provider | `Witness/SessionProvider.lean`, `SessionInitialization.lean` | Core contract P with the Session role (`satisfies_contract`, `SessionProviderWitness.satisfies_contract_throughout`); the effect obligation with `TableGranted` and `AdminInitial` (`provisioning_obligation`); the initialization steps 3–5 and relinquishment (`session_initialization`) |
| User executor | `Witness/UserExecutor.lean` | I0–I4, `ResponsesAuthorized` (`satisfies_contract`, `UserExecutorWitness.satisfies_contract_throughout`); E3 acceptance (`accepts_environment`); task results only from a reply read through the endpoint of the original dispatch (`results_grounded`) |
| Acknowledging User executor | `Witness/AcknowledgingUser.lean` | I0–I4 on every linked history, and along a Core run (`AcknowledgingUserWitness.satisfies_contract`, `satisfies_contract_throughout`); an admitted acknowledgement covering the recorded one becomes the recorded acknowledgement and removes the entries of the keys it acknowledges, accepted (cancellation) or dispatched (`acknowledgement_retires`); retired keys only grow (`retired_grows`); admission, binding calls, routes and dispatch as the User executor witness, without task results, responses or environment acceptance |
| Reclaiming User Interaction | `Witness/ReclaimingInteraction.lean`, over `Witness/ReleasingRecord.lean` | the SEL10 contract on a linked history in which no view after a close holds an end of the closed channel (`ReclaimingInteractionWitness.satisfies_contract`; the hypothesis is `closed_not_held_run`'s); every notice is recorded when it is told and goes to an observer its question allows (`ReclaimingInteractionWitness.told`, `ReclaimingInteractionWitness.announced`). A released result is removed with its identity, responder and response once nothing is owed for it; channels are closed, ends handed back, and the executor may end |
| Reclaiming Workspace | `Witness/ReclaimingWorkspace.lean`, over `Witness/ReleasingRecord.lean` | the SEL11 contract on a linked history in which a closed channel is neither held nor allocated again (`ReclaimingWorkspaceWitness.satisfies_contract`; the hypotheses are `closed_not_held_run`'s and `closed_not_allocated`'s). Closing a narrowed channel drops the results, bounds and scopes of its ends |
| Generic Tool | `Witness/Tool.lean` | T0–T3 from commit summaries (`contract_of_summaries`, `satisfies_contract`, `ToolWitness.satisfies_contract_throughout`) |
| Releasing Tool | `Witness/ReleasingTool.lean`, `Proofs/ClosedEnds.lean` | T0–T3 on a linked history in which no view after a close holds an end of the closed channel (`ReleasingToolWitness.satisfies_contract`), a hypothesis that holds for the retained history of every executor on every CEM run from initial names, without canonical names (`closed_not_held_run`: the close is realized on the actual channel, `close_realized_actual`, and no name is allocated twice in the journal, `allocated_once_run`); released keys kept as one bound per end (`releaseBound`), at most one entry per end, kept by every handler step, intake and transition (`lowOf_setLow`, `handler_lowUnique`, `intake_lowUnique`, `transition_lowUnique`); a released `done` entry removed, a released key refused; a channel closed only when none of its ends has an `intent` (a witness choice: T0 allows closing with unsettled intents, which are then kept), dropping the ends' entries and bounds (`recordOf_closeRecord`, `lowOf_closeLow`). The lists, the queue and one transition per commit are the witness's representation; the contract is stated without them |
| Auth Service | `Witness/ToolInstances.lean` (`ToolWitness.authorized`) | T0–T3; `Auth.Sound` (`authorized_sound`) |
| Model, native Tool, MCP adapter, Sandbox | `Witness/ToolInstances.lean` (`ToolWitness.described`) | T0–T3; description soundness (i)–(ii) (`described_sound`); $H_{\mathrm{ops}}$, $H_{\mathcal F_T}$, $H_{\mathrm{MCP}}$ external |
| User Interaction | `Witness/UserInteraction.lean` | the SEL10 contract (`satisfies_contract`, `UserInteractionWitness.satisfies_contract_throughout`) |
| Workspace | `Witness/Workspace.lean` | T0–T3 from Tool summaries; W0–W3 with narrowing by dup across the caller's end (`satisfies_contract`) |
| Pure standard Agent | `Witness/Agent.lean` | A1–A2 (`satisfies_contract`, `AgentWitness.satisfies_contract_throughout`) for any $\mathcal F_A$; A3 key uniqueness (`calls_keyed`); E3 acceptance (`accepts_environment`); Pu1 by having no external input type |

The witnesses' own choices (one transition per commit, FIFO intake, ignoring as the form of refusal, the registry restricted to commits that end with no pending request, `Cleared`; the registry's `Prov` admitting only typed initial data and agreeing on agreeing views) are recorded in their headers; they are conditions on these witnesses, not SEL requirements.

### SEL21.4 Authorized observation

The user-facing guarantee is stated on the egress relations of SEL7.3 and SEL10, with no further definition (`Proofs/Visibility.lean`). On any User executor history linked from creation data with an empty record and satisfying I0–I4:
- `visible_status_authorized`, `visible_result_authorized`: an item visible to $u$ (a key's status or its recorded task result) is about an input admitted, by the commit introducing its record entry, as `BoundAuthorized` for the executor's creation principal $u_0$ and that commit's delegations, and $u = u_0$ or the observer policy admits $u$ for that input (from I0, I4, SEL-16's `record_introduced` and `principal_constant`; `entry_authorized` is the shared step);
- with `visible_result_grounded` (under `ResultsGrounded`; the witness's `results_grounded`), a visible new task result was read as a reply through the endpoint of the original dispatch;
- for User Interaction, `Visible` admits only the question's observers $\mathit{Obs}$ (by definition), and SEL-18 grounds every resolution in an authorized response.

Observation is a read of committed data through the External API (CEM K4), not a commit; the runs check visibility on committed data. That a deployment's External API reveals only `Visible` items is its interface obligation (no observation journal or Engine operation).

### SEL21.5 Formalization choices

1. SEL7.2 policy clause 3's link $T(n)=f_{D_{SP}(n)}$, and the first admin end, are stated on the commit (`TableGranted`, `AdminInitial`, in the effect obligation), because Core's $\operatorname{Prov}(\Lambda,\rho,m,v,G)$ does not see the names allocated for the child's ends; the policy keeps the rest of clause 3. $D_{SP}$ is a parameter of the policy.
2. The Tool, Agent and Workspace states are read from data by a decoder; the contracts require the states to exist (`StatesDecode`, `ScopesDecode`).
3. $I_A$ is the commit's reads with a sub-multiset of the pending inputs committed in $x$ (`pend ++ rest` a permutation of the pending inputs); $O_A$ is its writes. Advancing and stuttering are not exclusive. A commit that ends the Agent leaves no work state and is not constrained by A1.
4. W0–W3 speak of the commit that **introduces** a result (`Workspace.Introduces`, T2's notion), so commits that only repeat a recorded reply, narrowing included, need no dup; current ownership of a narrowed end is not part of W1. W0's "set only by a narrowing dup" is stated as: a new scope entry is the service's new end of a dup across one of its ends in that commit, which introduces the matching narrowing result. Narrowings answered in one commit may share one dup; across commits a dup allocates a fresh name; no injectivity is required.
5. The Workspace's credential relation is `credentialFor : Cred → Scope → Prop` for its one resource $w$.
6. D1 applies to the listing class only: ok-replies whose result is a listing (`listingProtocol`). Where one program has both the registry and the describing role, the two tables are one (`TableAgrees`).
7. `InitialScopes` (including decoding of the initial scope record), `InitTyped` (for admitted configurations only) and `RegistryTyped` state, as conditions on parameters, the text on initial scopes, typed initial states and the registry's type.
8. SEL-3 and SEL-6 are stated over every history linked from creation data (`Linked`), which every retained history is (`retained_linked`), and need no canonical-names hypothesis: T0 and W0 let no removed entry be introduced again, and linkage makes the setting commit unique. Canonical names are needed only to read a key or a scoped name as one channel in a run (SEL-6's channel-allocation statement, CEM G3).
9. SEL-4 and SEL-10.1 are stated over a run at a trace index with `RunHypotheses` and `CanonicalNamesAll`; "acquired after the write" is a journal position below the right's `observedAt`; their hypotheses and conclusions are stated on the journal (`WritesAt`). They take acceptance and result relations per replier, so a reply end may change owner.
10. SEL-6 items 1 and 5 use narrowing links tied to the parent's narrowing result (`Workspace.NarrowsIn`); chains are `ReflTransGen` of `Workspace.Narrows`.
11. Occurrences are Core's `MessageOccurrence` (with the copy index), so non-branching keeps multiplicity. SEL-13 (d) and SEL-18 (b) assume the reader itself wrote no such message through the other end; the proof then gives a strictly earlier commit of another executor (`read_written_earlier`).
12. Additions to the admin ends and member records are stated as "in the view, or added by …" (`AdminAdded`, `MemberRecord`), classically the same clause as "not in the view → added by …" and constructively usable under the axiom gate. The same constructive reading states SEL-21's entry clause for $K$.
13. The Tool record is keyed by the service end's name; SEL-10.1's hypotheses and conclusions are stated on the journal at $j$ (`WritesAt`), with (b) and (c)'s $j_1<j_2<\alpha$ explicit.

### SEL21.6 Limitations

- **External hypotheses** stay hypotheses: $H_{\mathcal F_T}$, $H_{\mathrm{NR}}$, $H_{\mathrm{ops}}$, $H_{\mathrm{MCP}}$, $H_W$, $H_W^{\mathrm{file}}$, $H_{\mathrm{scope}}$, $H_S$, $H_{\mathrm{auth}}$, $H_{\mathrm{cred}}$, $H_K$, $H_{\mathrm{pure}}$, $H_{\mathrm{svc}}$ and External API observation. No external service, storage, model, MCP server or human is modelled.
- **Composition hypotheses** (retention, EnvKept, the requester's caller discipline, CanonicalNames, InitialNames) are hypotheses of the theorems, never execution restrictions.
- **Witnesses are representative, not exhaustive:** each standard executor has one witness meeting its contracts.
- **Runs are representative:** one or a few runs per acceptance criterion, from stated configurations; the cases not covered are listed per row in SEL22.2 with their reasons.
- **Not proved:** liveness and progress (a read, an answer or a completion happening), physical isolation or secrecy, SEL-A (optional), registry migration (outside the scope of SEL, SEL0, SEL5.5).

### SEL21.7 Gates

The gates of the repository (`reports/naming/audit/gates.sh`): `lake build` succeeds; every `#print axioms` in `lean/Checks.lean` shows only `propext` and `Quot.sound`; `lake env leanchecker Entelia` exits 0; no `sorry`, `admit` or `axiom`; and coverage (`audit/coverage.py`): every Lean name in the label tables of the specification is a constant of the library with the approved statement (`audit/required.tsv`), every theorem label has a row, and no constant of the library, listed in `Checks.lean` or not, depends on another axiom. The figures of the released version are in its release notes (`docs/releases/`). Lean wraps an axiom report over two lines when a fully qualified name is longer than about 77 characters, which the gate reads line by line; names are kept below that length.

## SEL22. Acceptance runs

### SEL22.1 Acceptance criteria

| Criterion | Checked |
|---|---|
| S5-A Bootstrap | standard providers created and registered in Root |
| S5-B Environments | a Session $(R,U)$ initialized by SEL7.2 from an external `createSession` with E0 or E2, $\operatorname{Fwd}=\bot$ and no User Provider in $T$; **the initial admin end $e^-\in\mathit{Mgmt}_0$ stays with $R$, its far end $e^+$ moves to $U$, and $SP$ keeps none**; **a `createSession` with a valid credential but without $\operatorname{Allow}(u,c,\mathsf{createSession})$ is dropped**; **a `grantAdmin` through a non-admin end refused**; a nested registry; a private provider registered with a description; a registry `create` |
| S5-C Resolution | resolve finds the Model Provider upstream; a locally denied name is not forwarded; budget 0 answers locally only; $\operatorname{Fwd}=\bot$ blocks upstream resolution; **two outstanding forwards whose answers arrive in either order, each request getting its own binding**; **a delayed answer to a forward already passed on is ignored, and a later forward uses a new key**; **a cyclic parent graph in which forwarding stops after $k$ forwards** |
| S5-D Authorization and routing | an authorized task reaches its target; **deferred dispatch: an input accepted in one commit, the target resolved through $R$ over later commits, and the dispatch in a later commit; a retry while accepted dispatches nothing, and a retry after dispatch gets the receipt**; a wrong target or action is refused; a lookup end cannot register; **another principal's valid credential refused by $U$**; delivery not claimed when the far end moves (retention variant) |
| S5-E Migration | a member migrated with consent; an unread request accessible to $R_2$ and read by it; an already-read request answered by $R_1$ before the transfer; existing bindings still usable; **an offer through an end outside $\operatorname{MigAllow}$, and a `moved` for an id without consent, not acted on** |
| S5-F User Interaction | a question pending across several activations, resolved by a later activation (the Tool record T0–T3 on the run); a direct and a delegated response; a wrong responder refused; a duplicate gets the recorded resolution; **an unauthorized user cannot obtain a resolved result**; a response for a request dropped by a restore refused |
| S5-G Agentic and external | a pure Agent binds the Model Provider once and makes three inferences (keyed invocations of the long-lived Model service over the binding; provisioning per inference is the optional one-shot pattern, SEL16); it **reads a Skill** through the file interface and uses Workspace, Sandbox, **a native Tool and MCP**; Workspace narrowing and attachment; an external authorization with consent through the External API, and its credential used for an MCP call; a wrong-resource credential refused; **an authenticated user without $\operatorname{Allow}(u,c,\mathsf{access}(r,\sigma))$ gets no credential**; Worker replacement. **A non-pure Agent (one that commits external input) fails the purity predicate** |
| S5-H Recovery and confinement | keyed retry returns the receipt; same key with a different request conflicts; a released Tool result removed, and a retired ingress entry removed, with neither key recorded or dispatched again; a restore; **a Tool commit that fails after its external call: no committed result, and the run records no claim about the external effect**; a second Session holds no protected end; **an attempt to pass a protected end through an intermediary outside $H$ falsifies SEL-21's hypothesis, and the run shows where** |

Each run is one CEM transition sequence from a stated configuration. Every **model-internal** hypothesis of what is applied in it is established on that run, not assumed (canonical names, key uniqueness, the provider witnesses' effect obligations, retention ranges by evaluation, program conformance and retained histories). **Worker and external hypotheses are not established by a run**: $H_{\mathrm{NR}}$, $H_{\mathrm{scope}}$, $H_K$, $H_W$, $H_S$ and the optional patterns are about what a Worker does outside the model; two Workers with the same DEM trace may have different external effects. A run can only be consistent with them, its acquire, commit and release sequence being one they permit.

### SEL22.2 Runs

On each run the general results are applied: P-1 (`programs`), S-1 (`typed_run`), `RunHypotheses`, and each witness's contract on its retained history at every prefix (`…_satisfies_contract_throughout`). Facts computed on a run (`by decide`) are kept apart from these applications.

| Criterion | Lean | Transitions | Covered | Not covered, and why |
|---|---|---|---|---|
| S5-A Bootstrap | `Runs/Bootstrap.lean` | Core run C (20), unchanged | a standard provider registered in Root (`registered`) and provisioning by configuration (`configured_effect`, `provisioning_obligation`: `InitLinked`); contract P throughout for the configured provider, contract R for Root | — |
| S5-B Environments | `Runs/Environments.lean`, `Runs/EnvironmentsAdmin.lean`, `Runs/RegistryCreate.lean` | 14; 22; 7 | a Session $(R,U)$ initialized by SEL7.2 from an external `createSession` with E0, $\operatorname{Fwd}=\bot$ and no User Provider in $R$'s table; the initial admin end $e^-\in\mathit{Mgmt}_0$ kept by $R$, $e^+$ moved to $U$ and $SP$ keeping none of the ends it handed over (`ready`, `sp_keeps_none`; `session_handover`, `session_ready` applied); a valid credential without $\operatorname{Allow}(u,c,\mathsf{createSession})$ dropped and never provisioned; contract P and the effect obligations for the Session Provider and the User Provider, I0–I4 for $U$; a `grantAdmin` through a non-admin end refused ($\mathit{Mgmt}$ unchanged); a private provider registered with a description through an admin end; a nested registry resolving it through its parent; an admin's `create(svc, model)` spawning the child with typed initial data, registering `svc` with its spawn end and description and answering `ok`, and a second `create(svc, ·)` refused with nothing spawned (`created`, `duplicate_refused`), with Core's contract R and the standard registry contract throughout (`registry_joint_contract_throughout`) | E2 for the Session (E0 is shown); the admin run starts from a given configuration (provisioning by configuration is S5-A, Session initialization the Environments run); E1 Create, a Create with grants, and a lookup of the created child |
| S5-C Resolution | `Runs/Resolution.lean`, `Runs/Forwarding.lean` | 29; `Cycle` 27, `Delayed` 24 | upstream binding of the Model Provider; two outstanding forwards answered in reverse order, each request with its own binding; a locally denied name refused and not forwarded; budget 0 answered locally; `Fwd = ⊥` answers locally, and its contract excludes every forward (`no_forward_of_contract`, `fwd_bot_never_forwards`); a cyclic parent graph stopping after 3 forwards (`cycle_stops`); a delayed answer ignored and a later forward with a new key | — |
| S5-D Authorization and routing | `Runs/Routing.lean` | 39 | deferred dispatch: accepted, target resolved through `R` over later commits, dispatched later, task result grounded in the original dispatch (`results_grounded` throughout); a retry while accepted dispatches nothing; a retry after dispatch keeps the receipt, `Visible` to the principal (`receipt_visible`); another principal's valid credential not admitted (`BoundAuthorized`); an unregistered target never dispatched; a register through a non-admin end dropped; the far end moved before the read, so SEL-15's retention hypothesis fails and the reply comes from the new owner | a wrong *action* refused by the target (the criterion asks for a wrong target **or** action; the target is shown); the register uses a non-admin client end, not an end a lookup returned (an end a lookup returns connects to the service, never to the registry, so it cannot reach `R` at all); SEL-15 shown by computation, not applied as a theorem |
| S5-E Migration | `Runs/Migration.lean` | 31 | migration with consent (member notice, `migrateOut`, offer with a dup-allocated id, consent, Detach + Transfer, `moved`, Attach); an already-read request answered by `R₁` before the transfer; an unread request kept in the payload, accessible to and answered by `R₂`; an existing binding still usable; an offer through an end outside `MigAllow` and a `moved` without consent not acted on | the negative cases are shown as "no consent or Attach possible, state unchanged" (ignoring is always permitted); `migrateOut` refused for a registry member is not exercised (no member is a registry) |
| S5-F User Interaction | `Runs/UserInteraction.lean`, `Runs/InteractionRelease.lean`, `Runs/InteractionLifetime.lean` | 27; 21; 44, 17 | a question pending over several activations and resolved later; a direct and a delegated response; a wrong responder refused; a duplicate answered with the recorded resolution; an unauthorized user cannot see a resolved result (`observer_visible`, `non_observer_not_visible`); a response for a request a restore dropped refused. `Runs/InteractionRelease.lean` (21): the service reclaims a released result with its identity and responder, and over the whole history the resolution is the only one (`resolved_once`), authorized through a delegation (`authorized_by_delegation`) and the source of what the User executor still shows (`shown_outcome_grounded`). `Runs/InteractionLifetime.lean`, two runs of typed Standard Programs (`programs`): a question asked, shown, answered by delegation, replied, told, released and removed, and one that nobody answers withdrawn by an authorized operator, after which the service closes its channels and ends (44: `lifetime_contract`, `lifetime_announced`, `lifetime_removed`, `lifetime_reclaimed`); and a service that ends with the question pending, replaced by a new one (17: `abandoned_contract`, `abandoned_ended`) | `Visible` is computed on committed data (observation is an External API read, not a commit); liveness of an answer or a release |
| S5-G Agentic and external | `Runs/Agentic.lean`, `Runs/ExternalAuthorization.lean`, `Runs/AgenticResources.lean`, `Runs/AgenticFiles.lean`, `Runs/CredentialFlow.lean`, `Runs/WorkspaceScopes.lean`, `Runs/ScopeRelease.lean`, `Runs/WorkspaceLifetime.lean` | 26; relations; 34; 24; 27; 21; 11; 21 | a pure Agent with keyed inferences to a Model Provider and a call to a native Tool, a second inference on the results, Worker replacement; A1–A2, A3 key uniqueness, Pu1, T0–T3 throughout; a non-pure Agent fails Pu1; external authorization (consent flow, incomplete flow, wrong resource, authenticated user without `Allow`, invalid credential) on a concrete Auth Service instance, `Auth.Sound`; the Agent binds the Model Provider once through a standard registry (`resolved_once`) and makes three inferences over the binding, each on the previous result (invocations of one long-lived Model service, not provisionings); it reads a Skill through the Workspace file interface within scope (W0–W3 throughout) and uses a Sandbox and an MCP adapter (described instances, `described_sound`); `acquireCredential` gives a pending flow, `resolveAuthorization` the credential reference after the external completion, and the client calls the MCP adapter with it and records the result, while the same reference for another resource is not accepted and nothing is recorded or written (`pending_then_credential`, `credential_used`, `mcp_result_received`, `wrong_resource_not_accepted`, `wrong_resource_not_recorded`; T0–T3 for both services throughout); a Workspace narrowing from $\{1,2\}$ to $\{1\}$ by dup across the caller's end, the narrowed end transferred to another executor, a read within scope completed and a read outside left an intent with no reply, `attach({2})` issuing a credential for a scope below the caller's, a narrowing to $\{3\}\not\sqsubseteq\{1,2\}$ left an intent with the scope record unchanged (`scope_attenuation` applied with its hypotheses checked, `attenuation_hypotheses`); a narrowed scope and its released result removed once the narrowed channel is closed, with `scope_attenuation` applied after the removal, and a removal before the close or a scope for a closed channel refused (`scope_reclaimed`, `set_once`, `early_removal_refused`, `reuse_refused`); `Runs/WorkspaceLifetime.lean`, a run of typed Standard Programs: a scope narrowed for a client, used, its end handed back, the channel closed and its scope, bound and results gone, with the SEL11 contract at every prefix (`lifetime_contract`, `lifetime_reclaimed`) | the binding, files, credential and scope parts are separate runs from separate configurations, not one chained run; in the files run the Agent reaches the services through initial ends; the MCP adapter's acceptance reads the deployment's credential relation, not the Auth Service's record; the Workspace witness writes no refusal message (refusal is an intent left open); the fail-closed case of an end with no scope; what a Sandbox reaches with a credential ($H_K$, isolation external); $H_{\mathrm{MCP}}$, $H_{\mathrm{ops}}$, $H_{\mathrm{cred}}$, $H_{\mathrm{auth}}$ are external; no OAuth, MCP server or transport is modelled |
| S5-H Recovery and confinement | `Runs/Recovery.lean`, `Runs/Confinement.lean`, `Runs/ToolRelease.lean`, `Runs/IngressRetirement.lean`, `Runs/ReleaseLifetime.lean`, `Runs/AcknowledgedCancellation.lean`, `Runs/ResultRetirement.lean` | 24; 9; 2; 2; 14; 2; 3 | the releasing Tool witness on a CEM run: a call, its result, the caller's release and a duplicate call of the key, then the caller's end handed to the Tool and the channel closed; the released result is removed (`result_released`), the duplicate is not recorded and gets no reply (`duplicate_refused`), and the close drops the ends' record and bound (`channel_reclaimed`), with P-1 and T0–T3 on the Tool's retained history (`programs`, `tool_satisfies_contract`); the acknowledging User witness on two commits: an accepted request cancelled by the principal's acknowledgement before dispatch, with I0–I4 (`contract`, `request_cancelled`) and the key not admitted again (`readmission_refused`); a Tool `done` entry removed after the caller's release, with T0–T3 on the run, and a later call of the released key executed again violating T0 (`entry_removed`, `rerun_refused`, SEL-3 item 6 applied: `released_never_reintroduced`); a User executor `Dispatched` entry removed with its key retired by the principal's acknowledgement (`retirement_acknowledged`), with I0–I4 on the run, and a readmission of the retired key violating I0 (`entry_retired`, `readmission_refused`, SEL-16 applied: `retired_after_dispatch`); a task result recorded from the reply to the dispatch, then removed with its retired key, with I0–I4 and `ResultsGrounded` (`contract`, `results_grounded`, `result_retired`), and the result recorded again from a duplicate reply violating `ResultsGrounded` (`late_result_refused`); a Tool commit that fails after its external call (no committed result, no claim about the external effect); a keyed retry returns the receipt; same key with a different request ignored; a restore and declared uncertainty (T3); SEL-21 applied to a segment with every hypothesis checked: the second Session holds no protected end; a transfer to an intermediary outside `H` falsifies the transfer hypothesis exactly at its commit (`transfer_hypothesis_fails`, `step_clauses_hold_elsewhere`, `protected_end_leaves`) | the confinement run's executors run no program (SEL-21 does not depend on programs); Sessions are represented by their executors |

### SEL22.3 What the runs apply

The general SEL theorems applied as theorems on a run are SEL-6 (`scope_attenuation`, S5-G), SEL-18 with its observed resolutions (`interaction_correctness`, `resolution_authorized`, `observed_visible`, S5-F) and SEL-21 (`capability_flow`, S5-H), with Session readiness (`session_handover`, `session_ready`, S5-B). The other theorems of SEL20 are non-vacuous through their program hypotheses: the witnesses' contracts (T0–T3, W0–W3, A1–A3, I0–I4, the registry, provider and User Interaction contracts) hold on every run throughout, and the runs compute the corresponding conclusions on committed data (for example the recorded Tool results, the grounded task results, the bounded forwarding and the migration's ownership facts) without applying the general statement.

## SEL23. Example System

The Example System is designed in [`example-system.md`](example-system.md). It is a target application built from Core, SEL and developer programs, outside SEL's completion. The acceptance runs (SEL22) are slices of it.

## SEL24. Exclusions

**Not in SEL (design rule 0).** Entelia's own authentication, roles, policy language; a Session type or program; Session lifecycle and configuration in SEL; Workspace, Sandbox, Model, MCP, human interaction, Workflow as standard types; a generic Environment type; a Subagent type; an external-effect framework; exactly-once.
