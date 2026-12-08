# SEL revision 5: requirements analysis and proposal

**Proposal revision 2, 2026-12-08, `docs/sel-spec`, base `0714da4`.** Revision 1 (`7ec1bd0`) analysed the review asking that SEL supply the system environment of a real service. Revision 2 integrates the second review round:
- corrections to N1–N6;
- the Workspace-aware and agentic environment;
- the Auth Provider and Auth Service;
- external credential mediation;
- the generic external-functionality interface with MCP as its first realization;
- split acceptance scenarios.

Two passages of that round were cut off in the paste: the Session-executor section and "10. 최종적으로 SEL이 제공할 구성". This revision uses the completion table of the last message (§0 below) as the scope, and the stated decomposition Session = GeneralRegistry + ExecutorManagement + AuthenticatedIngress + EventRouting (§3, N7).

This is a **proposal only**: `spec/sel.md` and Lean are unchanged. Revision 4's definitions, the approved L1 statements and the L2 proofs (`0714da4`) stay as they are.

Every requirement is classified by rule 0:
- **(D) derived:** Core, CEM or revision 4 gives it. Recorded, with no new definition.
- **(N) new contract:** independent programs must agree on it and nothing existing gives it. Given with the four answers.
- **(O) outside the formal model:** deployment, implementation, external protocol or Example System.

Some proposals **reopen approved decisions**. They are marked ⟲ and listed in §7.

## 0. Completion scope

SEL completion gains the requirement that SEL supplies a working environment for Agents, not only the means to run them. There are three composable environments over an unchanged Core:

| Environment | Standard functionality |
|---|---|
| Authenticated User Environment | Auth Provider and Auth Service (N8), Session Provider, Session (N7), managed registries (N1, N2), authorized actions (N3), private providers (SEL9) |
| Workspace-aware Execution Environment | Workspace with scopes and attachment (SEL7, SEL8), the resource interface (N10), Sandbox, native Workspace tools |
| General Agentic Environment | any harness (SEL5, unchanged), Skills, tool discovery and binding (N11), Models, MCP as the first external adapter (N12), subagents, Human service (N6) |

**Excluded:** A2A, ACP and any other external protocol, from both the specification and the acceptance scenarios. No abstraction is shaped in anticipation of them (rule 0).

Unchanged boundary (SEL0):
- every component is an ordinary executor;
- no Engine state, operation, right or transition is added;
- no Agent architecture, activation or scheduling pattern is mandatory.

## 1. Scenario

The Coding Agent system as one CEM run from the bootstrap. Every step is an ordinary commit.

1. **Bootstrap.** The administrator creates the standard providers (Auth, Session, Registry, Configured, Agent, Tool, Workspace, Sandbox, Human, MCP) and registers them in Root.
2. **Authentication and Session.** An external request with a credential reaches the Session Provider. The Auth Service verifies it (N8), and the Session gets exactly the allowed names (SEL-1).
3. **Project environment.** The Session obtains a managed project registry $P$ and holds its management end (N1). Through configured providers it obtains a private Coding-Agent provider, a Sandbox provider, a Human service and an MCP executor, and registers them in $P$ with descriptions (N2).
4. **Resources.** A Workspace service for the project. The Coding Agent gets a read-write scoped end and the Reviewer a read-only one (SEL7).
5. **Task.** External API → Session, authorized for this action on this target (N3) → a call to the Coding Agent (SEL3). Retries carry a key (N4).
6. **Agentic work.** The Agent:
   - reads its Skills from the Workspace (§2);
   - discovers and binds Model, Sandbox, Workspace tools and MCP operations through $P$ (N11);
   - edits files and runs tests on the same Workspace (N10);
   - provisions a Reviewer with read-only access. The composition depth is unbounded and need not be a tree.
7. **External authorization.** The MCP executor needs an OAuth grant. The Auth Service mediates; the user consents through the Session and the External API; the MCP Worker calls the external server with a credential valid for that server (N9, N12).
8. **Human approval.** The Agent calls the Human service. An authenticated user allowed to answer that request answers through the Session (N6).
9. **Failure, retry, restore.** A Worker is replaced, an API request is retried and a restore drops a suffix. Requests, records and tables are those of the retained histories; external grants are not undone by the restore (N9).
10. **Result.** The committed result reaches the authorized user through the Session (K4 egress).

**Confinement claim.** A second Session $B$ holds no endpoint of a protected set of channels of the project, directly or through any chain of executors (N5).

## 2. What already exists (D) and what is outside (O)

Rows of revision 1 that are unchanged are kept short.

| Requirement | Class | Derivation or reason |
|---|---|---|
| Standard providers installed in Root | D + O | Each is a configured provider (SEL9). Which ones a deployment installs is a deployment choice; SEL11 lists the standard configuration |
| Registration in Root is not exposure | D | SEL-1: a Session receives only $A(u,c,\Lambda)$ |
| Composition to any depth, as a graph | D | Core C5, C6, and `composition_unit` per link |
| Per-target decisions $\operatorname{Allow}(u,c,(s,a,r))$ | D | $\mathcal Q$ is abstract in SEL1 |
| External API, gateway, no Engine payload insertion, acknowledgement after commit | D | CEM K4, DEM D7 |
| Event lifecycle | D + O | Received and Authorized-before-commit are outside the model (O). Committed, Dispatched and Completed are notations on retained histories (D) |
| Task request and response; registry requests | D | SEL3, A1–A3, SEL-4; Core R |
| Recovery of requests, results, tables | D | SEL-3, SEL-5, SEL-10 item 2, `retained_linked`, R-1 |
| **Workspace binding** $(w,e,\sigma)$ | D | $e$ is a held endpoint and $\sigma$ the service's scope record for it (SEL7); $w$ is the service's resource. Authority is the scope record plus ownership, never a Workspace id in an Agent's data (W2, `ScopeAttenuation`). Recorded as a notation, with no definition |
| **Workspace-aware execution** (Agent, Tool, Sandbox use the granted scope) | D + hypotheses | Service access: W0–W3 and SEL-6. Direct access: attachment (SEL8) with $H_W$, $H_K$, $H_{\mathrm{scope}}$. Guarantees about committed results are separated from guarantees about external storage: the latter rest on those hypotheses, never on the journal |
| **Skills** | D (+ N10) + O | A Skill reference is a Workspace location; reading it is a Workspace read (N10). "Required tools" in a Skill is a declaration and confers nothing: tools are obtained by lookup (N11). Formats, directory layout and interpretation are the harness's and the SDK's |
| **Agentic composition** $\operatorname{AgenticAgent}(a)$ | D | A conjunction of existing and proposed contracts (Agent A1–A3, E0–E3, Workspace scopes, N11). Rule 6: composition, not a kind. Kept as a notation; it becomes a Lean definition only if a theorem uses it |
| Generic external functionality: Discovery, Binding, Invocation, Result, Recovery | D, except operation descriptions (N11) and authorization (N3, N8, N9) | Discovery is SEL6 listing; Binding is lookup (R-5); Invocation and Result are SEL3 and SEL-4; Recovery is SEL-3 with $H_{\mathrm{NR}}$ |
| MCP protocol, OAuth, OIDC, PKCE, token refresh, server discovery, STDIO credentials | O | External protocols, implemented by Workers and libraries; never formalized |
| MCP export (external MCP clients reach Entelia executors) | D | An External API front (K4) that authenticates by the MCP standard and passes verified requests to a Session (N3, N4) |
| Worker telemetry and diagnostic APIs; Worker supply | O | Implementation. K4 excludes logical state changes outside a commit |
| Real-time revocation of policies or capabilities | excluded | SEL1. No contract proposed |
| A2A, ACP, other protocols | excluded | §0 |

## 3. New contracts (N)

Each is a program contract: a hypothesis of the theorems that use it, never a condition for execution.

### N1. Managed registry (corrected)

A Generic Registry whose role separates **management** (Create, register, unregister, management-end creation) from **access** (lookup, list). It has three parts, as the review asked: acceptance, effect obligation and grant of management.

1. **State.** A set $\mathit{Mgmt}\subseteq O_R$ of the registry's own ends, recorded in its data. $\operatorname{Init}$ puts only the handover end in it.
2. **Acceptance.** Management requests are accepted only through ends in $\mathit{Mgmt}$. Access requests are accepted through any end the registry holds that is not a table entry.
3. **Effect obligation.** Every change of the table, both additions and removals, and every Create is the effect of an accepted management request in the same commit. This is stronger than Core R, where removals are free. *Decision requested:* whether the registry's own maintenance (removing entries whose endpoint it no longer owns) is also excluded, or allowed as a stated internal effect.
4. **Grant of management.** $\mathit{Mgmt}$ grows only when the registry makes a new end and returns it as the result of an accepted management request through a management end, as narrowing is (W1). It shrinks only when the registry no longer holds the end. Ends made by lookups or grants are dups and are never added.

The four answers:
- **Why necessary:** the project registry must be modifiable by the Session and its delegates but not by Agents that only use it. Two independent clients cannot know which ends may register.
- **Why SEL:** an interoperability policy of a Core program; Core leaves $\operatorname{Allow}$ to developers.
- **Why not derived:** Core R grounds additions only, never removals, and records no management ends.
- **What it excludes:**
  - registration or removal through access ends;
  - management obtained by lookup or grant;
  - removal not caused by a management request (subject to the decision in 3);
  - roles, groups, RBAC.

Theorem candidate: **management attenuation**, the analogue of SEL-6: every end in $\mathit{Mgmt}$ is the initial end or a management result.

### N2. Described registration (completed)

The request set of a managed describing registry is as follows. Each request uses Core R's own conditions; none is a new mechanism.

| Request | Meaning |
|---|---|
| `register(n, f, δ)` | Core register (the endpoint is owned by the registry, R's condition), with $\Delta'(n)=\delta$ in the same commit |
| `create(n, τ, d, δ)` | Core Create with its entry, and $\Delta'(n)=\delta$ in the same commit |
| `unregister(n)` | removes the entry and $\Delta'(n)$ in the same commit |
| `lookup(n)` | Core lookup (R-5) |
| `list` | SEL6 listing (D1), agreeing with the current table |

The four answers: as in revision 1. **Why necessary:** a registrant must rely on its description being what listings show. **Why SEL:** descriptions are SEL6's. **Why not derived:** D1 relates listings to $\Delta'$, not $\Delta'$ to requests. **Excludes:** descriptions changed except by accepted requests of the registry; a description schema (N11 fixes only what interoperation needs).

### N3. Authorized actions with effect correspondence (corrected)

Every commit of a Session acting on external input $m$ must link three things:
- the **authenticated principal**: $\operatorname{Auth}(\operatorname{cred}(m))=(u,c)$;
- the **authorized action**: $\operatorname{Allow}(u,c,(s,a,r))$ with $\operatorname{dec}(m)=(s,a,r)$;
- the **effect correspondence**: the commit's effects are those of action $a$ on target $r$, and on no other target.

The target $r$ is resolved through the Session's own committed routing data, which consists of:
- its table;
- endpoints it holds, including management ends of registries it created;
- keys of pending requests;
- results of its own lookups in nested registries.

Knowing a name gives no authority. A target is reachable only through an endpoint the Session holds.

The four answers:
- **Why necessary:** authorization succeeding says nothing about the effect being applied to the authorized target (the review's Agent X / Agent Y example). Dynamically created Agents and nested registries are targets too.
- **Why SEL:** $\operatorname{Auth}$ and $\operatorname{Allow}$ are SEL1's.
- **Why not derived:** the current obligation checks only the user's identity, not the action, the target or the effect.
- **What it excludes:**
  - effects on targets other than the authorized one;
  - authority from names or from identities claimed in messages;
  - a global executor directory;
  - JWTs carried in internal messages.

⟲ This changes SEL2.2's approved external-input obligation, which becomes the special case where Allow holds exactly for the Session's user.

### N4. Keyed ingress (now recommended)

Retries are a confirmed requirement. Keyed external requests are recorded per key scope, which is the user together with the Session, as Tool calls are recorded (T0–T2):

| Situation | Result |
|---|---|
| new key | a new request |
| same key, same request | the recorded receipt |
| same key, different request | a conflict; never the old result |
| another user or Session | a separate key scope |
| receipt dropped by a restore | outside the deduplication guarantee (stated, as SEL-3's limit) |

Unkeyed requests are not made idempotent. The contract also links the recorded receipt to the dispatch that followed it (Committed → Dispatched).

The four answers: **Why necessary:** clients retry, and a retried submission must not dispatch twice. **Why SEL:** it governs how independent clients address a Session. **Why not derived:** the Tool record is defined on channel calls, and external input is not a channel read. **Excludes:** exactly-once across a restore that drops the receipt; idempotence of unkeyed requests.

### N5. Capability confinement (restated after the counterexample)

**Counterexample to revision 1:**
1. $X$ transfers a protected end to a trusted executor $T$.
2. $T$ transfers it to $Y$.

Revision 1's hypotheses hold and the conclusion fails. Revision 1 also protected only channels created by $X$ after $t_0$.

**Restatement, on Core ownership semantics only.** Over a run from $t_0$:
- a set $K$ of **protected channels** is given at $t_0$, including existing private services;
- a set $H$ of **permitted holders** is given (the environment and its trusted executors), with $Y\cap H=\emptyset$.

Hypotheses:
1. **Initial:** at $t_0$, every endpoint of a channel in $K$ is held by $H$.
2. **Closure under flow:** no commit by a member of $H$ transfers an end of a $K$-channel to, or creates one in, an executor outside $H$. This applies to every member of $H$, trusted ones included.
3. **Peer dups:** no dup across an end of a $K$-channel gives a new end to an executor outside $H$. A dup gives the dual's owner a new end (Foundations Rule 5.5), so the condition is on the dup's target.
4. **Growth:** a channel created by a commit of a member of $H$ joins $K$ when the creating commit says so (stated per channel), and an executor created by a member of $H$ joins $H$ when it is spawned with a $K$-end, so new executors are covered.

**Conclusion:** at every state of the run, every end of a $K$-channel is held by a member of $H$. In particular, no executor of $Y$ holds one.

- **Restore:** a restored state is the replay of a journal prefix. That state occurred earlier in the run, so the invariant holds there too. To be proved, not assumed.
- **Not claimed:** physical network isolation, data secrecy, or channels outside the Engine (external APIs, attachment credentials, Workspace contents). They are stated as outside the theorem.

The four answers: **Why necessary:** confinement is otherwise only computed on runs, and the trusted-executor case needs indirect flows. **Why SEL:** it states when SEL environments are private, using the Core ownership rules. **Why not derived:** no Core or CEM theorem states confinement of a set of holders. **Excludes:** confinement for arbitrary programs; confinement through external channels.

### N6. Human service (completed)

A Human service is a Tool (T0–T3) whose external function is a person, with **authorized resolution**.

1. **Request identity.** A response names its request by the Human service, the key and the **introducing occurrence**: the generation and journal position of the record that introduced the intent. Records carry the generation and restore increments it, so a late response to a request dropped by a restore cannot resolve a new request that reuses the key. No new Engine identity is introduced.
2. **Two paths with one guarantee:**
   - *direct*: the service reads external input with a credential;
   - *delegated*: an authenticated user answers through their Session, which forwards an authorized response (N3) through an end it holds to the service. The service accepts forwarded responses only through ends recorded as delegation ends, granted by the service as management results (as in N1).

   In both paths: $\operatorname{HumanResult}(q,r)\Rightarrow\exists u.\ \operatorname{AuthorizedResponse}(u,q,r)$. The Session's authorized forwarding is linked to the service's result introduction. No credential needs to travel in internal messages.
3. **Waiting:** a pending request is a committed $\mathsf{intent}$. No Worker holds a right while waiting, and another Worker resolves it later (T-records, SEL-3).

The four answers: **Why necessary:** independent Agents and user interfaces must agree on who may answer and on what an answer resolves. **Why SEL:** it uses $\operatorname{Auth}$, $\operatorname{Allow}$ and Tool. **Why not derived:** T0–T3 say nothing about the responder or about request identity across restores. **Excludes:** a guarantee that anyone answers; modelling decisions; addressing by Worker.

### N7. Session as an environment manager ⟲

Session = GeneralRegistry + ExecutorManagement + AuthenticatedIngress + EventRouting, as a composition of roles in one Standard Program (as Core Run D), not a new machine operation. Its parts:
- **General registry:** the Session is a managed registry (N1, N2) for the user. Its initial table is the provisioned $T$ (SEL-1, unchanged). Later additions and removals come only from authorized user actions (N3) or management requests through its management ends.
- **Executor management:** provisioning, delivery and termination requests on executors the Session reaches, each as an authorized action (N3).
- **Authenticated ingress:** N3 with N4, verified by an Auth Service (N8) or VerifiedAuth.
- **Event routing:** external events (task results, human requests, authorization prompts) are delivered through the Session's egress; Committed, Dispatched and Completed are as in §2.

The four answers:
- **Why necessary:** the scenario needs per-user dynamic environments (steps 3, 6), and the review places the user registry in the Session.
- **Why SEL:** the Session is SEL's.
- **Why not derived:** SEL2.2 fixes the Session's table (S1 F13).
- **What it excludes:** a Session type or mechanism in the Engine; additions to the table except by N1/N3.

⟲ Reopens F13 ("the Session's table stays fixed"). SEL-1 then holds at creation, and SEL-7's listing claim holds over the current table. *Alternative:* keep F13 and give each Session a separate managed user registry. That changes no approved text.

### N8. Auth Provider and Auth Service ⟲

- **Auth Provider:** a configured provider of Auth executors. **Auth Service:** a Tool (T0–T3) whose external function is an identity provider or policy engine (OIDC, API key, enterprise system: O).
- **Requests:** `authenticate(cred)`, `authorize(u, c, a, r)` and `validateDelegation(ctx, a, r)`.
- **Answer obligation:** keyed grounding, with result relations given by SEL1's relations:
  - an ok-answer to `authenticate` is $\operatorname{Auth}(\mathit{cred})=(u,c)$;
  - an ok-answer to `authorize` holds only if $\operatorname{Allow}(u,c,(a,r))$;
  - delegation answers hold only within the delegated scope.
- **Who decides:** every consumer (Session, Registry, Provider, Workspace, Human service, Agent, Tool) keeps its own acceptance policy and effect obligations. An Auth answer is evidence its policy may use, never a substitute for it.

The four answers:
- **Why necessary:** with Auth only as an abstract relation checked by each Worker (VerifiedAuth), independently written Session, Human service and external tools have no common interface, and their authentication does not interoperate.
- **Why SEL:** SEL1 owns Auth and Allow.
- **Why not derived:** nothing relates an executor's answers to Auth or Allow.
- **What it excludes:**
  - an Entelia identity system, role model or policy language (the external relations stay external);
  - trusting an Auth answer in place of one's own policy;
  - a user id in a message as authority.

⟲ Reopens SEL1's exclusion of an Auth executor (rule 0, revision 3). The relations Auth and Allow are unchanged; the executor makes them reachable by message.

### N9. External credential mediation

The Auth Service also mediates credentials for external resources:
- **Requests:** `acquireCredential`, `resolveAuthorization` (consent callbacks) and `refreshCredential`.
- **Meaning:** $\operatorname{CredentialFor}(k,u,r,\sigma)$: credential $k$ gives principal (or delegated subject) $u$ access of scope $\sigma$ to external resource $r$. An external relation, like Auth; its truth is an implementation hypothesis.

Contract:
1. The service issues a **credential reference** for $(u,r,\sigma)$ only on an authorized request: an Allow for $u$ on $r$, and a delegation within scope when the requester acts for $u$.
2. Committed data holds only opaque references and authorization-request state. Secrets are never in messages, the journal or Workspace contents (stated as an implementation obligation, $H_{\mathrm{cred}}$).
3. An Entelia credential confers nothing on external resources. A credential is bound to its resource, principal and scope.
4. **Recovery:** a replacement Worker resolves the reference again. A restore drops references and request state from the retained history but does not revoke external grants or tokens (stated, as the outside world is not restored).

The four answers: **Why necessary:** MCP and other external tools need credentials valid for their own server, obtained through user consent mediated by the Session; independent tools must agree on how to get them. **Why SEL:** an authorization contract between SEL programs. **Why not derived:** Workspace attachment (SEL8) covers credentials for Workspace resources only. **Excludes:** formalizing OAuth, OIDC, MCP or a credential store; passing Entelia tokens to external servers.

### N10. Resource interface (standard operation interpretation)

A Workspace may declare the **file interface**. Its operations are `list`, `stat`, `read`, `write` and `delete`, besides `narrow` and `attach`. Each is an interpretation of SEL7's `op` with laws on $F_{\mathrm{op}}$, within the scope:
- read after write returns what was written;
- delete removes;
- list agrees with stat;
- operations outside the scope are refused (W2).

The laws concern the external storage and are hypotheses of the same kind as $H_W$. The contract is that a Workspace declaring the interface answers by these laws.

The four answers: **Why necessary:** independently written tools (Python runner, editor, Git, MCP) must act on the same project files with the same meaning. **Why SEL:** SEL7's `Op` and $F_{\mathrm{op}}$ are abstract. **Why not derived:** nothing fixes their meaning. **Excludes:** a mandatory backend; requiring every Workspace to be file-like; Engine file primitives.

### N11. Operation descriptions and description soundness

A description may declare **operations**: identifiers with input and result descriptions. **Soundness:** a Tool whose description declares operation $o$ accepts calls of $o$ with inputs as described and answers results as described; it accepts no undeclared operation.

The four answers:
- **Why necessary:** an Agent from one developer must discover and call a tool from another (Discover, Bind, Invoke). SEL6 leaves interface identifiers and schemas to the SDK, and D1 makes listings agree with descriptions but not descriptions with tools.
- **Why SEL:** descriptions and Tool are SEL's.
- **Why not derived:** no relation exists between a description and the tool's behaviour.
- **What it excludes:** a schema language (the SDK's); a single "ExternalProtocol" type; required capabilities granting authority.

One executor may offer several operations, or each operation may be a separate Tool.

### N12. MCP adapter (first realization of the external interface)

An MCP executor is a Tool satisfying N11. Its declared operations correspond to tools the MCP server advertised, and a call of $o$ is answered by the MCP server's result for that tool. The correspondence is an implementation hypothesis on its Worker ($H_{\mathrm{MCP}}$, like $H_{\mathrm{NR}}$). It authenticates by N9 with credentials valid for that server. MCP resources and prompts are content read through the adapter (as Skills are read through a Workspace).

Classification: the contract is N11. MCP itself is O, and the adapter is a **witness**, the first concrete check that the generic interface is realizable. It is not a new kind (rule 6).

## 4. Theorem candidates

| Candidate | Status |
|---|---|
| Management attenuation (N1) | new Lean theorem, the analogue of SEL-6 |
| Registration correctness (N1, N2) | derived from R-1 with N1 and N2 |
| Authorized action with effect correspondence (N3) | derived, like SEL-2 |
| Keyed ingress record and receipt stability (N4) | new Lean theorem, the analogue of SEL-3 |
| Capability confinement (N5) | new Lean theorem, restore included |
| Authorized human response, both paths (N6) | new Lean theorem (delegated path), with SEL-4 |
| Auth answer soundness (N8) | derived from keyed grounding (SEL-4 shape) |
| Credential reference soundness (N9) | derived from N9's effect obligation |
| Description soundness used by a caller (N11) | derived from N11 with SEL-4 |
| Recursive composition, any depth | derived (`composition_unit` per link) |

## 5. Acceptance criteria

The criteria can be met in one or more runs; each must be checked explicitly.

| Scenario | Checked |
|---|---|
| S4-A Bootstrap | standard providers created and registered in Root |
| S4-B Dynamic environments | a managed project registry, a nested registry, a private provider, registration with descriptions |
| S4-C Authorization | an authorized task reaches the right target; a request for a wrong target or action is refused; a lookup end cannot register |
| S4-D Confinement | another Session holds no protected end, including after a flow through a trusted executor that obeys N5's hypotheses (and a variant that breaks them, shown to violate the conclusion) |
| S4-E Human interaction | a direct and a delegated response; a wrong responder refused; a late response after a restore does not resolve a new request |
| S4-F Recovery | a Worker replaced; a retried keyed request returns the receipt; a same-key different request conflicts; a restore |
| S4-G Agentic and external | Skills read from the Workspace; MCP and native Workspace tools discovered (N11) and called by one Agent; an external authorization with consent through the External API; an incorrect-resource credential refused; credential reference recovery after Worker replacement |

## 6. Order

1. Approve the scope (§0) and the scenario (§1).
2. Approve the classification (§2).
3. Approve or reject each of N1–N12, deciding ⟲ items explicitly.
4. Write the `spec/sel.md` revision 5 sections.
5. L1 definitions and statements, then approval.
6. Proofs.
7. Witnesses: MCP adapter, a Workspace-aware native Tool, Auth Service, Human service, managed registry, Session.
8. Runs for S4-A–S4-G.

## 7. Decisions requested

1. Scope (§0): SEL completion includes the three environments; A2A and ACP are excluded.
2. The classification of §2. Workspace binding, Skills, agentic composition and the generic Discovery/Binding/Invocation/Result/Recovery are derived (notations, no definitions).
3. N1–N6 as corrected, including N1's question on internal maintenance.
4. ⟲ N3: SEL2.2's external-input obligation generalized.
5. ⟲ N7: the Session becomes a managed user registry (reopens S1 F13), or the alternative of a separate managed user registry per Session.
6. ⟲ N8: an Auth Service executor (reopens SEL1's exclusion); N9 credential mediation.
7. N10 resource interface; N11 operation descriptions and soundness; N12 MCP as the first adapter (a witness).
8. **Revision 4's L3/L4.** Recommendation: hold the S1–S3 runs until the revision 5 definitions are approved, since N3 and N7 change the Session that S1 and S3 exercise. Tool and Workspace witnesses (unaffected) may proceed after the L2 proof review.
