# Entelia-SEL revision 4: scope proposal (Workspace, Sandbox, Skills, Discovery, Provisioning)

**Proposal for review, 2026-12-08, on `docs/sel-spec`. Not approved; no Lean for the added scope before approval.** It revises the scope of [`spec/sel.md`](../spec/sel.md) revision 3 (approved 2026-12-07), as the user asked on 2026-12-08: Workspace and Sandbox are standard functionality; Skills are not Tools; discovery, provisioning of standard executors, MCP, delegation and workflows must be covered. Revision 3's SEL1–SEL5, the L1 definitions (`ea1cf05`, approved with corrections `d6816fc`) and the planned L2 theorems (SEL-3, SEL-4) are kept unchanged, with one small extension (§4.1, descriptions in the Session table). Core, CEM and the lower models are unchanged (v0.1.0).

Method (CLAUDE.md rules 0–2, `DESIGN_PRINCIPLES.md` §0, §3): each requirement below is one the user established. For each, the question is whether independently developed programs must agree on something Core and revision 3 do not already give. Where they need not, the item is a derivation, a template, or SDK work, and gets no SEL definition. Each proposed definition has its four answers.

## 1. Requirements derived from the intended systems

The reference harnesses (Pi, OpenClaude, OpenCode, Codex, Hermes, as the user listed them) are requirement sources, not architectures. What they share, and what Entelia must therefore let independent programs compose:

| # | Requirement | Source of the need |
|---|---|---|
| Q1 | Interchangeable Agent harnesses and model implementations | every harness separates the loop from the model backend |
| Q2 | Tools with results and effects under failure | revision 3 (SEL4) |
| Q3 | Persistent Workspaces, shared by Agents, Tools and Sandboxes, each within its own scope | files, source code, memory, artifacts live outside the agent |
| Q4 | Sandboxes: isolated external execution with direct, authorized Workspace attachment | `git`, builds and interpreters need a real filesystem |
| Q5 | Skills, instructions and memory as knowledge, not execution authority | Skills are procedures; running their scripts needs a Sandbox or Tool |
| Q6 | Discovery of available Tools, Agents, Providers and resources, apart from access | an Agent may not know names in advance |
| Q7 | Provisioning of every standard executor with its initial state, resources and access | an Agent is a program plus the environment it starts with |
| Q8 | MCP import and export | external interoperability |
| Q9 | Delegation, and deterministic and agentic workflows | subagents; graph-shaped flows whose nodes are functions, Tools, Agents, humans, workflows |
| Q10 | Develop, register, discover and provision custom programs | the development loop |
| Q11 | Restore does not undo external state; the contracts say what holds instead | Entelia's restore is internal |
| Q12 | A logical task's lifetime is independent of an activation's: no right is held across a wait for an independently executable service, and uncommitted work is kept small (amendment 2026-12-08, §4.6) | an Agent that calls a model inside its activation loses the call's progress on Worker failure, cannot observe new inputs meanwhile, and may repeat the call |

## 2. Standard assets and their relationships

Design categories, not new machine types: every executor below is an ordinary executor (`cem.md` K4); every resource is outside the state.

| Category | Assets | Mathematical status |
|---|---|---|
| Executor programs | Session Provider, Session, Agent, Tool, Workspace service, Sandbox, Catalogue (a registry), Workflow, Providers | SEM programs; standard ones meet SEL contracts |
| External resources | Workspace resource, Sandbox runtime, MCP servers, model backends, identity providers | external functionality $\mathcal F$ and assumptions $H_{\mathcal F}$ (`core.md` C3.7) |
| Knowledge assets | Skills, instructions, memory | data: Workspace content or initial data. Data carries no authority |
| Interoperability contracts | Authorization (SEL1), Call (SEL3), Discovery (§4.1), Tool (SEL4), Agent (SEL5), Workspace scopes (§4.2), Attachment (§4.3), Sandbox (§4.4), configured provisioning (§4.5) | SEL definitions |
| Generic templates | Generic Provider and Registry (Core), Generic Tool, Generic Agent, Workspace service, Sandbox service, Catalogue | Standard Programs (C9) meeting the contracts; L3 witnesses |
| Adapters and implementations | MCP adapters, model APIs, filesystems, object storage, Docker or VM sandboxes, Pi/Codex/Hermes adapters | SDK and integrations; outside the model |

Relationships (one system, all edges are channels or external configuration):

```
external user ──(credential)──▶ Session Provider ──provisions──▶ Session (registry: name ↦ endpoint, description)
Session ──E3 delivery──▶ Agent / Workflow  (their environment: lookup and list through the Session)
Agent ──call──▶ Tool, Model Tool, MCP-import Tool          (Call protocol, SEL3/SEL4)
Agent ──call──▶ Workspace service ──external──▶ Workspace resource     (access pattern A)
Agent ──narrowed Workspace endpoint──▶ Sandbox ──attach──▶ Workspace service
Sandbox runtime ──credential (external, direct)──▶ Workspace resource  (access pattern B)
Agent / Workflow ──provisioning request──▶ Provider ──▶ subagent, Sandbox, Tool (configured provisioning)
```

## 3. What is derived, with no new definition

| Requirement | Why Core and revision 3 already give it |
|---|---|
| Q1 harnesses | SEL5: any harness is $\mathcal F_A$; a harness choice is the child's type or its $\mathcal F_A$ parameter, chosen by a provider policy (§4.5) |
| Q1 models | a model backend is a Tool with the read-only class: the recorded result (SEL-3) makes a nondeterministic answer stable under replay and restore of the retained history. The request schema is an interface description (§4.1), agreed in the SDK, not in SEL |
| Q5 non-authority of Skills | authority is held endpoints; ownership changes only by spawn, dup, xfer and close (M5), never by data a program reads. A Skill in data can give no endpoint. Running a Skill's script needs a Sandbox or Tool endpoint the Agent holds. Limit: a credential written inside data is a bearer secret (§4.3) |
| Q5 instructions, memory | Agent initial data ($h_0$) or Workspace content; memory algorithms are the harness's |
| Q8 MCP import | a Tool whose $\mathcal F_T$ is the MCP server (adapter); MCP `tools/list` maps to that Tool's description or to Catalogue entries. No contract beyond SEL3/SEL4 |
| Q8 MCP export | the External API (`cem.md` K4) exposing a Session; the adapter maps MCP request ids to keys $\kappa$ and credentials to $\operatorname{cred}$; the Session's external-input obligation (SEL2.2) applies |
| Q9 delegation | provisioning with E3 delivery (`core.md` C6.1) and calls (SEL3): `system_composition` and SEL-4. A subagent is an Agent; no Subagent type |
| Q9 workflows | a Workflow is a Standard Program (C9); a deterministic node is a transition, a Tool or Agent node a call, an agentic node a provisioning then a call, a human node external input through the Session, a sub-workflow a call. Parallel nodes are distinguished by keys (SEL-4). No graph machine |
| Q10 custom programs | registration is of an endpoint (Core C5); provisioning needs a program type the deployment has installed (CEM open types). Turning source code into an installed type is the implementation's program management, outside the model |
| Q11 restore | stated per contract: Tool effect classes (SEL4, recorded derivations), Workspace (§4.2 limits), Sandbox (§4.4 limits) |

## 4. Minimal interoperability contracts (proposed)

### 4.1 Discovery: descriptions and listing

**Requirement Q6.** Core's lookup needs a known name (`core.md` C5.1). An Agent must be able to find what exists, with enough description to choose, before it binds.

**Definition.**
- A **description** is data $\delta\in\mathrm{Desc}$ attached to a registry entry: kind, interface identifier, human-readable text. SEL fixes no schema; interface identifiers and schemas are the SDK's.
- **Listing** is a call (SEL3) answered by a registry: $\mathsf{call}(\kappa,\mathsf{list}(\varphi))$ with a filter $\varphi$, and $\mathsf{reply}(\kappa,\mathsf{ok}(L))$ with $L$ a list of (name, description).
- **Listing contract (D1).** $\operatorname{KeyedGrounded}$ with $\operatorname{RS}_{\mathrm{list}}(\kappa,\mathsf{list}(\varphi),L,\mathit{cm})$: every $(n,\delta)\in L$ is an entry of the table committed at the end of $\mathit{cm}$, with description $\delta$, matching $\varphi$.
- **Session extension (SEL2.1).** $D_{SP}$ gets descriptions: $\Delta_{SP}:\mathrm{Name}\rightharpoonup\mathrm{Desc}$, and the Session's table carries $\Delta_{SP}(n)$ for each $n\in A(u,c,\Lambda)$. The grants, $A$ and `TableGranted` are unchanged.

Discovery is not authorization: a listed name gives no endpoint; access is the lookup, accepted by the registry's policy ($\operatorname{Allow}_{\mathrm{Session}}$).

- **Why necessary.** Q6; without listing an Agent can use only names written into its definition.
- **Why SEL.** It is an agreement between independently written registries and clients; Core's protocol is name-based.
- **Why not derived.** Core's registry has no descriptions and no enumeration; contract R leaves other messages free, so listing can be added without changing R.
- **What it excludes.** Search semantics, ranking, schemas, a global directory, freshness across registries (a listing is grounded in one registry's committed table, nothing more).

### 4.2 Workspace: resource, service and scopes

**Requirement Q3.** Agents, Tools and Sandboxes share a persistent workspace, each within its own scope, by channel access (pattern A) or directly (pattern B).

**What is separate.**
- The **Workspace resource** is external: an identifier $w$ and a resource state, with semantics $\mathcal F_W$ (operations on files and objects) and assumptions $H_W$. Persistence, consistency and isolation are $H_W$'s.
- The **Workspace service** is an ordinary executor exposing $w$: a Tool (SEL4, contract T0–T3 for its operations) whose state also records a **scope** for each of its service ends.
- **Workspace access** is holding an endpoint into the service; its scope is the service's record for the far end.

**Scopes.** A preorder $(\mathrm{Scope},\sqsubseteq)$, a parameter (for example path prefixes × {read, read-write}); SEL fixes no structure.

**Contract W** (on the service's retained history, in addition to T0–T3):
- **(W0) Scope record.** The state records $\mathit{scope}(\bar c)$ for each service end $\bar c$, fixed once set; initial ends have initial scopes in $\operatorname{Init}$.
- **(W1) Narrowing.** A new service end is made only for an accepted $\mathsf{call}(\kappa,\mathsf{narrow}(\sigma'))$ read through $\bar c$, by a dup across $\bar c$ (the caller receives the far end, as in lookup), with $\mathit{scope}=\sigma'\sqsubseteq\mathit{scope}(\bar c)$.
- **(W2) Operations within scope.** An operation is applied to $w$ (its $\mathcal F_W$ step, T2) for a call read through $\bar c$ only if it lies in $\mathit{scope}(\bar c)$.
- **(W3) Attachment credentials.** An ok-reply to $\mathsf{attach}(\sigma')$ through $\bar c$ carries a credential $k_w$ for $(w,\sigma')$ with $\sigma'\sqsubseteq\mathit{scope}(\bar c)$, grounded by $\operatorname{KeyedGrounded}$.

Sharing is holding endpoints into the same service, or credentials for the same $w$. Several services may expose one $w$ only if $H_W$ says so; SEL relates them by $w$ and nothing else.

- **Why necessary.** Q3 needs a scope that every path (channel, narrowed endpoint, direct credential) respects; endpoints alone give all-or-nothing access to the service.
- **Why SEL.** Agents, Tools and Sandboxes from different developers must agree on narrowing and attachment.
- **Why not derived.** Core has no notion of a sub-capability of a service; SEL4 has no scopes.
- **What it excludes.** Storage technology, file formats, mount paths, versioning and snapshots as SEL semantics (an implementation may offer them as operations of $\mathcal F_W$), revocation of issued scopes or credentials, any coupling of Entelia restore to the resource.

**Concurrency and consistency.** SEL claims only what the model gives: the service's commits are totally ordered in the journal, so pattern-A operations through one service are applied in commit order (T2, under $H_{\mathrm{NR}}$ for non-repeatable operations). Direct access (pattern B) and several services on one $w$ are ordered only by $H_W$. The minimum $H_W$ a shared workspace needs, and the one the guarantees below assume: an acknowledged write is durable and visible to later operations on the same object through any attachment of $w$ (per-object linearizability). Conditional writes and snapshots are operations an implementation may provide, not SEL requirements.

**Restore.** Entelia restore drops commits; it does not revert $w$. Writes are non-repeatable, or deduplicated when the storage accepts the key $(\bar c,\kappa)$; the recorded derivations of SEL6 apply unchanged.

### 4.3 Attachment discipline (direct access)

**Requirement Q4, and Q3 pattern B.** A Sandbox, or any Tool that touches storage directly, configures its external implementation with workspace access. That access must stay within what it was given in Entelia.

**Contract K** (on an executor $b$ whose implementation uses direct access): every credential with which $b$ configures its implementation was read by $b$ in an ok-reply to $\mathsf{attach}$ through an endpoint $c$ that $b$ held, from a Workspace service.

Authority stays on endpoints inside Entelia: a credential is obtained only through a held Workspace endpoint, and its scope is bounded by W3. The credential is a bearer secret between the service and the resource; that it is not leaked or forged, and that the resource enforces its scope, is $H_W$.

- **Why necessary.** Without K, a Sandbox could mount anything its implementation can reach; no Entelia fact would bound direct access.
- **Why SEL.** It is the agreement between independently written Sandboxes or Tools and Workspace services.
- **Why not derived.** Configuration of an external implementation is Compute; nothing in Core relates it to endpoints held.
- **What it excludes.** Credentials from anywhere other than an attach reply (for example in a Skill file or initial data). A deployment that wants pre-configured access gives the executor a Workspace endpoint instead.

### 4.4 Sandbox

**Requirement Q4.** Isolated external execution with workspace attachment.

**Definition.** A Sandbox is a Tool (SEL4) whose $\mathcal F_S$ runs commands in an external runtime, with:
- a **runtime configuration** in its initial data (runtime, network policy, resource limits, lifecycle policy), decided by its provider's policy (§4.5); SEL treats it as opaque data;
- contract K for its attachments; it receives Workspace endpoints by provisioning grant or by ordinary transfer after creation, and attaches through them;
- **runtime identity**: the runtime is created and destroyed as an external effect keyed by the Sandbox's creation identity (unique, CEM G3), so creation is create-if-absent under $H_S$.

**$H_S$ (isolation, the runtime's assumption).** The runtime's effects on workspaces are within its attached credentials' scopes; its network and resources are within its configuration; it has no other access. Lean does not verify an operating system: these are hypotheses.

- **Why necessary.** Q4: callers must know what a Sandbox can touch.
- **Why SEL.** Agents and Sandboxes from different developers interoperate through it.
- **Why not derived.** It is SEL4 plus K plus a configuration; the only new content is the configuration in initial data and $H_S$.
- **What it excludes.** Container technology, mount paths, image formats, guarantees about the runtime beyond $H_S$, atomicity of runtime creation with the commit.

### 4.5 Configured provisioning (Agent, Tool, Sandbox, Workspace service)

**Requirement Q7.** Every standard executor is created with its initial state and resources; an Agent with a harness, model, workspace, sandbox, tools, skills, memory and further services. One provider may create several types.

**Definition.** One policy shape for the Generic Provider (`core.md` C4.1), not one provider kind per executor:

$$\operatorname{Prov}_{\mathrm{cfg}}[\mathcal T,\operatorname{init},\operatorname{Ok}](\Lambda,\rho,m,v,G)\iff \exists\,\tau\in\mathcal T,\ \mathit{def}.\ m=\mathsf{prov}(\tau,\mathit{def})\ \wedge\ \operatorname{Ok}(\Lambda,\tau,\mathit{def},G)\ \wedge\ v=\operatorname{init}_\tau(\mathit{def}).$$

$\mathit{def}$ is the requester's definition, $\operatorname{init}_\tau$ the type's initial state from it, and $\operatorname{Ok}$ the provider's own admission (allowed types, allowed configurations, which of its endpoints it grants). The environment clause is E3 by default: the child inherits the requester's registry (`core.md` C6.1), so its access to services is what that registry allows.

**Agent definition** (what SEL fixes; the rest is $h_0$, the harness's):

| Field | Where it goes |
|---|---|
| harness | the child's type $\tau$ (one Agent program per harness adapter) |
| instructions, skills, memory | references in $h_0$: Workspace locations and descriptions; Skills are data |
| model, tools, MCP, delegation targets, workspace, sandbox | names in $x_0$, looked up (or listed) in the environment; or endpoints the provider holds and grants ($G$) |
| policy | the environment registry's table and its $\operatorname{Allow}$; the provider's $\operatorname{Ok}$ |

Workspace-aware provisioning needs no new operation: a provider grants a Workspace endpoint it holds (in $G$), or the requester narrows its own endpoint (W1) and transfers it after the handover; a Sandbox then attaches (K).

- **Why necessary.** Q7: requesters and providers written independently must agree on what a definition produces.
- **Why SEL.** Core gives the Generic Provider and $\operatorname{Prov}$ as a parameter; the standard definition shape for SEL's executors is SEL's.
- **Why not derived.** $\operatorname{Prov}$ is free in Core.
- **What it excludes.** A provider type per executor, Agent Providers as a kind, configuration languages, SDK syntax, provisioning of external resources atomically with the commit.

### 4.6 Execution discipline: interaction boundaries (amendment 2026-12-08)

**Requirement Q12** (the user, 2026-12-08). The concern is the duration of an activation and the amount of uncommitted work done under a held right, not the size of state. A standard Agent should send a service request through a channel, commit it with its pending work state, release its right, and resume in a new activation (by any Worker) when the reply is observable. The same reasoning applies to Model, Tool and Sandbox executors. No duration limit and no legality condition is added to the Engine, CEM or Core.

**Review of the current specification.**
1. *Core already gives the mechanism; nothing is missing below SEL.* In the paper's words (`docs/paper/entelia-machine-paper.tex`, §§2, 4, 5, 8): an executor's committed state does not depend on uncommitted worker state; a worker can fail, release a right or be replaced without terminating the executor. An activation runs from acquisition through zero or more commits until release, revoke, a terminating commit or restore; observation occurs at acquisition, and other executors' later arrivals are not seen under the same right (D-V1, D-V2), so a worker that must see a reply releases and acquires again. An executor that waits for a reply declares rest (an empty commit, E12.3); it becomes executable again when its context differs from the one declared, with no lost wakeup (D-W). Physical failure during local computation is not an EM or DEM transition: the failed worker's right ends by revoke, a DEM transition whose timing is implementation policy (§11), and a new acquisition starts from the committed state. The Standard Program Model already describes the pattern as its example (paper §8): a normal transition sends a request to a service and enters a Waiting state, and a later reply handler continues.
2. *Using SEL3 calls is the discipline.* A reply to a call is written by the service's commit that read the call, so it originates after the caller's commit that wrote the call (CEM G5), and the caller reads it only in an activation acquired after that (D-V1). So a call and the read of its reply are never in one activation (derived; §6 SEL-10).
3. *Gap in SEL5.* $\mathcal F_A$ is an arbitrary relation, so A1 cannot tell a harness step that only computes from $(h,\iota)$ from one that runs a whole model and tool loop inside the activation (inference inside a step is just nondeterminism of $\mathcal F_A$). Such a step holds the right for the whole loop, its external interactions are recorded nowhere, a Worker failure loses all of it, and a replacement may repeat its effects. $H_{\mathcal F_A}$ (harness state not in $h$ is reconstructible or lost) says nothing about this. The standard Agent therefore needs an implementation hypothesis on its harness adapter, as $H_{\mathrm{NR}}$ is on Tool Workers; it cannot be a contract on commits, since the commits look the same.
4. *Tools already allow asynchronous operations; one precision is missing.* T0–T3 do not constrain $s$ in commits that introduce no $\mathsf{done}$, so $S_T$ can hold durable operation references, and the $\mathsf{done}$ commit can come from a later activation. $H_{\mathrm{NR}}$ item 1 ("invokes … only in the activation whose commit introduced the entry") does not say whether completing a started operation through a committed reference is an invocation. It must not be one, or asynchronous non-repeatable Tools are excluded.
5. *No witness exists yet* (the Generic Agent template is L3). The L3 template is a scripted step function and satisfies the hypothesis by construction; the runs show its committed side.

**Proposed (a): $H_A^{\mathrm{step}}$, step-local harness** (hypothesis on a standard Agent's Workers, i.e. its harness adapter):
1. the $\mathcal F_A$ step of an advancing commit is computed from the view's $h$ and the commit's $\iota$; the Worker neither invokes an external service nor waits for one while computing it;
2. model inference, tool and sandbox operations and subagent work are requested as calls in $o$ (SEL3), and their results enter a later step's $\iota$ as replies;
3. the step has no direct external effect. Direct writes go through a Workspace service or a Sandbox (Tool records, §4.2, §4.4); direct reads of an attached workspace under K are allowed (they make the step nondeterministic, which $\mathcal F_A$ already permits).

The adapter is thus resumable: $(h,\iota)\mapsto(h',o)$, with explicit interaction boundaries. For a standard Agent it replaces $H_{\mathcal F_A}$: the only harness state not in $h$ is the current step's computation.

- **Why necessary.** Q12; without it a standard Agent may hold its right across every model and tool wait, and SEL-10 fails.
- **Why SEL.** It is the Agent's external implementation contract (`core.md` C3.7), as $H_{\mathrm{NR}}$ is the Tool's.
- **Why not derived.** A1 is the same for both kinds of step (finding 3).
- **What it excludes.** Harness adapters that run inference or tool loops inside an activation, as *standard* Agents. They stay legal executors and still satisfy A1 with a nondeterministic $\mathcal F_A$; SEL-10 does not apply to them. It excludes no long local computation: no duration limit.

**Proposed (b): $H_{\mathrm{NR}}$ precision and the asynchronous pattern** (a clarification, no new definition). *Invocation* means starting the external operation. Observing or completing an operation through a reference committed in $s$ is not an invocation, provided observation by reference has no effect and returns the operation's outcome (an assumption on the service, part of $H_{\mathcal F_T}$). The pattern, for Tools, Models and Sandboxes whose external service supports asynchronous operations with durable references:

1. a commit introduces $\mathsf{intent}(q)$ (after reading the call, T0);
2. in that activation, after that commit, the Worker starts the operation ($H_{\mathrm{NR}}$ item 1), passing $(\text{creation identity},\bar c,\kappa)$ as the external idempotency key where the service accepts one;
3. a commit records the reference in $s$; the Worker releases. While operations are outstanding, the Tool does not declare rest, so it stays executable (paper §6.2, `cem.md` K4: a program waiting for external input cannot use rest on an unchanged context); alternatively a boundary executor turns completion notices into channel messages;
4. a later activation, by any Worker, observes completion by the reference and commits $\mathsf{done}(q,r)$ with $(s,q,s',r)\in\mathcal F_T$, where $s$ holds the reference (T2), then replies.

Three kinds of loss are kept apart:

| | What it is | After a Worker failure |
|---|---|---|
| uncommitted computation | work in an activation not yet committed (an Agent step; a Tool's work before its intent) | lost; recomputed from committed state by any Worker |
| recoverable operation state | $\mathsf{intent}(q)$ with a committed reference | completed by any later activation through the reference |
| uncertain external effect | $\mathsf{intent}(q)$ with no reference and no $\mathsf{done}$ (failure between step 2 and step 3) | non-repeatable class: $\mathsf{uncertain}$ (T3); deduplicated class (the service's own key deduplicates): starting again with the same key, under the service's contract |

Not claimed: exactly-once execution, atomicity of an external start with a commit, completion of an external operation.


## 5. Generic templates (L3 witnesses, only as the runs need)

| Template | Standard Program (C9) | Parameters | Meets |
|---|---|---|---|
| Generic Provider | Core C4.1 witness | $\operatorname{Prov}_{\mathrm{cfg}}$, $\operatorname{Prov}_{\mathrm{Session}}$ (+`TableGranted`) | P; SEL2.1 effect obligation |
| Session | Generic Registry witness + requester part + listing | $T$, $\Delta$, $\operatorname{Allow}_{\mathrm{Session}}$ | R, D1, SEL2.2 |
| Generic Tool | intake of calls, record, reply | $\mathcal F_T$, effect class | T0–T3 |
| Workspace service | Generic Tool + scope record, narrow, attach | $\mathcal F_W$, scopes | T0–T3, W0–W3 |
| Sandbox service | Generic Tool + attachments | $\mathcal F_S$, configuration | T0–T3, K |
| Generic Agent | harness step as a transition (step-local, $H_A^{\mathrm{step}}$ by construction) | $\mathcal F_A$ | A1–A2, A3 |
| Workflow | none needed in SEL | — | (Example System) |

MCP adapters, model adapters and harness adapters are SDK implementations of these templates.

## 6. General guarantees and their hypotheses

Revision 3's SEL-1–SEL-5 stay as stated. Added:

| | Statement (hypotheses) | Status |
|---|---|---|
| SEL-6 Scope attenuation | for a Workspace service meeting W0–W3 from initial scopes $\Sigma_0$: every recorded scope and every issued credential's scope is $\sqsubseteq$ the scope of the end it was requested through, hence $\sqsubseteq$ some $\sigma_0\in\Sigma_0$; over the retained history, restores included | Lean (induction over the retained history, as SEL-3) |
| SEL-7 Listing grounded | a listed $(n,\delta)$ is an entry of the registry's committed table at the reply; for a Session, $n\in A(u,c,\Lambda)$, so listing reveals only allowed names, and a later lookup of $n$ succeeds while the table is unchanged | derived (D1, `KeyedGrounded`; SEL-1 for the table) |
| SEL-8 Workspace binding | a K-conforming executor's attachments are credentials for $(w,\sigma)$ with $\sigma\sqsubseteq$ the scope of a Workspace endpoint it held: SEL-4 (the reply it read was written by the service and grounded) with W3 and SEL-6. Under $H_W$ and $H_S$, its direct access stays within $\sigma$ | derived (SEL-4, SEL-6); the external part a recorded derivation |
| SEL-10 Resumption from committed state | for an Agent meeting A1 (and A3 for its calls): (i) a call it writes and the read of the reply to it are in different activations; (ii) after any worker failure (its right ended by revoke) or restore, its work state is SEL-5's, its outstanding calls are those of retained commits, and a reply committed later makes it executable again (D-W), for any worker to acquire. No progress is claimed: applicability is not progress (paper §12); that some worker acquires it is E12's fairness condition; (iii) under $H_A^{\mathrm{step}}$, a failure loses at most the current step's computation. For a Tool under (b): an intent with a committed reference is completed by a later activation; without one the entry is uncertain | derived (CEM G5, DEM D-V1, D-W, SEL-5, SEL-3); (iii) under the hypothesis |
| SEL-9 Configured provisioning | the child's initial data is $\operatorname{init}_\tau(\mathit{def})$ with $\operatorname{Ok}$, its endpoints exactly V-2's, its environment the requester's delivery | derived (`provisioning_correctness`, X4.1), as SEL-1 |

Not claimed: isolation of an operating system, correctness of $\mathcal F$, revocation, exactly-once effects, consistency beyond $H_W$, rollback of external state on restore.

## 7. Representative composition runs

- **S1** (revision 3, extended): add a listing by the Agent before its lookup (SEL-7).
- **S2, recovery and independent service execution** (revision 3, extended for Q12): a Session gives the Agent a task; the Agent writes a call to an asynchronous read-only Model Tool, commits its pending state (a Waiting state), declares rest and releases. The Model Tool commits the intent, starts the operation, commits the reference; its Worker is revoked; another Worker observes completion by the reference, commits $\mathsf{done}$ and replies. Meanwhile the Agent advances on a second Session input. An Agent activation is revoked before committing; another Worker resumes from the committed state. The Agent reads the model reply and calls a non-repeatable Sandbox, whose Worker is revoked after the intent and before a reference: a new activation answers $\mathsf{uncertain}$. Revision 3's steps (an intent revoked, answered uncertain; a restore past an Agent commit) are kept. Applied: SEL-3, SEL-4, SEL-5, SEL-10 (i)–(ii). Computed: no Agent activation contains both a call and the read of its reply; the work state after each failure.
- **S3, coding agent in a workflow** (new): a user's Session; a Workflow provisioned with E3; for its agentic node it asks a provider ($\operatorname{Prov}_{\mathrm{cfg}}$) for a Coding Agent with a harness type, a skill reference and service names. The Agent lists its environment, looks up the Workspace service and a Sandbox provider, narrows its Workspace endpoint to read-write on the project scope, provisions a Sandbox, transfers the narrowed endpoint, the Sandbox attaches; the Agent calls the Sandbox to run tests and replies to the Workflow, which moves to its next state. A reviewer subagent gets a read-only narrowed endpoint. Applied: SEL-1, SEL-4, SEL-6, SEL-7, SEL-8, SEL-9, Core P/R/X4.1. Computed: the reviewer's credentials are read-only; the Sandbox holds no endpoint outside its grants and transfers.

## 8. SEL, SDK, integrations and the Example System

| Layer | Contains |
|---|---|
| SEL (formal) | contracts SEL1–SEL5, D1, W0–W3, K, Sandbox, $\operatorname{Prov}_{\mathrm{cfg}}$; theorems SEL-1–SEL-9; templates as witnesses; runs S1–S3 |
| SDK (`entelia`) | the resumable harness adapter interface $(h,\iota)\mapsto(h',o)$, the asynchronous Tool pattern of §4.6 (b), template implementations, interface schemas (model, file, command), description formats, Agent definition syntax, key and credential handling |
| Integrations | MCP import and export adapters, model APIs, storage backends, sandbox runtimes, harness adapters (Pi, Codex, Hermes, …) |
| Example System | concrete Agents and Workflows, Skills and their formats, memory algorithms, sharing and conflict policies, the Graph Engineering Agent, UI |

## 9. Effect on the plan

- L1 (done, approved): kept. Extension for §4.1: descriptions in `SessionProvider` and the Session's initial state.
- L2: SEL-3 and SEL-4 as planned, then SEL-6.
- L3: the templates of §5 that the runs need.
- L4: runs S1–S3 (S2 extended per §4.6), closing review, four gates. §4.6 adds no Lean definition: $H_A^{\mathrm{step}}$ and the $H_{\mathrm{NR}}$ precision are hypotheses in the specification; SEL-10 is derived and shown in S2.

## 10. Questions for review

1. Scopes as a parameter preorder (§4.2), with no structure fixed by SEL.
2. Contract K, which excludes credentials obtained other than by an attach reply.
3. The minimum $H_W$ of per-object linearizability for shared workspaces; snapshots, versions and conditional writes left to $\mathcal F_W$.
4. One configured-provisioning policy shape for all standard executors, E3 by default, instead of per-executor provider kinds.
5. Descriptions added to the Session table (a small extension of the approved SEL2.1 and L1).
6. $H_A^{\mathrm{step}}$ (§4.6 (a)) as the standard Agent's implementation hypothesis, including item 3: no direct external effect inside an Agent step, direct reads allowed.
7. The $H_{\mathrm{NR}}$ precision (§4.6 (b)): observing or completing an operation through a committed reference is not an invocation.

## 11. Worker liveness: heartbeat and lease (amendment 2026-12-08)

No change to the formal models. The paper's principle (§2) is the one at stake: the executor persists, the worker is temporary, and the execution right is revocable. The DEM gives the logical transitions; failure detection, heartbeat, lease duration, activation supervision and timeouts decide *when* revoke happens, and are implementation policy, which rule 5 keeps out of general semantics. The implementation's protocol is correct when its actions refine the DEM transitions. Each rule the user listed for the standard heartbeat protocol corresponds to a DEM fact (paper §5):

| Implementation rule | DEM fact it must refine |
|---|---|
| right-specific renewal (not per worker) | a right is per executor identity, $\operatorname{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$; one worker may hold several |
| no resurrection of expired or revoked rights | revoke removes the right; a new acquisition needs a never-issued $x$ ($x\notin\mathrm{Issued}$) |
| fencing: stale commits rejected | a commit must match live identity, holder, $x$ and $n$; $(x,n)$ is applied at most once along a run |
| restore ends rights; pre-restore rights not renewable | restore ends all rights; $\mathrm{Issued}$ is not rolled back |
| recovery by another worker from committed state | release and revoke change no committed state; acquisition requires an executable executor and observes its committed context |
| no formal duration limit | no EM or DEM transition depends on time; supervision and timeouts may only cause revoke |

Heartbeat renewal, lease expiry and the Engine's clock are not formal objects: an expiry is realized as a revoke, and a heartbeat that changes nothing logical is idempotent by construction. A healthy heartbeat does not show that an activation progresses (applicability is not progress, paper §12). Defining and testing the protocol is the implementation's (`entelia`) Milestone 1 audit, not SEL's. SEL-10 and the S2 run use only revoke and acquire.
