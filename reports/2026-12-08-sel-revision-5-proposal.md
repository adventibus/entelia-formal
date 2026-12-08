# SEL revision 5: requirements analysis and proposal

**Proposal revision 3, 2026-12-08, `docs/sel-spec`, base `d7bbf39`.**

History:
- Revision 1 (`7ec1bd0`): the system-environment requirements.
- Revision 2 (`d7bbf39`): the second review round (N1–N12, three environments, MCP as the first adapter).
- Revision 3 (this one): the third review, which recentres the design on three things:
  - the standard interaction between external users and logical executors (§2);
  - the concrete contract of each standard Registry, Provider and Leaf program, as protocols $(\operatorname{Acc},\operatorname{Effect},\operatorname{Result})$ (§3);
  - a **pure standard Agent** separated from the executors that perform external effects (N13).

It also applies the review's correction table (§9 of the review).

This is a **proposal only**: `spec/sel.md` and Lean are unchanged. Revision 4's definitions, the approved L1 statements and the L2 proofs stay as they are.

## 0. Principle and completion criterion

**Principle.** Core defines safe execution and composition. SEL defines, on that machine, the semantics of the standard programs through which real users and external systems interoperate. "No concrete implementation" does not mean abstract behaviour. For each standard program, SEL fixes:
- which inputs it accepts and under which condition;
- which committed state change and outputs follow;
- how it connects to other executors;
- which external-implementation hypotheses it needs.

Serialization, HTTP paths, SDKs and runtimes are not fixed.

**Completion criterion (proposed change of SEL0).** SEL is complete when:
- the standard programs are defined and individually correct;
- the meaning of inputs, outputs, authority and state change is fixed for the compositions real users make of them, from authenticated ingress to observed result;
- representative runs exercise those compositions (memory: completion = definitions, theorems, representative runs; no exhaustive witnesses).

**Unchanged boundary.**
- Every component is an ordinary executor.
- No Engine state, primitive, execution restriction or control-plane mechanism is added.
- Foundations through Core are unchanged.
- Custom programs and arbitrary harnesses keep running on Core with no SEL contract.
- No activation, release or scheduling pattern is mandatory (SEL0, SEL10). The pure-Agent contract (N13) is a contract of the *standard* Agent program, a hypothesis of the theorems that use it, never a condition for execution.

**Scope.** Three composable environments: authenticated users; Workspace-aware execution; general agentic work. MCP is the first external adapter. **Excluded:** A2A, ACP and protocol-specific abstractions in anticipation of them.

## 1. Scenario

As in revision 2 (Coding Agent, project registry, private providers, Workspace scopes, MCP with OAuth consent, human approval, retry, restore, result). Changes in revision 3:
- **The Agent is pure (N13).** It calls a Model executor for inference, the Workspace for files, a Sandbox for commands, a User Interaction executor for input and approval, and the MCP adapter for external tools. It performs no external effect itself.
- **Human input comes from the User Interaction executor** (N6) supplied by a User Provider. The user observes its committed pending requests through the External API and answers there.
- **Registry lifecycle:** a service is unregistered, its existing connections are handled by policy, and it is asked to stop. This is distinct from revoking capabilities, which is not claimed.

## 2. Interface boundaries (I1)

The interfaces of CEM K4 are kept. SEL fixes how standard external interaction uses them.

| Interface | Who uses it | What it does | Formal status |
|---|---|---|---|
| **External API** (engine side) | external users and applications | authenticated input to a logical executor, events, observation of committed results | CEM K4: addresses an executor, never a Worker; the outside world owns no endpoint |
| **Engine Control API** | Workers and legitimate operators | acquire, observe, commit, release, revoke, restore | CEM K4 "Engine API", **unchanged**: exactly the DEM transitions |
| **Worker Effect Interface** | Worker implementations | external APIs, models, files, runtimes | O; it is the external part of SEM S6 |
| **Worker Observation API** | operations tools | telemetry, diagnostics | O |

Obligations, stated as hypotheses on implementations (as in K4):
- The Worker Effect and Observation interfaces change no logical state outside a commit. They are not a bypass of committed execution or of logical authorization.
- They expose no activation control to application users. Acquiring a right stays the Core execution contract.

Several of these may share one server; their authority and meaning stay separate.

**External input path, with no new Engine event injection.** Each step is an existing mechanism:
1. **External request** (session, target, operation, key, input) to the Session through the External API (K4 ingress).
2. **Authentication and authorization**: by the Auth Service (N8) or VerifiedAuth, $\operatorname{Allow}(u,c,(s,a,r))$ (N3).
3. **Session ingress**: the accepted input is committed in the Session's state (K4: the input is the program's nondeterminism, committed by the Session's Worker); keyed requests are recorded (N4).
4. **Target resolution**: from the Session's committed routing data to an endpoint the Session holds (N3).
5. **Channel dispatch**: an ordinary write.
6. **Target execution**: the target's program reads and processes it.

**Delivery to the intended executor.** The far end of a channel may change owner (Core: discovery connects to the *current* owner of the dual). That the target executor receives a dispatched input is therefore a theorem under a **retention hypothesis**: the target owns the far end from the dispatch to the read (Core `HoldsDuring`, as in C6.4's retention of $g_L$). It is never inferred from the endpoint name (N3).

**Result exposure.** The committed result is observed through the External API at the Session (K4 egress, an outbox in committed data). Observation reads committed state, never a Worker's memory.

## 3. Standard program inventory and protocols

### 3.1 Protocol form

Each standard protocol fixes, for the role that answers it:
- $\operatorname{Acc}(\Lambda,m)$: whether a request $m$ is accepted on view $\Lambda$ (an acceptance policy, as in Core X1 and SEL3);
- $\operatorname{Effect}(\Lambda,m,\mathit{cm})$: which committed execution $\mathit{cm}$ realizes an accepted request (an effect obligation, as Core P and R and SEL2.1's `TableGranted`);
- $\operatorname{Result}(\mathit{cm},r)$: the meaning of the reply $r$ (keyed grounding, SEL3).

These are the existing forms (Core X1 and P/R, SEL3, SEL4). No message schema is shared beyond each protocol's own classes.

| Protocol | Requests and results | Source |
|---|---|---|
| Auth | authenticate, authorize, validate delegation; credential acquire, resolve, refresh | N8, N9 |
| Registry | register, create, lookup, list, unregister, delegate management | Core R + N1, N2 |
| Provision | type, initial data, capabilities | Core P, SEL9 |
| Environment | delivery and acceptance | Core E0–E3 |
| Call | request, key, result | SEL3, SEL-4 |
| User Interaction | question or approval request, user response | N6 |
| Workspace | operations, narrowing, attachment | SEL7, SEL8, N10 |
| External functionality | operation discovery and invocation | N11, N12 |
| Lifecycle | stop request and the program's reaction | Core X2 (meaning only) |

### 3.2 Inventory

Role is Core's: Registry, Provider, Leaf, or a composition of roles in one Standard Program (Core Run D). "Leaf" is a role, not a restriction: a Leaf may create and call other executors. No program is a new executor kind.

| Program | Role | Initial data | Accepts | Effect and result | External hypotheses |
|---|---|---|---|---|---|
| Root | Registry | Core C7 | Core C11.2 | Core R | — |
| General Registry | Registry (+ Provider part) | table, $\mathit{Mgmt}$ | Registry protocol | Core R; N1 effect obligation | — |
| Managed / describing registry | Registry | table, $\Delta$, $\mathit{Mgmt}$ | management only through $\mathit{Mgmt}$ (N1) | N1, N2 | — |
| Session | Registry + Provider-requester + ingress + routing | provisioned table $T$, $\Delta_T$, user policy | External input (N3, N4), Registry protocol, Call replies | N3 effect correspondence, N7 | VerifiedAuth or N8 |
| Auth Provider, Session Provider, Registry Provider, Configured Provider, Agent / User / Workspace / Tool / Sandbox / MCP Provider | Provider | $\mathcal T$, init, Ok | Provision protocol | SEL9, Core P | — |
| Auth Service | Leaf (Tool) | policy refs | Auth protocol | keyed grounding to Auth, Allow, CredentialFor (N8, N9) | external IdP / AS; $H_{\mathrm{cred}}$ |
| Agent (standard) | Leaf | work state | Call requests, replies | A1–A3 + purity (N13) | $H_{\mathrm{pure}}$ |
| User Interaction | Leaf (Tool) | empty record | User Interaction protocol | N6 | none beyond K4 ingress |
| Model | Leaf (Tool) | — | Call | T0–T3 | the model provider; $H_{\mathrm{NR}}$ |
| Tool (general) | Leaf | — | Call, N11 operations | T0–T3, N11 | $H_{\mathrm{NR}}$ |
| Workspace | Leaf (Tool) | scope record | Workspace protocol | W0–W3, N10 | $H_W$, $H_K$, $H_{\mathrm{scope}}$ |
| Sandbox | Leaf (Tool) | — | Call with attachment | SEL8 | $H_W$, $H_{\mathrm{scope}}$ |
| MCP adapter | Leaf (Tool) | server ref, credential ref | N11 operations | N11, N12 | $H_{\mathrm{MCP}}$, N9 |

Provider kinds are policy specializations of the Generic and Configured Provider, with no separate model each.

## 4. What already exists (D) and what is outside (O)

As in revision 2 §2, with these rows changed or added:

| Requirement | Class | Derivation or reason |
|---|---|---|
| Engine-side External API, Control API unchanged | D | CEM K4 |
| Worker Effect and Observation APIs as no bypass | O + stated hypothesis | K4 ("no executor has direct state access"); §2 obligations |
| Target resolution and channel dispatch | D, with retention as a hypothesis | Core lookup, write, `HoldsDuring` |
| Stop | D | Core X2: one Stop class, meaning only. No executor is ended except by its own termination |
| Registration, capability, lifecycle and execution rights independent | D | Core: a table entry, an owned endpoint, a live executor and a held right are distinct facts. N1 and N7 state them separately |
| Revocation of distributed capabilities by unregistering | excluded | Not claimed. A service-level revocation contract would be a separate requirement (none established). No Engine revocation or kill primitive |
| Workflow | D | An ordinary pure program (N13 applies to it as to the Agent); no Workflow type (removed under rule 0, revision 3) |

## 5. Contracts (N), corrected

Each is a program contract: a hypothesis of the theorems that use it. The four answers are as in revision 2 unless shown.

### N1. Managed registry, with lifecycle

Revision 2's parts (state $\mathit{Mgmt}$, acceptance, effect obligation for additions *and* removals, grant of management) are kept. Added:
- **Authenticated external management.** A management request originating outside reaches the registry only through a Session that holds a management end. It is an authorized action of the Session (N3): the external user must be authorized for that action on that registry.
- **Endpoint condition.** `register` keeps Core R's condition: the registry owns the registered endpoint, received by a legitimate transfer. Knowing an executor's identity gives no right to register it.
- **Unregister is not stop, and not revocation.**
  - `unregister(n)` removes the entry (and $\Delta(n)$, N2): new lookups of $n$ fail.
  - Endpoints already given to others are not affected, and the service keeps running.
  - The **safe removal** composition is:
    1. unregister;
    2. a policy for existing connections and outstanding calls (the registry's or the service's);
    3. optionally a Stop to the service (X2, meaning only);
    4. the registry closes or transfers the endpoints it holds by ordinary Core steps.

  Each step is ordinary; no step claims that distributed capabilities are revoked.
- **Delegate.** Management is delegated by moving a management end or by a new management end returned as a management result. Access is delegated by lookup or grant (dups, never management).

Open decision kept from revision 2: whether the registry's own maintenance removals are allowed as a stated internal effect.

### N2. Described registration

As revision 2: register, create, unregister, lookup, list, with $\Delta$ changed only in the commit of the accepted request.

### N3. Authorized actions, target and recipient

Revision 2's three links (authenticated principal, authorized action, effect correspondence) are kept. Added: **recipient correspondence.** For a dispatch on target $r$, the target executor is the current owner of the far end of the endpoint resolved for $r$. The guarantee that this executor reads the input holds under the retention hypothesis of §2. Without it, only "written to the endpoint resolved for $r$" is claimed.

⟲ It changes SEL2.2's external-input obligation (special case: Allow holds exactly for the Session's user).

### N4. Keyed ingress

As revision 2 (key scope user × Session; same key and same request give the receipt; same key and a different request give a conflict; a receipt dropped by a restore is outside the guarantee), linked to dispatch.

### N5. Capability confinement

As revision 2: protected channels $K$ from $t_0$, permitted holders $H$ closed under transfer and dup, growth for new channels and executors, restore proved. Physical isolation and secrecy are not claimed.

### N6. User Provider and User Interaction executor (replaces "Human service")

- **User Provider:** a configured provider of User Interaction executors (SEL9).
- **User Interaction:** a Tool (T0–T3) whose record has per request $(\bar c,\kappa)$ the states:
  - $\mathsf{Pending}(q,A)$: the committed intent, with question or approval request $q$ and allowed responders $A$;
  - $\mathsf{Resolved}(q,u,r)$: done, with the responder.

Conditions, each a separate predicate:
1. **Observation:** a user may observe $\mathsf{Pending}(q,A)$ through the External API when their Session is authorized for that request (N3, action "observe"). What is observed is the executor's committed state, never a Worker's memory, so it survives Worker replacement.
2. **Response:** a response resolves the request only if:
   - the responder is authenticated, with $u\in A$ and Allow for the action "respond";
   - the request is $\mathsf{Pending}$;
   - the response names the **request identity**: the service, the key and the introducing occurrence (generation and journal position of the record introducing the intent).
3. **Duplicates:** a response to a $\mathsf{Resolved}$ request is refused or answered with the recorded resolution (T1 stability), never re-resolved.
4. **Stale responses after a restore:** the introducing occurrence carries the generation, so a response to a dropped request cannot resolve a new request that reuses the key.
5. **Paths:** direct (the executor reads external input) or delegated (the user's Session forwards an authorized response through a delegation end). In both: $\operatorname{Resolved}(q,u,r)\Rightarrow\operatorname{AuthorizedResponse}(u,q,r)$.
6. **Delivery to the Agent:** an ordinary keyed reply on the channel (SEL3).

**Waiting (corrected).** Revision 2 said "no Worker holds a right while waiting". That contradicted the optional-pattern principle and is removed. What holds:
- the pending request is durable committed state;
- its resolution does not require any particular Worker to be alive;
- whether a Worker holds or releases the right while waiting is its strategy.

Executability follows K4 and is not changed:
- an executor awaiting *external* input (the direct path) has no empty "rest" for it;
- an executor awaiting a *channel* input (the delegated path) may rest.

### N7. Session

Session = General Registry + logical Executor Management + Authenticated Ingress + Event Routing, a composition of roles in one Standard Program.
- **Four facts kept distinct:**
  - **registration:** table entries;
  - **capability:** endpoints the Session or others own;
  - **executor lifecycle:** live or ended, only by the executor's own termination;
  - **execution rights:** Engine Control API, never addressed by the Session or by users.

  "Executor management" means provisioning, delivery, Stop requests and registration on executors the Session reaches. It never means acquiring, releasing or revoking rights.
- **Dynamic environments:** registration and authorized removal (N1, N3), nested registries, private providers, any finite depth (Core `composition_unit` per link).
- **Ingress, resolution, dispatch, exposure:** §2 and N3, N4.

⟲ Reopens S1 F13, or the alternative of a separate managed user registry per Session (decision kept from revision 2).

### N8. Auth Service: common interface and basis of trust

As revision 2 (keyed grounding to Auth and Allow; consumers keep their own policies). Added: **basis of trust.**
- A consumer may rely on an Auth answer only if it reached it through an endpoint to an Auth Service that the consumer obtained legitimately: from its initial capabilities, a lookup in a registry it trusts, or delivery. The trust is a hypothesis of the consumer's theorems, $H_{\mathrm{auth}}$: "the executor at the far end satisfies N8".
- An answer arriving on any other channel, or an identity claimed in a message, carries no authority.

⟲ Reopens SEL1's exclusion of an Auth executor.

### N9–N12

As revision 2: credential mediation ($\operatorname{CredentialFor}$, opaque references, no secrets in committed data, restore does not revoke external grants), the resource interface, operation descriptions with soundness, and MCP as the first adapter witness.

### N13. Pure standard Agent (new)

**Contract.** The standard SEL Agent satisfies A1–A3 and, in addition, **purity**: each commit's data change and writes are determined, through $\mathcal F_A$, by its committed work state and the messages it reads on channels. Domain-level external inputs and effects (model inference, Workspace access, command execution, external authentication, user interaction) are obtained only by calls to the corresponding service executors (Model, Workspace, Sandbox, Auth, User Interaction, Tool, MCP).

What purity does **not** mean:
- deterministic reasoning: $\mathcal F_A$ stays a relation, and the harness and its internal computation are free;
- one commit per step, a mandatory release or a scheduling strategy;
- a particular architecture (loop, planner, graph).

**The Worker hypothesis $H_{\mathrm{pure}}$, stated separately.** The Agent's Worker performs no external domain effect and reads no external domain input outside Compute of $\mathcal F_A$. The journal cannot show this, so it is a hypothesis, like VerifiedAuth and $H_{\mathrm{NR}}$. On the journal, purity gives:
- no external input in the Agent's commits (SEM S6 / K4 ingress is not used by the Agent);
- every external effect in a run is attributable to a service executor's commit.

The four answers:
- **Why necessary:** independent harnesses must share Model, Workspace, User and Auth services with their recovery and authorization guarantees. An Agent that calls an LLM, edits files or waits for a user directly bypasses those services' contracts (T-records, scopes, N6, N8), and its effects are recovered by nothing.
- **Why SEL:** the Agent is SEL5's.
- **Why not derived:** A1–A3 allow any harness, including one with direct external interaction. SEL10's separation is only an optional pattern.
- **What it excludes:** the standard Agent performing external effects directly. Custom programs and SEL5's general Agent are unaffected.

SEL5's general Agent stays. The standard Agent is general Agent plus purity.

## 6. Theorem candidates

As revision 2 §4, plus:

| Candidate | Status |
|---|---|
| Delivery to the intended executor under retention (§2, N3) | new Lean theorem; uses Core retention, R-5, G5 |
| User Interaction response correctness: authorized responder, request identity, no re-resolution, no stale resolution (N6) | new Lean theorem, with SEL-3 and SEL-4 |
| Purity on the journal: no external input in the standard Agent's commits; effects attributed to service commits (N13) | new Lean theorem under $H_{\mathrm{pure}}$ |
| Unregister does not affect existing endpoints (N1) | derived (a fact of Core R and ownership), recorded |

## 7. Acceptance criteria

As revision 2 §5 (S4-A to S4-G), with these additions checked explicitly:
- **S4-C:** a dispatch reaches the intended executor under retention, and a variant where the far end moves shows the hypothesis is needed.
- **S4-E:** a User Provider supplies a User Interaction executor; its pending request is observed through the External API after a Worker replacement; a duplicate response is refused; a stale response after a restore is refused.
- **S4-B:** unregister followed by Stop, with a previously looked-up endpoint still usable (showing that unregister does not revoke).
- **S4-G:** a pure Agent uses Model, Workspace, Sandbox, MCP and User Interaction executors in one run, and every external effect is a service executor's commit.

## 8. Order

1. Approve §0 (principle, completion criterion, scope) and §2 (interfaces).
2. Approve the inventory and protocols (§3) and the classification (§4).
3. Approve or reject N1–N13, deciding the ⟲ items.
4. Write the exact semantic definitions as the `spec/sel.md` revision 5 sections, as a draft report first, as revision 4 was.
5. L1 definitions and statements, correspondence review, then approval.
6. Proofs.
7. Witnesses and integrated runs.

## 9. Decisions requested

1. §0: the principle and the revised completion criterion (a change of SEL0).
2. §2: interface boundaries and the six-step input path with the retention hypothesis for delivery.
3. §3: the inventory and the protocol form $(\operatorname{Acc},\operatorname{Effect},\operatorname{Result})$.
4. N1 lifecycle (unregister ≠ stop ≠ revocation) and its open maintenance question; N3 recipient correspondence.
5. N6 as User Provider and User Interaction, with the waiting text corrected.
6. ⟲ N3, ⟲ N7 (or a separate user registry), ⟲ N8 with basis of trust.
7. **N13:** the pure standard Agent with $H_{\mathrm{pure}}$.
8. Whether to write the revision 5 specification draft (step 4) now, before the individual approvals, so that the decisions are taken on exact definitions. *Recommended:* yes, as a draft report that changes nothing approved.
