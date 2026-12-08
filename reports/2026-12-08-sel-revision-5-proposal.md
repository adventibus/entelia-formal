# SEL revision 5: requirements analysis and proposal

**2026-12-08, `docs/sel-spec`, base `7178f84`.** This follows the review asking that SEL cover the system environment of a real service:
- the providers installed at bootstrap;
- dynamic per-Session environments of any depth;
- per-action authorization;
- an authenticated External API;
- an event lifecycle;
- Human interaction;
- an end-to-end Coding Agent scenario.

This is a **proposal only**: `spec/sel.md` is not changed. Revision 4's approved definitions and the approved L1 statements stay as they are, and L2 proceeds on them. None of the L2 targets (Tool, Call, Workspace, the interaction boundary) depends on the Session or Registry policies that revision 5 would extend.

The method is rule 0 applied to each requirement. Each one falls into one of three classes:
- **(D) derived:** Core, CEM or revision 4 already give it. The derivation is recorded, with no new definition.
- **(N) new contract:** independently developed programs must agree on it, and nothing existing gives it. It comes with the four answers.
- **(O) outside the formal model:** deployment, implementation or Example System.

## 1. Scenario (to be fixed first)

The Coding Agent system of the review, as one CEM run from the bootstrap. Every step is an ordinary commit of a Core or SEL program.

1. **Bootstrap.** Through $u$ and Root, the administrator creates the standard providers and registers them in Root (SEL11 steps 1–3).
2. **Authentication and Session.** An external request with a credential reaches the Session Provider (K4 ingress). The Session gets exactly the allowed names (SEL-1).
3. **Project environment:**
   - The Session asks a Registry Provider for a **project registry** $P$ and holds its management end.
   - It asks a configured provider for a private Coding-Agent provider $p_A$, and a Sandbox provider and Human service for the project.
   - It registers them in $P$, with descriptions.
4. **Delegation of resources.** A Workspace service. The Coding Agent gets a read-write end; a Reviewer gets a read-only end (SEL7 narrowing and transfer).
5. **Task submission.** External API → Session (authorized for *this* action on *this* target) → a call to the Coding Agent (SEL3).
6. **Dynamic composition.** The Agent provisions a subagent from $p_A$. It creates a further registry and registers a provider there. The depth is unbounded and nothing makes it a tree.
7. **Human approval.** The Agent calls the project's Human service. An authenticated user allowed to answer that request answers through the Session, and the Agent resumes.
8. **Failure and restore.** A Worker is replaced and a restore drops a suffix. Pending calls, Human requests and registry tables are those of the retained histories.
9. **Result.** The committed result reaches the authorized user through the Session (an outbox observed by the External API, K4 egress).

**Isolation claim of the scenario.** A second Session $B$ holds no endpoint of $P$, $p_A$ or the project's Human service. This is to be stated as a theorem with explicit capability-flow hypotheses (§3, N5), not assumed of arbitrary programs.

## 2. What already exists (D)

| Requirement | Class | Derivation |
|---|---|---|
| Standard providers in Root (Session, Registry, Configured, Agent, Tool, Workspace, Sandbox, Human) | D + O | Each is a configured provider (SEL9) with its $\mathcal T$, $\operatorname{init}$ and $\operatorname{Ok}$: Registry Provider $\mathcal T=\{\mathrm{Registry}\}$ (Core Run B provisions a registry); the others likewise. *Which* providers a deployment installs is a deployment choice (SEL0 criterion: independent programs need not agree on it). SEL11 gains the list as the **standard configuration**, with no new definition |
| Registration in Root is not exposure | D | A Session receives only $A(u,c,\Lambda)$ (SEL-1). Root access is held endpoints plus Root's $\operatorname{Allow}$ |
| Registries and providers composed to any depth, as a graph | D | Core C5, C6 E0–E3. Inheritance along a chain is `composition_unit` per link (Core C12.3 records it). No depth bound and no tree structure exist anywhere in Core or SEL |
| A private provider in a project registry (steps 1–7 of the review's table) | D, except management (N1) and descriptions (N2) | Create or provisioning of $P$ (R-1 at run time, Run B); configured provisioning of $p_A$ (SEL9); `register` transfers $p_A$'s endpoint (Core R); the Agent framed with $P$ (E3); lookup in $P$ (R-5) |
| `register(name, endpoint, description)` as an Engine operation | excluded | A program protocol over xfer, Core's register and Compute (SEL0 boundary). N2 adds only the description's meaning |
| Per-target decisions $\operatorname{Allow}(u,c,(s,a,r))$ | D | $\mathcal Q$ is already abstract (SEL1); $(s,a,r)$ is an element of $\mathcal Q$. No new relation |
| External API addresses executors; gateway placement free; no Engine payload insertion | D | CEM K4: the External API addresses an executor, may be hosted in a gateway, and the outside world owns no endpoint. Ingress is the program's nondeterminism, committed by the boundary executor's Worker |
| Acknowledgement after commit, not irreversibility | D | K4 acknowledgement, DEM D7 |
| Received / Authorized (before commit) | O | Outside the model before the commit (K4 ingress) |
| Committed / Dispatched / Completed | D | Notations on retained histories: the commit containing the input; the commit writing the call to the target; the commit reading the target's ok-reply. Like SEL10's outstanding calls, they are notations, not state |
| Task request and response | D | A call to an Agent (SEL3, A1–A3); SEL-4 |
| Registry request (register, unregister, lookup, Create) | D | Core R |
| Recovery of requests, results and tables after Worker replacement or restore | D | SEL-3, SEL-5, SEL-10 item 2, Core `retained_linked`, R-1 over retained histories |
| Worker Telemetry and Diagnostic APIs; Worker supply | O | Implementation (`entelia`). A Worker API that changes logical state outside a commit is excluded by K4: "no executor has direct state access" |
| Real-time revocation of authorization or of issued capabilities | excluded | No contract is proposed. SEL1 already excludes time-varying policies inside a run; a requirement with its own contract would be needed (the review agrees) |
| A Session that extends its own table | excluded (rule 0) | S1 F13 decided this: a project registry gives dynamic configuration, and the Session's table stays fixed (SEL-7's listing claim depends on it). The review offers it only as "if needed"; no requirement is established |

## 3. New contracts proposed (N)

Each is a program contract: a hypothesis of the theorems that use it, never a condition for execution (SEL0).

### N1. Managed registry (registry management by capability)

A Generic Registry whose $\operatorname{Allow}$ separates **management** (register, unregister, Create) from **access** (lookup, list). Like Workspace scopes, the decision is tied to the end a request arrives through:
- The registry records a set $\mathit{Mgmt}$ of its own ends.
- $\operatorname{Init}$ puts only the handover end in $\mathit{Mgmt}$.
- $\mathit{Mgmt}$ changes only when the registry itself makes a new management end. That is a pure result, as narrowing is (W1), returned only through a management end.
- Ends made by lookups or grants are dups, so they are never management ends.
- $\operatorname{Allow}_{\mathrm{mgmt}}$ accepts management requests only through ends in $\mathit{Mgmt}$, and access requests through any end the registry holds that is not a table entry.

The four answers:
- **Why necessary:** steps 3–6 need a project registry that the Session (and agents it delegates to) can modify while the Agents that merely use it cannot. Without a standard policy, two independently written clients cannot know which ends may register. A Generic Registry with an arbitrary $\operatorname{Allow}$ cannot exclude a lookup end from registering.
- **Why SEL:** it is an interoperability policy of a Core program (Core leaves $\operatorname{Allow}$ to developers, C5), like $\operatorname{Allow}_{\mathrm{Session}}$.
- **Why not derived:** Core's register path only requires the request to be accepted. Nothing marks which ends carry management authority, and dup-made ends are indistinguishable without a record.
- **What it excludes:**
  - registration through access ends;
  - management authority obtained by lookup or grant;
  - management transferred other than by moving a management end;
  - roles, groups or RBAC inside Entelia.

  Delegating management is a transfer of a management end, or a new management end made by the registry.

### N2. Described registration

For a managed, describing registry, an accepted `register(n, f, δ)` sets the description $\Delta'(n)=\delta$ in the commit that adds the entry. `unregister(n)` removes both.

The four answers:
- **Why necessary:** a registrant must be able to rely on its description being what listings show. Today descriptions are just data (SEL6), fixed at the Session's creation.
- **Why SEL:** descriptions are SEL6's.
- **Why not derived:** D1 makes listings agree with $\Delta'$ but says nothing about how $\Delta'$ is formed.
- **What it excludes:** descriptions changed by anyone but the registry's accepted requests; a description schema (interface information is data).

### N3. Authorized external actions (refines SEL2.2's external-input obligation)

Today a Session's commits acting on external input require only that $\operatorname{Auth}(\operatorname{cred})=(u,c')$ is its own user. Proposed: every commit of a Session acting on external input $m$ (a task submission, a status query answered through egress, a Human response it forwards) has $\operatorname{Authorized}(m)$ on the view at the effect, with $\operatorname{dec}(m)=(s,a,r)$, where $s$ is this Session, $a$ the action and $r$ the target (a name in its table, or a key of a pending request).

The four answers:
- **Why necessary:** the scenario's per-action table (agent request, result query, human response) needs authorization of the action on the target, not only identity. Two users may share a Session, for example a reviewer with read-only rights.
- **Why SEL:** $\operatorname{Auth}$ and $\operatorname{Allow}$ are SEL1's.
- **Why not derived:** the current obligation checks only the user.
- **What it excludes:**
  - acting on input whose user is allowed in the Session but not for that action or target;
  - an Engine authorization table;
  - JWTs carried in internal messages: inside the system, authority is held endpoints.

**This changes an approved contract (revision 3/4).** The old obligation is the special case where $\operatorname{Allow}(u,c,(s,a,r))$ holds exactly for the Session's own user.

### N4. Keyed ingress (optional, for retried API requests)

A Session records external requests by $(u,\text{request key})$, as a Tool records calls (T0–T2): at most one introduction per key, and a stable receipt. A retried request with the same key gets the recorded receipt.

The four answers:
- **Why necessary:** clients (Web, CLI, MCP export, SEL11) retry. Without a standard, a retried task submission may dispatch twice.
- **Why SEL:** it concerns how independent clients address a Session.
- **Why not derived:** the Tool record is defined on channel calls, while external input is not a channel read.
- **What it excludes:** exactly-once across a restore that drops the receipt. That case is stated as excluded, like SEL-3's non-repeatable limit.

*Recommendation:* include N4 only if retries are a confirmed requirement. Otherwise drop it (rule 0).

### N5. Environment confinement (a theorem, with hypotheses)

This is not a contract on programs: it is a theorem whose hypotheses are capability-flow conditions on the executors of an environment. Let $X$ be a set of executors (a project environment) and $Y$ a set disjoint from it (another Session's environment). Assume, over a run from $t_0$:
- at $t_0$, no executor of $Y$ holds an endpoint whose dual is held by $X$;
- no commit of $X$ transfers an endpoint of a channel known to $X$ to an executor outside $X$, or creates one there, except to a stated set of trusted executors;
- no commit dups across an end of $X$ held by $Y$.

The last condition is needed because a dup gives the dual's owner a new end (Foundations Rule 5.5).

Conclusion: no executor of $Y$ holds an endpoint of a channel created by $X$ after $t_0$.

The four answers:
- **Why necessary:** the review's "isolation of private services" is otherwise only computed on a run. Revision 4 states no isolation theorem (SEL12 Limits).
- **Why SEL:** it states the conditions under which SEL environments are private. Core gives the ownership rules it rests on.
- **Why not derived:** no Core or CEM theorem states confinement of a set of executors.
- **What it excludes:**
  - claiming isolation for arbitrary programs;
  - isolation through external channels: a provider or external API that bypasses the boundary violates the hypotheses, and that is stated.

### N6. Human service (a Tool with authorized resolution)

A Human service is a Tool (T0–T3) whose external function is a person. To that it adds **authorized resolution:** a commit introducing $\mathsf{done}(q,r)$ for $(\bar c,\kappa)$ from external input $m$ has $\operatorname{Authorized}(m)$ with $\operatorname{dec}(m)=\mathsf{respond}(\text{service},\bar c,\kappa)$. A user addresses a request by the Human service (reached through its Session's environment) and the key, never by a Worker. Pending requests are $\mathsf{intent}$ entries; the allowed responders are part of $q$ or of $\operatorname{Allow}$.

The four answers:
- **Why necessary:** independently developed Agents and user interfaces must agree on what a human answer means. Today "a Tool whose $\mathcal F_T$ is a person" says nothing about who may answer.
- **Why SEL:** it uses $\operatorname{Auth}$ and $\operatorname{Allow}$.
- **Why not derived:** T0–T3 give record, stability and recovery (SEL-3), but not the responder's authorization.
- **What it excludes:** a guarantee that anyone answers; modelling human decisions; answering by Worker address.

Cross-Session misapplication is excluded by keying on $(\bar c,\kappa)$ of a service in the responder's environment, together with N3 at the forwarding Session.

## 4. Theorem candidates

| Candidate | Proposed status |
|---|---|
| Authorized ingress | derived from N3 (like SEL-2) |
| Session routing correctness | derived: N3 (target allowed) with the table (SEL-1) and SEL-4 |
| Registration correctness | derived: Core R-1 with N1 (who may register) and N2 (description) |
| Recursive composition, any finite depth | derived: `composition_unit` per link (Core C12.3). A Lean induction is added only if a run needs it |
| Environment confinement | **new Lean theorem** (N5) |
| Authorized human response | derived from N6 with SEL-4 (the reply rests on an authorized resolution of that key) |
| Interaction recovery | derived: SEL-3, SEL-5, SEL-10 item 2 |
| Management attenuation: ends made by lookups or grants never carry management | **new Lean theorem**, the analogue of SEL-6 for N1 |

**Acceptance.** A run S4 (the scenario of §1): a project registry with a private provider, a nested registry, an authorized task, a human approval, a restore, and the confinement hypotheses established on the run.

## 5. Order (as before)

1. Fix the scenario (§1).
2. Approve the classification (§2).
3. Approve N1–N6 or reject each.
4. Write the `spec/sel.md` revision 5 sections.
5. L1 definitions and statements.
6. Approval.
7. Proofs.
8. Witnesses and run S4.

L2 for revision 4's five propositions runs independently meanwhile.

## 6. Decisions requested

1. The scenario of §1 as the requirement.
2. The classification of §2, including the exclusions: a Session's own table stays fixed; revocation; Worker APIs.
3. For each of N1, N2, N3, N5, N6: accept or reject. N3 changes an approved contract.
4. N4 (keyed ingress): only if retried requests are a confirmed requirement.
