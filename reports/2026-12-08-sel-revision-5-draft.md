# SEL revision 5: specification draft (exact semantics)

**Draft, 2026-12-08, `docs/sel-spec`, base `adbfab4`.**

- **Source:** proposal revision 4 (`reports/2026-12-08-sel-revision-5-proposal.md`), approved in principle with corrections by the fifth review.
- **Status:** a draft for review. It replaces or extends the `spec/sel.md` sections named below **on approval only**, as revision 4's draft did. Until then `spec/sel.md` and Lean are unchanged.
- **Unchanged:** Foundations, EM, DEM, SEM, CEM, Core v0.1.0 and the Engine execution contract.

Reading notes:
- $o_t$ is endpoint ownership at state $t$, and $\mathsf{reg}$, `RegistryRef`, E0–E3, R-1–R-5, X2, P/V-1/V-2, G3 and G5 are Core's and CEM's (`core.md` C4–C7, `cem.md`).
- "Standard" means a program SEL defines. Every standard program is a Core program, $\mathcal B^{\mathrm{SEL}}_\tau\subseteq\mathcal L^{\mathrm{Core}}_\tau$, and its contract is a hypothesis of SEL's theorems, never a condition for execution.

## D0. Impact on existing SEL definitions and proofs (checked, not assumed)

**Import closure of the L2 proofs (computed from the Lean sources).** The SEL modules among the imports of `SEL.Proofs.ObservableWrite`, which imports the other three proof files, are:
- `SEL.Authorization`, `SEL.Call`, `SEL.Tool`, `SEL.Workspace`;
- `SEL.Statements`;
- the four proof files themselves.

`SEL.Session`, `SEL.Discovery`, `SEL.Provisioning` and `SEL.Agent` are **not** in the closure.

**Consequence.** The five L2 theorems stay valid exactly as long as `Authorization`, `Call`, `Tool`, `Workspace` and `Statements` are unchanged. This draft is written to keep them unchanged. Every revision 5 definition is a new module or a change to a module outside the closure. The four gates will confirm it after L1.

| Existing item | Revision 5 | Lean impact |
|---|---|---|
| SEL1 `ExternalAuthorization`, `Authorized` | kept. The Auth Service (D5) is a Tool instance that answers by these relations | none (`Authorization.lean` unchanged) |
| SEL2.1 Session Provider (`SessionProvider`, `prov`, `TableGranted`, `ProvisioningEffect`) | **replaced** by the Session Provider policy of D4 (child: a registry with initial table) | `Session.lean` rewritten. Not in the L2 closure |
| SEL2.2 Session program (`Session.allow`, `Session.listAccepts`, `SessionTyped`) | **replaced** by the configuration $(R,U,\mathcal P)$ and the User executor (D4) | as above |
| SEL3 Call, `KeyedGrounded` | kept | none |
| SEL4 Tool T0–T3 | kept. User Interaction, Auth Service and Model are instances | none |
| SEL5 Agent A1–A3 | kept. Purity added as a separate predicate (D7) | `Agent.lean` gains a predicate. Not in the closure |
| SEL6 Describing, listing, `TableAgrees` | kept. The standard registry describes (D3.2) | `Discovery.lean`: `TableAgrees` is now used for the standard registry. Not in the closure |
| SEL7 Workspace W0–W3 | kept. The file interface is a separate predicate on an instance (D8) | none (`Workspace.lean` unchanged) |
| SEL8 Sandbox, SEL9 `Prov_cfg`, `InitLinked`, `InitTyped` | kept | none |
| SEL10 patterns | kept | none |
| SEL-1 | **restated** on the registry's initial table (D4) | statement in a new module |
| SEL-2, SEL-7 Session part | **restated** for the User executor and the standard registry (D4, D3) | new statements |
| SEL-3, SEL-4, SEL-6, SEL-10.1 | unchanged | proved (L2) |

## D1. Changes to SEL0 (purpose, scope, completion)

**Principle.** The Execution Machine defines how programs execute safely; Core defines how general programs compose; SEL defines which standard programs and interoperability contracts a real system is built from. For each standard program SEL fixes:
- its initial data;
- its accepted requests, $\operatorname{Acc}(\Lambda,m)$;
- its committed effect, $\operatorname{Effect}(\Lambda,m,\mathit{cm})$;
- the meaning of its results, $\operatorname{Result}(\mathit{cm},r)$;
- the capabilities it supplies;
- its external-implementation hypotheses.

Serialization, transport, SDKs, Worker placement and Worker strategy are not fixed. SEL defines only what Core does not derive and independent programs need to agree on (minimality).

**Completion criterion.** SEL is complete when:
- the standard programs are defined and individually correct;
- the meaning of inputs, acceptance, state change, outputs and authority is fixed for the compositions users make of them, from authenticated ingress to observed result;
- representative compositional runs exercise those compositions, including refusals, wrong routing, registration and removal, human input, scoped Workspace access, an external MCP invocation and recovery.

**Scope.** Standard environment (D3), Session (D4), Auth (D5), User Interaction (D6), pure standard Agent (D7), external functionality with MCP as the first adapter and the Workspace file interface (D8), Model and Tool patterns (D9), confinement (D10). **Excluded:** A2A, ACP and other protocols; registry migration (deferred); a universal acyclicity invariant; global hierarchy management; revocation of distributed capabilities; Engine state, primitives, execution restrictions or control-plane mechanisms.

## D2. Interfaces (new section)

| Interface | Users | Role | Status |
|---|---|---|---|
| External API (engine side) | external users and applications | authenticated input to a logical executor, observation of committed results | CEM K4: addresses executors, never Workers; the outside world owns no endpoint |
| Engine Control API | Workers, legitimate operators | acquire, observe, commit, release, revoke, restore | CEM K4, unchanged |
| Worker Effect Interface | Worker implementations | external APIs, models, files, runtimes | outside the model (SEM S6) |
| Worker Observation API | operations tools | telemetry, diagnostics | outside the model |

**Implementation hypotheses** ($H_{\mathrm{if}}$): the Worker Effect and Observation interfaces change no logical state outside a commit, give application users no activation control, and bypass no logical authorization.

**External input path.** All steps are existing mechanisms:
1. external request $(\text{target},\text{operation},\text{key},\text{input},\text{credential})$ to a **User executor** (D4.3) through the External API;
2. authentication and authorization (D5 or VerifiedAuth);
3. the input is committed by the User executor's Worker (K4 ingress);
4. target resolution through endpoints the User executor holds, or through `lookup` and `resolve` (D3);
5. an ordinary channel write;
6. the target reads it.

**Delivery** to the intended executor holds under a retention hypothesis: the target owns the far end from the dispatch to the read. The endpoint name alone never establishes it (D4.3, SEL-15).

## D3. The standard environment (new section; replaces nothing)

### D3.1 Parent and membership are Core's environment relation

For an executor $a$ whose committed RegistryRef is $\mathsf{Endpoint}(d_a)$, with $a$ owning $d_a$ at $t$ and $o_t(\bar d_a)$ running the standard registry:

$$\operatorname{parent}_t(a):=\mathsf{reg}_t(a)=o_t(\bar d_a).$$

It is undefined otherwise: $\mathsf{Self}$ (an independent registry), $\mathsf{Pending}$ (before acceptance), no registry use, or $d_a$ not owned. This is a notation for Core's relation, not a new one. By M4 it is a partial function. By Core acceptance, once $a$ is ready its RegistryRef stays $\mathsf{Endpoint}(d_a)$, so $\operatorname{parent}$ changes only if $a$ gives up $d_a$ or the owner of $\bar d_a$ changes.

- **Adoption** is E3 delivery followed by acceptance:
  - inheritance gives the requester's parent;
  - framing makes the delivering registry the parent;
  - substitution gives another registry the requester holds an endpoint into.
- **Membership is not registration.** Entries may name members or non-members (Core's general table). A member is named by registering $\bar d_a$.
- **Binding is not membership.** A lookup or resolve result changes no RegistryRef.
- **Root:** $u$'s environment endpoint is $e_0^+$, so $\operatorname{parent}(u)=\mathrm{Root}$, with no change to the initial state (`core.md` C7).

### D3.2 The standard registry program

One program: Core's Generic Registry, which is also describing (SEL6), with the following parameters and protocols. No other registry type exists.

**State (in data).**
- $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, with Core's R-1 and R-3;
- descriptions $\Delta$ with $\operatorname{dom}\Delta\subseteq\operatorname{dom}D$;
- admin ends $\mathit{Mgmt}\subseteq O_r$;
- member records $M_r\subseteq O_r$ (D3.4);
- outstanding forwards $F$ (D3.3);
- migration offers and consents (D3.5).

**Policies (parameters).**
- $\operatorname{Allow}$ for lookup, resolve and list;
- the forwarding policy $\operatorname{Fwd}(\Lambda,\rho,n)$, the delegation condition (D3.3);
- the admin policy;
- the maintenance effects (below).

**Requests.** Each line gives Acc / Effect / Result.

| Request | Accepted through | Effect (same commit) | Result |
|---|---|---|---|
| `register(n, f, δ)` | an end in $\mathit{Mgmt}$ | Core register ($f$ owned by $r$, R-1; $n\notin\operatorname{dom}D$); $\Delta(n):=\delta$ | ok / refused |
| `unregister(n)` | $\mathit{Mgmt}$ | remove $D(n)$ and $\Delta(n)$. The endpoint stays owned: unregister is not Stop and not revocation | ok / refused |
| `create(n, τ, d, δ)` | $\mathit{Mgmt}$ | Core Create (E0/E1), entry, $\Delta(n):=\delta$ | ok / refused |
| `lookup(n)` | per $\operatorname{Allow}$ | Core R-5 fresh binding | endpoint / refused / not found |
| `resolve(n, k)` | per $\operatorname{Allow}$ | D3.3 | endpoint / refused / not found |
| `list(φ)` | per $\operatorname{Allow}$ | none | listing sound and complete over $D$, $\Delta$ (SEL6 D1) |
| `members` | $\mathit{Mgmt}$ | none | $M_r$ |
| `grantAdmin` | $\mathit{Mgmt}$ | a new end, added to $\mathit{Mgmt}$, returned as the result | the new end |
| `migrateOut(a, R₂)`, `migrateIn` | $\mathit{Mgmt}$, and D3.5 | D3.5 | D3.5 |

**Admin authority is a policy, not a reserved-endpoint test.** Reserved endpoints ($\mathrm{Res}$, R-3) may not be table entries, but requests may arrive through them. For example, Root's administrator resolves through $e_0^-$. $\mathit{Mgmt}$ decides management; $\operatorname{Allow}$ decides access.

**Effect obligation.** Every change of $D$, $\Delta$, $\mathit{Mgmt}$ or $M_r$ is one of:
- the effect of an accepted request in the same commit;
- an enumerated **maintenance effect**:
  - (m1) removing an entry, record or admin end whose endpoint the registry no longer owns or whose channel it has closed;
  - (m2) removing a member record whose member's notice of departure it read (D3.4);
  - (m3) the removals forced by R-1 in a migration commit (D3.5).

No other change is allowed, so maintenance cannot bypass the admin policy.

**Admin attenuation (SEL-14).** Every end in $\mathit{Mgmt}$ is an initial admin end or the result of an accepted `grantAdmin`. Ends obtained by lookup, resolve or grants (dups) are never admin ends.

### D3.3 Hierarchical resolution

A registry $r$ receives `resolve(n, k)` with key $\kappa$ through an end $\rho$, from the requester $a=o(\bar\rho)$:

1. **Local first:** if $n\in\operatorname{dom}D_r$, answer as `lookup(n)` by $\operatorname{Allow}$: a fresh binding, or refused. **A local refusal is final and is never forwarded.**
2. **Forward:** if $n\notin\operatorname{dom}D_r$, $k>0$, $\operatorname{parent}(r)$ is defined, and the **delegation condition** $\operatorname{Fwd}(\Lambda,\rho,n)$ holds, then:
   - write `resolve(n, k-1)` with a fresh key $\kappa'$ through $d_r$;
   - record $(\kappa'\mapsto(\rho,\kappa,O^{\Lambda}))$ in $F$: the requester, its key and the endpoints $r$ owns at this commit.
3. **Otherwise:** not found. In particular $k=0$ still answers locally (step 1) and only stops forwarding.
4. **Answer passing:** on reading the upstream answer for $\kappa'$:
   - if it names an endpoint $g$ such that $g\in O^{\Lambda}$ now and $g$ was not in the set recorded with $\kappa'$, then $r$ passes it to $a$ by transferring $g$ over $\rho$ (minimal witness), or by duplicating across $g$ and transferring the new end;
   - otherwise $r$ passes the refusal or not-found;
   - $\kappa'$ is then removed from $F$.

   **Provenance:** the forwarded endpoint must be newly owned and named by the answer to *that* forward. That is the C6.6 lesson: never hand on an endpoint because a message names it. The keys make the correspondence; names are not reused (CEM G3).

Two points to note:
- **Delegation, not mere access.** $\operatorname{Fwd}$ is $r$'s decision that $a$ may receive, through $r$, a binding $r$ obtains upstream. The upstream registry judges $r$. Hence (SEL-11 (c)) what $a$ obtains through $r$ is bounded by $\operatorname{Fwd}$ at $r$ and by the upstream's $\operatorname{Allow}$ for $r$, and so on up the path.
- **Caching** of bindings is an implementation choice of a registry. A cached endpoint is then an ordinary owned endpoint, and the minimal witness has none.

**SEL-11 (resolution).** For a standard registry and conforming registries on the path:

- (a) **Bounded depth (safety).** Each forward strictly decreases $k$, so a request with budget $k$ causes at most $k$ forwards. There is no infinite forwarding even on a cyclic parent graph. **No completion is claimed:** a registry or Worker that never runs leaves the request pending (liveness needs a separate fairness hypothesis, as in E12).
- (b) **Final local refusal:** no forward is caused for a name in the local table.
- (c) **Attenuation:** an endpoint $a$ receives in answer to `resolve` is:
  - a fresh binding by the first registry on the path whose table had $n$ at its answering commit and whose $\operatorname{Allow}$ admitted its requester;
  - passed down only through registries whose $\operatorname{Fwd}$ admitted their requester at their forwarding commits.
- (d) **Static nearest binding.** Hypotheses:
  - the parent path $r=r_0,r_1,\dots$ and the tables are unchanged during the resolution;
  - $k\geq j$, where $r_j$ is the first on the path with $n\in\operatorname{dom}D_{r_j}$;
  - $\operatorname{Fwd}$ holds at $r_0,\dots,r_{j-1}$ and $\operatorname{Allow}$ at $r_j$;
  - every registry keeps $\bar d$ of the next and the forwarded endpoints until passed on (retention);
  - the request is answered.

  Then the result connects $a$ to $o(\overline{D_{r_j}(n)})$, by R-5's meaning, with retention of the entry's far end.
- (e) **Dynamic resolution:** each forward and each answer is justified at its own commit, as in (b) and (c). No claim is made against a global snapshot.

### D3.4 Member record

The registry's committed representation of members, **not** a definition of membership.

- **Member side (contract of standard programs that use a registry):** after acceptance, a member writes `member` notices only through its environment endpoint $d_a$, and writes `leave` before it gives up $d_a$.
- **Registry side:** $\bar d\in M_r$ is added only:
  - (i) in a commit that reads a `member` notice through $\bar d$; or
  - (ii) by a grounded migration (D3.5).

  $\bar d$ is removed by (m1), by (m2), or by migration out (m3).

**SEL-12 (record soundness).** Hypotheses: conforming members, and records added by (i). If $\bar d\in M_r$ at $t$, $r$ has kept $\bar d$, and the writer of the notice has kept $d$ since, then that writer is a member: $\operatorname{parent}_t(\text{writer})=r$. The writer is the owner of $d$ at the notice, by G5 (`write_owner`). Its RegistryRef was then $\mathsf{Endpoint}(d)$ by its contract, and it stays so by Core acceptance.

**Validity conditions** (the hypotheses above):
- the registry keeps $\bar d$, or removes the record when it gives it up (m1, m3);
- the member keeps $d$, or announces `leave` (m2).

Without them the record may be stale. That is stated, not excluded.

### D3.5 Member migration (registry migration deferred)

Member $a$ moves from $R_1$ to $R_2$ by transfer of $\bar d_a$. $a$'s endpoint, data and other channels are unchanged.

| Step | By | Content |
|---|---|---|
| Offer | $R_1$ | over an end $q$ with $o(\bar q)=R_2$: `offer(μ, ē)`, where μ is a fresh migration id (a name allocated in this commit, unique by G3) and $\bar e=\bar d_a$ |
| Consent | $R_2$ | `consent(μ, ē)` through the end it holds for $q$'s channel. It consents to *this* $\mu$ and *this* endpoint, from the registry at the other end of that channel |
| Detach + Transfer | $R_1$, one commit | requires the consent for $(\mu,\bar e)$ read through $q$, and that $R_1$ holds **no accepted-but-unanswered request of $a$**: it answers or refuses each one in this commit or earlier. Then it removes $\bar e$ from $M_r$, from $D$ (forced by R-1) and from $F$, transfers $\bar e$ over $q$, and writes `moved(μ, ē)` |
| Attach | $R_2$, a later commit | reads `moved(μ, ē)` for a consent it gave, now owns $\bar e$, and adds $\bar e$ to $M_{R_2}$: the **grounded migration** basis (ii) of D3.4 |

**SEL-13 (member migration).** Hypotheses: $R_1$ and $R_2$ conform, and the far end of $q$ stays $R_2$'s from consent to transfer (retention of $q$). After the Detach+Transfer commit:

- (a) $\operatorname{parent}(a)=R_2$, and every endpoint other than $\bar e$ keeps its owner (Rule 5.6, transfer property);
- (b) no entry or record of $R_1$ contains $\bar e$;
- (c) **unread** requests on $\bar e$ move with it and are read by $R_2$, while requests $R_1$ had already read were answered or refused by $R_1$ before the transfer;
- (d) $R_2$'s record of $\bar e$ (after Attach) is sound in SEL-12's sense, with basis (ii): the member was $R_1$'s by a sound record, and the transfer preserved $a$'s ownership of $d_a$;
- (e) **existing bindings and capabilities are unaffected:** migration revokes nothing;
- (f) **restore:** the parent and records after a restore are those of the journal prefix's state.

Core's environment guarantees (X4.1, persistent access) assume the registry keeps $\bar d$ (C6.2). They hold until the migration, and SEL-13 gives the guarantee after it. The member's participation is not required; a notice to it is optional.

### D3.6 Acyclicity (optional composition property)

Not a universal invariant. **SEL-A (optional):** the parent relation stays acyclic over a run segment if every adoption and migration in it delivers or moves into a registry that is not the receiving executor and not one of its descendants at that commit, and no other change of environment relations in the segment makes it one. Pending executors may act before acceptance (C6.1), so adoption is covered by the same hypothesis and is not exempt. Resolution is safe without SEL-A (SEL-11 (a)).

## D4. Session (replaces SEL2.1 and SEL2.2)

### D4.1 Configuration

$$\mathsf{Session}=(R,U,\mathcal P)$$

- $R$ is a standard registry with $\operatorname{RInit}$: table $T$ and $\Delta_T$ for the user's allowed services.
- $U$ is a User executor with $\operatorname{parent}(U)=R$ (framing), holding an admin end of $R$.
- $\mathcal P$ is the authorization policy ($\operatorname{Auth}$, $\operatorname{Allow}$, and $R$'s $\operatorname{Allow}$ and $\operatorname{Fwd}$).

$\operatorname{parent}(R)$ is chosen at provisioning: inheritance or substitution. There is no Session program, kind or proxy. A registry need not have a User executor: internal environments have none.

### D4.2 Session Provider

A configured provider (SEL9) with this policy. On a request (external, $\rho=\mathsf{ext}$, or through a User executor) with credential $k$ and $\operatorname{Auth}(k)=(u,c)$:
1. it provisions $R$ with $\operatorname{RInit}$, where $T(n)$ is the granted endpoint for $D_{SP}(n)$ for exactly the allowed names $A(u,c,\Lambda)$ (SEL2.1 clause 3 and `TableGranted`, carried over), $\Delta_T=\Delta_{SP}|_{A}$, and the forwarding policy $\operatorname{Fwd}_{u,c}$ fixed by the provider's configuration;
2. a User executor is obtained for $R$ from a User Provider found by `resolve` (by $R$ or by the provider);
3. $R$ frames $U$ and gives it an admin end;
4. $U$ accepts.

**Ready:** $U$ is ready and holds the admin end. Several ordinary commits, no initialization operation.

**SEL-1 (restated).** In the provisioning commit of $R$, $\operatorname{dom}T=A(u,c,\Lambda)$, each $T(n)$ is owned by $R$ with far end $o(\overline{D_{SP}(n)})$, and $R$'s data decodes to the standard registry with this $\operatorname{RInit}$. The hypotheses are SEL2.1's H1–H4, with the Session type replaced by the standard registry type.

**Initial table vs upstream authority.** SEL-1 bounds the *table*. What $R$'s users can *reach* additionally is bounded by $\operatorname{Fwd}_{u,c}$ at $R$ and the policies upstream (SEL-11 (c)). The two are stated separately, and a deployment that wants the table to be the whole reach sets $\operatorname{Fwd}=\bot$.

### D4.3 User executor (new Leaf)

The interface through which one external principal uses the system. It is distinct from the User Interaction service (D6), which Agents call to ask a person something. Contract:

- **Ingress:** external input $m$ is committed only with $\operatorname{Authorized}(m)$ (SEL1), $\operatorname{dec}(m)=(s,a,r)$.
- **Effect correspondence:** the commit's effects are those of action $a$ on target $r$, and on no other target. $r$ is resolved through endpoints $U$ holds, or through `lookup`/`resolve`/admin requests to $R$. Never by name alone.
- **Keyed requests:** with a key in scope $(u,U)$, the first request is recorded with a receipt. The same key with an equal request returns the receipt; the same key with a different request is a conflict; unkeyed requests are not deduplicated; a receipt dropped by a restore is outside the guarantee.
- **Egress:** results and events (task results, User Interaction prompts, authorization prompts) are exposed from committed data (an outbox), never from a Worker's memory.

Theorems:
- **SEL-2 (restated, authorized ingress):** every committed external input of $U$ satisfies $\operatorname{Authorized}$ (derived from the contract, as before).
- **SEL-15 (delivery):** a dispatch for target $r$ is a write to the endpoint resolved for $r$. If the executor $b$ owning its far end at the dispatch keeps it until it reads, then $b$ reads the input (G5 occurrence). Without retention, only the write is claimed.
- **SEL-16 (keyed ingress):** the analogue of SEL-3 for the receipt record.

## D5. Auth Service and credential mediation (amends SEL1; relations unchanged)

- **Auth Provider:** a configured provider of Auth Services.
- **Auth Service:** a Tool (T0–T3) whose external function is an IdP, policy engine or credential manager (outside the model).

**Protocol and result relations.** These are keyed grounding with $\operatorname{RS}$ given by SEL1's relations:

| Request | ok-result holds only if |
|---|---|
| `authenticate(k)` | $\operatorname{Auth}(k)=(u,c)$ |
| `authorize(u, c, q)` | $\operatorname{Allow}(u,c,q)$ |
| `validateDelegation(ctx, q)` | $q$ within the scope of the delegation recorded for $ctx$ |
| `acquireCredential(u, r, σ)` | an authorized request for $u$ on $r$ (and a delegation within scope if the requester acts for $u$), and the result is a **reference** $\iota$ with $\operatorname{CredentialFor}(\iota,u,r,\sigma)$ |
| `resolveAuthorization(…)`, `refreshCredential(ι)` | the external flow's completion for the recorded request, and the same $(u,r,\sigma)$ |

**Basis of trust ($H_{\mathrm{auth}}$).** A consumer relies on an Auth answer only if it arrived through an endpoint to an Auth Service the consumer obtained legitimately: initial capabilities, lookup or resolve in a registry it trusts, or delivery. Answers on other channels and identities claimed in messages carry no authority. Every consumer keeps its own acceptance policy and effect obligations.

**Credentials ($H_{\mathrm{cred}}$).**
- Committed data contains references and request state only, never secret material.
- A restore drops references from retained histories but does not revoke external grants.
- An Entelia credential confers no authority on external resources.

**SEL-17 (Auth answer soundness),** derived from SEL-4: an ok-answer received from a conforming Auth Service corresponds to the relation of its request kind.

## D6. User Interaction service (new; formerly "Human service")

- **User Provider:** a configured provider of User Interaction executors.
- **User Interaction executor:** a Tool. Its record per call $(\bar c,\kappa)$ is $\mathsf{Pending}(q,A,\iota)$ (the intent) or $\mathsf{Resolved}(q,u,r,\iota)$ (done). Here:
  - $A$ is the set of allowed responders;
  - $\iota$ is the **request identity**: a channel name allocated in the commit that introduces the intent. It is known to the program under CanonicalNames and never reallocated, restores included (CEM G3, `allocated_name_never_reallocated`, `restore_allocates_nothing`).

  Journal positions and generations are not visible to programs and are not used.

**Responses.** A response $(\iota,r)$ resolves the request only if all of the following hold:
- it arrives either:
  - directly as external input with $\operatorname{Authorized}$ for a responder $u\in A$; or
  - delegated, through an end the service recorded as a delegation end for a User executor, carrying a response that User executor committed with $\operatorname{Authorized}$ for $u\in A$;
- the record for $\iota$ is $\mathsf{Pending}$.

A response for a $\mathsf{Resolved}$ $\iota$ gets the recorded resolution and is never re-resolved. A response whose $\iota$ is not in the record (for example a request dropped by a restore) is refused.

**Observation.** A pending request is visible through the External API to authorized users. What is observed is committed state.

**Waiting.** The pending request is durable. No particular Worker must be alive, and a Worker may hold or release its right while waiting (strategy). Executability is as in K4:
- the direct path awaits external input (no empty rest for it);
- the delegated path awaits a channel input.

**Delivery to the Agent:** an ordinary keyed reply (SEL3).

**SEL-18 (response correctness).** Every resolution in a retained history:
- is for a pending $\iota$;
- has an authorized responder $u\in A$ (direct, or delegated with the User executor's authorized commit, by G5);
- is unique per $\iota$;
- no $\iota$ introduced in a commit dropped by a restore is resolved after the restore.

## D7. Pure standard Agent (amends SEL5; the general Agent unchanged)

**Standard Agent** = SEL5 Agent (A1–A3) + **purity**:
- every commit's data change and writes are related by $\mathcal F_A$ to its committed work state and the messages it reads on channels;
- it commits no external input (SEM S6 / K4 ingress is not used by the Agent);
- model inference, Workspace access, command execution, authentication and user interaction are obtained by calls to the corresponding service executors (Model, Workspace, Sandbox, Auth, User Interaction, Tool, MCP).

Purity is not determinism. It requires neither one commit per step, nor release, nor any architecture.

**$H_{\mathrm{pure}}$ (Worker hypothesis):** the Agent's Worker performs no external domain effect outside Compute of $\mathcal F_A$. The journal cannot show it.

**SEL-19 (purity on the journal).** Under purity, no commit of a standard Agent contains external input. Under $H_{\mathrm{pure}}$ for the Agents and the service contracts, every external domain effect in a run is attributable to a service executor's commit.

## D8. External functionality and the Workspace file interface (extends SEL6, SEL7)

- **Operation descriptions (amends SEL6 Desc):** a description may declare operations $o$ with input and result descriptions.
- **Description soundness:** a Tool whose description declares $o$ accepts calls of $o$ with inputs as described, answers results as described, and accepts no undeclared operation.
- **Discovery, Binding, Invocation, Result, Recovery** are SEL6 listing, R-5/D3.3, SEL3, SEL-4 and SEL-3 respectively.
- **SEL-20 (derived):** a caller of a sound Tool's declared $o$ gets results as described (SEL-4).
- **MCP adapter:** a Tool satisfying description soundness, whose declared operations are the MCP server's advertised tools and whose answers are the server's results ($H_{\mathrm{MCP}}$), with credentials by D5. MCP, OAuth and transport are outside the model. **Witness**, not a kind.
- **File interface (an optional predicate on a SEL7 instance; `Workspace.lean` unchanged).** Operations `list`, `stat`, `read`, `write` and `delete` within the scope. Laws on $F_{\mathrm{op}}$:
  - read returns the last write;
  - delete removes;
  - list agrees with stat;
  - out-of-scope operations are refused (W2).

  The laws hold of the external storage under $H_W$.
- **Skills** are content read through the file interface. A Skill's declared requirements grant nothing.

## D9. Model and Tool patterns (optional; derived)

- **Provider reuse.** An Agent binds a Model or Tool Provider once and keeps the endpoint (persistent access, with retention). Each inference or invocation is a separate provisioning (P, V-1/V-2), and the executors run independently. A long-lived service is equally standard.
- **Ending.** An executor ends only by its own `terminate`, which requires a view that owns nothing, at count 0 from a closed observed view (DEM D3, K7). Before it, the executor may close channels it owns both ends of (when empty), transfer endpoints (for example return them to the requester), or keep none by construction. The combination is the program's lifecycle policy. Returning a result does not end an executor.

## D10. Confinement (new theorem)

**SEL-21.** Over a run segment from $t_0$, let $K$ be the protected channels and $H$ the permitted holders. Assume:
- every end of a $K$-channel is held by $H$ at $t_0$;
- no commit transfers a $K$-end to, or creates one in, an executor outside $H$;
- no dup across a $K$-end gives a new end outside $H$;
- channels created by $H$-commits are added to $K$ as stated, and executors spawned by $H$ with a $K$-end join $H$.

Then every $K$-end is held by $H$ at every state of the segment, restores included. Physical isolation, secrecy and channels outside the Engine are not claimed.

## D11. Theorem list (labels continue SEL-1–SEL-10)

| Label | Statement | Kind |
|---|---|---|
| SEL-1 | restated (D4.2) | Lean, new statement |
| SEL-2 | restated for the User executor (D4.3) | derived |
| SEL-11 | resolution (a)–(e) (D3.3) | Lean |
| SEL-12 | member record soundness (D3.4) | Lean |
| SEL-13 | member migration (a)–(f) (D3.5) | Lean |
| SEL-14 | admin attenuation (D3.2) | Lean |
| SEL-15 | delivery under retention (D4.3) | Lean |
| SEL-16 | keyed ingress (D4.3) | Lean |
| SEL-17 | Auth answer soundness (D5) | derived from SEL-4 |
| SEL-18 | User Interaction response correctness (D6) | Lean |
| SEL-19 | purity on the journal (D7) | Lean |
| SEL-20 | description soundness for callers (D8) | derived from SEL-4 |
| SEL-21 | confinement (D10) | Lean |
| SEL-A | optional acyclicity (D3.6) | Lean, optional |

## D12. Formalization plan

- **Unchanged modules** (the L2 closure, D0): `Authorization`, `Call`, `Tool`, `Workspace`, `Statements` and the proofs.
- **Rewritten:** `Session.lean` becomes the Session Provider policy, the User executor contract and SEL-1.
- **New modules:**
  - `Registry.lean`: the standard registry, admin, maintenance, resolve, records, migration;
  - `Auth.lean`;
  - `UserInteraction.lean`;
  - `Purity.lean` (on `Agent`);
  - `FileInterface.lean`;
  - `Confinement.lean`;
  - `Statements5.lean`.
- **Order:** L1 definitions and statements, correspondence review, approval; then proofs; then witnesses (standard registry with resolve and migration, Session Provider, User executor, User Interaction, Auth Service, a pure Agent, a Model Provider with one-shot inference, a Workspace-aware native Tool, the MCP adapter); then runs.

## D13. Acceptance (runs; criteria checked explicitly, one or more runs)

| Criterion | Checked |
|---|---|
| S5-A Bootstrap | standard providers created and registered in Root |
| S5-B Environments | a Session $(R,U)$ under an organization registry, ready; a nested registry; a private provider registered with a description |
| S5-C Resolution | resolve finds the Model Provider upstream; a locally denied name is not forwarded; a budget of 0 answers locally only; $\operatorname{Fwd}=\bot$ blocks upstream reach |
| S5-D Authorization and routing | an authorized task reaches its target; a wrong target or action is refused; a lookup end cannot register; delivery fails to be claimed when the far end moves (retention variant) |
| S5-E Migration | a member migrated with consent; an unread request served by $R_2$; an already-read request answered by $R_1$ before the transfer; existing bindings still usable |
| S5-F User Interaction | a direct and a delegated response; a wrong responder refused; a duplicate gets the recorded resolution; a response for a request dropped by a restore refused |
| S5-G Agentic and external | a pure Agent binds the Model Provider once and provisions three inferences; it uses Workspace (file interface), Sandbox and MCP; an external authorization with consent through the External API; a wrong-resource credential refused; Worker replacement |
| S5-H Recovery and confinement | keyed retry returns the receipt; same key with a different request conflicts; a restore; a second Session holds no protected end |

## D14. Record of the fifth review's corrections

| Review item | Where |
|---|---|
| parent = reg, membership ≠ registration, no direct-members-only | D3.1 |
| hop budget bounds depth, not completion; budget 0 still answers locally | SEL-11 (a), D3.3 step 3 |
| delegation condition, not only upstream access | $\operatorname{Fwd}$, SEL-11 (c) |
| forwarded endpoints grounded in the upstream result (provenance) | D3.3 step 4 |
| direct transfer as minimal witness; dup+transfer allowed; caching an implementation choice | D3.3 |
| static nearest binding with budget, policy, retention hypotheses; dynamic per commit | SEL-11 (d), (e) |
| member record = committed representation; notices from accepted environment endpoints; validity conditions | D3.4, SEL-12 |
| member migration only; registry migration deferred | D3.5, D1 |
| unread payload vs requests already read | D3.5 Detach condition, SEL-13 (c) |
| consent bound to the exact migration and receiving registry | D3.5 Offer and Consent, retention of $q$ |
| N-E2 vs Attach inconsistency resolved by grounded migration | D3.4 basis (ii), SEL-13 (d) |
| migration revokes nothing | SEL-13 (e) |
| acyclicity optional; serialization alone insufficient; pending executors | D3.6 |
| one registry program; admin a policy; maintenance enumerated; reserved ≠ no authority | D3.2 |
| Session = (R, U, P); initial table vs upstream authority | D4 |
| User executor ≠ User Interaction service | D4.3, D6 |
| one-shot ending by Core's conditions; returning endpoints one strategy | D9 |
| impact on existing definitions and proofs checked | D0 |
| **found in drafting:** request identity cannot use journal positions or generations (not visible to programs); uses an allocation name (G3) | D6 |
