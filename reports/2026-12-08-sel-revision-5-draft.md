# SEL revision 5: specification draft (exact semantics)

**Draft, 2026-12-08, `docs/sel-spec`.**
- **First round:** `44deb1d`, base `adbfab4`.
- **Second round:** corrected in place after the sixth review. That review approved the architecture and scope in principle and required semantic corrections before L1.
- **Third round:** corrected in place after the seventh review. That review approved the architecture, scope, program inventory and formalization plan, and asked for closure of eight contract-composition points before L1 statements.

All three rounds' findings are recorded in D15.

- **Source:** proposal revision 4 (`reports/2026-12-08-sel-revision-5-proposal.md`), approved in principle with corrections by the fifth review.
- **Status:** **approved by the user 2026-12-09 and moved to `spec/sel.md`** (revision 5; section map in its SEL15). This draft is kept as the record (D0, D12, D15–D18 are cited there as "record D*n*").
- **Unchanged:** Foundations, EM, DEM, SEM, CEM, Core v0.1.0 and the Engine execution contract.

Reading notes:
- $o_t$ is endpoint ownership at state $t$, and $\mathsf{reg}$, `RegistryRef`, E0–E3, R-1–R-5, X2, P/V-1/V-2, G3 and G5 are Core's and CEM's (`core.md` C4–C7, `cem.md`).
- "Standard" means a program SEL defines. Every standard program is a Core program, $\mathcal B^{\mathrm{SEL}}_\tau\subseteq\mathcal L^{\mathrm{Core}}_\tau$, and its contract is a hypothesis of SEL's theorems, never a condition for execution.
- **Two Foundation facts used throughout:**
  - (F1) In one step, only endpoints the acting executor owns change owner. Transfer (Rule 5.6) moves one owned endpoint; spawn and dup (Rules 5.4, 5.5) create new channels; reduction (Rule 4.14) removes a channel whose two ends one executor owns.
  - (F2) By G5 (`write_owner`), the writer through $p$ is $p$'s owner at the write, so a message read through $q$ was written by the owner of $\bar q$ at its write.

## D0. Impact on existing SEL definitions and proofs (checked, not assumed)

**Import closure of the L2 proofs (computed from the Lean sources).** The SEL modules among the imports of `SEL.Proofs.ObservableWrite`, which imports the other three proof files, are:
- `SEL.Authorization`, `SEL.Call`, `SEL.Tool`, `SEL.Workspace`;
- `SEL.Statements`;
- the four proof files themselves.

`SEL.Session`, `SEL.Discovery`, `SEL.Provisioning` and `SEL.Agent` are **not** in the closure. The sixth review re-checked this independently.

**Consequence.** The five L2 theorems stay valid as long as `Authorization`, `Call`, `Tool`, `Workspace`, `Statements` and the lower models are unchanged. This draft keeps them unchanged; every revision 5 definition is a new module or a change outside the closure. **The final confirmation is the full build, axiom audit and checker after the revised definitions are added (L1).** Until then the claim rests on the import analysis.

| Existing item | Revision 5 | Lean impact |
|---|---|---|
| SEL1 `ExternalAuthorization`, `Authorized` | kept. The User executor adds a principal binding (D4.3) as a separate predicate over these relations | none (`Authorization.lean` unchanged) |
| SEL2.1 Session Provider (`SessionProvider`, `prov`, `TableGranted`, `ProvisioningEffect`) | **replaced** by the Session Provider policy of D4 (child: a standard registry with initial table) | `Session.lean` rewritten. Not in the L2 closure |
| SEL2.2 Session program (`Session.allow`, `Session.listAccepts`, `SessionTyped`) | **replaced** by the configuration $(R,U,\mathcal P)$ and the User executor (D4) | as above |
| SEL3 Call, `KeyedGrounded` | kept | none |
| SEL4 Tool T0–T3 | kept. User Interaction, Auth Service and Model are instances | none |
| SEL5 Agent A1–A3 | kept. Purity added as a separate predicate (D7) | `Agent.lean` gains a predicate. Not in the closure |
| SEL6 Describing, listing, `TableAgrees` | kept. Operation descriptions are added in a new module (D8) | `Discovery.lean` unchanged or extended outside the closure |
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

Serialization, transport, SDKs, Worker placement and Worker strategy are not fixed. SEL defines only what Core does not derive and independent programs need to agree on (minimality). SEL does not become another Core: no new composition relation where Core's suffices.

**Completion criterion.** SEL is complete when:
- the standard programs are defined and individually correct;
- the meaning of inputs, acceptance, state change, outputs and authority is fixed for the compositions users make of them, from authenticated ingress to observed result;
- representative compositional runs exercise those compositions, including the negative cases of D13.

The runs are minimal non-vacuity witnesses, not tests of every implementation.

**Scope.** Standard environment (D3), Session (D4), Auth (D5), User Interaction (D6), pure standard Agent (D7), external functionality with MCP as the first adapter and the Workspace file interface (D8), Model and Tool patterns (D9), confinement (D10).

**Excluded:**
- A2A, ACP and other external protocols;
- registry migration (deferred);
- a universal acyclicity invariant;
- global hierarchy management;
- revocation of distributed capabilities;
- exactly-once guarantees across abandoned histories;
- Engine state, primitives, execution restrictions, mandatory activation strategies and control-plane mechanisms.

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
2. authentication, authorization and binding to the executor's principal (D4.3);
3. the input is committed by the User executor's Worker (K4 ingress);
4. target resolution through endpoints the User executor holds, or through `lookup` and `resolve` (D3);
5. an ordinary channel write;
6. the target reads it, if it runs.

Delivery is stated in SEL-15.

## D3. The standard environment (new section; replaces nothing)

### D3.1 Parent and membership are Core's environment relation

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

### D3.2 The standard registry program

One program: Core's Generic Registry, which is also describing (SEL6), with the following parameters and protocols. No other registry type exists.

**State (in data).**
- $D:\mathrm{Name}\rightharpoonup\mathrm{Endpoint}$, with Core's R-1 and R-3; several names may map to one endpoint (aliases);
- descriptions $\Delta$ with $\operatorname{dom}\Delta\subseteq\operatorname{dom}D$;
- admin ends $\mathit{Mgmt}\subseteq O_r$;
- member records $M_r\subseteq O_r$ (D3.4);
- outstanding forwards $F$ (D3.3);
- migration offers and consents (D3.5).

**Policies (parameters).**
- $\operatorname{Allow}$ for lookup, resolve and list;
- the forwarding policy $\operatorname{Fwd}(\Lambda,\rho,n)$, the delegation condition (D3.3);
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
| `resolve(n, k)` | per $\operatorname{Allow}$ | D3.3 | endpoint / refused / not found |
| `list(φ)` | per $\operatorname{Allow}$ | none | listing sound and complete over $D$, $\Delta$ (SEL6 D1) |
| `members` | $\rho\in\mathit{Mgmt}$ | none | $M_r$ |
| `grantAdmin` | $\rho\in\mathit{Mgmt}$ | dup across $\rho$: a new channel with $e$ to $o(\bar\rho)$ and $\bar e$ to $r$ (Rule 5.5); $\bar e$ added to $\mathit{Mgmt}$ | ok, naming $e$ |
| `migrateOut(a, …)` | $\rho\in\mathit{Mgmt}$ | starts D3.5 | D3.5 |
| `offer`, `consent`, `moved` | per $\operatorname{MigAllow}$ (D3.5) | D3.5 | D3.5 |

**Admin ends are the registry's own ends.** The requester holds $e$ with $o(e)=a$ and $o(\bar e)=r$; the registry records $\bar e\in\mathit{Mgmt}_r$. Requests $a$ writes through $e$ are read by $r$ through $\bar e$, so the test is "read through an end in $\mathit{Mgmt}$".

**Admin authority is a policy, not a reserved-endpoint test.** Reserved endpoints ($\mathrm{Res}$, R-3) may not be table entries, but requests may arrive through them. For example, Root's administrator resolves through $e_0^-$ if Root's $\operatorname{Allow}$ admits it. $\mathit{Mgmt}$ decides management; $\operatorname{Allow}$ decides access. **A connection between two registries confers no migration authority:** only $\operatorname{MigAllow}$ does.

**Effect obligation.** Every change of $D$, $\Delta$, $\mathit{Mgmt}$ or $M_r$ is one of:
- the effect of an accepted request in the same commit;
- an enumerated **maintenance effect**:
  - (m1) removing an entry, record or admin end whose endpoint the registry does not own at the end of the commit;
  - (m2) removing a member record whose member's `leave` notice it read through that record's end (D3.4);
  - (m3) the removals of a migration's Detach (D3.5).

No other change is allowed, so maintenance cannot bypass the admin policy.

**SEL-14 (admin authority provenance).** For a conforming registry $r$, every end in $\mathit{Mgmt}_r$ at every state of a retained history is either:
- an initial admin end; or
- the registry's end $\bar e$ of a channel created by `grantAdmin` in a commit that read that request through an end then in $\mathit{Mgmt}_r$.

Ends $r$ hands out by lookup, resolve, provisioning grants or `grantAdmin`'s requester side are never added to $\mathit{Mgmt}_r$ by any other effect.

### D3.3 Hierarchical resolution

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

  Its keys are those it read (the requester's and each forward's). No uniqueness of the endpoint across answers is assumed: provenance is keyed (D17.10, removal approved).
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

### D3.4 Member record

The registry's committed representation of members, **not** a definition of membership (D3.1).

- **Member side** (contract of the standard programs that use a registry, under their own $\operatorname{EnvKept}$):
  - after acceptance, a member writes `member` notices only through its environment endpoint $d_a$;
  - it writes `leave` before it gives up $d_a$ or changes its RegistryRef.
- **Registry side:** $\bar d\in M_r$ is added only:
  - (i) in a commit that reads a `member` notice through $\bar d$; or
  - (ii) in an Attach grounded in a migration (D3.5).

  $\bar d$ is removed by (m1), by (m2), or by Detach (m3).

**SEL-12 (record soundness).** Let $\bar d\in M_r$ at $t$, added by (i) at $t_0\le t$, with writer $w$ of the notice. Hypotheses:
- $w$ conforms;
- $\operatorname{EnvKept}(w,d,[t_0,t])$;
- $r$ owns $\bar d$ throughout $[t_0,t]$;
- $w$ wrote no `leave` that $r$ read in $[t_0,t]$.

Then $\operatorname{parent}_t(w)=r$. Proof sketch:
- by F2, $w$ owned $d$ at the notice;
- by $w$'s contract, $w$'s RegistryRef was $\mathsf{Endpoint}(d)$;
- the hypotheses keep both until $t$, so $\operatorname{parent}_t(w)=r$ (structural, D3.1).

For records added by (ii), SEL-13 (d) gives the same conclusion. In Lean, `MemberRecordGrounding` states the grounding: the record was added by an Attach, or by a `member` notice whose writer, under the hypotheses above, has $r$ as parent. The soundness for both cases is the derivation above, with SEL-13 (d) and the source's soundness for the Attach case.

Without these hypotheses the record may be stale. That is stated, not excluded.

### D3.5 Member migration (registry migration deferred)

Member $a$ moves from $R_1$ to $R_2$ by transfer of $\bar e:=\bar d_a$, owned by $R_1$. $a$'s endpoint, data and other channels are not touched. **$a$ is an executor that does not run the standard registry:** registry migration is deferred (D1), and $R_1$ refuses `migrateOut` for an end whose description or record marks it as a registry's.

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

### D3.6 Acyclicity (optional composition property)

Not a universal invariant. **SEL-A (optional).** Over a run segment $[t_0,t_1]$, assume:
- the parent relation is acyclic at $t_0$;
- at every commit that changes it, the new edge $a\to R$ is created by acceptance (adoption) or by a migration Detach+Transfer, and $R\notin\{a\}\cup\operatorname{Desc}_t(a)$ at that commit;
- no other step in the segment changes a parent edge. That includes giving up $d_a$, changing ownership of $\bar d_a$ outside a migration, and restore to a state outside the segment.

Then the parent relation is acyclic at every state of the segment.

Serialization of migrations alone does not give the hypothesis. Pending executors may act before acceptance (C6.1), so adoption is covered by the same hypothesis and is not exempt. Resolution is safe without SEL-A (SEL-11 (a)).

## D4. Session (replaces SEL2.1 and SEL2.2)

### D4.1 Configuration

$$\mathsf{Session}=(R,U,\mathcal P)$$

- $R$ is a standard registry with $\operatorname{RInit}$: table $T$ and $\Delta_T$ for the user's allowed services, and initial admin ends $\mathit{Mgmt}_0$ (D4.2).
- $U$ is a User executor bound to principal $u_0$ (D4.3), with $\operatorname{parent}(U)=R$, holding an admin end of $R$.
- $\mathcal P$ is the authorization policy: $\operatorname{Auth}$, $\operatorname{Allow}$, and $R$'s $\operatorname{Allow}$ and $\operatorname{Fwd}$.

There is no Session program, kind or proxy. A registry need not have a User executor: internal environments have none.

### D4.2 Session Provider and a realizable initialization

A configured provider (SEL9). A session request $m$ carries $\operatorname{cred}(m)=k$ and $\operatorname{dec}(m)=\mathsf{createSession}$. It arrives in one of two ways:
- as **external input** on the provider's External API (SEL2.1);
- as a **channel request** through $\rho$, for example from a User executor that found the provider by `resolve` in any registry. This is the established requirement of discovering and binding a Session Provider from an arbitrary registry; the third round's removal of this path is withdrawn (eighth review). The credential is the principal's, carried by the requester under its own principal binding (D4.3) and $H_{\mathrm{cred}}$.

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

### D4.3 User executor (new Leaf)

The interface through which one external principal uses the system. It is distinct from the User Interaction service (D6), which Agents call to ask a person something.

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
  - (I4) **Principal, delegations, routes.** No commit changes $u_0$. A delegation is added only by an input admitted in that commit whose decision is $\mathsf{delegate}(u,q)$. A route $(r,p)$ is added only from a binding answer, read in that commit, to an outstanding I3 call made for $r$. That the route still reaches $r$'s executor is a composition consequence under retention (D16, ninth review), not a contract clause.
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

## D5. Auth Service and credential mediation (amends SEL1; relations unchanged)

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

## D6. User Interaction service (new; formerly "Human service")

- **User Provider:** a configured provider of User Interaction executors (and of User executors, D4.2).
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

## D7. Pure standard Agent (amends SEL5; the general Agent unchanged)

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

## D8. External functionality and the Workspace file interface (extends SEL6, SEL7)

**Operation descriptions** (an extension of SEL6 Desc, in a new module): a description may declare operations $o$ with an input contract $\mathrm{In}_o$ and a result contract $\mathrm{Out}_o$.

**Description soundness** of a Tool:
- (i) every call it accepts is of a declared operation $o$, and its input satisfies $\mathrm{In}_o$;
- (ii) every ok-result it answers for a call of $o$ satisfies $\mathrm{Out}_o$ for that input.

**External hypothesis $H_{\mathrm{ops}}$** (a Worker property, not part of description soundness): the Tool's Worker performs no undeclared operation. What a Worker does outside the Engine is not visible in committed executions, so $H_{\mathrm{ops}}$ is assumed by the composition, like $H_{\mathcal F_T}$ and $H_{\mathrm{MCP}}$, and is not a Lean predicate (`Operations.Sound` states (i) and (ii); final verification, D18).

Satisfying $\mathrm{In}_o$ does not oblige the Tool to accept: acceptance remains subject to its policy (authentication, authorization, resource availability). Completion is not claimed.

- **Discovery, Binding, Invocation, Result, Recovery** are SEL6 listing, R-5/D3.3, SEL3, SEL-4 and SEL-3 respectively.
- **SEL-20 (derived from SEL-4).** For a caller of a description-sound Tool, every ok-result it receives for a call of a declared $o$ satisfies $\mathrm{Out}_o$ for that call's input. No result and no acceptance are promised.
- **MCP adapter:** a description-sound Tool whose declared operations are the MCP server's advertised tools and whose answers are the server's results ($H_{\mathrm{MCP}}$), with credentials by D5. MCP, OAuth and transport are outside the model. It is a **witness**, not a kind.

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

## D9. Model and Tool patterns (optional; derived)

- **Provider reuse.** An Agent binds a Model or Tool Provider once and keeps the endpoint (persistent access, with retention). Two patterns are standard and are not the same thing: **provisioning** per inference or invocation, a one-shot executor created each time (P, V-1/V-2; the executors run independently), or **invocation** of a long-lived service over the kept binding, each a keyed SEL3 call with its result under T0–T3. An invocation is not a provisioning. One-shot executors are an optional pattern; the realization run S5-G (D18) uses the long-lived service.
- **Ending.** An executor ends only by its own `terminate`, which requires a view that owns nothing, at count 0 from a closed observed view (DEM D3, K7). Before that, the executor may:
  - close (reduce) channels whose two ends it owns, when empty;
  - transfer endpoints, for example return them to the requester;
  - keep none by construction.

  The combination is the program's lifecycle policy; returning endpoints is one strategy, not a requirement. Returning a result does not end an executor.

## D10. Confinement (new theorem)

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

## D11. Theorem list (labels continue SEL-1–SEL-10)

| Label | Statement | Kind |
|---|---|---|
| SEL-1 | restated on the registry's initial table (D4.2) | derived (as in revision 4), from the Session Provider's effect obligation with V-1/V-2 |
| SEL-2 | principal-bound authorized ingress (D4.3) | derived |
| SEL-11 | resolution (a)–(e): bounded forwarding, final local refusal, attenuation with provenance (Pv1–Pv3, caller discipline on $d_r$), static nearest binding, dynamic (D3.3) | derived (L1 finding): SEL-4 with the upstream registry as replier and `ResolveResult` as its result relation; (a), (b) from `ForwardRule`; the chain by induction |
| SEL-12 | member record grounding (Lean); soundness under EnvKept and retention derived with SEL-13 (d) (D3.4) | Lean, derived |
| SEL-13 | member migration (a)–(f): transfer step vs commit, Detach, accessible unread requests, record after Attach, no revocation, restore (D3.5) | Lean: (a), (e) `MigrationTransfer`; (d) `AttachGrounding`; (b) is `DetachTransfer`; (c) from (a) and Rule 5.6; (f) by retained histories |
| SEL-14 | admin authority provenance, registry-side ends (D3.2) | Lean |
| SEL-15 | delivery conditional on a read and retention (D4.3) | Lean |
| SEL-16 | keyed ingress: monotone record, at most one dispatch, dispatch grounded in acceptance (possibly a later commit), retries (D4.3) | Lean |
| SEL-17 | Auth answer soundness for the call's arguments (D5) | derived from SEL-4 |
| SEL-18 | User Interaction response correctness per retained history (D6) | derived (L1 finding): SEL-3 with the User Interaction clauses |
| SEL-19 | purity on the journal; no Agent Worker interaction; attribution to services under $H_{\mathrm{svc}}$ (D7) | no Lean (L1 finding): external input is nondeterminism (SEM S6) and is not visible in a committed execution, so Pu1, $H_{\mathrm{pure}}$ and $H_{\mathrm{svc}}$ are hypotheses |
| SEL-20 | description soundness for ok-results (D8) | derived from SEL-4 |
| SEL-21 | conditional capability flow with dynamic $K$, $H$ (D10) | Lean |
| SEL-A | optional acyclicity over a segment (D3.6) | optional, not stated in L1 |

Where each theorem is proved, which witnesses satisfy which contracts and which runs exercise them: D16, D17 and D18.

## D12. New definitions, with the four answers (CLAUDE.md rule 2)

Definitions added in this round beyond the first draft. The others were reported with the proposal.

| Definition | Why necessary | Why in SEL | Why not derivable | What it excludes |
|---|---|---|---|---|
| $\operatorname{EnvKept}$ | SEL-12, SEL-13 and SEL-11 (d) need the RegistryRef stable; Core's acceptance does not give it | the hypothesis is Core's C6.2 retention, named for SEL statements | Core states it as a composition hypothesis, not a relation | nothing: it is a hypothesis |
| Non-branching forwarding (D3.3 step 2) | a bound on total forwards (SEL-11 (a)) fails if one request is forwarded several times | a rule of the standard registry program | budget decrease bounds depth only | a registry that forwards one request to several upstreams or more than once |
| Pv2, upstream answer contract | the review's counterexample: a local test cannot tie an endpoint to a forward | the standard registry's answer protocol | ownership and naming do not determine the supplying request | an answer naming an endpoint not transferred for that key in that commit |
| $\operatorname{MigAllow}$ | a connection between registries must not imply migration authority | a policy of the standard registry | Core has no migration | offers or consents through ends outside the policy |
| $\operatorname{BoundAuthorized}$ | `Authorized` is existential over principals; a Session's User executor must serve its principal or a delegate | the User executor's contract | `Authorized` does not name the principal | inputs with another principal's valid credential and no delegation |
| $\mathit{Obs}$ for User Interaction | resolved results must not be revealed to unauthorized users | the User Interaction contract | the Tool record has no observer set | observation by users outside $\mathit{Obs}$ |
| $H_W^{\mathrm{file}}$ with $\prec$ | "last write" needs an order, and journal order is not the storage's | the file interface's external hypothesis | SEL7's $F_{\mathrm{op}}$ fixes no order | storages without a per-scope linearization of committed operations |
| dynamic $K_t$, $H_t$ | confinement must follow dup, spawn and restore | SEL-21's statement | Core has no protected-set notion | nothing beyond SEL-21's hypotheses |
| ingress record I0–I2 (third round) | acceptance and dispatch can be separate commits when the target is resolved dynamically, and retries must not dispatch twice | the User executor's contract | SEL4's record is about Tool results; this reuses its discipline (T0/T2 shape) for dispatch | a second dispatch for a key, and dispatches not grounded in an accepted input |
| $\mathit{Mgmt}_0=\{e^-\}$ in the Session initialization (third round) | the first admin authority cannot come from `grantAdmin` | the Session Provider's policy | it is an instance of "initial admin end", already in SEL-14 | a session without an admin holder |
| $H_{\mathrm{svc}}$ (third round) | whole-run attribution needs the non-Agent programs to conform | SEL-19 (c)'s hypothesis | Agent purity says nothing about other programs | nothing: a hypothesis |

The keys of D3.3 add no definition: they are SEL3's caller discipline, applied to the registry as a caller.

## D13. Formalization plan

Corrected in the final verification (D18; interface audit §10.7). The modules as built:

- **Unchanged since revision 4** (the L2 closure, D0): `Authorization`, `Call`, `Tool`, `Workspace`, `Statements`, `Discovery`, `Provisioning`, `Agent` and the revision 4 proofs.
- **Rewritten:** `Session.lean`: the Session Provider policy, the User executor contract with `BoundAuthorized`, SEL-1, and the egress relation `Visible` with task results (`TaskResults`, `ResultsGrounded`).
- **Definitions and statements (L1):**
  - `Registry.lean`: the standard registry, admin, maintenance, resolve, records, migration, `MembersResult`;
  - `Auth.lean`;
  - `UserInteraction.lean`, with its observation relation;
  - `Operations.lean` (descriptions; D8 (i), (ii));
  - `CompositionStatements.lean` (the revision 5 statements; the draft's `Statements5.lean`).
- **Not separate modules** (the draft's names):
  - `Purity.lean`: Pu1 is a property of the Agent witness (no external input type); SEL-19 has no Lean statement (D16 finding 2);
  - `FileInterface.lean`: the file interface is an `Op` instance of a Workspace (D8), with $H_W^{\mathrm{file}}$ external;
  - `Confinement.lean`: SEL-21 is `CapabilityFlow` (`CompositionStatements.lean`) and `capability_flow` (`Proofs/CapabilityFlow.lean`).
- **Proofs (L2):** `Proofs/` (D16 tables, D17.8–D17.12).
- **Witnesses (L3):** `Witness/StandardRegistry.lean`, `StandardRegistryCore.lean`, `StandardRegistryService.lean`, `SessionProvider.lean`, `SessionInitialization.lean`, `UserExecutor.lean`, `UserInteraction.lean`, `Tool.lean`, `ToolInstances.lean` (Auth Service, Model, native Tool, MCP adapter and Sandbox as instances), `Workspace.lean`, `ConfiguredProvider.lean`, `Agent.lean`.
- **Runs (L4):** `Runs/` (D18.2).
- **The four gates** at every stage, with the full build re-confirming D0.

## D14. Acceptance (runs; criteria checked explicitly, one or more runs)

| Criterion | Checked |
|---|---|
| S5-A Bootstrap | standard providers created and registered in Root |
| S5-B Environments | a Session $(R,U)$ initialized by D4.2 from an external `createSession` with E0 or E2, $\operatorname{Fwd}=\bot$ and no User Provider in $T$; **the initial admin end $e^-\in\mathit{Mgmt}_0$ moves to $U$, and $SP$ keeps none**; **a `createSession` with a valid credential but without $\operatorname{Allow}(u,c,\mathsf{createSession})$ is dropped**; **a `grantAdmin` through a non-admin end refused**; a nested registry; a private provider registered with a description |
| S5-C Resolution | resolve finds the Model Provider upstream; a locally denied name is not forwarded; budget 0 answers locally only; $\operatorname{Fwd}=\bot$ blocks upstream resolution; **two outstanding forwards whose answers arrive in either order, each request getting its own binding**; **a delayed answer to a forward already passed on is ignored, and a later forward uses a new key**; **a cyclic parent graph in which forwarding stops after $k$ forwards** |
| S5-D Authorization and routing | an authorized task reaches its target; **deferred dispatch: an input accepted in one commit, the target resolved through $R$ over later commits, and the dispatch in a later commit; a retry while accepted dispatches nothing, and a retry after dispatch gets the receipt**; a wrong target or action is refused; a lookup end cannot register; **another principal's valid credential refused by $U$**; delivery not claimed when the far end moves (retention variant) |
| S5-E Migration | a member migrated with consent; an unread request accessible to $R_2$ and read by it; an already-read request answered by $R_1$ before the transfer; existing bindings still usable; **an offer through an end outside $\operatorname{MigAllow}$, and a `moved` for an id without consent, not acted on** |
| S5-F User Interaction | a question pending across several activations, resolved by a later activation (the Tool record T0–T3 on the run); a direct and a delegated response; a wrong responder refused; a duplicate gets the recorded resolution; **an unauthorized user cannot obtain a resolved result**; a response for a request dropped by a restore refused |
| S5-G Agentic and external | a pure Agent binds the Model Provider once and makes three inferences (keyed invocations of the long-lived Model service over the binding; provisioning per inference is the optional one-shot pattern, D9); it **reads a Skill** through the file interface and uses Workspace, Sandbox, **a native Tool and MCP**; an external authorization with consent through the External API; a wrong-resource credential refused; **an authenticated user without $\operatorname{Allow}(u,c,\mathsf{access}(r,\sigma))$ gets no credential**; Worker replacement. **A non-pure Agent (one that commits external input) fails the purity predicate** |
| S5-H Recovery and confinement | keyed retry returns the receipt; same key with a different request conflicts; a restore; **a Tool commit that fails after its external call: no committed result, and the run records no claim about the external effect**; a second Session holds no protected end; **an attempt to pass a protected end through an intermediary outside $H$ falsifies SEL-21's hypothesis, and the run shows where** |

## D15. Record of corrections

### Fifth review (first round)

| Review item | Where |
|---|---|
| parent = reg, membership ≠ registration, no direct-members-only | D3.1 |
| hop budget bounds depth, not completion; budget 0 still answers locally | SEL-11 (a), D3.3 step 3 |
| delegation condition, not only upstream access | $\operatorname{Fwd}$, SEL-11 (c) |
| direct transfer as minimal witness; dup+transfer allowed; caching an implementation choice | D3.3 |
| static nearest binding with hypotheses; dynamic per commit | SEL-11 (d), (e) |
| member record = committed representation; notices from accepted environment endpoints | D3.4 |
| member migration only; registry migration deferred | D3.5, D1 |
| acyclicity optional; pending executors | D3.6 |
| one registry program; admin a policy; maintenance enumerated; reserved ≠ no authority | D3.2 |
| Session = (R, U, P); User executor ≠ User Interaction service | D4, D6 |
| one-shot ending by Core's conditions | D9 |
| request identity by allocation name (found in drafting) | D6 |

### Sixth review (second round, this revision)

| Review item | Correction | Where |
|---|---|---|
| RegistryRef stability not derivable from acceptance | $\operatorname{EnvKept}$ as a hypothesis (C6.2); Root's User has no RegistryRef, so no parent is claimed | D3.1 |
| resolve provenance counterexample (two outstanding forwards) | local ownership test dropped as a ground; provenance from Pv1 writer (G5), Pv2 upstream answer contract, Pv3 retention; keys distinct among outstanding forwards | D3.3 |
| total forwards need non-branching | each read request forwarded at most once; depth and total bounds separated | D3.3 step 2, SEL-11 (a) |
| member record hypotheses | EnvKept of the writer, retention by the registry, no `leave` | SEL-12 |
| consent bound to migration id, endpoint, source and target | Consent row, recorded $(\mu,\bar e,\bar q)$, Attach checks it | D3.5 |
| Detach removes all aliases and descriptions | every $n$ with $D(n)=\bar e$, $\Delta(n)$, $M$, $\mathit{Mgmt}$, forwards | D3.5, SEL-13 (b) |
| "are read by $R_2$" is liveness | unread requests stay in the payload and are accessible to $R_2$ | SEL-13 (c) |
| transfer step vs whole commit | Rule 5.6 for the step; F1 for endpoints $R_1$ did not own; no claim about $R_1$'s own others | SEL-13 (a) |
| target record needs source soundness | hypothesis in SEL-13 (d) | SEL-13 (d) |
| admin endpoint direction | requester gets $e$, registry records $\bar e\in\mathit{Mgmt}$; `grantAdmin` by dup across $\rho$ | D3.2, SEL-14 |
| migration messages' authority | $\operatorname{MigAllow}$; a connection alone is not authority | D3.2, D3.5 |
| User executor principal | $\operatorname{BoundAuthorized}$ with principal and delegations | D4.3, SEL-2 |
| $\operatorname{Fwd}=\bot$ overstated | bounds resolution through $R$ only; full reach is SEL-21's matter | D4.2 |
| Session initialization realizability | environment by request kind (E3; E0/E2; E0/E1); User executor via an initial User Provider capability, framing and `grantAdmin` | D4.2 |
| Auth answers vs identity | answers are evidence of relations; linking discipline to the served request's credential | D5, SEL-17 |
| request identity conditions | CanonicalNames, one allocation occurrence per intent, identity kept across statuses, allocation and reduction in one commit | D6 |
| repeated retrieval authorization | $\mathit{Obs}$; resolved results only to authorized users | D6 |
| retained-history uniqueness | SEL-18 per retained history; abandoned-history exactly-once not claimed | SEL-18 |
| $H_{\mathrm{pure}}$ allowed effects inside Compute | excludes all direct external domain input and effect, Compute included | D7 |
| every external effect attributed to a successful commit | dropped; attribution to service Workers only; table of committed vs uncommitted effects | SEL-19 |
| description soundness vs acceptance | constrains accepted inputs and ok-results; no acceptance or completion promised | D8, SEL-20 |
| Workspace ordering | $H_W^{\mathrm{file}}$ with the storage's linearization $\prec$, distinct from journal order | D8 |
| confinement dynamics | $K_t$, $H_t$ under dup, spawn, reduction, restore; restores at or after $t_0$; conditional only | D10, SEL-21 |
| SEL-A precision | acyclic at $t_0$; edges only by adoption or migration with the no-descendant condition; no other edge change | D3.6 |
| additional negative acceptance cases | S5-C to S5-H, marked in bold | D14 |

### Seventh review (third round, this revision)

| Review item | Correction | Where |
|---|---|---|
| resolve keys: freshness among outstanding forwards allows reuse | SEL3's caller discipline on $d_r$ (no key reused on the channel; counter in data); late answers to removed keys ignored | D3.3 step 2, step 4, SEL-11 (c) |
| binding provenance vs persistent access | stated separately; later connection only under retention | D3.3, SEL-11 (d) |
| first admin capability | $\mathit{Mgmt}_0=\{e^-\}$, $R$'s spawn end; $SP$ moves $e^+$ to $U$ by transfer; `grantAdmin` only for later delegation | D4.2, SEL-1 |
| createSession authorization | $\operatorname{Allow}(u,c,\mathsf{createSession})$ restated as the precondition; the unrequired channel-request path dropped | D4.2 |
| acceptance vs dispatch | ingress record Accepted → Dispatched (I0–I3); SEL-16 restated: at most one dispatch, grounded in acceptance, possibly later | D4.3, SEL-16 |
| migration preservation scope | (e) scoped to the transfer step and Detach's stated removals; the member is not a registry | D3.5, SEL-13 (e) |
| Auth: authorization for the resource | `acquireCredential` needs authentication or delegation **and** $\operatorname{Allow}(u,c,\mathsf{access}(r,\sigma))$ | D5 |
| credentials in requests vs no secrets in committed data | $\mathcal K$ holds opaque references or deployment-accepted tokens; journal payloads included in $H_{\mathrm{cred}}$ | D5 |
| User Interaction vs T0–T3 and $H_{\mathrm{NR}}$ | human response as accepted input; $\mathcal F_{UI}$ on view and final state; non-repeatable class with $H_{\mathrm{NR}}$ vacuous (no invocation), as for narrowing | D6 |
| Pure Agent keeps A1–A3 | purity = Pu1 + $H_{\mathrm{pure}}$ only; the first draft's "every data change and write related by $\mathcal F_A$" removed (it contradicted A1's stuttering freedom) | D7 |
| whole-run attribution | SEL-19 (c) under $H_{\mathrm{svc}}$ | D7 |
| Workspace storage order | $\prec$ over all operations that reach $w$, failed commits and direct access included; committed results agree with it | D8 |
| boundary witnesses | initial admin authority, delayed resolve answers, deferred dispatch, createSession and access refusals, multi-activation User Interaction | D14 |

## D16. L1: definitions and statements (2026-12-08; for the correspondence review, no proofs)

New modules: `SEL/Registry.lean`, `SEL/Auth.lean`, `SEL/UserInteraction.lean`, `SEL/Operations.lean`, `SEL/CompositionStatements.lean`. `SEL/Session.lean` is rewritten. Unchanged: `Authorization`, `Call`, `Tool`, `Workspace`, `Statements`, `Agent`, `Discovery`, `Provisioning`, the L2 proofs and every lower model, as `git diff` confirms. **The four gates are green** (build, axioms only `propext`/`Quot.sound`, no gaps, leanchecker). That confirms D0: the five L2 theorems check unchanged with the revision 5 definitions present.

### Correspondence

| Specification | Lean |
|---|---|
| D3.2 the standard registry | `StandardRegistry` (Core `Registry.Role` plus SEL parameters), `StandardRegistry.Contract` |
| D3.2 `grantAdmin`, admin ends registry-side, effect obligation for $\mathit{Mgmt}$ | `GrantsAdmin` (dup across an admin end $\rho$; the registry's new end is admin), `AdminAdded` |
| D3.3 `resolve` as a SEL3 call, results | `Resolution`, `protocol`, `resolve`, `resolveAccepts` |
| D3.3 Pv2 / the registry's own answers | `ResolveResult` (local fresh binding or passed from the recorded forward; `notFound` only without an entry), `ResolveGrounded` (`KeyedGrounded` per end) |
| D3.3 step 2, non-branching over message occurrences, fresh keys, the record $F$ | `WriteIn`, `ReadIn` (Core's `MessageOccurrence`, copy index included), `ForwardWrite`, `ResolveRead`, `ForwardRuleIn`, `ForwardKeysFresh`, `ForwardRecordIn`, `ForwardRule` |
| D3.4 member record, member side | `Attaches`, `MemberRecord`, `MemberNotices` |
| D3.5 offer (fresh id, no registry members), consent, Detach + Transfer (aliases, descriptions, records, admin ends, forwards, accepted work), `moved` | `OfferRule`, `ConsentRule`, `DetachTransfer`, `MovedInDetach`; fields `registryMember`, `pendingFrom`, `described` |
| D4.2 Session Provider, external and channel requests, `createSession`, E0/E2/E3, first admin end | `SessionProvider.prov`, `role`, `TableGranted`, `AdminInitial`, `ProvisioningEffect` (with $\rho$, $N$, handover), `RegistryTyped` |
| D4.3 principal binding | `BoundAuthorized`, `authorized_of_boundAuthorized` |
| D4.3 ingress record I0–I2, effect correspondence (action, target route, one occurrence), `dispatched` only with its dispatch | `Ingress.Entry`, `UserExecutor` (`action`, `target`, `route`, `dispatch`), `DispatchIn`, `RecordMonotone`, `DispatchFromAcceptance`, `UserExecutor.Contract` |
| D6 delegated responses (User executor side) | `UserExecutor.ResponsesAuthorized` |
| D5 Auth requests (incl. `resolveAuthorization`, `refreshCredential`), results (incl. pending flows), relations; credentials need authentication or delegation **and** `Allow` on both paths | `Auth.Request`, `Auth.Result`, `Auth.Relations` (`flowFor`, `completed`), `Auth.Entitled`, `Auth.AuthRelation`, `Auth.Sound` |
| D6 User Interaction as a Tool; identity per call, distinct; result tied to the call's identity; responses tied to identity, value and authorization | `UserInteractionService` (`responseOf`), `ResolvesPending` ($\mathcal F_{UI}$), `ToolFits` (non-repeatable), `IdentityAllocated`, `IdentityInjective`, `ResultFromIdentity`, `IdentityKept`, `ResponseAdmitted`, `Contract` |
| D8 description soundness | `Operations`, `Operations.Sound` |
| D3.1 parent, EnvKept | `RegistryRefAt`, `ParentAt` (Core's `reg`), `EnvKept` |
| SEL-12 | `MemberRecordGrounding` |
| SEL-13 (a), (e); (d) | `MigrationTransfer`; `AttachGrounding` |
| SEL-14 | `AdminAuthorityProvenance` |
| SEL-15 | `ConditionalDelivery` |
| SEL-16 | `IngressRecordCorrectness` (one dispatch occurrence in the whole history) |
| SEL-18 (b) delegated | `DelegatedResponseGrounding` |
| SEL-21 | `CapabilityFlow` |

### Formalization findings and choices (for review)

1. **Fewer new theorems than D11 first listed.**
   - SEL-11 is SEL-4 applied with the upstream registry as replier and `ResolveResult` as its result relation. Pv2 *is* that registry's `KeyedGrounded`; (a) and (b) are `ForwardRule`; the chain is by induction.
   - SEL-18 is SEL-3 with the User Interaction clauses.
   - SEL-1 and SEL-2 stay derived, as in revision 4.

   No statement or hypothesis changes; only the kind column of D11.
2. **SEL-19 has no Lean statement.** External input is nondeterminism of a program (SEM S6). A committed execution shows its steps, not whether a Compute came from outside, so "contains external input" is not a property of the journal. Pu1, $H_{\mathrm{pure}}$ and $H_{\mathrm{svc}}$ are hypotheses on programs and Workers, and SEL-19 is a recorded derivation. D7's text is unchanged.
3. **Admitted inputs are stored inputs.** For the same reason, I0's "a new entry requires the admitted input" is stated on the record: the entry's stored input satisfies `BoundAuthorized` for the principal and delegations of the commit's view. The direct User Interaction response likewise uses stored evidence.
4. **Non-branching** is an injective map from the commit's forward write occurrences (step, message) to its resolve read occurrences.
5. **Detach's "no accepted-but-unanswered request"** is stated for resolves: no outstanding forward with requester end $\bar e$ at the end of the commit. Other requests are answered in the commit that reads them; that is a choice of the witness.
6. **SEL-13** is split by content:
   - (a) the transfer and its ownership facts, with F1 as "every endpoint owned before by an executor other than $R_1$ keeps its owner";
   - (d) the Attach grounded in a commit transferring $\bar e$ over $q$ (G5).

   (b) is the `DetachTransfer` clause, (c) follows from (a) and Rule 5.6, and (f) holds by retained histories.
7. **SEL-21** uses monotone families $K_j$, $H_j$ over the segment instead of resetting them on restore. Restores must keep the journal at $t_0$, and with canonical names no name or identity is reissued, so channels and executors of dropped commits no longer exist and the conclusion is the same. The spawn rule is stated as a condition on the owners of a protected spawn channel's ends.
8. **SEL-15** is stated for any commit that reads $\mu$ through $\bar p$ while $b$ holds it. Which equal write a read consumes is not identified (multiset payloads, as in SEL-10.1).
9. **No definition** for:
   - the external and interface hypotheses ($H_W^{\mathrm{file}}$, $H_{\mathrm{MCP}}$, $H_{\mathrm{auth}}$, $H_{\mathrm{cred}}$, $H_{\mathrm{svc}}$, $H_{\mathrm{pure}}$, External API observation $\mathit{Obs}$);
   - the Session initialization steps 2–6 (witness behaviour, L3);
   - the file interface;
   - SEL-A (optional).
10. **Removed with SEL2.2:** `Session.allow`, `Session.listAccepts` and `SessionTyped` (now `RegistryTyped`). `prov` requires registry data with E0 or E2; that an E2 endpoint is one of the child's access ends is Core's `ProvisioningEnvironment`, inside `ProvisioningEffect`.

Next, after the correspondence review: proofs of SEL-12, SEL-13 (a), (d), SEL-14, SEL-15, SEL-16 and SEL-21; then witnesses and runs (D13, D14).

### L1 correspondence corrections (eighth review, 2026-12-08)

The review approved the design and found that several L1 definitions were weaker than the specification. Each counterexample is now excluded by a definition:

| Finding | Correction |
|---|---|
| non-branching identified occurrences by (step, message), losing multiplicity | Core's `MessageOccurrence` (copy index) via `WriteIn`/`ReadIn`; distinct forward occurrences have distinct sources and distinct keys |
| $F$ entries could be inserted, replaced or kept arbitrarily | `ForwardRecordIn`: an entry is added only with its forward, never replaced, removed only with a reply to the requester (or when the requester end is gone); passing consumes it (`ReadsUpstreamBinding`); keys never reused in the history (`ForwardKeysFresh`), so late answers cannot match later forwards |
| SEL-11 is more than SEL-4 | derivation recorded below |
| dispatch identified only by key | `UserExecutor` gains `action`, `target`, `route`; a dispatch carries the input's action through the route recorded for its target (effect correspondence) |
| one commit ≠ one dispatch | exactly one dispatch occurrence per key per commit; SEL-16 (ii) is now one occurrence in the whole history |
| `dispatched` without a dispatch | introducing `dispatched` requires the commit's dispatch occurrence |
| UI identities could be shared | `IdentityInjective` |
| UI result not tied to the call's identity | `ResultFromIdentity`: the identity recorded for $(\bar c,\kappa)$ is the one resolved |
| UI evidence not tied to identity and value | direct: the stored input submitted $(\iota,r)$ (`responseOf`); delegated: `UserExecutor.ResponsesAuthorized` and the run statement `DelegatedResponseGrounding` |
| delegated credential path missed `Allow` | `Auth.Entitled`: both paths need authentication or delegation **and** $\operatorname{Allow}(u,c,\mathsf{access}(r,\sigma))$ |
| `resolveAuthorization`, `refreshCredential` missing | added, with pending flows (`flowFor`, `completed`; the flow itself external) |
| migration id, registry exclusion, consent ↔ transfer ↔ attach, descriptions, accepted work | `OfferRule` (fresh allocated id, `¬registryMember`), `DetachTransfer` (`pendingFrom`, `described`), `MovedInDetach` (`moved` only in the Detach of the offered and consented migration); `AttachGrounding` concludes that exact Detach |
| intra-commit dup chains | dup closure stated against $K_{j+1}$ |
| initial protected channels might not exist | existence at $t_0$ required |
| $H$ growth not tied to the spawn | the new executor's creation identity is `allocated(η, i, n)` of that record and spawn step |
| channel-based Session provisioning dropped | restored (D4.2), with E3 and handover; the external path kept |

**SEL-11 derivation (recorded; no further Lean statement).**
1. **One hop (c).** Let $r$ pass $g$ for $(\rho,\kappa)$. By `ResolveGrounded` at $r$, `ResolveResult` gives either:
   - a local fresh binding (Core R-5 shape); or
   - `ReadsUpstreamBinding`: an answer `reply(κ', ok(bound g₀))` read through $d_r$ for $F(\kappa')=(\rho,\kappa)$.

   For the answer, $F(\kappa')$ was added only with $r$'s forward of key $\kappa'$, sourced by the read of $(\rho,\kappa)$ with $n\notin\operatorname{dom}D_r$ and $\operatorname{Fwd}$ (`ForwardRuleIn`, `ForwardRecordIn`). By `ForwardKeysFresh`, the caller discipline holds for $\kappa'$ on $d_r$. SEL-4, with the parent's `ResolveGrounded` as (C2), gives the parent's commit that read that forward and introduced `bound g₀` by its own `ResolveResult`.
2. **Chain (c).** Induction on the number of hops, each hop by step 1. The budget decreases by one per hop (`ForwardRuleIn`'s $k'+1$), so the chain ends at a local binding within $k$ hops.
3. **(a).** Per commit, forward occurrences inject into resolve read occurrences of budget $k'+1$ (`ForwardRuleIn`). Each upstream read occurrence is matched to a unique forward occurrence by SEL-4's call correspondence, and a single forward occurrence can be read at most once (G5 accounting). So the forwards caused by one request form a path, not a tree, of length at most $k$. No completion is claimed.
4. **(b)** is the entry condition of `ForwardRuleIn`.
5. **(d)** is (c) with the stability hypotheses, plus R-5 for the binding's meaning and retention for later states.
6. **(e)** is (a)–(c) without them.

If the review prefers, (a)'s path property can be stated and proved as a Lean lemma at the proof stage. It needs only the definitions above.

**Still without definitions:** the external hypotheses (D16 item 9). The file interface's operation contract is the SEL7 Workspace contract (W0–W3 with $F_{\mathrm{op}}$); its storage consistency $H_W^{\mathrm{file}}$ stays external.

**Gates:** green after these corrections (build, axioms, no gaps, leanchecker), and L2 unchanged.


### Ninth review: localized corrections and proofs (2026-12-08)

The ninth review approved the eighth-review corrections and the channel-based Session provisioning, authorized the proofs of SEL-12, SEL-13 (a), SEL-14, SEL-15, the ingress-record part of SEL-16, SEL-21 and a Lean lemma for SEL-11 (a), and asked for five localized correspondence corrections before the affected proofs.

**Corrections requested by the review.**

| Finding | Correction |
|---|---|
| route an arbitrary predicate; principal and delegations could change | `UserExecutor` gains `delegate`, `lookups`, `binding`; I4: `PrincipalStable` (no commit changes the principal), `DelegationsGranted` (a new delegation $(u,q)$ only by an input admitted in that commit deciding $\mathsf{delegate}(u,q)$, hence `BoundAuthorized` for the principal by I0), `RoutesFromBindings` (a new route $(t,p)$ only from a binding answer, read in that commit, to an outstanding binding call made for $t$); all in `UserExecutor.Contract`, unused by SEL-16 |
| resolve: initial $F$, original requester's keys | `StandardRegistry.ForwardEmpty` ($F_{\mathrm{init}}=\varnothing$); the original requester's caller discipline is SEL-4's (C3) on its channel, as the forwards' is `ForwardKeysFresh` on $d_r$ (derivation below) |
| strictly earlier writer needs distinct executors | SEL-13 (d) and SEL-18 (b) assume the reader itself wrote no such message through the other end; the proof then gives a strictly earlier commit of another executor (`read_written_earlier`) |
| UI: resolution ↔ pending record both ways; delegated decision | `UserInteractionService.StatusFromRecord` (a status appears only as pending with its call's new intent; a pending identity is resolved only with its call's `intent(q)` becoming `done(q, r)`, $u\in A$); `UserExecutor.ResponsesAuthorized` and SEL-18 (b) require the input's decision to be $\mathsf{respond}(\iota)$ and `Allow` of exactly that decision; the Tool contract unchanged |
| confinement: monotone sets, commit boundaries | SEL-21's statement says the guarantee is about states at trace indices (restores included), not intermediate states of a commit's path, and about the live endpoints of a restored state |

**Corrections found while proving (reported, rule 7).**

| Finding | Correction |
|---|---|
| `DispatchFromAcceptance` constrained the end record only "if the commit has an end view", so a commit ending the executor could dispatch an unadmitted input; I1 says the dispatching commit changes the record to `Dispatched` | the dispatching commit has an end view with `dispatched(m, ·)` (a dispatch is never made by a commit that ends the executor) |
| SEL-15 had no `CanonicalNamesAll`; local steps name actual endpoints only under CanonicalNames (K3.2), the hypothesis of every other statement over runs | added |
| `AdminAdded` and `MemberRecord` stated additions as "not in the view → added by …", which needs excluded middle on an undecidable predicate to use (the axiom gate allows only `propext`, `Quot.sound`) | restated as "in the view, or added by …": classically the same clause, constructively usable |

**Routing (composition consequence, recorded; no new Lean statement).** Let $U$ dispatch for target $t$ through $p$, with $(t,p)$ a route of the dispatching commit's view.
1. By `RoutesFromBindings`, $(t,p)$ is in the creation data (the provider's choice, `InitLinked`) or was added by a commit of $U$ that read an answer `binding(κ, p)` to its outstanding call $\kappa$ for $t$.
2. By I3 the call is keyed under SEL3's caller discipline, so SEL-4 applies with the registry as replier: some registry commit read `resolve(name(t), k)` (or `lookup`) with key $\kappa$ and wrote the answer with result relation `ResolveResult` (for a standard registry).
3. `ResolveResult` gives a fresh binding by Core's R-5 (a dup across the table entry of $\mathit{name}(t)$, the new end transferred to $U$), or one passed down a forwarding chain, which SEL-11 (c) traces to a fresh binding at some $r_j$.
4. With R-5's meaning, at that registry's answering commit $\bar p$ is owned by the owner of the entry's far end, the executor registered under $\mathit{name}(t)$. That this still holds at the dispatch needs retention of $\bar p$ by that executor and of $p$ by $U$ (C6.2), a composition hypothesis; SEL-15 then gives that a commit reading the dispatch is that executor's.
5. Principal: by `PrincipalStable` the principal of every commit is the creation data's; by I0 every admitted input, delegation grants included, is `BoundAuthorized` for it.

**SEL-11 derivation, amended.** Step 1 uses SEL-4 at each hop with (C3) on the forwarding registry's $d_r$ (`ForwardKeysFresh` plus `forward_copies`: one copy, one key) **and at hop 0 on the original requester's channel** (the requester's own caller discipline, a hypothesis); `ForwardEmpty` on the creation data makes every entry of $F$ in a history grounded in a forward of that history (`ForwardRecordIn`). Step 3, (a), is now Lean (below).

**Proofs (L2, revision 5).** Statements unchanged except as recorded above; four gates green.

| Theorem | Lean | Proof |
|---|---|---|
| SEL-14 | `admin_authority_provenance` (`Proofs/AdminAuthorityProvenance.lean`) | linkage (`linked_view_data`) and `AdminAdded` by induction on the commit index |
| SEL-16 (i)–(iii) | `ingress_record_correctness` (`Proofs/IngressRecord.lean`) | SEL-3's pattern: I0 forward (`final_forward`), backward search (`record_introduced`); a dispatch leaves `dispatched`, which later views keep, while a dispatch needs `accepted` or no entry; I0–I2 only |
| SEL-11 (a), (b) | `forward_nonbranching`, `forward_copies`, `forwarding_chain_bounded` (`Proofs/Resolution.lean`) | over Core's `MessageOccurrence`; budget $k-i$ at hop $i$, so at most $k$ forwards; one copy per forward, so with G5 (`message_provenance`) each forward is read at most once |
| SEL-12 | `member_record_grounding` (`Proofs/Grounding.lean`) | backward search (`member_introduced`); the notice's writer by G5 (`read_written_at_or_before`); `EnvKept` and the registry's retention give `ParentAt` |
| SEL-13 (d) | `attach_grounding` | `read_written_earlier` (G5 on the journal prefix ending with the reading record; trace order of retained commits, `retained_trace_order`), then `MovedInDetach` of the writer |
| SEL-18 (b) delegated | `delegated_response_grounding` | `read_written_earlier`, then `ResponsesAuthorized` of the writer |
| SEL-15 | `conditional_delivery` (`Proofs/Delivery.lean`) | `read_owner` (as Core's `write_owner`): the reader owns $\bar p$ at its commit |
| SEL-13 (a) | `migration_transfer` | the realization's transfer moves $e$ to the owner of $\bar q$, not the actor, so unchanged (F1); `NoMoveAfter`; `commit_owner_keep` for every other executor |
| SEL-21 | `capability_flow` (`Proofs/CapabilityFlow.lean`) | proved after the tenth review (below) |

**SEL-21: a hypothesis to decide before the proof (rule 7).** The proof goes by induction over trace indices of the segment.
- **A commit.** An invariant along the commit's realized path: every live end of a $K_{j+1}$ channel is owned by an executor whose identity at $j+1$ is in $H_{j+1}$.
  - A transfer to another executor stays with it to the commit's end, since only the actor acts and a close needs both ends. So the transfer clause (owner at $j+1$) covers it.
  - A dup across a protected end gives both new ends to owners of protected ends.
  - A protected spawn needs $H_j(\mathit{actor})$.
- **A restore.** The restored state equals the state at the trace index where the journal was that prefix, which lies in the segment because restores keep $|J_{t_0}|$. Monotonicity of $K$ and $H$ then gives the claim.

Both steps need **allocation freshness**: a channel that enters $K$ by an allocation at $j$ was not live at $j$, and is not live at an earlier state that a restore returns to. Otherwise a name live at $j$, outside $K_j$, could be closed and reallocated in the same commit, or revived by a restore with owners the hypotheses never constrained.

CEM G3 gives freshness (`prescribed_names_fresh`, `allocated_name_never_reallocated`, `restore_allocates_nothing`) under CanonicalNames **and** `InitialNames M0` (initial channel names are not allocation names; CEM K3, the condition the G3 theorems assume). SEL-21's statement has `CanonicalNamesAll` but not `InitialNames M0`.

Proposal: add `InitialNames M0` to SEL-21, the same CEM condition as G3's.
- **Why necessary:** freshness of allocated names.
- **Why it belongs here:** it is the CEM's own condition for G3, not a new SEL notion.
- **Why it cannot be derived:** `RunHypotheses` does not constrain initial names.
- **What it excludes:** initial configurations whose channel names collide with allocation names.

Proving SEL-21 without it would need a different and longer argument (that a reallocating actor is already in $H$). Whether the statement even holds then is not established.

## Tenth review: SEL-21

The tenth review approved adding `InitialNames M0` to SEL-21 and the three corrections found while proving (dispatch never by a commit that ends the executor, `CanonicalNamesAll` in SEL-15, the constructive `AdminAdded` and `MemberRecord`). It asked that the restore case use replayed logical states and retained identities, never a claim that the whole DEM state is restored, and that the commit-boundary scope be kept.

**Statement, as approved, plus one constructive restatement.**
- `InitialNames M0` added (approved).
- The entry clause for $K$ was `Kp (j+1) e → ¬ Kp j e → (allocated at j)`. It is now `Kp (j+1) e → Kp j e ∨ (allocated at j)`. As with `AdminAdded`, the two are classically equivalent, and only the second can be used without a case split on an arbitrary `Kp`, which needs `Classical.choice`. The entry clause for $H$ is unchanged: the proof does not use it, and it stays as stated so that $H$ cannot simply be taken to be every executor.

**Proof** (`capability_flow`, `Proofs/CapabilityFlow.lean`; four gates green, 501 axiom reports, only `propext` and `Quot.sound`).
- **Invariant over replayed states.** At each trace index $j$ of the segment, for every prefix of the journal $J_j$ at least as long as $J_{t_0}$: in the replay of that prefix, with that prefix's executor identities, every end of a $K_j$ channel is owned by an $H_j$ executor. $J_{t_0}$ stays a prefix of $J_j$, because restores keep $|J_{t_0}|$.
  - The state at $j$ is the replay of the whole of $J_j$ (E-I), so the invariant gives the claim.
  - A restore to $i$ cuts the journal to its prefix of length $i$, whose replay the invariant already covers. Acquire, release and revoke leave the EM state as it was. An empty commit leaves resources and identities as they were.
  - Rights, generations and issued identities play no part. This replaces the plan recorded above ("the restored state equals the state at the trace index where the journal was that prefix"), which would have needed to locate that index.
- **Freshness** (CEM G3 under `InitialNames`).
  - Under canonical names, a name allocated by the commit at $j$ is $(x, n, 1+i)$ for the commit's right $(x, n)$ (`alloc_step_name`). It is live in the replay of no prefix of $J_j$ (`alloc_not_live_prefix`, from the freshness invariant).
  - No two commits of the run allocate the same name (`alloc_once`, from `commit_at_most_once`).
  - So a channel that enters $K$ at $j$ is live in no state the invariant covers at $j$. A channel of $K_j$, which was live at $t_0$ or allocated earlier in the segment, is not allocated again at $j$.
- **One commit** (`commit_confined`). Induction along the commit's realized path, in which only the actor acts. Every end of a $K_{j+1}$ channel is owned by an executor whose identity after the commit is in $H_{j+1}$.
  - **Transfer.** An end transferred to another executor stays with it to the end of the commit (`path_owner_keep`), so the transfer clause applies.
  - **Dup.** A protected dup is across an end of a protected channel: the step that allocates a name is unique (canonical names), and the entry clause names that step. Its two new owners are the owners of the two ends of that channel.
  - **Spawn.** A protected spawn channel's ends are with the child, which keeps its end to the end of the commit, so the spawn clause applies; or with the actor, an $H$ executor by the entry clause.
  - **Identities.** Identities are compared after the commit (`path_identities_executor`).
- **Scope.** Trace indices only, as the statement says. Intermediate states of a commit's path are not claimed: the path invariant reads identities after the commit and is not a statement about those states.

The bounded-forwarding lemmas (SEL-11 (a), (b)) bound a given forwarding chain. That causal forwarding in a run forms such a chain is the run-level derivation recorded above (G5, `ForwardRule`, non-branching), not a Lean theorem.

Next: L3 witnesses and L4 compositional runs S5-A–S5-H (D13, D14), reusing Core and SEL definitions.

## D17. L3 and L4: staging (after the tenth review)

The witness list is D13's and the realization runs are D14's; nothing is added. D14's criteria are the checks those runs must meet. Two choices reduce the work without narrowing either list.
- **One Tool witness.** A generic Tool program, parameterized by $\mathcal F_T$, the effect class and the acceptance policy, satisfies T0–T3 on every history linked from an empty record. The Auth Service, the Model Provider's inference, the Workspace-aware native Tool and the MCP adapter are instances of it, and so is the base of User Interaction. An Auth instance is `Auth.Sound` when its $\mathcal F_T$ only introduces results related by `AuthRelation`. What each external implementation does is its own hypothesis ($H_{\mathcal F_T}$), never a witness property.
- **Witnesses build on Core's.** The Session Provider is Core's Generic Provider witness with the Session policy. The standard registry reuses the Generic Registry witness's fragments and adds the SEL operations.

Stages, one commit each with the four gates. Each stage separates what is machine-checked in general (conformance on linked histories, then along a run by `retained_linked`), what is derived, what is an external hypothesis, and what is specific to the witness.
1. **Tool witness** (T0–T3).
2. **User Interaction** (stage 1 plus identity and status).
3. **User executor.**
4. **Session Provider.**
5. **Standard registry** (admin, resolve with forwarding, member record, migration).
6. **Pure Agent** (a loop Agent).
7. **Proof closure** (fourteenth review): the results recorded as derivations in D11 are formalized in Lean where they are general guarantees, by reusing existing definitions and theorems. This covers binding provenance and caller discipline, forwarding chains, target routing, member grounding with soundness, and Session initialization. No new abstraction is introduced only to formalize a derivation, and no existing theorem is duplicated. External hypotheses stay hypotheses.
8. **Final naming pass**, mechanical, before L4, so that the runs use the final names.
9. **Compositional realization runs S5-A–S5-H** (L4), split as the Core runs were. A run constructs a concrete Core run, checks its hypotheses and applies the completed general theorems; it proves no new general result. In each run, properties computed on the concrete run are kept apart from applications of the general theorems. A semantic deficiency found in L4 is reported before any definition or contract changes.

### D17.1 Stage 1: the Tool witness (done)

`SEL/Witness/Tool.lean` (`Entelia.SEL.Witness.ToolWitness`).
- **Machine-checked in general.**
  - `satisfies_contract`: T0–T3 and `StatesDecode` on every history linked from data whose record and queue are empty. It holds for every `𝓕_T`, every effect class and every acceptance policy.
  - `satisfies_contract_throughout`: the same at every prefix of a Core run, restores included, by `retained_linked`.
  - `wellFormed`: C9 validity. Its transitions spawn nothing and read nothing.
- **Hypotheses of these theorems.**
  - The encoding decodes (`decode ∘ enc = some`) and is typed.
  - The protocol decodes the witness's reply messages (`ProtocolReplies`).
  - The acceptance policy is observable (needed for validity only).
  - Conformance of the executor's commits (SEM S3, a Worker contract).
- **External implementation hypothesis, not proved.** $H_{\mathcal F_T}$: a completing commit records a result that the implementation's call actually returned. The witness only guarantees that the recorded result is related by $\mathcal F_T$.
- **Witness-specific behaviour, not SEL requirements.**
  - Acceptance at intake.
  - One message per read.
  - One transition per commit.
  - Every effect class records its intent before completing it, so T2's intent-first clause holds even where only the non-repeatable class needs it.
  - Repeated results and uncertainty are written from the record.
  - The record is a list read by its first entry.

Naming (twelfth review): new L3/L4 code uses the corrected terms. `ToolWitness.get`, `okMsg` and `uncertainMsg` became `decode`, `okMessage` and `uncertainMessage`. Statements are unchanged.

T0–T3 are now proved once, from commit summaries (`ToolWitness.contract_of_summaries`). A summary says three things about one commit:
- the view and final data decode, or the commit ends the executor and writes nothing;
- each entry is unchanged, becomes an intent for a call read and accepted up to that commit, or turns from an intent into a result related by $\mathcal F_T$;
- each write is a reply grounded in the record.

The Tool witness proves only its summaries, so `satisfies_contract` keeps its statement. The disjunct for a commit that ends the executor serves the one-shot Model's terminating commit (stage 1 review, item ③).

### D17.2 Stage 2: the User Interaction witness (done)

`SEL/Witness/UserInteraction.lean` (`Entelia.SEL.Witness.UserInteractionWitness`).
- **Machine-checked in general.**
  - `satisfies_contract`: the whole D6 contract, on every history linked from data with an empty record, queue and request-identity list. That is T0–T3 through `contract_of_summaries`, with no second copy of the record semantics, plus `IdentityAllocated`, `IdentityInjective`, `ResultFromIdentity`, `StatusFromRecord`, `IdentityKept` and `ResponseAdmitted`. It holds for every acceptance policy, response decoder and external authorization.
  - `satisfies_contract_throughout`: the same along a Core run, restores included.
  - `wellFormed`: C9 validity.
  - `service_toolFits`: `ToolFits` by construction.
- **Hypotheses of these theorems.**
  - The encoding decodes and is typed.
  - The protocol decodes the reply messages.
  - The acceptance policy is observable (validity only).
  - The commits conform (SEM S3).
- **Not proved here.**
  - That a delegated response comes from authorized human input. This is `DelegatedResponseGrounding` with the User executor's `ResponsesAuthorized` (SEL-18 (b)), applied in the runs.
  - Observation through the External API (`Obs`). D6 leaves it as an interface condition with no definition.
- **Why the program is not an instance of the Tool transitions.**
  - A delegated response must be read in the commit that resolves it (D6 `ResponseAdmitted`), so resolution happens at intake, not in a later transition. The external input route does the same.
  - The witness has no completion by $\mathcal F_T$ at execution: every result comes from an admitted response. $H_{NR}$ is vacuous here.
  - The record semantics are still shared: `ToolState`, `recordOf`, `Grounded` and `ReadAccepted`, and T0–T3 come through `contract_of_summaries`.
- **Witness-specific behaviour, not SEL requirements.**
  - The Tool state $s$ holds the call identities, the identity statuses, the stored direct responses and the delegation ends.
  - Each of these is a list read by its first entry, and the delegation ends come only from creation data.
  - Recording an intent allocates its request identity in the same commit, by one `duplicate` of an owned end, with a name new to the state.
  - An inadmissible response is ignored.

### Naming review (twelfth review): findings on meaning

These names were checked against the source. All four findings are confirmed. Nothing is changed before approval.
1. **`ParentAt` does not match D3.1.**
   - D3.1 defines $\operatorname{parent}_t(a)$ with three conditions: (i) RegistryRef, (ii) $a$ owns $d_a$, and (iii) $o_t(\bar d_a)$ runs the standard registry. It also calls this "a notation for Core's relation", and Core's `reg` has no role condition.
   - `ParentAt` (`CompositionStatements.lean`) has (i) and (ii) and both ownerships, but not (iii).
   - Proposed correction (text only, no Lean change): D3.1 defines $\operatorname{parent}$ as Core's structural `reg`, (i)–(ii). That the parent runs the standard registry becomes, where it is used, the theorem hypothesis it already is there: SEL-12 and SEL-13 assume `R`'s contract.
2. **`AdminAttenuation` / `admin_attenuation` are misnamed.** The statement says an admin end at the end of a commit was an initial admin end or granted by `grantAdmin`. That is provenance, not attenuation: a grant gives the same kind of authority. Proposed names: `AdminAuthorityProvenance` and `admin_authority_provenance`. Workspace's `ScopeAttenuation` really narrows and keeps its name.
3. **`MemberRecordSoundness` / `member_record_soundness` overstate the result.** The conclusion is a disjunction: an Attach added the record, or a `member` notice was written and, under the retention hypotheses, $\operatorname{parent}_j(w)=r$. The Attach branch gives no soundness by itself; that needs SEL-13 (d) and the source's soundness. Proposed names: `MemberRecordGrounding` and `member_record_grounding`. SEL-12's full soundness then stays a derived result with that chain written out.
4. **`read_written_before` is misnamed.** Its conclusion is `c'.journalPosition ≤ cm.journalPosition`, which includes the same commit. `read_written_earlier` is the strict one. Proposed name: `read_written_at_or_before`.

These are mechanical renames and one specification text correction. Proposed: one separate commit with no change of statement, hypothesis or proof, made after approval. The other stylistic renames are left for the final pass after L4, as the review proposes.

**Approved (twelfth review) and done.** The four corrections were made in one separate commit.
- D3.1 now describes $\operatorname{parent}$ as the structural, endpoint-based environment relation, with the Self case distinguished. The registry role is a hypothesis of the composition results that need it.
- Renamed: `AdminAuthorityProvenance` / `admin_authority_provenance` (file `Proofs/AdminAuthorityProvenance.lean`), `MemberRecordGrounding` / `member_record_grounding`, and `read_written_at_or_before`.
- No statement, hypothesis or proof changed.

### D17.3 Stage 2 review (thirteenth review): checks for the realization runs

Stage 2 and `contract_of_summaries` were approved. `Summary` is a sufficient proof condition for witnesses, not a normative SEL requirement. The realization runs must check five things, with no new general abstraction:
1. **Empty initial state.** A User Interaction service is created with empty statuses and stored responses, as well as the empty record, queue and identity list that `Init` requires.
2. **Allocation and cleanup.** D6 describes the allocation channel as allocated and closed in one commit. The witness only duplicates. The run shows a legitimate cleanup, or D6's text is aligned with the witness at the final pass.
3. **Observation.** Authorized observation and repeated retrieval (`Obs`) are interface behaviour.
4. **Repeated retrieval.** A response for an already-resolved request is ignored by the handler. D6's authorized repeated retrieval is shown as interface behaviour.
5. **Waiting.** While the service waits for direct external input, the existing CEM executability conditions must keep it able to receive that input; empty rest must not block it.

### D17.4 Stage 3: the User executor witness (done)

`SEL/Witness/UserExecutor.lean` (`Entelia.SEL.Witness.UserExecutorWitness`).
- **Machine-checked in general.**
  - `satisfies_contract`: D4.3's I0–I4 (`RecordMonotone`, `DispatchFromAcceptance`, `PrincipalStable`, `DelegationsGranted`, `RoutesFromBindings`) on every history linked from data that decode.
  - `responses_authorized`: D6's `ResponsesAuthorized`, the User executor's part of SEL-18 (b).
  - `satisfies_contract_throughout`: both, along a Core run, restores included.
  - `wellFormed`: C9 validity.
  - All of these hold for every external authorization, input decoder and message decoder.
  - No empty initial record is needed for the contract. SEL-16 assumes one.
- **Hypotheses of these theorems.** The encoding decodes and is typed, and the commits conform. Every message property is a guard checked by a transition, not an assumption:
  - a binding call is neither a dispatch nor a response;
  - a dispatch decodes as `(κ, action m)`;
  - a dispatch that is a response is written only for the submitting, deciding, authorized input.
- **Composition matters, not proved here.**
  - That a route still reaches its target's executor (retention, C6.2).
  - That a binding answer is the replier's. SEL-4 and SEL-11 (c) give this under I3's caller discipline and the replier's contract; the realization runs check it.
- **Witness-specific behaviour, not SEL requirements.**
  - Principal, delegations and the registry end come from creation data and never change. The realization runs need no delegation grant, so `DelegationsGranted` holds with no grant.
  - Admission at intake against them, so an input is authorized for the view's principal and delegations (I0). Retries and conflicts are ignored and write nothing (I2).
  - A binding answer read for an outstanding call adds an unsettled route in the commit that reads it (I4).
  - Routes are settled by a later transition, and dispatch uses only settled routes. A dispatch therefore goes through a route of its commit's view (I1).
  - A response to a User Interaction service is an ordinary dispatch.
  - Receipts are chosen at dispatch, and exposing the recorded status (egress) is interface behaviour.

**Fourteenth review (stage 3 approved).** One routing correction was made to the witness. Its handler admitted a binding answer for an outstanding key through any channel; it now admits one only through the registry end (`p = x.registryEnd`). This is a witness correction, not a contract clause. The intake facts record the end, and `routes_from_registry` states what this witness gives beyond I4: a route new in a commit comes from a binding answer read through the view's registry end, for an outstanding call of the view made for that target, and no commit changes the registry end.

Scope of the stage 3 results:
- `satisfies_contract` proves the five Lean clauses of `UserExecutor.Contract`. I3's caller discipline and the provenance of a binding (that the answer is the registry's answer to that call) are separate results, for the proof closure (stage 7). They follow from SEL-4 with the registry as replier.
- The contract theorem assumes no empty record. SEL-16 assumes one, and normal User provisioning supplies it.
- Receipt exposure, repeated retrieval and conflict reporting are interface behaviour, not covered by the proved dispatch safety.
- The realization runs check four things:
  - that `lookupMessage` is an actual lookup or resolve request;
  - that the answer corresponds to that request on the same channel;
  - that the initial routes and outstanding lookups are empty or legitimately supplied;
  - that the returned endpoint is retained by the intended target.

### D17.5 Stage 4: the Session Provider witness (done)

`SEL/Witness/SessionProvider.lean` (`Entelia.SEL.Witness.SessionProviderWitness`). Core's provider fragments and their effect and freshness lemmas are reused through `base`, which is Core's Generic Provider witness with the Session policy as its role. Core's queue invariant `JobsRead` is reused too. The intake and queue lemmas are restated for the larger state, which also holds the sessions being initialized.

**Two results, kept apart.**
- **The registry provisioning obligation**, machine-checked in general:
  - `satisfies_contract`: Core's contract P with the Session Provider's role, on histories linked from an empty queue.
  - `satisfies_contract_throughout`: the same along a Core run, restores included.
  - `provisioning_obligation`: every spawn of every commit has `SessionProvider.ProvisioningEffect`, which is C4.2's effect with `Prov_Session`, `TableGranted` on the effect's own access grants, and `AdminInitial`. This is shown per commit, so it holds in every retained history as well.
  - `wellFormed`, under `RegistryTyped`.
  - Two general lemmas on Core's `ProvisioningEffect`: a spawn at a step of `S` is the effect's spawn, and a dup at a step of `S` across an endpoint other than the spawn end is one of its access grants. They tie the witness's grants to the access grants of Core's effect.
- **The complete Registry–User Session composition** (D4.2 steps 2–6) is witness behaviour. The general theorems are applied to it in the realization runs.
  - The witness requests `U` through the configured User Provider endpoint and notes `U`'s end `g` from the answer read there for the recorded request.
  - One commit then dups across `e⁺`, moves `f⁺` over `g`, writes `env(f⁺)`, moves `e⁺` over `g`, moves `g` over itself (external request) or over `ρ` (channel request), and forgets the session.
  - That `g` is `U`'s end needs the User Provider's contract P and V-2′. That `U` accepts and then has `parent(U) = R` with `e⁺` held is `U`'s acceptance under Core's E3. That `SP` keeps no end of the session is a property computed on the run.

**Hypotheses.** The protocol hypotheses are:
- ok and refused answers are answers;
- User executor requests and environment messages are not answers;
- `Stop` is reserved.

The other hypotheses are the encoding round trip and typing, `RegistryTyped`, and conformance.

**Witness choices, not SEL requirements.** Core's provider behaviour for session requests (acceptance at intake, eligibility at execution, refusal or drop, FIFO, external requests without handover). The table linked to the grants is checked as a transition guard (`TableFromGrants`). D4.2 steps 2–5 are three later transitions.

A `createSession` with a valid credential but without `Allow(u, c, createSession)` is never provisioned, because `Prov_Session` requires that `Allow`. The S5-B check uses this.

### D17.6 Stage 5: the standard registry witness (done)

`SEL/Witness/StandardRegistry.lean` (`Entelia.SEL.Witness.StandardRegistryWitness`).

**A finding on C9, recorded and not acted on in the contract.** Several clauses of `StandardRegistry.Contract` require the effect to be in the commit that reads its request: the dup of `grantAdmin` (`GrantsAdmin`), a forward (`ForwardRuleIn`), passing an upstream answer (`ReadsUpstreamBinding`), a member notice and an Attach (`MemberRecord`). A C9 translation may take in requests and end the commit with no transition. A request kept in the state could then be acted on in a later commit, where these clauses fail. The contract is unchanged. The witness's program is restricted instead, as a conformance choice: `registryProgram := Translation ∧ Cleared`, local executions whose final Compute leaves no pending request. `Cleared` reads only the steps, so the four SEM clauses follow from P-1 (`registryProgram_agree_iff`, `registryProgram_legal`, `registryProgram_keeps_type`, `registryProgram_spawns_typed`). The requests the contract lets span commits (offers, consents, migration requests, outstanding forwards) are kept in the state.

**Machine-checked in general.**
- `satisfies_contract`: all eight clauses of `StandardRegistry.Contract` (`AdminAdded`, `ResolveGrounded`, `ForwardRule` with `ForwardKeysFresh`, `MemberRecord`, `OfferRule`, `ConsentRule`, `DetachTransfer`, `MovedInDetach`), on every history linked from data that decode to a C9 `Init` state: no pending request, no outstanding forward (`ForwardEmpty`), no migration request, offer or consent received.
- `satisfies_contract_throughout`: the same along a Core run, restores included (`retained_linked`).
- `wellFormed`, under an observable resolve acceptance (`Observable`, as for the Tool witness).
- The proof uses a history invariant (`Inv`): no pending request at a commit's start, forward keys below the counter, every outstanding forward, migration request, offer and consent received grounded in an earlier read, and the keys of earlier forwards below the counter. The empty history satisfies the contract (`StandardRegistry.contract_nil`).

**Hypotheses.** `Messages`: each message the witness writes decodes as what it is and as nothing else (reply, call with `resolve(n, k)`, admin answer, offer, consent, moved), and `key` is injective. Then the encoding round trip, typing, `Observable` and conformance.

**Witness choices, not SEL requirements** (completion minimality, D17):
- one pending request per commit; later ones in the same commit are ignored;
- register is taken in at intake through an admin end, with its description, under `n ∉ dom D`, `f` owned and not reserved, and is not answered;
- lookup, unregister, Create and `leave` are not implemented; resolve answers locally first;
- forward keys come from a counter, `key(nextKey)`;
- Detach only for a member end with no entry, no admin end and no outstanding forward of its own;
- an upstream binding is passed on only if it is no member end and no entry;
- `Fwd` and `MigAllow` are parameters on the owned set, so the transition's decision is the decision on the commit's view.

**Superseded by D17.8.** At stage 5, Core's registry contract was not claimed for this witness. The fifteenth review required it, and D17.8 proves it for the same program.

### D17.7 Stage 6: the pure Agent witness (done)

`SEL/Witness/Agent.lean` (`Entelia.SEL.Witness.AgentWitness`). A loop Agent for any $\mathcal F_A$, call protocol and acceptance policy. The Agent contract (SEL5) and D7 are unchanged.

**Machine-checked in general.**
- `satisfies_contract`: A1 (`AdvanceOrStutter`) and A2 (`TaskRepliesGrounded`), on every history linked from data with no unconsumed read and no task (C9 `Init`).
- `satisfies_contract_throughout`: the same along a Core run, restores included.
- `no_external_input`: Pu1 for the witness's program. Its input type is empty, so no intake takes in external input. This is a property of the program, not of the journal, which agrees with D16's finding that SEL-19 has no journal statement.
- `wellFormed`, under an observable acceptance policy, and the SEM clauses of the restricted program from P-1.

**Behaviour.** The handlers note every read in order and record an accepted single call `call(κ, q)` through `c̄` as the task `(c̄, κ)`. A transition does one of two things:
- it stores the commit's reads as committed pending inputs, which is a stuttering commit;
- it takes one $\mathcal F_A$ step from the view's work state, with the commit's reads and a selection `pend` of the pending inputs, and writes exactly its outputs. That is an advancing commit.

An output carrying an ok-reply with key `κ` through `c̄` is allowed only for a recorded task, so A2's grounding is a guard of the witness, not a restriction of $\mathcal F_A$.

**The same C9 finding as D17.6.** A1 relates an advancing commit's own reads to its $\mathcal F_A$ step. A C9 commit that takes in reads and stops with no transition would leave them to a later commit, so the witness's program is `Translation ∧ Cleared`: no unconsumed read at a commit's end.

**Hypotheses.** The encoding round trip, typing, an observable acceptance policy, and conformance. $H_{\mathrm{pure}}$ and $H_{\mathrm{svc}}$ stay Worker hypotheses (D7, D16).

**Witness choices, not SEL requirements:** one $\mathcal F_A$ step per advancing commit; outputs are writes only, with no transfer, spawn or close; tasks are kept once recorded.

## Fifteenth review: L3 approved, stage 7 authorized (2026-12-09)

The review approves `Translation ∧ Cleared` as a witness-specific choice only: it is not a Standard Program requirement, and durable work (offers, consents, migration requests, outstanding forwards) may carry over between commits. It also approves the witness hypotheses: `Messages`, which is protocol interpretation and not sender trust, key injectivity, `Fwd` and `MigAllow` on the owned set, an observable acceptance, and no initial pending work. It requires the following before L4:
- one standard registry program satisfying both contracts;
- the D4.2 Session initialization, with E3 acceptance in the User executor;
- the remaining general proofs (stage 7);
- then stage 8, naming and correspondence.

### D17.8 Stage 7a: joint registry contract (done)

`SEL/Witness/StandardRegistryCore.lean`. The program `registryProgram` of D17.6 satisfies Core's contract R (`Registry.Contract`, C5.2) for its Core part `W.registry.core`, on any history of its commits. `joint_contract` and `joint_contract_throughout` give both contracts on one program, with Core's contract proved, not assumed.

**Changes to the witness (D17.6).** Each is a witness behaviour; the contracts are unchanged.
- Register at intake checks Core's `Allow` at the read and records `(n, μ, i)` in `regs`, with `i` the read's intake index. A counter `reads` counts the intake's reads and is reset by every transition. `Cleared` also requires `reads = 0`, so an empty transition still drops the counter.
- The three transitions that transfer an endpoint check that it is not reserved, besides not being an entry:
  - the fresh bound end of a local resolve;
  - an upstream binding passed on;
  - a detached member.
- `Observable` also covers `Allow`.

**Proofs, all per commit (no history invariant).**
- `core_consistent` (C5.2 (1)). The intake reads and computes only. A new entry is owned and not reserved at its read (`IntakeFacts.newEntries`). Transitions keep the table and `Res`, close nothing, and transfer only endpoints that are neither entries nor reserved (`transition_transfer_undesignated`). `path_keeps_owned` then keeps every designated endpoint.
- `additionAssignment` (C5.2 (2)), with no choice. The request occurrence of an addition `(k, n)` is read from the committed state's registration record of `n` (`registrationRequest`). `registrationRequest_spec` gives four facts:
  - the read occurrence in commit `k`;
  - `Allow` on the view at the read;
  - `register(n, p)`;
  - `p` owned and not reserved at the end.

  Injectivity holds because distinct additions differ in commit index or in name, and the name is decoded from the message. There is no Create, so the effect sets are empty and disjointness is vacuous.
- `core_answers_grounded` (X1), by operation scope: the witness writes no Core answer.
- X2 is the protocol's `StopReserved`, the same hypothesis as for Core's Generic Registry (`GenericRegistry.satisfies_contract`).

**New witness hypothesis `CoreSilent π`.** The six message families the witness writes (reply, call, admin answer, offer, consent, moved) are not Core answers: `π.ans = none`. It belongs to the same category as `Messages`, protocol interpretation of the witness's own encoding. It is not a restriction of SEL or Core.

**Reuse.** The contract is Core's definition, unchanged. The proof reuses:
- Core's table functions `entryOf`;
- `localExecutionPath_suffix` from the Generic Provider witness;
- the stage 5 commit lemmas: `commit_shape`, `step_facts`, `commit_read`, `commit_write`, `commit_take`, `transition_write`.

The Generic Registry's own consistency and assignment proofs are not reused. They are about its FIFO job queue and sequence numbers, a different state and transition relation. Reusing them would need the Generic Registry program itself, which does not implement the SEL clauses. Lookup, Unregister and Create stay unimplemented (completion minimality), and Core's contract does not require them.


### D17.9 Stage 7b: Session initialization (done)

**User executor (D17.4 amended).** The fixed registry end is replaced by Core's `RegistryRef` (C6.0).
- The creation data give `Pending(h)`. An `env(d)` read through `h` with `d` owned is accepted at intake: `Pending(h) → Endpoint(d)`. From `Endpoint(d)`, `env` messages are ignored.
- Binding calls go only through the accepted endpoint, and binding answers are taken only through it.
- `accepts_environment` proves Core's `EnvironmentAcceptanceContract` (C6.1, H3's conformance part) for the witness, on every linked history. It is the Core contract, not a new one.
- I0–I4 and `ResponsesAuthorized` are unchanged in statement, and I4's principal stability is kept: the principal comes from the creation data and never changes.
- `routes_from_registry` now says that a new route is read through the endpoint the commit ends with, and that a commit changes the RegistryRef only from `Pending` to `Endpoint`.
- New witness parameter: the protocol `π`, for `env`. `wellFormed` holds because the handler reads only the view's endpoints.

**Session Provider (`SEL/Witness/SessionInitialization.lean`).** `session_initialization` holds on every linked history from data with no session. Every commit that writes an environment message finishes a session `s`. It establishes three kinds of guarantee.

*Role-specific (the Session Provider):*
- `s` was recorded at a spawn of an earlier commit (`RecordedAt`):
  - `s.admin = e⁺` is the spawn end;
  - the child's initial admin ends are `{e⁻}` (`AdminInitial`, `Mgmt₀`);
  - `Auth(k) = (u, c)` and `Allow(u, c, createSession)` hold for the session request;
  - the child's table is for `u` (`sessionInit v = (u, c, T)`). The table's exactness is `provisioning_obligation`, SEL-1.
- The User executor request `userRequest(u, e⁺)` was written through the configured User Provider endpoint in an earlier commit. This is the supplied principal.
- The User Provider's answer with `g` to that request was read through the same endpoint, in this commit or earlier.

*Structural (Core):*
- `EnvironmentDelivery π g (some e⁺) f⁺`: Core's E3 substitution, with exactly one `env(f⁺)` occurrence on `g`, the dup across `e⁺` and the transfer of `f⁺` over `g`;
- the transfer of `e⁺` over `g`: admin authority moves and is not duplicated;
- the transfer of `g` over itself (external request) or to the requester.

*Relinquishment:* at the end of the commit the provider owns none of `e⁺`, `f⁺` and `g` (`finish_relinquishes`, from the local step rules and the dup's freshness). This requires that it holds none of the three far ends: `e⁻`, `ḡ` and the requester's `ρ̄`.

The proof uses a session invariant (`sessionInvariant_all`): record, request write and answer read, in earlier commits.

**New witness hypothesis `EnvironmentMessages`.** `π.env(envMessage d) = d`, and the provider's ok, refusal and User executor request messages are not `env` messages. It belongs to the same category as `ProtocolAnswers` (protocol interpretation).

**Composition, for L4 (not proved in general, stated as hypotheses where used):**
- the far ends `e⁻`, `ḡ` and `ρ̄` are not the provider's. They are `R`'s spawn end (Rule 5.4), the User Provider's handover (V-2′) and the requester's end;
- the User Provider's policy creates `U` with principal `u` and `Pending(h̄)` for `userRequest(u, e⁺)`. This is the User Provider's configured provisioning (`Prov`), checked on its witness in the runs;
- `U`'s acceptance happens after delivery. Then Core's X4.1 (`environment_delivery`) gives persistent access to `R` through `f⁺`, with `f⁻` at `R` (Rule 5.5). Retention of `f⁻` and `e⁻` by `R` is a composition hypothesis (C6.2).

D4.2's "Ready" state therefore needs four facts: `parent(U) = R`, `U` owning `e⁺`, `e⁻ ∈ Mgmt_R`, and SP keeping nothing. Each is one of the general results above, or one of these composition facts, checked on the run.

### D17.10 Stage 7c: binding provenance at a registry (SEL-11 (c), done)

`SEL/Proofs/BindingProvenance.lean`, from `StandardRegistry.Contract` alone, on a history linked from data with `ForwardEmpty`. No new definition beyond the abbreviation `ForwardRecorded`, and no new hypothesis.

- `forward_origin`: every outstanding forward `F(κ') = (ρ, κ)` in a commit's view was recorded by an earlier commit. That commit wrote a forward with key `κ'` for a resolve request with key `κ` read through `ρ`, with budget one more, for a name with no local entry, admitted by `Fwd`. The proof uses `ForwardRecordIn` and `ForwardRuleIn`, by induction over the linked history.
- `forward_key_unique`: SEL3's caller discipline for the registry's own forwards. Two forward occurrences with the same key are the same occurrence (`ForwardKeysFresh` across commits, non-branching within one). This is the registry's part of SEL-4's (C3) on its environment channel. That no other executor writes calls through `d_r` is the composition fact that `r` owns `d_r` (Pv3).
- `resolve_answer_provenance`: one hop of SEL-11 (c). Every ok-binding answer for key `κ` through `c̄`:
  - answers an accepted `call(κ, q)` read through `c̄` no later;
  - is written in a commit that transfers `g` over `c̄`;
  - names a binding that is either fresh (a dup across the entry of `q`'s name), or passed on from the upstream answer for `κ'`, whose forward was recorded earlier for `(c̄, κ)`.

**The chain.** SEL-11 (c) along `r₀, …, r_j` is the composition of this hop with SEL-4 (`call_correspondence`) across each forwarding channel. The upstream registry is the replier, with `ResolveResult` as its result relation. Pv1 and Pv3 are SEL-4's run hypotheses (retention, writer), and the caller discipline is `forward_key_unique`. The hop count is bounded by `forwarding_chain_bounded`, with occurrences counted by G5's `MessageOccurrence` and no unique write–read matching assumed: non-branching is `forward_nonbranching`/`forward_copies`.

**Pv2's "each binding named in exactly one answer" (review item).** It is not derivable from the contracts, and it is not needed.
- *Not derivable:* `ResolveResult` asks for a transfer of `g` over `c̄` in the answering commit. Two answers in one commit could name the same `g` with one transfer, and across commits `g` can be transferred back to the registry and passed again.
- *Not needed:* provenance is keyed. The requester identifies its answer by key (SEL-4 with (C3)), and each hop identifies the upstream answer by `κ' ∈ dom F`, whose record is unique by `forward_key_unique`. The endpoint passed is the one named in that keyed answer, and the upstream's conformance (`ResolveResult`) places a transfer of it over `d̄_r` in the answering commit.
- So the sentence is removed from Pv2 rather than added as a hypothesis. Rule 0: no requirement uses it. **Approved (sixteenth review); D3.3 Pv2 edited.** Core's fresh-binding Lookup (R-5) is unchanged. Distinct requests receiving independent bindings, as in S5-C's two outstanding forwards, is checked on the run (L4), not withdrawn.

Pending for stage 7: I3 routing under retention, member soundness with Attach, migration correspondence, Agent A3 composition, and the Workspace, Auth and Tool instantiations.

### D17.11 Stage 7d: SEL-11 along the chain (done)

The sixteenth review asked for the chain-level derivation in Lean. It is now proved: `SEL/Proofs/ResolutionChain.lean` and `SEL/Proofs/ResolutionAccounting.lean`. They use the single-hop results, SEL-4 (`call_correspondence`), G5 (`read_written`, `read_occurrences_written`) and Core's `MessageOccurrence`, with no other occurrence model.

**Conclusion form.** `ResolveProvenance` is SEL-11 (c)'s statement as D3.3 gives it, written as an inductive predicate over the hops. It is not a new semantic notion.
- *Last hop:* the request was accepted, and the registry has `n` in its table and supplies a fresh binding (a dup across the entry, transferred over the requester end).
- *Each earlier hop:* the request was accepted, and the registry had no entry for `n` and `Fwd` at its forwarding commit. It forwarded `resolve(n, k−1)` under a recorded key, read the upstream answer naming `g₀` through its environment endpoint `d`, and passed `g₀` (or a dup across it) over the requester end in that commit.
- The next hop is the replier through `d̄`.
- A budget-`k` request has at most `k` passing hops (the index drops by one per hop).

**Lemmas.**

| Review item | Lemma |
|---|---|
| request name and budget correspondence | `read_call_eq`: under the requester's caller discipline, every call with its key read through `c̄` by a retained commit carries its request (G5 back to the write). Inside `resolve_provenance` this identifies the answered request with the forwarded one (`n` equal, budget `k+1 ↦ k`), and it excludes passing at budget 0. |
| forwarding-channel correspondence | `forward_caller`: SEL-4's (C3) on `d`, from the registry's `forward_key_unique` and the channel facts `hch`. SEL-4 then gives the replier that read the forwarded request through `d̄`. `forward_endpoint_eq` (seventeenth review): that read traces back (G5) to a write through `d`, which `hch` and `forward_key_unique` identify with the recorded forward, so the forward was written through the same `d` its answer is read through. `ResolveProvenance.passed` records the forward on `d` itself. |
| registry key uniqueness vs. complete caller discipline | kept apart: `forward_key_unique` is the registry's own. `forward_caller` adds `hch`: every retained commit writing a call through `d` is the registry's, with `d` as its environment endpoint, writing a resolve request. That is Pv3 (`r` holds `d`) plus the registry's channel use (it writes only forwards as calls through its environment endpoint). It is an explicit hypothesis, checked on the witness and runs. |
| occurrence accounting, causal non-branching | `forward_written_once`: the journal's writes at `d` hold at most one occurrence of a forward message (each record writing it is a registry commit with a forward of that key: `originFrom_of_run`, `hch`; `forward_key_unique` gives one commit and one step; `forward_copies` one copy; counting over records aligned with commits, `retained_record`). `forward_read_once`: G5 (reads ≤ writes at `d`) makes any two read steps of it, in any retained commits, the same record and step, with one copy. With `forward_nonbranching` (≤ 1 forward per read request), the forwards caused by one request form a path. Its length is bounded by the budget (`resolve_provenance`'s index, and `forwarding_chain_bounded`). No unique write–read matching is assumed: only multiset counts. |
| binding provenance, delivery, persistent access | three guarantees, kept apart (seventeenth review). **(1) Logical binding provenance** (`resolve_provenance`): needs keyed correspondence and conforming registries, and no retention. Each hop's binding is transferred in the commit named, and G3 makes the endpoint named by the upstream answer the one the upstream allocated or passed. **(2) Delivery to the intended executor**: a transfer of `g₀` over `d̄` moves it to the owner of `d` *at that transfer* (Rule 5.6, `handover_at`). The recipient is determined by ownership at the transfer, not by the transfer's existence. G3 gives name freshness, not ownership stability, so `r` receives `g₀` only if it holds `d` then (Pv3). **(3) Persistent access after delivery**: retention of the ends from then on (C6.2), as used by SEL-11 (d). |

**Hypotheses of `resolve_provenance`.**
- CEM run hypotheses and canonical names;
- a set `Reg` of conforming standard registries on their retained histories, linked from data with `ForwardEmpty` and sharing the call protocol and resolve decoder;
- `hup` (Pv2): repliers through `d̄` are in `Reg`;
- `hch` (above);
- the requester's caller discipline for its key.

No new definition beyond the conclusion predicate and the proof-local counting lemmas. Lower models are unchanged.

### D17.12 Stage 7e: Session Ready (done)

The sixteenth review asked for a general, conditional Session Ready composition from the existing theorems. It is proved in `SEL/Proofs/SessionReady.lean`. No new Session state model was introduced.

**One commit, in the run.**
- `handover_at`: a commit transferring `p` over `g`, moving `p` only over `g` and never moving `ḡ`, leaves `p` with the owner of `ḡ` (Rule 5.6). This is Core's X4.1 argument for any endpoint. Unlike X4.1, it does not forbid moving `g` itself in the commit; the Session Provider hands `g` on in the same commit, after the transfers over it.
- `dup_peer_at`: a dup across `r` gives the new peer end to the owner of `r̄` (Rule 5.5).
- `session_handover`: right after the Session Provider's finishing commit, the owner `R` of `e⁻` owns `f⁻`, and the owner `U` of `ḡ` owns `f⁺` and `e⁺`.

**The commit facts come from `session_initialization`.** Its statement gains conclusions only, with no new hypothesis:
- the dup across `e⁺` and the transfer of `f⁺` over `g` are in the commit;
- its only transfers are those of `f⁺` and `e⁺` over `g` and of `g` to the requester;
- it has no close;
- the moved and unmoved endpoints are distinct (`finish_distinct`, from the local step rules and the dup's freshness, under the same "provider holds none of `e⁻`, `ḡ`" condition as relinquishment).

**At a later index (`session_ready`).** Assume:
- `U` accepted `Endpoint(f⁺)` (Core's E3, which the User executor witness satisfies: `accepts_environment`);
- `R` keeps `f⁻` and `U` keeps `f⁺` and `e⁺` up to `j` (retention, C6.2).

Then at `j`, `parent_j(U) = R` through `f⁺` (D3.1 `ParentAt`), and `U` owns `e⁺`.

**Principal.** `principal_constant`: on `U`'s history, linked from creation data with I4's `PrincipalStable`, every commit carries the creation principal.

**The D4.2 Ready list.**

| Fact | Source |
|---|---|
| principal(U) = u | The User Provider's configured policy creates `U` with `u` for `userRequest(u, e⁺)`, which `session_initialization` shows was written for the session's `u`. `principal_constant` keeps it. |
| parent(U) = R | `session_ready` |
| o(e⁺) = U | `session_handover` at delivery; `session_ready` at `j` |
| e⁻ ∈ Mgmt_R | `RecordedAt` (`AdminInitial`: the registry's initial admin ends are `{e⁻}`). Removal of an admin end is the registry's policy (D3.2: `AdminAdded` constrains additions only), so a later `e⁻ ∈ Mgmt_R` is the registry's retention of its record. |
| SP keeps none of `e⁺`, `f⁺`, `g` | relinquishment on the provider's final view (`session_initialization`), for those three endpoints only. In the run, `e⁺` and `f⁺` are `U`'s and `f⁻` is `R`'s (`session_handover`). |

**Explicit composition hypotheses, discharged in L4:**
- `R` owns `e⁻` and `U` owns `ḡ` at the finishing commit, with `R ≠ U` (V-1/V-2 for the spawned registry; the User Provider's handover);
- the User Provider's configured policy;
- `U`'s acceptance;
- the retention.

## D18. SEL completion and final verification (2026-12-09)

After the eighteenth review (interface audit, `reports/2026-12-09-sel-interface-audit.md` §12), SEL was completed as one task: Phase B (B1–B7), then the final verification (S5 runs, correspondence, naming, the four gates). No contract definition of Core v0.1.0 or a lower model changed; no new general definition beyond the three approved in §12 (`MembersResult`, `Visible`, the task-result grounding).

### D18.1 Phase B: the library's witnesses

| Item | Lean | Contract proved for the witness |
|---|---|---|
| B1 Registry: `create` (Core Create with the description, E0; at most one per commit), `register`, `unregister`, `lookup`, `list`, `members` answered; `leave` (m2); Detach removes aliases; `CoreSilent` narrowed to `CoreAnswers` | `Witness/StandardRegistry.lean`, `StandardRegistryCore.lean`, `StandardRegistryService.lean` | `satisfies_contract` and `satisfies_contract_throughout` (D3.2–D3.5); `joint_contract`, `joint_contract_throughout` (with Core's `Registry.Contract`); `listing_contract` (sound and complete over the Core table, `TableAgrees`); `members_listed` (`MembersResult`) |
| B2 Configured Provider | `Witness/ConfiguredProvider.lean` | Core contract P (`satisfies_contract`, `..._throughout`); SEL9's effect obligation with `InitLinked` and `InitTyped` (`provisioning_obligation`) |
| B3 Auth Service | `Witness/ToolInstances.lean` (`ToolWitness.authorized`) | T0–T3 (the generic Tool witness's); `Auth.Sound` (`authorized_sound`) |
| B4 Workspace | `Witness/Workspace.lean` | T0–T3 from Tool summaries (`contract_of_summaries`); W0–W3 with narrowing by dup across the caller's end (`satisfies_contract`) |
| B5 Model, native Tool, MCP adapter, Sandbox | `Witness/ToolInstances.lean` (`ToolWitness.described`) | T0–T3; description soundness D8 (i)–(ii) (`described_sound`); $H_{\mathrm{ops}}$, $H_{\mathcal F_T}$, $H_{\mathrm{MCP}}$ external |
| B6 User executor task results; egress | `Session.lean` (`TaskResults`, `ResultsGrounded`, `Item`, `Visible`), `UserInteraction.lean` (observation), `Witness/UserExecutor.lean` | I0–I4, `ResponsesAuthorized` (`satisfies_contract_throughout`); `results_grounded` (a result only from a reply read through the endpoint of the original dispatch) |
| B7 Agent: transfer outputs, E3 acceptance, program-managed keys | `Witness/Agent.lean` | A1–A2 (statements unchanged), `accepts_environment` (Core C6.1), `calls_keyed` (A3) |

### D18.1a Authorized observation (D4.3 egress, D6 `Obs`)

The user-facing guarantee is stated on the approved egress relations, with no new definition (`Proofs/Visibility.lean`). On any User executor history linked from creation data with an empty record and satisfying I0–I4:
- `visible_status_authorized`, `visible_result_authorized`: an item visible to `u` (a key's status or its recorded task result) is about an input admitted, by the commit introducing its record entry, as `BoundAuthorized` for the executor's creation principal $u_0$ and that commit's delegations, and $u = u_0$ or the observer policy admits $u$ for that input (from I0, I4, SEL-16's `record_introduced` and `principal_constant`; `entry_authorized` is the shared step);
- with `visible_result_grounded`, a visible new task result was read as a reply through the endpoint of the original dispatch;
- for User Interaction, `Visible` admits only the question's observers $\mathit{Obs}$ (by definition), and SEL-18 grounds every resolution in an authorized response.

Observation is a read of committed data through the External API (CEM K4), not a commit; the runs therefore check visibility on committed data (S5-D `receipt_visible`, S5-F `observer_visible`, `non_observer_not_visible`). That a deployment's External API reveals only `Visible` items is its interface obligation, as the eighteenth review decided (no observation journal or Engine operation).

### D18.2 Runs (D14)

Every run is a concrete CEM run from a stated initial configuration. On each run the four general theorems are applied: P-1 (`programs`), S-1 (`typed_run`), `RunHypotheses`, and each witness's contract on its retained history at every prefix (`…_satisfies_contract_throughout`). Facts computed on a run (`by decide`) are kept apart from these applications.

| Criterion | Lean | Transitions | Covered | Not covered, and why |
|---|---|---|---|---|
| S5-A Bootstrap | `Runs/Bootstrap.lean` | Core run C (20), unchanged | a standard provider registered in Root (`registered`) and provisioning by configuration (`configured_effect`, `provisioning_obligation`: `InitLinked`); contract P throughout for the configured provider, contract R for Root | — |
| S5-B Environments | `Runs/Environments.lean`, `Runs/EnvironmentsAdmin.lean` | 14; 22 | a Session $(R,U)$ initialized by D4.2 from an external `createSession` with E0, $\operatorname{Fwd}=\bot$ and no User Provider in $R$'s table; the initial admin end $e^-\in\mathit{Mgmt}_0$, $e^+$ moved to $U$ and $SP$ keeping none of the ends it handed over (`ready`, `sp_keeps_none`; `session_handover`, `session_ready` applied); a valid credential without $\operatorname{Allow}(u,c,\mathsf{createSession})$ dropped and never provisioned; contract P and the effect obligations for the Session Provider and the User Provider, I0–I4 for $U$; a `grantAdmin` through a non-admin end refused ($\mathit{Mgmt}$ unchanged); a private provider registered with a description through an admin end; a nested registry resolving it through its parent | E2 for the Session (D14 asks for E0 **or** E2; E0 is shown); the admin run starts from a given configuration (provisioning by configuration is S5-A, Session initialization the Environments run) |
| S5-C Resolution | `Runs/Resolution.lean`, `Runs/Forwarding.lean` | 29; `Cycle` 27, `Delayed` 24 | upstream binding of the Model Provider; two outstanding forwards answered in reverse order, each request with its own binding; a locally denied name refused and not forwarded; budget 0 answered locally; `Fwd = ⊥` answers locally, and its contract excludes every forward (`no_forward_of_contract`, `fwd_bot_never_forwards`); a cyclic parent graph stopping after 3 forwards (`cycle_stops`); a delayed answer ignored and a later forward with a new key | — |
| S5-D Authorization and routing | `Runs/Routing.lean` | 39 | deferred dispatch: accepted, target resolved through `R` over later commits, dispatched later, task result grounded in the original dispatch (`results_grounded` throughout); a retry while accepted dispatches nothing; a retry after dispatch keeps the receipt, `Visible` to the principal; another principal's valid credential not admitted (`BoundAuthorized`); an unregistered target never dispatched; a register through a non-admin end dropped; the far end moved before the read, so SEL-15's retention hypothesis fails and the reply comes from the new owner | a wrong *action* refused by the target (D14 asks for a wrong target **or** action; the target is shown); the register uses a non-admin client end, not an end a lookup returned (an end a lookup returns connects to the service, never to the registry, so it cannot reach `R` at all); SEL-15 shown by computation, not applied as a theorem |
| S5-E Migration | `Runs/Migration.lean` | 31 | migration with consent (member notice, `migrateOut`, offer with a dup-allocated id, consent, Detach + Transfer, `moved`, Attach); an already-read request answered by `R₁` before the transfer; an unread request kept in the payload, accessible to and answered by `R₂`; an existing binding still usable; an offer through an end outside `MigAllow` and a `moved` without consent not acted on | the negative cases are shown as "no consent or Attach possible, state unchanged" (ignoring is always permitted); `migrateOut` refused for a registry member is not exercised (no member is a registry) |
| S5-F User Interaction | `Runs/UserInteraction.lean` | 27 | a question pending over several activations and resolved later; a direct and a delegated response; a wrong responder refused; a duplicate answered with the recorded resolution; an unauthorized user cannot see a resolved result (`non_observer_not_visible`); a response for a request a restore dropped refused | `Visible` is computed on committed data (observation is an External API read, not a commit) |
| S5-G Agentic and external | `Runs/Agentic.lean`, `Runs/ExternalAuthorization.lean`, `Runs/AgenticResources.lean`, `Runs/AgenticFiles.lean` | 26; 34; 24 | a pure Agent with keyed inferences to a Model Provider and a call to a native Tool, a second inference on the results, Worker replacement; A1–A2, A3 key uniqueness, Pu1, T0–T3 throughout; a non-pure Agent fails Pu1; external authorization (consent flow, incomplete flow, wrong resource, authenticated user without `Allow`, invalid credential) on a concrete Auth Service instance, `Auth.Sound`; the Agent binds the Model Provider once through a standard registry (`resolved_once`) and makes three inferences over the binding, each on the previous result (invocations of one long-lived Model service, not provisionings); it reads a Skill through the Workspace file interface within scope (W0–W3 throughout) and uses a Sandbox and an MCP adapter (described instances, `described_sound`) | the binding, files and native Tool parts are three runs from separate configurations, not one chained run; in the files run the Agent reaches the services through initial ends; the Auth Service is checked on its D5 relations, not as an executor in a run (its T0–T3 are the generic Tool witness's, exercised on S5-G and S5-H); Workspace refusal, narrowing and attach are not exercised (W0–W3 hold throughout); $H_{\mathrm{MCP}}$, $H_{\mathrm{ops}}$ and Sandbox isolation are external |
| S5-H Recovery and confinement | `Runs/Recovery.lean`, `Runs/Confinement.lean` | 24; 9 | a Tool commit that fails after its external call (no committed result, no claim about the external effect); a keyed retry returns the receipt; same key with a different request ignored; a restore and declared uncertainty (T3); SEL-21 applied to a segment with every hypothesis checked: the second Session holds no protected end; a transfer to an intermediary outside `H` falsifies the transfer hypothesis exactly at its commit (`transfer_hypothesis_fails`, `step_clauses_hold_elsewhere`, `protected_end_leaves`) | the confinement run's executors run no program (SEL-21 does not depend on programs); Sessions are represented by their executors |


### D18.2a Interface realization (after the approval of revision 5)

Closing the interface realization gaps named in the approval review, with existing witnesses, contracts and proofs; no new SEL definition, no general proof, no concrete external implementation:

| Gap | Lean | Realized | Not covered |
|---|---|---|---|
| Registry `create` (SEL17.2) | `Witness/StandardRegistry.lean` (`CreateTransition`, `slotFill_create`), `StandardRegistryCore.lean` (`create_effect` through Core's `GenericRegistry.create_effect`; the addition assignment gives a Create its spawn; X1 for the Create answer); `Runs/RegistryCreate.lean` (7 transitions) | an admin client's `create(svc, model)` spawns the child with typed initial data, registers `svc` with its spawn end and description, answers `ok`; a second `create(svc, ·)` is refused, nothing spawned, table unchanged (`created`, `duplicate_refused`); P-1, S-1 including the created child, and Core's contract R with the standard registry contract throughout (`registry_joint_contract_throughout`, the first run applying `joint_contract_throughout`) | E1 Create (with an environment); a Create with grants; a later lookup of the created child (lookup is shown in S5-B) |
| Auth → MCP credential flow (SEL18, SEL21) | `Runs/CredentialFlow.lean` (27 transitions), the Auth Service and MCP adapter as the Tool witness instances | `acquireCredential` gives `pending(7)`; `resolveAuthorization(7)` gives the credential reference after the external completion; the client calls the MCP adapter with it and records the result; the same reference for another resource is not accepted, nothing recorded or written (`pending_then_credential`, `credential_used`, `mcp_result_received`, `wrong_resource_not_accepted`, `wrong_resource_not_recorded`); T0–T3 for both throughout, `Auth.Sound`, description soundness | $H_{\mathrm{cred}}$, $H_{\mathrm{MCP}}$, $H_{\mathcal F_T}$, $H_{\mathrm{auth}}$ external; the adapter's acceptance reads the deployment relation, not the Auth Service's record; no OAuth, MCP server or transport modelled |
| Workspace narrowing and attachment (SEL7, W0–W3) | `Runs/WorkspaceScopes.lean` (21 transitions), the Workspace witness | narrowing `{1,2}` to `{1}` by dup across the caller's end; the narrowed end transferred to another executor; a read within `{1}` completes, a read outside stays an intent with no reply; `attach({2})` issues a credential for a scope below the caller's; a narrowing to `{3} ⋢ {1,2}` stays an intent, scope record unchanged; SEL-6 `scope_attenuation` applied with its hypotheses checked (`attenuation_hypotheses`); T0–T3, W0–W3, P-1, S-1 | what a Sandbox reaches with the credential ($H_K$, isolation external); the witness writes no refusal message; the fail-closed case of an end with no scope |
| Model invocation versus provisioning (SEL22) | `Runs/AgenticResources.lean` (comment only) | the specification and the record distinguish keyed invocation of a long-lived service from provisioning per inference; S5-G uses invocation | — |

The registry witness's `wellFormed` takes one more hypothesis, `Prov` admits only typed initial data, and `Observable` a `prov` field (`Prov` agrees on agreeing views): conditions on this witness only, as in Core's Generic Registry, discharged trivially in the runs whose `Prov` is empty. Contract and theorem statements are unchanged.


### D18.3 Correspondence corrections made in the final verification

- **D13** module list corrected to the modules as built (audit finding 7).
- **D8 (iii)** is the external Worker hypothesis $H_{\mathrm{ops}}$, not part of description soundness (audit finding 8); `Operations.lean`'s doc comment says the same. `Operations.Sound` is unchanged.
- **D11:** SEL-17 is also exercised by the Auth Service instance (`authorized_sound`), SEL-20 by the described instances (`described_sound`); SEL-21 is applied on run S5-H (`Runs/Confinement.lean`). No kind changes.
- **D16:** the correspondence table stands; Phase B adds `MembersResult` (D3.2 `members`), `CoreAnswers` (replacing `CoreSilent`), `TaskResults`/`ResultsGrounded`/`Visible` (D4.3 egress) and the User Interaction observation relation (D6 `Obs`), as approved in the eighteenth review.

### D18.4 Naming

New identifiers in Phase B and the runs follow CLAUDE.md's conventions: predicates and types `UpperCamelCase`, functions `lowerCamelCase`, theorems `snake_case` with `lowerCamelCase` identifiers kept inside. Run-local witness values keep the specification's one-letter symbols (`W`, `WT`, `I`), as local symbols do. The glossary terms are kept (retained history vs trace, restore vs recovery, Worker, commit vs execution). No rename was needed.

### D18.5 Limitations

- **External hypotheses** stay hypotheses: $H_{\mathcal F_T}$, $H_{\mathrm{NR}}$, $H_{\mathrm{ops}}$, $H_{\mathrm{MCP}}$, $H_W^{\mathrm{file}}$, $H_{\mathrm{auth}}$, $H_{\mathrm{cred}}$, $H_K$, $H_{\mathrm{pure}}$, $H_{\mathrm{svc}}$ and External API observation. No external service, storage, model, MCP server or human is modelled; SEL-19 has no Lean statement (D16 finding 2).
- **Composition hypotheses** (retention, EnvKept, the requester's caller discipline, CanonicalNames, InitialNames) are hypotheses of the theorems, discharged on the runs where a theorem is applied, never execution restrictions.
- **Witnesses are representative, not exhaustive** (completion minimality): each standard executor has one witness meeting its contracts; the witnesses' own choices (one transition per commit, FIFO intake, ignoring as the form of refusal, scripted clients and targets in runs) are recorded in their headers and are not SEL requirements.
- **Runs are representative**: one or a few runs per S5 row, from stated configurations; the cases not covered are listed per row in D18.2 with their reasons.
- **Not proved:** liveness and progress (a read, an answer or a completion happening), physical isolation or secrecy, SEL-A (optional), registry migration (deferred, D3.5).


### D18.6 Gates

On `docs/sel-spec` after the last run: build succeeds (160 jobs); `Checks.lean` elaborates with 755 axiom reports, none naming an axiom other than `propext` and `Quot.sound`; no `sorry`, `admit` or `axiom`; `leanchecker` exits 0. `git diff v0.1.0` on Foundation, EM, DEM, SEM, CEM and Core (Lean and specifications) is empty. After the interface realization (SEL13.7.2a), on `feature/sel-interface-realization`: build succeeds (163 jobs), 790 axiom reports, none other than `propext` and `Quot.sound`, no gaps, `leanchecker` exits 0; lower models unchanged. The gate script is unchanged. Lean wraps an axiom report over two lines when a name is longer than about 77 characters, which the gate reads line by line; the run of the cycle, `Fwd = ⊥` and delayed-answer cases is therefore named `Runs/Forwarding.lean` (first called `ResolutionLimits`), so every report fits on one line.
