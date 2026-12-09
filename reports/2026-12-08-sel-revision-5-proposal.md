# SEL revision 5: requirements analysis and proposal

**Proposal revision 4, 2026-12-08, `docs/sel-spec`, base `2ab67c8`.**

History:
- Revision 1 (`7ec1bd0`): system-environment requirements.
- Revision 2 (`d7bbf39`): N1–N12, three environments, MCP first.
- Revision 3 (`2ab67c8`): interfaces, program inventory, pure Agent.
- Revision 4 (this one): the fourth review round, which converges on four points:
  - **Core v0.1.0 is kept unchanged**, its execution semantics and its Registry, Provider and Leaf contracts included.
  - **SEL adds only the minimal interoperability contracts** of standard programs. Every SEL program is a Core program, $\mathcal B^{\mathrm{SEL}}_\tau\subseteq\mathcal L^{\mathrm{Core}}_\tau$, and installing or removing SEL changes nothing in the Engine.
  - **There are three roles:** Registry, Provider, Leaf (Core C6.0). The Session is not a program of its own: it is a Registry together with a User executor and an authorization policy.
  - **The standard environment contracts come first:** hierarchical resolution, membership, adoption, migration. The other programs (Auth, User, Agent, Model, Tool, Workspace, Sandbox, MCP) are defined on them.

This is a **proposal only**: `spec/sel.md` and Lean are unchanged. The L2 proofs do not depend on the Session and are unaffected.

## 1. The Core facts this rests on (v0.1.0, unchanged)

| Fact | Where |
|---|---|
| Registry, Provider and Leaf are roles of ordinary programs, not executor kinds; one program may have several | C6.0 |
| A registry's table holds endpoints it owns, $\operatorname{ran}D_r\subseteq O_r$; lookup is a fresh binding (a dup), and connects to the current owner of the entry's dual | C5.2, R-1, R-5 |
| A provider's child has exactly $\{\bar e\}\cup\{h\}\cup\{f_k\}$; the provider knows nothing of the requester's registry | C4.2, V-2 |
| Creation, registration, provisioning and environment are independent | C6.0 table |
| `RegistryRef` $=\mathsf{Self}\mid\mathsf{Endpoint}(d)\mid\mathsf{Pending}(h)$, and $\mathsf{reg}(B)$ is the owner of $\bar d$. E0–E3; E3 delivery by inheritance, framing or substitution, using only dup, xfer and write | C6.1 |
| Four facts at four commits: $B$ exists; $A$ has access to $B$; $B$ owns $d$; $B$ is ready (RegistryRef $=\mathsf{Endpoint}(d)$) | C6.1 |
| Keeping the environment after acceptance is a composition hypothesis, not a contract | C6.1, C6.2 |
| R-2 retention is a property of the Generic Registry program, not a contract. A program that gives endpoints away has R-2 only for its other commits | C5.2 R-2 |
| Not in Core: a mandatory hierarchy; an invariant that every executor holds a registry endpoint; hierarchical or delegated lookup ("expressible later as a Standard Program, without a mechanism"); environment migration or re-delivery | C12.5 |

## 2. The main finding: the "parent Registry" is Core's `reg`

The review defines a parent through a designated endpoint $p_a$ with $\operatorname{parent}_t(a)=o_t(\bar p_a)$. Core already has exactly this endpoint. It is the environment endpoint $d$ of `RegistryRef` $=\mathsf{Endpoint}(d)$, with $\mathsf{reg}(a)=o(\bar d)$. A registry may itself have `RegistryRef` $=\mathsf{Endpoint}(d)$, whatever its own table (framing: "A is a registry, whatever its own RegistryRef"). So:

$$\operatorname{parent}_t(a)\;:=\;\mathsf{reg}_t(a)=o_t(\bar d_a)\quad\text{when }a\text{ is ready with }\mathsf{Endpoint}(d_a)\text{ and owns }d_a.$$

It is undefined for $\mathsf{Self}$ (the top of a management tree, e.g. Root) and for $\mathsf{Pending}$. It is undefined for executors that use no registry, so no "every executor has a parent" invariant is added (C12.5).

Consequences, all **derived**:
- **No new endpoint or relation.** Membership in a registry is environment. The member's lookups and the registry's messages to its member use the same channel; the registry owns its end $\bar d_a$.
- **Adoption is Core E3 plus acceptance.** The review's rule "a child created on request belongs to the requester's parent" is **inheritance**. "A registry provisioning its own member" is **framing**. "Placement in another authorized registry" is **substitution**. The provider stays unaware (C6.6), and no `TargetEnvironment` mechanism is needed.
- **ParentConnected vs MembershipReady is Core's four-facts table:**
  - "$B$ owns $d$" holds from the requester's delivery commit, and the registry already owns $\bar d$ from that same commit;
  - "$B$ is ready" holds from $B$'s acceptance commit.

  The registry *recording* the member in its data is a further commit, needed only where a contract uses the record (migration, N-E3).
- **Membership is not registration.** Naming a member is registering $\bar d_a$ in the registry's table (an ordinary Core register: the registry owns $\bar d_a$). A lookup then dups across $\bar d_a$ and connects to $a$. Members need not be named, and entries need not be members: the table keeps Core's generality. "Direct-members-only tables" is therefore **not proposed**. Nothing established requires it, and it would forbid naming a non-member service (rule 0).
- **Binding is not membership.** A lookup result is another channel, and it changes no `RegistryRef`.
- **Root and the superuser fit the same structure.** $u$ holds $e_0^+$ and Root owns $e_0^-$ (C7). Read $e_0^+$ as $u$'s environment endpoint and $\operatorname{parent}(u)=\mathrm{Root}$, with no change to the initial state.

The communication graph stays Core's general graph. Only $\operatorname{parent}$, a partial function, is meant to form a forest, and only under N-E4.

## 3. Standard environment contracts (new; N-E1–N-E4)

### N-E1. Hierarchical resolution (`resolve`)

A protocol of a standard registry, separate from Core's `lookup`, which is unchanged. Registry $r$, receiving `resolve(n, k)` with hop budget $k$ through a non-reserved end:

| Case | Result |
|---|---|
| $n\in\operatorname{dom}D_r$ and $r$'s policy allows | a fresh binding, as Core lookup (R-5) |
| $n\in\operatorname{dom}D_r$ and $r$'s policy denies | refused. **Never forwarded**, so a local denial cannot be bypassed upstream |
| $n\notin\operatorname{dom}D_r$, $r$ has a parent, $k>0$, and $r$'s forwarding policy allows the requester | `resolve(n, k-1)` sent to $\operatorname{parent}(r)$ through $d_r$; the upstream answer is passed to the requester |
| otherwise | not found |

Members of other registries (subtrees) are never searched.

Points to fix, each found in this analysis:
1. **Attenuation, not escalation (confused deputy).** The upstream registry judges $r$, the forwarder, not the original requester. A requester can therefore obtain through $r$ at most what $r$ is allowed upstream *and* what $r$'s forwarding policy allows the requester. The contract states this bound, and the theorem proves it.
2. **Termination despite cycles.** The parent graph can contain a cycle (substitution can make two registries each other's environment; N-E4 rules that out only under its hypothesis). The hop budget makes every resolution finite regardless.
3. **Passing the answer on.** $r$ receives an endpoint $g$ bound to the target. It may:
   - (a) transfer $g$ to the requester. Its commit gives away an endpoint it did not allocate, so it is outside R-2's scope, which Core allows;
   - (b) keep $g$ (a cache), dup across $g$, and transfer the new end. It then transfers only endpoints it allocates, and R-2 holds.

   Either way the requester ends up connected directly to the target (R-5's meaning): the registry relays the binding, never the later messages.
4. **What "nearest" can mean.**
   - *Static:* for a fixed parent path and fixed tables during the resolution, the result is the entry of the nearest registry whose table has $n$.
   - *Dynamic:* every registry that forwarded had no entry for $n$ at its forwarding commit, and the binding comes from the registry whose table had $n$ at its answering commit. No claim is made against one global snapshot.

The four answers:
- **Why necessary:** a user registry must find organization-level providers (the Session Provider, the Model Provider) without copying them into every table.
- **Why SEL:** Core leaves it to "a Standard Program" (C12.5).
- **Why not derived:** R-5 binds only the registry's own entries.
- **What it excludes:**
  - searching subtrees;
  - forwarding after a local denial;
  - unbounded forwarding;
  - authority beyond the forwarder's.

### N-E2. Member record

A standard registry may record a member $a$, an end $\bar d_a$ it owns that is the far end of $a$'s environment endpoint. It records it only in a commit where it reads $a$'s membership notice (a message on $\bar d_a$), so that the record is grounded rather than guessed.

The four answers:
- **Why necessary:** migration (N-E3) and member listing need to know which owned ends are member channels. Ownership alone does not say which end is which.
- **Why SEL:** a standard registry protocol.
- **Why not derived:** Core gives ownership of $\bar d_a$, not its role.
- **What it excludes:** records not grounded in the member's notice; a requirement that every member be recorded.

### N-E3. Migration

Migration of a member $a$ from $R_1$ to $R_2$ uses only Core steps. $R_1$ transfers $\bar d_a$ over an end $q$ with $o(\bar q)=R_2$ (Rule 5.6). Then $\operatorname{parent}(a)=R_2$ and $a$'s endpoint $d_a$ is unchanged. No `setParent` exists. The protocol and its obligations:

| Step | By | Content |
|---|---|---|
| Prepare | $R_1$ → $R_2$, answer by $R_2$ | $R_2$ accepts the member *before* the transfer. A transfer needs no consent (Rule 5.6), and a registry that receives an end cannot close it alone (close needs both ends), so consent must come first |
| Detach + Transfer | $R_1$, one commit | drop the member record and any entry naming $\bar d_a$, and transfer $\bar d_a$ over $q$. **Dropping entries is forced in the same commit:** after the transfer $R_1$ no longer owns $\bar d_a$, and R-1 requires $\operatorname{ran}D\subseteq O_r$ |
| Attach | $R_2$, a later commit | record the member (N-E2) and optionally name it |

Facts to state, each found in this analysis:
1. **Requests in flight move with the endpoint.** A request $a$ wrote on $d_a$ before the transfer and that $R_1$ had not read is read by $R_2$. The contract says what $a$ relies on: requests through $d_a$ are answered by the current owner of $\bar d_a$, a registry satisfying the contract. That is R-5's "current owner", lifted to $a$'s environment.
2. **The member's environment changes without its participation.** Core's environment guarantees (X4.1, persistent access) assume the registry keeps $\bar d$ (C6.2), so they do not apply across a migration. The migration contract supplies its own guarantee. A notice to $a$ is optional.
3. **The intermediate state** after the transfer and before Attach is "parent connected, not recorded": the review's ParentConnected without MembershipReady.

- **Registry migration:** a registry is migrated the same way, through its own $\bar d_r$. Its members stay its members, and their endpoints are untouched.
- **Restore:** a restore returns to a journal prefix, and the parent of each executor is that of the prefix's state (C9 P-7). To be proved.

The four answers:
- **Why necessary:** the user's proposal includes moving executors and environments between registries.
- **Why SEL:** Core excludes migration (C12.5) but allows its steps.
- **Why not derived:** no Core contract orders consent, detach and attach.
- **What it excludes:**
  - a parent change by any means other than transferring $\bar d_a$;
  - forced acceptance by the target;
  - re-delivery of an environment to the member, which C12.5 also excludes.

### N-E4. Acyclicity of the parent relation

$\forall r,\forall k>0:\ \operatorname{parent}^k_t(r)\neq r$ is preserved by adoption (inheritance, framing, substitution of a registry child) and by migration, **under a hypothesis**. Per-step checks are not enough: two registries migrating each into the other concurrently can each pass a local check and still end in a cycle. Hypothesis: registry migrations are serialized, at most one in progress, and each target is not a descendant at the Prepare commit. Adoption of a new executor cannot close a cycle, because the new executor has no descendants.

No global lock or Engine transaction is proposed. Resolution is safe even without N-E4 (N-E1 item 2).

The four answers:
- **Why necessary:** "nearest binding" and member management assume a forest.
- **Why SEL:** the contracts it constrains are SEL's.
- **Why not derived:** Core allows cyclic environments.
- **What it excludes:** concurrent overlapping registry migrations within the guarantee.

## 4. Registry policy (N1 and N2, reduced: no separate managed-registry type)

The standard registry is Core's Generic Registry with these policies as parameters:
- **Admin ends.** Management requests (register, unregister, create, migrate, admin-end creation) are accepted only through a set $\mathit{Mgmt}$ of its own ends. This generalizes Root's configuration through $e_0^-$ (C11.2). Ends obtained by lookup or grant are dups and never admin ends. New admin ends exist only as admin results.
- **Effect obligation.** Additions *and* removals of entries come only from accepted management requests. The R-1-forced removal of N-E3 is the migration request's own effect. *Open decision:* allow the registry's internal maintenance removals as a stated effect, or not.
- **Described registration (N2).** register, create and unregister set or remove $\Delta(n)$ in the same commit, and list agrees with the table (SEL6 D1).
- **Lifecycle.** unregister ≠ Stop ≠ revocation (revision 3 N1). Safe removal is unregister, then a connection policy, an optional Stop (X2), and cleanup of the registry's own ends.
- **Authenticated external management.** It arrives only through a User executor that holds an admin end and is authorized for that action (§5).

## 5. Session as a configuration (replaces revision 3's N7)

$$\mathsf{Session}=(\text{registry }R,\ \text{User executor }U,\ \text{authorization policy})$$

These are ordinary executors, with no Session program, kind or proxy:
- $\operatorname{parent}(U)=R$ by framing;
- $U$ holds an admin end of $R$;
- $R$'s initial table is the user's allowed services (SEL2.1's $A$, $T$, $\Delta_T$ become $R$'s $\operatorname{RInit}$, which Core allows: Run B);
- $\operatorname{parent}(R)$ is the registry chosen at provisioning (inheritance or substitution).

**N-U. User executor (new; takes over N3, N4 and event routing).** A Leaf that mediates one external principal's I/O (K4 ingress and egress):
- External input is accepted only with $\operatorname{Auth}$ and $\operatorname{Allow}(u,c,(s,a,r))$ (N8 or VerifiedAuth).
- Every effect corresponds to the authorized action and target (N3). The target is resolved through endpoints $U$ holds, or through resolve and lookup from $R$; never by name alone.
- Delivery to the intended executor holds under retention (revision 3 §2).
- Keyed requests are recorded (N4).
- Results and events are exposed from committed data (outbox).

The User executor is to $R$ what $u$ is to Root.

**Session Provider (a provider policy, SEL2.1 adapted).** On an authenticated request, external or through a User executor:
1. it provisions $R$ with $\operatorname{RInit}=T$, $\Delta_T$;
2. $R$ (or the provider) obtains a User executor from a User Provider found by `resolve`;
3. $R$ frames $U$;
4. $U$ accepts.

The Session is "ready" when $U$ is ready and holds its admin end. This is several ordinary commits with no Engine initialization operation. **SEL-1 is restated on $R$'s initial table.** A registry need not have a User: internal environments have none.

⟲ This **replaces the approved SEL2.2 Session program** and its L1 definitions:
- `Session.allow`, `Session.listAccepts`, `SessionTyped`, `TableAgrees`;
- SEL-1 (H4) and SEL-7's Session part are restated.

It also makes revision 2 and 3's question on S1 F13 moot: $R$'s table is a Core registry table and changes only by its admin policy. SEL-1 holds at creation, and SEL-7's listing over the current table.

## 6. The standard programs on top (kept from revision 3, adjusted)

Each Leaf uses `RegistryRef` only if it needs services. A fully configured one-shot Leaf may have none.

| Program | Contract |
|---|---|
| Auth Service, Auth Provider | N8 (keyed grounding to Auth and Allow; basis of trust $H_{\mathrm{auth}}$); N9 (credential references, $\operatorname{CredentialFor}$, no secrets in committed data, restore does not revoke external grants). ⟲ Reopens SEL1's exclusion of an Auth executor |
| User executor | N-U (§5) |
| User Interaction, User Provider | N6 (Pending and Resolved, request identity with generation, duplicates, stale responses, direct and delegated paths; no mandatory hold or release) |
| Agent | SEL5 general; the standard Agent adds purity, N13 with $H_{\mathrm{pure}}$ |
| Model, Model Provider | T0–T3. **Standard pattern, optional:** the Agent binds the Model Provider once and keeps the endpoint; each inference is a separate provisioning. Several Model executors run independently, each with its own record; a long-lived Model service is equally allowed |
| Tool, MCP adapter | N11 (operation descriptions, soundness); N12 (MCP as the first realization, $H_{\mathrm{MCP}}$, credentials by N9) |
| Workspace, Sandbox | SEL7, SEL8, N10 |
| Configured Provider of providers | derived: a configured provider whose $\mathcal T$ contains a provider type (Core Run B provisions a registry). No meta-provider |
| Confinement | N5 (protected channels, permitted holders closed under flow, restore) |

**Ending of one-shot executors (derived, stated).** An executor ends only by its own termination from a closed observed view that owns nothing open (K7, `terminate_refused_open_view`). A one-shot executor therefore first gives away every endpoint it holds: for example it returns its handover and environment ends to the requester by transfer, and the requester may then close them. Returning a result does not end it. Lifetimes in the review's table are program configurations and usage patterns, not Engine lifecycle rules.

## 7. Removed relative to revision 3

- the Session program, the Session's executor-management part and a Registry proxy (§5);
- a managed-registry type (§4: policies of the standard registry);
- a separate `parent`, membership or adoption relation, and `TargetEnvironment` (§2: Core's `reg` and E3);
- a requirement that tables hold only members (§2);
- the F13 question (§5).

## 8. Theorem candidates

| Candidate | Status |
|---|---|
| Parent well-definedness: $\operatorname{parent}=\mathsf{reg}$ is a partial function, determined by ownership of $\bar d_a$ given that $a$ keeps $d_a$ | derived from M4 (one owner per endpoint) and C6.1; recorded |
| Adoption by inheritance, framing, substitution | derived: Core X4.1, `composition_unit` |
| Resolution: bounded; local denial final; attenuation; static nearest binding; dynamic per-commit statement | new Lean theorems (N-E1) |
| Member record grounded | new, small (N-E2) |
| Migration correctness: after Detach+Transfer, $\operatorname{parent}(a)=R_2$; other channels unchanged; no entry of $R_1$ names $\bar d_a$; in-flight requests served by $R_2$ | new Lean theorem (N-E3). The structural part is Rule 5.6, the entry part R-1 |
| Acyclicity under serialized registry migration | new Lean theorem (N-E4) |
| Restore consistency of parents and records | new, from C9 P-7 and replay |
| Admin attenuation: admin ends are initial or admin results | new (§4), the analogue of SEL-6 |
| SEL-1 on $R$'s initial table | restated (§5) |
| N-U, N6, N8, N9, N11, N13, N5 | as in revision 3 §6 |

## 9. Acceptance criteria (changes to revision 3 §7)

- **S4-B:**
  - a user environment as $(R,U)$ under an organization registry;
  - `resolve` from $R$ finds the Model Provider upstream, while a name denied locally is not forwarded and a hop budget of 0 gives "not found";
  - a member migrated from $R_1$ to $R_2$, including a request in flight served by $R_2$;
  - an attempted cyclic registry migration that violates N-E4's hypothesis, shown to break acyclicity.
- **S4-G:** the Agent binds the Model Provider once and provisions three independent inferences, each ending by returning its endpoints.
- The other criteria as in revision 3, with "Session" read as $(R,U)$.

## 10. Order

1. Approve the convergence (§0 of revision 4: Core unchanged, minimal SEL contracts, three roles) and the finding of §2.
2. Approve N-E1–N-E4, §4, §5 (⟲) and §6.
3. Write the exact definitions as a revision 5 specification draft (a report, as revision 4's draft was).
4. L1, approval, proofs, witnesses, runs.

## 11. Decisions requested

1. §2: $\operatorname{parent}:=\mathsf{reg}$ (membership is environment). Hence no separate membership endpoint, adoption by Core E3, and no members-only table restriction.
2. N-E1 resolve, with the hop budget, final local denial, attenuation, and the (a)/(b) choice for passing answers on; N-E2 member record.
3. N-E3 migration: Prepare before transfer, Detach forced in the same commit by R-1, in-flight requests served by the new registry, no member consent. Should **registry** migration be included now, or only member migration?
4. N-E4 acyclicity under serialized registry migrations.
5. §4: admin ends as a registry policy, and the open question on internal maintenance removals.
6. ⟲ §5: the Session as $(R,U,\text{policy})$, replacing the approved SEL2.2 Session program and restating SEL-1 and SEL-7; N-U taking over N3 and N4.
7. ⟲ N8 Auth executor; N13 pure Agent; N6, N9–N12, N5 as in revision 3.
8. Whether to write the specification draft (step 3) now.
