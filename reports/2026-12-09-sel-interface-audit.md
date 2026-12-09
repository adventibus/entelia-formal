# SEL — Phase A: interface audit (2026-12-09)

Base: `docs/sel-spec` at `68fc7d6`; specification `reports/2026-12-08-sel-revision-5-draft.md` (D2–D10, D14), Lean `lean/Entelia/SEL/`.
No definitions or proofs were added for this audit. Lower models are unchanged.

The audit follows the seventeenth review's plan (SEL purpose, scope and revised completion plan). For every standard operation it checks:
- what can be requested;
- when it is accepted;
- its effect;
- what its result means;
- the existing contract that states it;
- whether a witness provides it;
- what is left to the implementation.

**Status codes.**
- **P** — provided by a witness, with its contract proved.
- **C** — the contract exists, but no witness provides the operation.
- **V** — the contract is met only vacuously: the witness never answers, so the obligation holds trivially. The operation is not available.
- **—** — neither a contract nor a witness.

## 0. Summary

- **Common semantics is complete.** That covers T0–T3, keyed calls, SEL-4, resolution, records, migration rules and the Session initialization.
- **The library is not.** Of the 9 standard executors:
  - 4 have a witness that provides only part of their advertised operations: Registry, User executor, User Interaction and Agent;
  - 3 have contracts but no witness: Auth Service, Workspace and Configured Provider;
  - the Tool adapters (Model, Native Tool, MCP, Sandbox) are pure instantiations, not yet written.
- **Eight correspondence findings** (§10). None needs a new general concept.
- **Phase B needs no new execution contract.** The only definitions it proposes are three small interface relations (§10), each submitted with the four answers before any Lean.

## 1. Registry (D3.2–D3.5)

The standard registry witness is `Witness/StandardRegistry.lean`. Its joint contract is in `StandardRegistryCore.lean` (Core `Registry.Contract` together with `StandardRegistry.Contract`).

| Request | Acceptance | Effect | Result | Contract | Status | Gap |
|---|---|---|---|---|---|---|
| `register(n,f,δ)` | ρ ∈ Mgmt, `Allow` | Core register, Δ(n) := δ | ok / refused | Core R (additions, consistency); SEL effect obligation | P (effect), V (result) | Taken in at intake and **never answered**. The spec's result `ok / refused` is missing. |
| `unregister(n)` | ρ ∈ Mgmt | remove D(n), Δ(n); endpoint kept | ok / refused | Core R; SEL effect obligation | C | Core contract exists; this witness does not provide it. Core's Generic Registry witness has it (fragment to reuse). |
| `create(n,τ,d,δ)` | ρ ∈ Mgmt | Core Create (E0/E1), entry, Δ(n) | ok / refused | Core R; Core P (creation) | C | Core contract exists; this witness does not provide it. Core's Generic Registry witness has it. |
| `lookup(n)` | `Allow` | Core R-5 fresh binding | endpoint / refused / not found | Core R (lookup = fresh binding) | C | Core contract exists; this witness does not provide it: resolve answers locally instead. `CoreSilent` is what makes Core's answer clauses hold today (§10.1). |
| `resolve(n,k)` | `Allow`, `Fwd` | D3.3 | endpoint / refused / not found | `ResolveGrounded`, `ForwardRule`; SEL-11 | P | — |
| `list(φ)` | `Allow` | none | listing sound and complete over D, Δ | `Discovery.ListingContract`, `TableAgrees` | C | No handler. The listing must read the same table as lookup and resolve (`TableAgrees` with `core.entry`). |
| `members` | ρ ∈ Mgmt | none | M_r | **no Lean result relation** (§10.5) | — | Not implemented. |
| `grantAdmin` | ρ ∈ Mgmt | dup across ρ, ē into Mgmt | ok, naming e | `AdminAdded`; SEL-14 | P | — |
| `migrateOut(ē,…)` | ρ ∈ Mgmt | offer (D3.5) | — | `OfferRule` | P | — |
| `offer` / `consent` / `moved` | `MigAllow` | D3.5 | — | `ConsentRule`, `DetachTransfer`, `MovedInDetach`, Attach in `MemberRecord`; SEL-13 | P | Detach only for an end with **no alias**, where the spec removes the aliases (§10.3). |
| `member` / `leave` notices | through the record's end | add / remove M_r | — | `MemberRecord` (m2 permitted) | P (`member`); `leave` ignored | `leave` is conformant (m2 is a permission), but the record goes stale (§10.4). |

**External hypotheses.** None beyond the protocol interpretations already approved: `Messages`, `CoreSilent` (to be narrowed, §10.1) and `Observable`.

## 2. Configured Provider (SEL9; `Provisioning.lean`)

| Operation | Acceptance | Effect | Result | Contract | Status | Gap |
|---|---|---|---|---|---|---|
| `prov(τ, def)` (channel) | `Prov_cfg` at execution | Core provisioning with typed initial data `init_τ(def,N)` | ok with handover / refused | Core P, V-1/V-2; SEL `ProvisioningEffect`, `InitTyped`, `InitLinked` | C | No SEL witness. The fix needs no new provider witness: instantiate Core's Generic Provider witness with `ConfiguredProvider.role`, as the Session Provider already does. `InitLinked` does not follow from passing the role: it needs a check, from the provider's effect obligation, that the initial data is built from the endpoints actually allocated. |
| external `prov` | same | Core external provisioning (Run E shape) | none | Core `external_provisioning_effect` | C | Same instantiation. |

**External:** deployment, code installation and Worker registration (outside the model).

## 3. Session Provider and Session (D4.1–D4.2)

| Operation | Acceptance | Effect | Result | Contract | Status | Gap |
|---|---|---|---|---|---|---|
| `createSession` (external or channel) | `Auth(k)=(u,c)` ∧ `Allow(u,c,createSession)` | D4.2 steps 1–5 | handover / none | Core P; `SessionProvider.ProvisioningEffect`; `session_initialization`, `session_handover`, `session_ready` | P | Only the L4 run is missing. |

**External:** `Auth` correctness, and the User Provider's configured policy.

## 4. User executor (D4.3)

| Interface | Acceptance | Effect | Result | Contract | Status | Gap |
|---|---|---|---|---|---|---|
| Submit (external input) | `BoundAuthorized` | record `Accepted(q)` | status | I0, I2; SEL-2, SEL-16 | P | — |
| route (binding call) | own transition | keyed call through the registry endpoint | route on answer | I3, I4; `routes_from_registry` | P (lookup only) | Uses `lookup`, which the registry witness does not answer (§1). **The pair does not interoperate today.** |
| dispatch | own transition | write through the route; `Dispatched(q, receipt)` | receipt | I1; SEL-15, SEL-16 | P | — |
| E3 acceptance | env read through Pending | RegistryRef := Endpoint | — | Core `EnvironmentAcceptanceContract` | P | — |
| Status / Retry / Conflict | `BoundAuthorized` | none | recorded status or receipt | I2 (retries write nothing) | **status not exposed** | The record is committed data, but no egress relation states what an observer may see (§10.6). |
| Result (task reply) | — | **none** | — | **none** | — | The witness never reads replies to its dispatches, so no task result is recorded or retrievable. D4.3's egress ("results … exposed from committed data") has no realization (§10.6). |
| Delegation grant | admitted `delegate(u,q)` | add Del | — | I4 `DelegationsGranted` | V | Delegations are fixed at creation; no grant is implemented. No D14 criterion needs a grant. |

**External:** External API transport and UI.

## 5. User Interaction (D6)

| Interface | Acceptance | Effect | Result | Contract | Status | Gap |
|---|---|---|---|---|---|---|
| `ask(q,A,Obs)` | Tool `Acc` | intent and allocated ι | keyed reply on resolution | T0–T3; D6 identity, status, response | P | — |
| Respond (direct / delegated) | `BoundAuthorized`, u ∈ A, ι pending | resolve ι | — | `ResponseAdmitted`, `DelegatedResponseGrounding`; SEL-18 | P | — |
| duplicate response | u ∈ A | none | recorded resolution | D6 | P (no change) | Returning the recorded resolution to the responder is an egress matter (§10.6). |
| Observe | u ∈ Obs | none | pending question or resolution | **none** (D6 says "interface condition") | — | No observation relation (§10.6). |

**External:** human behaviour and the UI.

## 6. Auth Service (D5; `Auth.lean`)

| Request | Result relation | Status | Gap |
|---|---|---|---|
| `authenticate`, `authorize`, `validateDelegation` | `AuthRelation` | C | No witness. The Tool witness is generic in `𝓕_T`; with `𝓕_T := AuthRelation`, T0–T3 and `Auth.Sound` follow (`Sound` constrains only `T.F`). |
| `acquireCredential(For)` → credential or pending flow | `Entitled ∧ credentialFor / flowFor` | C | Same instantiation. |
| `resolveAuthorization(f)`, `refreshCredential(ι)` | completed flow or same `(u,r,σ)` | C | Same instantiation. **Correspondence point (§10.2): who may complete or refresh.** |
| Consumer linking (authenticate the carried k, then authorize) | — | — | A consumer pattern under `H_auth`. Its correctness is SEL-17 (SEL-4) plus the consumer's own acceptance. No new definition; shown in L4. |

**External:** IdP, policy engine, credential store, consent UI (`Auth`, `completed`, `H_auth`, `H_cred`).

## 7. Workspace (D8, SEL7; `Workspace.lean`)

| Request | Acceptance | Effect | Result | Contract | Status | Gap |
|---|---|---|---|---|---|---|
| initial scope | — | scope on the handover end | — | `InitialScopes` (configured provisioning) | C | No witness. |
| `op(o)` (file: list, stat, read, write, delete; Skills as content) | scope(c̄) defined, `within(o, ·)` | external | `Fop` | W2; `H_W`, `H_W^file` | C | No witness. The file interface is an `Op` instance, not a module. D13's planned `FileInterface.lean` is not needed (§10.7). |
| `narrow(σ')` | σ' ⊑ scope(c̄) | dup across c̄; scope(e) := σ' | ē | W0, W1; SEL-6 `scope_attenuation` | C | Needs a Tool witness that also performs the dup and the scope record. T0–T3 from `contract_of_summaries`; only W0–W3 are new. |
| `attach(σ')` | σ' ⊑ scope(c̄) | external issue | credential | W3; `H_K` | C | Same witness. |

**External:** storage, ordering (`H_W^file`), credentials and isolation (`H_K`).

## 8. Generic Tool and its instances (SEL4, D8, D9)

| Instance | Composition | Status | Gap |
|---|---|---|---|
| Generic Tool | `Witness/Tool.lean`, T0–T3 for any `𝓕_T` | P | — |
| Description soundness | `Operations.Sound` (i), (ii) | C | A one-line instance lemma: (i) from the acceptance policy, (ii) from `𝓕_T`. Clause (iii) of D8 ("performs no undeclared operation") is **not** in `Operations.Sound`, correctly: it is external (§10.8). |
| Model | Tool with an inference relation, provisioned one-shot or long-lived by the configured provider | — | Instantiation only. |
| Native Tool (Workspace-aware) | Tool whose external call uses a credential from Workspace `attach` | — | Instantiation only. |
| MCP adapter | description-sound Tool; operations = advertised tools; `H_MCP`; credentials by Auth | — | Instantiation only. Not a kind. |
| Sandbox | Tool with Workspace `attach` under `H_K` | — | Instantiation only. |

## 9. Agent (SEL5 A1–A3, D7)

| Capability | Status | Gap |
|---|---|---|
| A1, A2 (harness steps, task replies) | P | — |
| Pu1 (no external input) | P | — |
| A3 caller discipline for its own calls | — | `𝓕_A` is abstract and may reuse keys. Choose one: (a) A3 as a hypothesis on `𝓕_A` (the harness issues fresh keys); or (b) the witness draws keys from a counter, as the registry does. **(b)** needs no hypothesis. |
| bind and call services (lookup, resolve, call) | writes only | Usable: calls and lookups are writes, and answers are reads. Needs the registry to answer `lookup` (§1). |
| provision executors | writes only | A provisioning request is a write; the handover arrives by the provider's transfer. Usable. |
| pass capabilities (narrowed Workspace end to a Subagent, attachment to a Tool) | **not possible** | Outputs are writes only. **The Agent cannot transfer.** |
| be provisioned with an environment (E3) | **not possible** | The Agent has no RegistryRef or acceptance. The User executor's E3 code is the pattern to reuse. |

## 10. Correspondence findings

1. **`CoreSilent` and real answers.** `joint_contract` meets Core's `AnswersGrounded` because the witness writes no Core answer. Once `lookup`, `register`, `unregister` and `create` answer, Core's answer clauses apply to those answers. Resolve, list and SEL answers must then be classified apart from Core answers: a protocol interpretation, like `Messages`. `CoreSilent` narrows to "SEL replies are not Core answers"; it is not dropped silently.
2. **Auth: completing and refreshing a flow.**
   - D5 says `resolveAuthorization` gives "the external flow's completion **for the recorded request**".
   - `AuthRelation` asks only `completed f ∧ flowFor f u r σ` — any requester holding the flow name.
   - Likewise `refreshCredential(ι)` by any holder of ι.

   This is consistent if flow names and references are capabilities (`H_cred`: opaque, unguessable). Otherwise the service's acceptance policy must tie completion to the recorded requester. The audit recommends the first reading, stated explicitly in D5: no new relation, and the witness's `Acc` admits any holder.
3. **Detach and aliases.** D3.5 says the Detach removes every alias of ē. The witness only detaches an end with no alias. This is narrower but conformant. For library completeness the witness should remove aliases, as specified.
4. **`leave` ignored.** Conformant, since m2 is a permission. But SEL-12's soundness then rests only on the retention hypotheses. Implementing m2 is cheap.
5. **`members` has no result relation.** The spec's result `M_r` is not stated in Lean. Proposal (needs approval, §11): a keyed reply grounded with `RS(members, L, cm) := L` lists exactly `M_r` of the view. This is an instance of `KeyedGrounded`, not a new contract kind.
6. **Egress and observation are undefined.**
   - D4.3 (status, result) and D6 (`Obs`) state what an observer sees only in prose.
   - In the model, an observation is a read of committed data through the External API (CEM K4), not a commit.
   - Proposal (needs approval, §11): one relation per service, `Visible(u, d, item)`: what principal `u` may see in committed data `d`. Two instances:
     - User executor: the status or receipt of keys in `(u, U)`, and the recorded result;
     - User Interaction: the question or resolution of ι, for `u ∈ Obs`.
   - The User executor witness also has to **record task results** (read the target's reply for a dispatched key) so there is something to retrieve.
7. **D13's module list is out of date.**
   - `Purity.lean` is covered by Pu1 in the Agent witness.
   - `FileInterface.lean` is an `Op` instance.
   - `Confinement.lean` is the `CapabilityFlow` statement and proof.
   - `Statements5.lean` is `CompositionStatements.lean`.

   To be corrected in Phase D, together with the D11 and D16 correspondence tables.
8. **D8 (iii) is external.** "Performs no undeclared operation" is a Worker property. D8 lists it under description soundness; the Lean `Sound` correctly omits it. D8 should name it `H_ops` (external).

## 11. Proposed Phase B (for review)

Each item reuses existing contracts. Changes to contract definitions are limited to the three interface relations below; witness changes and instance lemmas need no new contract.

| # | Work | New Lean | Proof reuse |
|---|---|---|---|
| B1 | Registry: answer `register`; add `unregister`, `create`, `lookup` (fragments from Core's Generic Registry witness); `list` with `TableAgrees`; `members`; `leave` (m2); Detach with alias removal. Narrow `CoreSilent` (§10.1). | witness changes; joint contract re-proved for the added operations | Core R proofs of the Generic Registry witness for lookup, create and unregister; `ListingContract` |
| B2 | Configured Provider: Core's Generic Provider witness with `ConfiguredProvider.role` | instance lemma for `InitLinked` and `InitTyped` | Core P, V-1/V-2, `satisfies_contract_throughout` |
| B3 | Auth Service: Tool witness with `𝓕_T := AuthRelation` | instance lemma `Auth.Sound` | T0–T3 unchanged |
| B4 | Workspace: Tool witness plus narrowing dup and scope record; `op` over a file `Op` type | W0–W3 for the witness | T0–T3 via `contract_of_summaries`; SEL-6 |
| B5 | Model, Native Tool, MCP, Sandbox: instances of the Tool witness; MCP description soundness | instance lemmas only | Tool witness, `Operations.Sound` |
| B6 | User executor: record task results; egress relation. User Interaction: observation relation | `Visible` (§10.6), small witness change | I0–I4 unchanged |
| B7 | Agent: transfer outputs; E3 acceptance; key counter for A3 | witness change; A1/A2 re-proved | User executor's E3 lemmas |

**Definitions submitted for approval (the four answers follow on request; none is a contract kind):**
- (a) the `members` result relation (§10.5);
- (b) `Visible` for User executor and User Interaction egress (§10.6);
- (c) D5's reading of flow completion and refresh as capability use (§10.2) — a sentence, not a definition.

**Folded from the old stage-7 list.** Each becomes a written derivation or a check on the run, with no new general theorem:
- **I3 routing under retention:** SEL-15 plus `routes_from_registry` plus SEL-11/SEL-4, under retention; written derivation.
- **Member soundness with Attach:** D3.4's derivation with `attach_grounding`.
- **Migration correspondence:** `migration_transfer`, `attach_grounding`, `DetachTransfer`; shown by the run (S5-E).
- **Agent A3:** B7's counter.
- **Workspace, Auth and Tool instantiations:** B3–B5.

**Then:** Phase C proves only what B's witnesses need. Phase D handles naming and correspondence, including findings 7 and 8. L4 runs the representative application flows with abstract external implementations, which is D14 organized by flow.

## 12. Review decisions (eighteenth review, 2026-12-09)

Phase A approved; the 7d correction approved; Phase B authorized in the order B1–B7.

1. **`members` — approved.** An instance of keyed-reply grounding: the result lists exactly the member records `M_r` in the replying commit's view, accepted only through an admin end. It returns the *recorded* members, not membership in the environment relation (D3.1); no membership model is added. Four answers: needed for management observation; part of the standard Registry interface; the record-change contracts do not define a query's result; excludes inaccurate or unauthorized successful listings.
2. **`Visible(u, d, item)` — approved with clarification.** An interface relation over an authenticated principal, committed data and an item. Authentication and claims-based authorization stay with `Auth` and `Allow`; `Visible` respects the principal binding, the delegation scope and the observer policy. Delegation to submit an action does not by itself authorize observing every result. No observation journal, Engine operation or External API mechanism. **Task results are kept apart from dispatch receipts:** a recorded task result is grounded in a committed reply read for the original dispatch (its key and the endpoint the dispatch used), not in a route that may have changed since.
3. **Auth flow completion and refresh — the capability reading is not adopted.** An opaque reference is not thereby a bearer capability. SEL admits bearer, principal-bound, client- or session-bound and externally authorized references without choosing. Whether a completion or refresh is accepted is the Auth Service's acceptance policy and the external authorization; a successful result corresponds to the principal, resource and scope the flow or credential stands for. The interpretation of a reference is part of the external interface's meaning. A `pending(f)` result is a recorded Tool result; completion is a separate `resolveAuthorization(f)` call, never an overwrite of the earlier keyed result.
4. **Agent A3 — counter approved as a witness choice.** A1's exact correspondence between harness outputs and advancing-commit writes is kept: the witness never rewrites the keys of harness outputs. Calls with program-managed keys are written by stuttering commits (SEL5 allows protocol bookkeeping there). A3 requires that one key on one channel never denotes two different requests; a retry of the same request may reuse its key.

Further corrections: `CoreSilent` narrowed and Core's answer obligations applied to real Core answers; Detach removes aliases as specified; `leave` handled by m2; D13 module list and D8 (iii) as an external Worker hypothesis in Phase D; old stage-7 derivations by documentation and run checks.
