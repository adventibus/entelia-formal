# Entelia-Core specification: development history removed for publication

This file holds development-history material (status lines, approval records, review records, correction narratives, plans, proof-date logs and label maps) removed from `spec/core.md` for the v0.1.1 publication, verbatim, under the heading of the section it came from.

## Document header (line 3 of the former text)

**Released in v0.1.0 (2026-12-08); closed: definitions, contracts and theorem statements are fixed unless a genuine mathematical deficiency is established.** Part I System Model (C0–C8), Part II Programming Model (C9), Part III Interfaces (C10), Part IV Witnesses, formalization and records (C11, C12). Programs over the CEM ([`cem.md`](cem.md)), used unchanged, and through it over the SEM, the DEM and the EM. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md). The approval records are C12.6; the development history is in [`../reports/development-history.md`](../reports/development-history.md); the label maps of the 2026-12-07 restructuring (from the former SEL0–SEL7 and the former Core, now the CEM) are at the end.

## C0. Purpose and scope (sentence 1 of the first paragraph)

The Foundations, the EM, the DEM and the SEM are general mathematical models; CEM is their concrete instance, on which any program runs. **Entelia-Core defines the common semantic contracts that make arbitrary CEM executors interoperable and composable into a coherent execution system** (purpose approved 2026-12-07, C2.1). The CEM guarantees that executors can run and exchange messages; Core gives the common meanings by which arbitrary programs discover their execution environments, request and receive new executors, interact directly, construct new environments, and take compositions apart again, all by ordinary program execution under the CEM's execution contract. Executors and execution environments alike are built by programs.

## C2.1 Method (criteria heading)

**Review criteria** for every definition and theorem:

## C2.2 Findings of the whole-system review (whole section)

### C2.2 Findings of the whole-system review

| # | Finding | Status | Resolution |
|---|---|---|---|
| 1 | Common stop | Established: a stop request has no common meaning (K7) | X2: a message class only |
| 2 | Request–result association | Established. Counterexamples: two lookups through one channel; an answer naming an endpoint produced for another request | X1 |
| 3 | Cleanup in service | Established: C4–C6's R-2 and V-0 forbid every close | R-2 and V-0 are no longer contracts (C3–C6) |
| 4 | Returned registrations | Structural correctness already holds (R-5). Excluding self-connections is a service policy, not a common contract: a registry may legitimately register a self-channel | cleanup allowed (R-4); policy left to programs |
| 5 | Environment dissolution | The four statements need exact hypotheses. No new contract: the proposed use condition cannot tell a raced delivery from legitimate framing through a self-channel | X4, derived |
| 6 | Administration | Not a Core requirement | derived (C6.5) |
| 7 | Authorization | Acceptance is each program's policy | no model |
| 8 | Reconfiguration | No deficiency | derived |
| 9 | Draft errors | the old L-5; shared retention (counterexample: a registry acting as a requester returns its end of a finished channel to $B$); `transfer e e` as the definition of ending; self-channel exclusion; `Usable` named as validity; decoders required of every program | all removed |

## C2.3 Review against the top-level principles (former heading)

### C2.3 Review against the top-level principles

## C3.4 X1 Policy-conforming answers (former "Removed" item)

- **Removed.** Theorem X-1 (`RequestResultAssociation`, `ResultHandover`), the injective answer assignment and disjoint channel operations. X-1 claimed request provenance, result correspondence for the requester and capability handover from what the requester observes: that is message origin and counterpart attribution, which Core does not need. Handover is a fact of the role's effect steps (R-5, V-2′); composition uses the role theorems directly (C6.4). The general provenance result (`Contract/Proofs/Origin.lean`) stays as a consequence of the CEM; Core does not depend on it.

## C4.1 Generic Provider (guarantee heading and V-0 item)

**Guarantees** (for a conforming provider; proved or recorded, C12.3 closing review).
- **V-0 Retention:** as R-2: a property of this program, recorded with its derivation (C12.3, final scope), not a consequence of contract P.

## C4.2 Provider contract P (definition paragraph and V-2′ paragraph, as they stood)

  And, in the commit containing $S$, the endpoints given to $b$ are exactly those of $S$: $\bar e$, $h$ and the $f_k$. "Given to $b$" is read semantically, whatever steps do it: $b$ holds $\bar e$ from the spawn, and a step gives it one more endpoint exactly when it transfers over, or dups across, an endpoint whose dual $b$ already holds (Rules 5.5, 5.6); $b$ takes no step in that commit and loses nothing. This set is computed from the commit's steps (`Provider.childHeld`), with no list of permitted paths. The earlier parenthetical "transferred over $q$ or allocated across $q$" missed $g$ before its transfer and far access ends the provider holds itself. V-2 is proved from it through the correspondence of `Provider.childHeld` with the actual ownership after the commit, under legality and CanonicalNames.

    These are the provider, $o(\bar\rho)$ at the transfer, and $o(\bar k)$ at the dup, respectively, **if** the provider does not move $q$, $g$ or those ends later in the same commit. That condition holds for the witness. In general it is a hypothesis, since the provider's other steps are free. For $g$, "later" means every later step of the commit, effect steps included (`NoMoveAfter` after the transfer): in a self-request the provider receives $g$, and an access step with $k=q$ may transfer it on to the child, so a condition only on steps outside $S$ is not enough (Lean statement corrected 2026-12-07, in line with this text). For $q$ and the access ends the condition outside $S$ suffices: the steps of $S$ move only endpoints allocated in the commit, which canonical names and liveness keep apart from them.

## C5.1 Generic Registry (Root items, guarantee heading, R-2, R-6, as they stood)

**Root** is $\mathsf{Registry}[\operatorname{Allow}_r,\operatorname{Prov}_r,\{e_0^-\}]$ with RegistryRef $=\mathsf{Self}$:
- $\operatorname{Allow}_r$ is C11.2.1.
- $\operatorname{Prov}_r(\mathsf{create}(n,k))=\langle\tau_k,\operatorname{init}(k)\rangle$, with no access endpoints.
- $\mathrm{Res}=\{e_0^-\}$ is the register correction.
- C11.2.2 is exactly this instance. In Root, Register is done by the handler, so its conditions are evaluated at intake, which is also when it executes.
- **Legacy and revised.** C11.2 does not ask $\operatorname{init}(k)$ to record a RegistryRef. Its theorems and the concrete run `BootstrapRun` keep their statements and stay valid as they are. The *revised* Root instance adds the C6.1 clause for E1: when $\tau_k$ uses a registry, $\operatorname{init}(k)$ records $\mathsf{Endpoint}$ of the child's spawn end. No theorem about the old `rootProgram` is read as establishing this clause.

**Guarantees** (proved or recorded, C12.3 closing review), for a registry executor $r$ that conforms in a CEM run with canonical names, from the commit that creates it or from $M_0$. Restores are included.

- **R-2 Retention:** $r$ owns, after each of its commits, every endpoint it owned before that commit. It follows from the transfer property and Theorem 5.10. It is a property of this program, recorded with its derivation (C12.3, final scope), not a consequence of contract R, which lets a registry return, close or transfer any non-designated endpoint.

- **R-6 Binding retention, conditional**: suppose $b$ owns $\bar f$ when $D_r(n)=f$ is recorded, and $b$'s program never transfers $\bar f$. Then $\bar f$ stays $b$'s for as long as the entry stays (`owner_kept_along_segment`).
  - That $b$ is the service the administrator meant is outside the model ($H_{admin}$).
  - The unconditional "service binding" of C11.2 is withdrawn.

## C5.2 Registry contract R (items 2 and 3, R-6, witness, as they stood)

  2. **Additions**, on the registry's history and its *committed* tables (the data at commit boundaries, which is what other executors observe; data inside a commit is free). An entry added by a commit is assigned, injectively, an accepted request, read with $\operatorname{Allow}$ true at that read (a Registry contract item, kept by decision 2026-12-07: an accepted registration request is a request for one operation, not a permanent authorization, so re-registering after an unregister needs another accepted request; Register may still introduce aliases, and several requests may share a computation):

  3. **Lookup is fresh binding.** $\operatorname{ResultOf}(\mathsf{lookup}(n),c,\{g\},S)$ holds when $S$ consists of a dup across $q$, with $(n,q)$ an entry of a committed table of that commit (at its start or at its end), and the transfer of its new end $g$ over $\bar c$. An entry that exists only inside a commit is not registry state. If one commit changes $D(n)$ from $q_1$ to $q_2$, a lookup of $n$ in that commit may bind to either; which one is the program's choice, and Core claims no ordering between a lookup and a change in the same commit (approved 2026-12-07). A connection through an entry that exists only inside a commit is legal CEM, but it is not this contract's lookup.

  - **R-6:** unchanged.
- **Witness.** The C5.1 program, with answers and cleanup of returned entries. Root is an instance; its commits never give anything away, so the old R-2 holds for it.

## C6.0 (fifth relation)

An optional upstream registry for delegated lookup is a fifth, and is not included now (C12.5).

## C6.5 Derived system properties (creation independence item, as it stood)

- **Creation independence** (unconditional, K7). **Environment retention** (conditional, X4.2). If the ending executor is $\operatorname{reg}(B)$, $B$'s access ends (the old L-5 counterexample).

## C6.6 Decision record: why delegation is after handover, not through the provider (whole section, as it stood)

### C6.6 Decision record: why delegation is after handover, not through the provider

The first C4–C6 draft had the requester transfer an environment endpoint $d$ to the provider with the request, and the provider pass it on ($G_{\mathrm{xfer}}$).

**Its defect.** A provider cannot observe which endpoints arrived with which message. "Named in the request, owned, not reserved" is only an eligible endpoint, not delegation provenance. A non-conforming requester could therefore name an endpoint of the provider's other clients, for example the new end of a lookup connection not yet read, and have it handed to a child. That is a safety problem for third parties, and conditional guarantees cannot remove it.

**Its costs.** The draft needed:
- a definition of $\operatorname{Deleg}$;
- the residual case;
- disposition of unused delegated endpoints on success;
- returning endpoints on refusal, with its self-target conditions.

**Delivery after handover** removes all of these:
- The provider transfers only endpoints it allocates in the same commit (V-0). It cannot be made to give away anything.
- A requester can only give away its own endpoints.
- The provider is structurally irrelevant to the environment.

**The price.** For a requester-chosen environment (E3), the environment is available one delivery commit after creation, not at creation, and nothing guarantees that the requester delivers it (no liveness). A child pending its environment rests. E1 and E2 still give an environment at creation.

The provider-mediated form remains expressible as an ordinary program, but it is not the standard contract.
## C7. Bootstrap (configuration paragraph, as it stood)

The types and programs of $u$ and $r$ are parameters. The External API initially exposes only $u$ (`cem.md` K4). The DEM state is $\operatorname{dinit}(M_0)$: no right is issued, and the first acquire of $u$ by the User Worker is an ordinary acquire. System initialization is therefore not a transition: it is the choice of the SEM's initial state. Root is special only in being there at the start and reachable from $u$; C11.1 gives the User's program, and Root's is the Generic Registry of C5.1, of which Root is the initial instance (C11.2 is kept as the approved legacy program; `cem.md` K9 gave witness programs).

## C8.1 Guarantees C-1–C-7 (heading, intro and C-3 row, as they stood)

### C8.1 Guarantees C-1–C-7 (extended by C8.2 and C8.3)

**Extended by C8.2** for the completed Core.

Formerly SEL12 rows SEL-1–SEL-5, SEL-10, SEL-11 (relabeled C-1–C-7); the rows on Session, protected services, Agent and Tool are `sel.md` SEL20.

| C-3 | Root ownership consistency, partial function; discovery (unconditional service binding withdrawn: R-6 is conditional) | Root conforms; services keep their ends | C11.2 |

## C8.2 Guarantees of the completed Core (rows, as they stood)

| Guarantee | Meaning | Theorem | Hypotheses |
|---|---|---|---|
| Program correctness | transitions and invariants of a program | P-1–P-7 (C9), closed | conformance; `InitAgree` |
| Retention | the standard registry and provider programs keep what they own | R-2, V-0: properties of these programs, recorded (C12.3) | the executor runs the standard program; not a consequence of contracts R and P |
| Policy conformance | additions only from accepted requests | R-4; admin-only configuration is proved for the User–Root composition (C11.1, C11.2: `root_admin_only_configuration`, `request_provenance`); for the revised Root, R-4 with $\operatorname{Allow}_r$ gives additions only through $e_0^-$, and nothing more is claimed | conformance; for the User–Root proof, $H_{admin}$ |

## C8.4 Theorem structure (intro, as it stood)

These are the theorem groups Core proves, in the user's order, mapped to the labels above. Each holds for **every** program satisfying the named contracts (T3), under the stated composition conditions. None changes the execution semantics.

## C9. Standard Program Model (passages, as they stood)

It is not an executor type, not a new execution model and not mandatory. It carries forward the method of the earlier Entelia agent model (`entelia` branch `0.0.2-dev`, `formal/lean/Entelia/Model/Agent.lean`: `Program`, `Commit`, `Handle`, `state_follows_graph`, `Phi_restores`), but not that model's execution machinery (C9.6).

  - handlers perform no channel operation other than the read of a channel event. Effects belong to $T$, as in the earlier model.

*C9.4 Guarantees (proved, C12.1 step 1; for an executor $a$ conforming to $\mathcal B_\tau[\mathsf P]$ in a CEM run, over the history the current journal replays).* The **expansion** of a commit (step) is its path $x_0\xrightarrow{H,e_1}x_1\cdots\xrightarrow{H,e_k}x_k\xrightarrow{T}x'$ (no $T$-edge when there is no transition). The expansion of $a$'s history is the concatenation of the expansions of its commits, in journal order, from its initial state.

| | Guarantee | Statement | Source (closing review) |

*Closing review (2026-12-06).* P-1, P-2 and P-6 are Lean theorems, for every program and over every conforming run, restores included. P-3 is a Lean theorem for its structural part; deferral and P-5 are derived from the translation, DEM commit atomicity and G5, with no new execution semantics. P-4 holds by definition (`FollowsGraph`). P-7 is `history_expansion` read as recovery; progress after recovery is E12's, not claimed. The concrete run (`lean/Entelia/Core/Runs/ProgramRun.lean`) exercises P-1, P-2, P-3 and P-6 on two acquires and two commits; it contains no restore, rest, Worker change or deferred event, which rest on the general theorems.

An interrupt does not stop a running computation in place. A handler records it, and a later normal transition acts on it, as in the earlier model.

*C9.6 Not carried over from the earlier model.* CEM supplies execution, isolation, atomicity and recovery. So these are dropped:
- engine handling ($\Phi_e$, $t_H$, the measure $\mu$) and engine defaults (drop, forward to parent, resolve Failed);
- request validation by the engine (`applyReq`): replaced by LExec and the DEM commit;
- revisions against stale proposals: replaced by DEM rights;
- agent lifecycle states (Active, Stopped, Ending) as machine state: replaced by `cem.md` K7, with a program's own control states if it wants them;
- kernel commands and privileged operations.

## Part IV heading and C11 intro (as they stood)

# Part IV. Witnesses, formalization and records

## C11. Witness programs

Concrete programs that satisfy the contracts, kept with their approvals and proofs. They are one implementation each (C2.1).

## C11.1 User (internal semantics heading, as it stood)

- **Internal semantics** (a Standard Program, C9; approved 2026-12-07).

## C11.2 Root (status lines and correction, as they stood)

### C11.2 Root (the legacy instance; revised Root is an instance of C5.1)

**Superseded 2026-12-07 by C5.1**, of which Root is the initial instance. The text below is the approved legacy contract: its theorems and `BootstrapRun` keep their statements.

- **Internal semantics** (a Standard Program, C9; approved 2026-12-07).

**C11.2.1 Configuration through the User channel (approved).**

**C11.2.2 Execution paths (approved 2026-12-07, with the register correction).**

  *Correction (2026-12-07).* The earlier text said the registered endpoint is never $e_0^-$ because the request names an endpoint. That is false: $e_0^-\in O^\Lambda$, so $\mathsf{register}(n,e_0^-)$ passed the check, and $\mathsf{lookup}(n)$ would then connect any requester to the owner of $e_0^+$, the User. The condition $f\neq e_0^-$ is a restriction of Root's program only.

## C11.3 Generic Provider (status lines, as they stood)

### C11.3 Generic Provider of 2026-12-06 (superseded by C4.1)

**Superseded 2026-12-07 by C4.1 and C6.1.**

**C11.3.1 Initial capabilities (superseded with C11.3 by C4.1/C4.2; its structural half is `Provider.childHeld_owner`, its exact set V-2, `provisioning_correctness`).**

*Creation endpoints (structural, to prove; no conformance).* After the commit that creates $b$, $b$ owns exactly the endpoints the commit gave it, minus those it no longer owns at the end of the commit:

## C12. Formalization and records (whole chapter, as it stood)

The whole former C12 follows verbatim; the current `spec/core.md` C12 restates its current definitions, results, hypotheses and runs without the process material.

## C12. Formalization and records

### C12.1 Formalization (steps 1–2 done; steps 3–6 replaced by C12.2 and C12.3)

**Steps 3–6 replaced by C12.2.**

Formerly SEL13 Phase I steps 1–6; the Lean modules of C-L1–C-L7 (formerly SEL-L1–SEL-L7) are listed as they stand. Steps 7–9 (Session, the concrete Session run, Agent and Tool) are `sel.md` SEL21–SEL22.

| Order | Work |
|---|---|
| 1 | Standard Program Model (C9): $\mathsf P$, the translation $\mathcal B_\tau[\mathsf P]$ and its clauses, P-1–P-7, a concrete program with a state-preserving and a state-changing handler in a CEM run. The executors below may use it, but need not.  **C-L1 done** (`lean/Entelia/Core/`): `StandardProgram`, `Intake`, the translation `StandardProgram.Translation`, `WellFormed`, `FollowsGraph`; P-1 (`translation_agree_iff`, `translation_legal`, `translation_keeps_type`, `translation_spawns_typed`, `programs_of_wellFormed`, `keptFor_of_wellFormed`); the expansion of a commit (`commit_expansion`); P-2 and P-6 on expansions (`expansion_follows_graph`, `expansion_refines`, `expansion_preserves_invariant`). **C-L2 done** (`StandardProgram/Proofs/History.lean`): P-2 and P-6 over a run's history: every live executor of type $\tau$ in a conforming run (DEM `ConformingDEMStep` or CEM `ConformingCEMStep`) holds a state reached from an initial state by a chain of handler and transition edges, and keeps type $\tau$ (`history_expansion`, `history_expansion_cem`), hence graph conformance (`history_follows_graph`), refinement (`history_refines`) and invariant preservation (`history_preserves_invariant`); hypothesis: initial states of type $\tau$ decode to $\operatorname{Init}$ states (`InitAgree`). **C-L3 done** (`Runs/ProgramRun.lean`): a CEM run of two Standard Programs from $M_0=\{u,r\}$: `user` handles an external input and writes it on $e_0^+$ by a transition; `sm`, a two-state machine, reads `tick` and `ping` in one commit, each handled on the view after the earlier read (`tick` changes the control state, `ping` keeps it and counts to a bound). Both types are SEM types by P-1 (`programs`); S-1 (`typed_run`); `r`'s history (`r_history`), graph conformance (`r_graph`) and invariant (`r_inv`) on the run. The instance's programs are the translations, through `reindex_translation` (a translation depends on the instance only through $\ell$). Closing review: `translation_read_handled` (P-3, structural), applied on the run (`r_reads`); the sources of P-1–P-7 in C9.4. Step 1 complete; C9 closed. |
| 2 | User as a Standard Program: retention, program-level provenance (C11.1). **C-L4 done** (`Core/Bootstrap.lean`, `Bootstrap/Proofs/User.lean`): `userProgram`, `user_wellFormed` (P-1), `user_channel_event`, `user_external_event`, `user_intake_items`, `user_write_request`, `user_provenance` (program-level provenance), `user_keeps_e0`, `user_retention` (from `registry_entries_owned` with the constant entry $e_0^+$, restores included) |
| 3 | Root as a Standard Program: configuration through $e_0^-$, the register path with $\operatorname{RegisterAllowed}$, the name rule; ownership consistency, the configuration endpoint, discovery (C11.2). Then the User–Root composition (admin-only configuration, request provenance, recovery) and a concrete run with Create, Register and Lookup, including a configuration request through a non-administrative endpoint and $\mathsf{register}(n,e_0^-)$, both refused. **C-L5 done** (`Bootstrap/Proofs/Root.lean`, `Bootstrap/Proofs/RootRun.lean`): `rootProgram` with `RegisterAllowed`, `UserRootParams.root_wellFormed` (P-1), `root_admin_only_configuration` and `root_transition_entries` (admin-only configuration, program level), `root_keeps_held`, `root_ownership_consistency` (ownership consistency and Root keeps $e_0^-$, from `registry_entries_owned` with the entry relation `RootHolds`), `root_handler_names_nodup`, `root_transition_names_nodup`, `root_discovery` (CEM's `lookup_connects_requester` with an intake in front). **C-L6 done** (`Bootstrap/Proofs/UserRoot.lean`): the composition, for a CEM run in which User and Root conform with canonical names (`UserRootStep`), restores included: the User never ends and owns $e_0^+$ (`user_no_term`, `user_live_retains_e0`); Root's entries are endpoints it owns, Root keeps $e_0^-$, and $e_0^-$ is never an entry (`root_configuration_endpoint`: the administrative configuration endpoint itself is never registered; on the create path by freshness, on the register path by $f\neq e_0^-$); every write at $e_0^+$ in the history is by a User commit that is a step of $\mathcal B_{User}$, realized by that record from a view whose data is the User's data just before it in the history (`e0_writes_by_user`; review fix 2026-12-07: the view is tied to the right the commit used, through the DEM simulation invariant); request provenance (`request_provenance`): in the free payload monoid, every message occurrence read from $e_0^+$'s payload in a prefix of the history was written at $e_0^+$ in that prefix by such a commit, as the request of an item in the User's state or of an external event of the commit (structural: retention and G5; program level: `user_provenance`; $H_{admin}$ external); name uniqueness over a run (`root_names_unique`, P-6). **C-L7 done** (`Core/Runs/BootstrapRun.lean`): a concrete CEM run of User, Root and a service Root creates (three Standard Programs, SEM types by P-1), 13 steps: the User takes in `create(7,1)`, `lookup(7)` and `register(9, e₀⁻)` and writes them on $e_0^+$; Root creates the service and records $(7,e_1^+)$ (Create, `created`), refusing `register(9, e₀⁻)`; Root connects the User to the service (Lookup, `connected`, `discovery_run`); the service writes `create(8,1)` on $e_1^-$; the User reacquires and takes the register path for $f^+$; Root reacquires, records $(10,g^+)$ (Register) and refuses `create(8,1)` read through $e_1^+$. On the run: S-1 (`typed_run`), retention (`user_retention_run`), the configuration endpoint (`configuration_endpoint_run`), name uniqueness (`names_run`), request provenance for `register(10, g⁺)` (`provenance_run`); the negative cases as handler facts (`refuse_register_e0n`: every edge for `register(n, e₀⁻)` keeps Root's state; `refuse_nonadmin`: every edge for `create(n,k)` through $p\neq e_0^-$ keeps it) and on the run (`refusals_run`, `final_root`) |
| 4 | Generic Provider with $\operatorname{Prov}$ as a parameter (C11.3) |
| 5 | Creation endpoints; $O'_b$ for a finite $G$ (C11.3.1) |
| 6 | Registration consistency for registries created at run time ($D_{SP}$) |

Lean work starts only after this specification is approved (design rule 3).

**Open points and removed features.**

**Open:**
1. **Registries created at run time.** *Closed 2026-12-07:* R-1 (`registration_consistency`), applied in Run B. CEM proves registration consistency for a registry of $M_0$. $D_{SP}$ belongs to an executor created at run time, so the theorem must extend: the invariant at creation, kept by its own commits and others', with its scope limited after a restore to before the creation. It uses the existing creation identities and ownership facts.

**Removed under design rule 0** (no established requirement):
- *Root policy table, policy order, `assign` protocol and attenuation chain.* Authorization is external.
- *Per-name discovery restriction at Root.* Separate registries give it by composition.
- *Endpoint labels, capability provenance and a general authority-preservation theorem.* Isolation is proved for the programs of a composition, not as a general model.
- *Request–answer correlation keys as a Core scheme* (C3.2).
- *List* in Root's protocol.
- *A non-transferability guarantee for endpoints.*

### C12.2 Formalization plan of the Generic Registry and Provider

*Superseded by C12.3. Its scenario table is superseded by the final completion scope (C12.3, Runs A–E). Scenarios not run are covered by the general theorems.*

1. $\mathsf{Registry}[\operatorname{Allow},\operatorname{Prov},\mathrm{Res}]$ as a Standard Program, with the revised Root as its instance. Every existing Root, User–Root and `BootstrapRun` theorem is kept with its statement (the legacy instance).
2. R-1 for registries created at run time; R-2 and R-3.
3. R-4 and R-5; then R-6.
4. The Generic Provider with finite $G$, handover and refusal; V-0–V-2.
5. The environment clause, E3 delivery and the child's handler; EnvironmentAccess 1–3 with inheritance.
6. A concrete Core run without SEL, from the bootstrap $\{u,r_0\}$:

| Scenario | Shows |
|---|---|
| $u$ has $r_0$ create a provider $P$ | bootstrap, E1 |
| $r_0$ creates a registry $R_1$ with RegistryRef $\mathsf{Self}$ | dynamic, independent environment (E0) |
| $R_1$ registers $P$, obtained through $r_0$ | provider sharing |
| a client $A$ of $r_0$ obtains $B_0$ from $P$ in environment $r_0$ | ordinary provisioning, E3 |
| $R_1$ obtains $B$ from $P$ in environment $R_1$ | fixed point (C6.3) |
| $B$, a non-registry executor, obtains $C$ from $P$ and delivers its own environment | recursive E3; $C$ uses $R_1$ |
| $P$ refuses one request | refusal, no ownership change |
| the same name registered in $r_0$ and $R_1$ | local names |
| a Worker is replaced | state is kept |
| restores to prefixes before and after $R_1$'s creation | recovery of dynamic registries and environments |
| a registry created with a non-empty initial table | $\operatorname{RInit}$ beyond the empty table |
| restores to prefixes with $B$ pending, delivered (owning $d$) and ready | the four facts of C6.1 restored exactly |
| $R_1$, a registry using $r_0$, frames its child in itself | framing |

Additions to the plan (2026-12-07, no new definition):
- **Step 0, Core runs on CEM.** A run conforming for Core's programs is a CEM run (the conformance only restricts commit labels of named executors). Every guarantee is stated for an arbitrary instance and set of types and assumes nothing of other executors, so adding developer programs keeps it (open extensibility).
- **The composition unit as one theorem** (C6.4): after the bind, provisioning, handover, delivery and acceptance commits, under H1–H3 and the retention hypotheses, $B$ was created with its typed initial state, $A$ holds a channel to $B$, and $B$ has persistent access to $R$. "$B$ is live" needs the hypothesis that $B$ has not ended (K7).
- **Recursive composition:** $\mathsf{reg}(A_i)=R$ along a finite chain of standard provisioning, by induction.
- C12.3 replaces steps 1–6 above (C2–C6 approved 2026-12-07).

Then the Core closing review and the four gates. SEL formalization starts only after Core is approved and closed.

### C12.3 Formalization plan of the contracts (current)

1. Core runs on CEM; open extensibility.
2. Executor contracts as predicates on local executions and on an executor's history in the replayed journal: X1, R, P. Run theorems for **every** conforming executor, generalizing `registry_entries_owned` to executors created at run time.
3. **Witnesses:** revised Standard Programs (answers, cleanup) proved to satisfy the contracts. Legacy `rootProgram`, `userProgram` and `BootstrapRun` are unchanged.
4. Environment theorems with exact hypotheses; inheritance by induction; reconfiguration and decomposition.
5. **Realization runs** A–E (final scope, approved 2026-12-07): contract conformance and construction (A, B), system composition (C), registry and provider roles in one executor (D), external provisioning and independent decomposition (E).
6. Closing review and the four gates.

**Statements after the X1 simplification of 2026-12-07** (Lean, `Contract/Statements.lean`): R-1, R-4 (`additions_accepted`, proved), the R-4 shape of X1 (`answer_accepted`, proved), R-5/R-5′, V-1/V-2 (`ProvisioningCorrectness`, with SEM typed initialization), V-2′, X4.1, X4.2 (`persistent_access_of_retention`, proved), X4.3, C6.4 steps 2–5 (`CompositionUnit`) and steps 1–5 (`SystemComposition`). `RequestResultAssociation` and `ResultHandover` are removed.

**childHeld correspondence, proved 2026-12-07** (`Contract/Proofs/ChildHeld.lean`): in a CEM commit with canonical names whose step $i$ spawns with spawn end $q$, the child $b$ is new, owns $\bar q$, and owns after the commit exactly `Provider.childHeld q i lw` (`Provider.childHeld_owner`, from `Provider.childFold_owner` along the realization). This is the ownership part of V-2: the contract's exactness, stated over `childHeld`, is exactness over actual ownership, under legality and CanonicalNames only.

**V-1/V-2 proved 2026-12-07** (`Contract/Proofs/Provisioning.lean`, `provisioning_correctness`): three facts derived separately: the child's data allowed by $\operatorname{Prov}$ (contract P), a typed initial state (SEM clause 4 for the provider's type, `ChildrenTypedFor`), and the child new, with that data, owning exactly $\{\bar q\}\cup\{f_k\}\cup\{h\}$ (`Provider.spawned_child` and P's exactness). No hypothesis beyond the statement's.

**V-2′ proved 2026-12-07** (`Contract/Proofs/Counterparts.lean`, `child_counterparts`), with the no-later-move condition on $g$ after its transfer (see V-2′ above).

**R-5/R-5′ proved 2026-12-07** (`Contract/Proofs/Discovery.lean`, `discovery_correctness`), as stated: the lookup's only moving effect step is the transfer of $g$.

**X4.1 proved 2026-12-07** (`Contract/Proofs/EnvironmentDelivery.lean`, `environment_delivery_correctness`). The registry part is C6.2's statement, as stated. The Lean statement's second part, that the owner of $\bar g$ at the commit receives $d$, now assumes that nothing in the delivery commit moves $\bar g$ (the part of H3 this commit needs): if $A$ itself held $\bar g$, it could transfer it away before transferring $d$ (review correction 2026-12-07).

**X4.3 proved 2026-12-07** (`Contract/Proofs/ObservedOwnership.lean`, `observed_ownership`), from the DEM simulation invariant (`ViewRelated`, D-4); its CanonicalNames hypothesis is not used.

**R-1 proved 2026-12-07** (`Contract/Proofs/Registration.lean`, `registration_consistency`), as stated, for a registry of $M_0$ or created at run time: the CEM invariant (`RegistrationInvariant`) with two added facts, that every commit of the registry is in its retained history right after it, and that a registry created by another executor's commit has an empty retained history there (a retained commit sits no lower in the journal than the record that created its identity).

**C6.4 steps 2–5 proved 2026-12-07** (`Contract/Proofs/CompositionUnit.lean`, `composition_unit`), as stated, with no new hypothesis. The child's data and the two ends of $g$ come from V-1 and the hypotheses; persistent access from X4.2. The one derived fact is that the `env` occurrence $B$ accepts is $\mathsf{env}(d)$. It is G5 provenance with multiset occurrences and no message identities, over the journal of the state $B$'s commit starts from:
- the journal starts with the journal right after the provisioning commit, because $B$, created there, exists until the acceptance (H3), so no restore goes below that record;
- in the provisioning commit, $g$'s channel is new at the dup that allocates it, and the later steps write no `env` occurrence on $g$ (H2);
- a later retained record that writes at $g$ is a commit of $A$, because $A$ holds $g$ at every commit boundary (H1) and an actor writes only through endpoints it owns. That commit is in $A$'s history retained at the acceptance, at the same journal position, so H2 or the delivery's single $\mathsf{env}(d)$ applies;
- in $B$'s commit, the steps before the read write nothing at $g$.

Restored records are never sources, and no final history is used for an earlier observation.

**Message provenance (formerly X-1, layer 1) proved 2026-12-07** (`Contract/Proofs/Origin.lean`). A consequence of the CEM, kept apart; Core's theorems do not use it:
- `originFrom_of_run`: every record of the journal at $t$, from the journal at $t_0$ on, that writes occurrences of $\mu$ at $p$ is the record of a commit of its own executor made in $[t_0,t)$. That commit is still in the executor's history retained at $t$, at the same journal position, and its local steps write occurrences of $\mu$ through $p$;
- `payload_from_prefix`: when the journal at $t$ extends the journal at $t_0$, the payload at $p$ is bounded by the payload at $t_0$ plus what the later records wrote;
- `journal_provenance`: the combination of the two, giving the actual writer of an occurrence new since $t_0$;
- `write_owner` (attribution): a write through $p$ is by the owner of $p$ at the commit's start.

**X1 simplified and C6.4 steps 1–5 proved 2026-12-07** (`Contract/Proofs/SystemComposition.lean`, `system_composition`). The narrowed X1 is approved (C3.4). The composition theorem, corrected after review the same day so that discovery feeds provisioning, **approved 2026-12-07 (commit 2e216f0)**, with the abstract Core contract formalization within its stated scope. The temporal order and the retention of $g_L$ are composition hypotheses, sufficient conditions of this theorem, not execution restrictions: a lookup and a provisioning in one commit stay legal. The Registry's `injective` and `disjoint` stay, specific to contract R, not a general request–answer mechanism. Next: the witness programs, their conformance proofs, and the realization runs (C12.3 steps 3 and 5).
- the registry's and the provider's effect commits are found from their own ok-answers in their histories retained at the observation points $j_L$ and $j_P$ (X1), with the accepted reads ($\operatorname{Allow}$, $\operatorname{Accepts}$) in the conclusion;
- R-5/R-5′ give the requester $g_L$ and the service $\bar g_L$ at the lookup commit $j_R<j_L$;
- **the access discovery gave is what provisioning uses**: the provisioning commit $j_2$ comes at or after $j_L$ (a temporal-order composition condition), so $j_R<j_2$; the requester keeps $g_L$ up to $j_P$ (retention), so it holds $g_L$ at $j_2$, and V-2′ then gives it $g$. The conclusion states $j_R<j_L\le j_2<j_P$ and $A$'s ownership of $g_L$ at $j_2$;
- V-1, V-2 give the child and its data (allowed by $\operatorname{Prov}$, typed); X4.1 the delivered endpoints; `composition_unit` the rest;
- the child is $B$ by retention of $h=\bar g$, and it is not $A$: its identity is allocated by the provisioning commit, and $A$'s exists before it. So $A$'s delivery commit cannot transfer $\bar g$ (`transfer_by_owner`), and the delivery-undisturbed condition excludes closing its channel.

Why the order is a hypothesis and not derived: in the lookup commit itself, a registry that is also the provider may transfer $g$ over $\bar g_L$ before it hands $g_L$ to the requester, and $g$ then does not reach the requester. Freshness (G3, `prescribed_names_fresh`, `allocationOccurrence_unique`) shows $g_L$'s channel is new at $j_R$, but it cannot exclude this same-commit case, so the order is a composition condition; with it no freshness argument and no `InitialNames` is needed (`RunHypotheses` is unchanged).

Composition conditions, each on one party: `LookupConditions` (on every registry commit executing the lookup: the requester holds $c$, PeerRetained for the looked-up entries, the no-later-move condition of R-5); `ProvisioningConditions` (on every provider commit executing the request: at or after $j_L$, E3 with $\mathsf{Pending}(h)$, no `env` occurrence on $g$, the no-later-move conditions of V-2′); retention of $g_L$ by $A$ to $j_P$. No message provenance is used, and `Origin.lean` is no longer in Core's import graph: it is imported only by the root module, and its structural lemma `path_actor` moved to `CompositionUnit.lean`. New lemmas: `retained_commitsAt`, `ownerIs_unique`, `transfer_by_owner`.

**Witness stage, step 1: retained histories are linked, proved 2026-12-07** (`Contract/Proofs/Linked.lean`, `retained_linked`). Infrastructure for the witness conformance proofs, no new definition in the model: in a Core run, the retained history of every executor at every prefix of the run, restores included, starts from the executor's creation data, and each commit starts from the data the previous one ended with. A witness's contract is then a property of the chain of its own commits (its own state carried from commit to commit), and a conformance proof reduces to a statement about such chains. Proof: an invariant over every prefix of the journal, the data an executor has in its replay being where its commits below that prefix end; a commit appends an entry that starts from the right's view (D-4) and ends with the data after it (D-V2); a restore keeps a prefix of the history (journal positions increase along it).

**Witness stage, step 2: the Generic Provider witness with $G=\emptyset$, proved 2026-12-07** (`Witness/GenericProvider.lean`). A staged witness, not a narrowing of C4.1 or contract P: the general finite $G$, external provisioning and the environment cases stay in the specification, and the witness is extended to arbitrary finite $G$ (with a non-empty-$G$ realization run) before the closing review. The witness is a Standard Program (C9), not a new request-processing abstraction. Its implementation choices, approved 2026-12-07 and not Core requirements: one request per read step; acceptance at intake (the handler queues $(m,\rho)$ only if $m$ is a provisioning request accepted by the policy on the view at its read, otherwise it ignores the message); one job per transition, first in first out; eligibility at execution (the head job is executed only if $\rho$ is the provider's on the transition's view and $\operatorname{Prov}$ allows the child's data with $G=\emptyset$; otherwise it is refused with a written refusal or dropped); the ok-answer in the same commit as its effects: spawn, dup across the spawn end, transfer of the new end over $\rho$ (the handover), write of $\mathsf{ok}[g]$ through $\rho$. The queue and its history invariant are local to the witness (`JobsRead`, `jobsRead_invariant`: every queued job was read in an earlier commit through its endpoint and accepted on the view at that read).
- `GenericProvider.satisfies_contract`: on a linked history of the witness's commits from an empty queue, contract P holds (`Provider.Contract`): every ok-answer has the accepted read of its request no later and, in its own commit, the effect of C4.2 with the spawn, the handover dup and transfer, the environment clause from $\operatorname{Prov}$'s premise, the exact step set, and the child holding exactly $\bar q$ and $h$ (`provisioning_effect`; the requester's end is on another channel by local legality, `provisioningSteps_fresh`).
- `GenericProvider.satisfies_contract_throughout`: along a Core run, for an executor whose commits follow the witness (conformance, the Worker contract of SEM S3, stated on its retained histories) and whose creation data decode to an empty queue, contract P holds of its retained history at every prefix, restores included (from `retained_linked`).
- Hypotheses, each on the parameters: the witness's answer messages are the protocol's `ok` and `refused` answers (`ProtocolAnswers`), the protocol keeps `Stop` out of the requests (X2), and the queue encoding decodes (C9 well-formedness clause 1). Nothing is assumed of the requester or of other executors.
- Next: the extension to finite $G$, and the C12 realization runs, where the witnesses' well-formedness as SEM programs (C9 clauses 2–4) is checked on a concrete instance.

**Witness stage, step 3: the Generic Registry witness, proved 2026-12-07** (`Witness/GenericRegistry.lean`). A Standard Program (C9) for C5.1 with Create, Register, Unregister and Lookup, using the same approved implementation choices as the provider witness: one request per read step; acceptance at intake (a registry request accepted by $\operatorname{Allow}$ on the view at its read is queued as a job $(m,\rho,s)$ with its sequence number $s$, anything else is ignored); one job per transition, first in first out; conditions checked at execution on the transition's view (Create: $n\notin\operatorname{dom}D$, a spawn end not in $\mathrm{Res}$, $\operatorname{Prov}$ with E0 or E1; Register: $f\in O^\Lambda$, $f\notin\mathrm{Res}$, $n\notin\operatorname{dom}D$; Lookup: $D(n)=q$ with $q,\rho\in O^\Lambda$); the ok-answer in the same commit as its effects; refusal or dropping of jobs. $\mathrm{Res}$ is a list in the state that this witness never changes. The witness does not accept ordinary provisioning (its provider part is used by Create only). The queue, the sequence numbers and their invariants are local to the witness. The Create check "the spawn end is not in $\mathrm{Res}$" is how this program keeps $\operatorname{ran}(D)\cap\mathrm{Res}=\varnothing$ (C5.1: every edge keeps it); it is a condition of the witness, not of the contract.
- `GenericRegistry.satisfies_contract`: on a linked history of the witness's commits from a state with an empty queue, contract R holds (`Registry.Contract`): consistency in every commit (`consistent`), the addition assignment (`addition_assignment`), X1 with fresh-binding lookup and the committed-table effects of Create, Register and Unregister (`answers_grounded`), and X2.
- The addition assignment is computed from the history, with no choice principle: an adding commit takes a head job (`headJob`, from its decoded state and its intake), and the request occurrence is the first *queue read* of that job no later than the commit (`isQueueRead`, decidable: a read whose handler took the decoded counter from $s$ to $s+1$ with the job last in the queue). Soundness of a queue read (`isQueueRead_sound`) gives the read, its message and $\operatorname{Allow}$ on the view at the read. Injectivity: one occurrence is the queue read of one job (`isQueueRead_unique`), and two adding commits take different jobs, because every commit that adds takes a head job below the watermark of every later commit (`queueInvariant`, `head_above`). Disjointness holds because a commit of the witness adds entries of one name at most (`adds_unique_name`).
- `GenericRegistry.satisfies_contract_throughout`: along a Core run, for an executor whose commits follow the witness and whose creation data decode to a state with an empty queue, contract R holds of its retained history at every prefix, restores included.
- Hypotheses, each on the parameters: the answer messages are the protocol's `ok` and `refused` answers (`ProtocolAnswers`), X2 for the role's requests, the encoding decodes (C9 well-formedness clause 1), the role's interpretations read the decoded state (`InterpretsState`: $\operatorname{ent}$ is the table's first binding, $\mathrm{Res}$ the reserved list), and the message type is inhabited (the addition assignment is a total function on every name and commit).

**Approved 2026-12-07 (e4324b1, 01ebef6).** The provider and registry witnesses and their conformance theorems are approved, with every reported implementation choice and theorem condition: the Create check that the spawn end is not reserved, the fixed reserved list, the FIFO queue and sequence numbers, the addition assignment computed by a search of the history, `ProtocolAnswers`, X2, `dec_enc`, `InterpretsState`, `Inhabited Msg` (a technical condition of Lean's total functions, not a semantic restriction), and the empty initial queue. These are local witness choices, not general Core requirements; the sequence numbers are the registry program's own state, not a Core request identifier. The registry restricted to Create, Register, Unregister and Lookup is a valid staged witness; C5.1 is not narrowed to match it. Before the closing review, the remaining approved functionality is covered by extensions or separate conforming witnesses: arbitrary finite access grants with a non-empty-$G$ run; externally initiated provisioning; composition of the registry and ordinary provider roles; non-empty initial registry tables; environment acceptance, resource return, cleanup and lifecycle. `Rest := True` establishes no progress guarantee; extensions keep E12's rest and external-waiting semantics.

**Witness stage, step 4: finite access grants, proved 2026-12-07** (`Witness/GenericProvider.lean`, extending step 2). The provisioning transition takes a finite list $gs$ of access grants $(k,f,\sigma)$ with $k$ owned by the provider on the transition's view, alongside $\rho$; $\operatorname{Prov}$ is asked for the list of the $k$ and the environment clause receives the granted ends. The fragment is the comp step that records the child's data, the spawn, then for each grant `duplicate k f σ` and `transfer ⟨f,σ⟩ q` across the spawn end $q$ (`grantSteps`), then the handover and the answer as before (`handoverSteps`). Every other choice of step 2 is kept; $G=\emptyset$ is the case $gs=[]$.
- `provisioning_effect`: the provisioning commit gives the C4.2 effect with the grants `accessGrants`, the step set (the spawn, each grant's dup and transfer, the handover's dup and transfer) and the child holding exactly its spawn end's dual, the granted ends and the handover end (`childFold_grantSteps`, `childFold_handoverSteps`).
- `provisioningSteps_fresh`: from the local legality of the fragment, the child's channel, the grants' channels and the handover channel are fresh, so they differ from $\rho$'s and every owned endpoint's channel (`grantSteps_keep_owned`).
- `answers_grounded`, `GenericProvider.satisfies_contract` and `GenericProvider.satisfies_contract_throughout` hold unchanged in statement; their hypotheses are unchanged.
- Not covered by this witness at this step: externally initiated provisioning (added by witness extension 2, stage 1); a non-empty-$G$ run comes with the C12 realization runs.

**Approved 2026-12-07 (a66b224).** The finite access-grant extension is approved; the existing contracts and the general finite-$G$ specification are kept. Run A approved as proposed, with the concrete `cli` and `child` programs (witness choices, not Core concepts), and three clarifications: Run A establishes construction from the bootstrap, typed Standard Program validity, discovery followed by provisioning, exact initial capabilities with non-empty $G$, successful and refused requests, and actual use of the granted capability; `system_composition` is not forced into Run A (its hypotheses include E3 delivery, environment acceptance and persistent access) and is demonstrated in a later run that naturally contains those operations; a type with no RegistryRef is not E0 (E0 is `Self` for an independent registry). The realization runs are split into several runs.

**Realization run A, proved 2026-12-07** (`Core/Runs/Provisioning.lean`). A concrete CEM instance with five types, all Standard Programs: the approved User (C11.1, `UserRootParams.userProgram`, only its User part used), Root as the Generic Registry witness, the Generic Provider witness, and two scripted programs that exist only to exercise the run, a client and the provisioned child. Witness choices of the instance: the witnesses' queues are encoded as message chains (so that equality of messages stays decidable); Root's `Allow` admits Create, Register and Unregister only through $e_0^-$ and Lookup through any endpoint; Root's Create `Prov` allows a provider or a client; the provider accepts every provisioning request at intake and its `Prov` allows the child only for `prov(1)`, with any access grants. Environment interpretation: registry data has RegistryRef `Self` (E0, an independent registry); every other type has none, for which the clause is void (not E0).
- The run (21 CEM steps from $M_0=\{u,r\}$, one channel, $e_0^-$ reserved, Root's table empty): $u$ writes `create(1,1)` and `create(2,2)`; Root reads both and creates the provider and the client (two commits, each spawn end kept and registered); the client writes `lookup(1)`; Root answers it by fresh binding ($g^+$ to the client, $g^-$ to the provider); the client writes `prov(1)` and `prov(0)` through $g^+$; the provider reads both and provisions the child for `prov(1)` with one access grant, a dup across $e_1^-$ (its endpoint to Root) whose new end goes to the child, hands $f_5^+$ to the client and answers `ok [f₅⁺]`; it refuses `prov(0)` with a written refusal; the child writes `lookup(2)` through its granted end $f_4^+$; Root reads it through $f_4^-$ and answers it, giving the child an endpoint to the client. Releases and reacquisitions let Root, the client and the provider observe arrivals.
- P-1 (`programs`) from the well-formedness of each program; S-1 on the run (`typed_run`).
- The run as a Core run (`coreRun`), and the witnesses' contracts on it: contract P for the provider (`provider_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout`) and contract R for Root (`registry_satisfies_contract_throughout`, from `GenericRegistry.satisfies_contract_throughout`), at every prefix.
- V-1/V-2 with non-empty $G$, exactly (`child_exact`, from `provisioning_correctness` with the effect from `provisioning_effect`): right after the provisioning commit the child owns exactly $e_3^-$, $f_4^+$ and $f_5^-$; their peers are held by the provider, Root and the client (`provisioned`).
- Use of the granted capability: Root's right holds $f_4^-$ with the child's request on it (`arrived4`), and Root's answer connects the child to the client (`child_connected`). Both answers reach the client (`answered`).
- Generic lemmas added for the witnesses, without changing any contract: well-formedness of each witness as an SEM program when its policies read only what a Worker observes and `Prov` allows only typed initial data (`GenericProvider.wellFormed`, `GenericRegistry.wellFormed`, with `Observable`); conformance throughout a trace from conformance of each commit (`satisfiedThroughout_of_commits`); creation data stable along a trace with no restore (`stateFrom_journal_prefix`, `creData_prefix`).
- Not in Run A: E3 delivery, environment acceptance and `system_composition`; restores; external provisioning; non-empty initial tables; Stop; decomposition; cleanup. These belong to later realization runs.
- Directly computed on the concrete run, not applications of the general theorems: `created`, `discovered` (the fresh binding is shown by computing ownership, not by `discovery_correctness`), `provisioned`, `answered`, `arrived1`–`arrived4`, `child_connected`. Applications of the general theorems: `programs` (P-1), `typed_run` (S-1), `provider_satisfies_contract_throughout`, `registry_satisfies_contract_throughout`, `child_exact` (`provisioning_correctness`). The scripted client writes its requests through owned endpoints chosen by its script; it does not read the lookup answer to choose them.

**Approved 2026-12-07 (f6a9f02).** Run A is approved. `Observable` and the typed-initialization condition are approved as sufficient conditions for the validity of these Standard Program witnesses, consistent with observational equivalence and C9; they are not added to the general role contracts and Local View semantics is unchanged. The concrete message encoding and the unused `UserRootParams` fields are acceptable implementation choices. Order: Run B, Run C, then the witness extensions. In Run C a requester actually reads the lookup and provisioning answers, records the returned endpoints and uses them in later operations; `system_composition` is instantiated there, with E3 delivery and acceptance. A provider creating a registry is distinct from one executor implementing both the registry and an ordinary provider role; both are covered before Core closes. Records distinguish properties computed directly on a concrete run from applications of the general theorems.

**Realization run B, proved 2026-12-07** (`Core/Runs/RuntimeRegistry.lean`). A registry created at run time by an ordinary provider, with a non-empty initial table, and a restore with a Worker replacement. The instance has run A's five types; two programs differ, both witness choices: the provider's `Prov` allows, for `prov(2)` only, registry data whose table has one entry and nothing reserved (with any access grants), and the scripted client writes `lookup(1)`, `prov(2)` and `lookup(7)` through owned endpoints chosen by its script. The created registry $Q$ is an executor of the registry type, with the registry witness and Root's role (it serves Lookup; configuration is accepted only through $e_0^-$, which $Q$ does not hold). Its RegistryRef is `Self` (E0, an independent registry).
- The run (24 CEM transitions from $M_0$): run A's first twelve (Root creates the provider and the client; the client discovers the provider); the client writes `prov(2)` through $g^+$; the provider provisions $Q$ with the initial table $\{7\mapsto f_4^+\}$ and one access grant, a dup across $e_1^-$ whose new end $f_4^+$ goes to $Q$ (the entry names $f_4^+$ by its canonical name, fixed by the provider's right); it hands $f_5^+$ to the client and answers `ok [f₅⁺]`; the client writes `lookup(7)` through $f_5^+$; $Q$ answers it by fresh binding across its entry ($h_1^+$ to the client, $h_1^-$ to Root); a restore to the journal prefix before $Q$'s commit ends every right and drops that commit; another Worker acquires $Q$ under a new right and answers again with new canonical names $h_2$; the client acquires and holds $h_2^+$.
- Applications of the general theorems: P-1 (`programs`); S-1 after the restore (`typed_run`); contract P for the provider (`provider_satisfies_contract_throughout`), contract R for Root (`registry_satisfies_contract_throughout`) and for $Q$ (`registry_Q_satisfies_contract_throughout`), at every prefix, across the restore (from `GenericProvider.satisfies_contract_throughout` and `GenericRegistry.satisfies_contract_throughout`, with creation data stable across the restore, `creData_constant`); V-1/V-2 for a registry child, exactly (`registry_child_exact`, `provisioning_correctness`): $Q$'s data was allowed by `Prov`, is a typed initial state, and $Q$ owns exactly $e_3^-$, $f_4^+$ and $f_5^-$; R-1 for a registry created at run time (`registration_consistency_Q`, `registration_consistency`), whose initial-data hypothesis is checked exactly where $Q$'s retained history is empty: from its creation to its first commit, and again after the restore (`Q_initial_owned`); R-5 for the lookup after the restore (`discovered_Q`, `discovery_correctness`): the client holds $h_2^+$ and Root, the counterpart of $Q$'s initial entry, holds $h_2^-$, with $h_2$ new.
- Directly computed on the run: `registry_created`, `answered`, `bound_before_restore`, `restored` (after the restore $Q$ has its initial table and owns its entry, the client's `lookup(7)` is unread again, $h_1$ does not exist, no right is held), `found`.
- Run A's conformance proofs of the User and Root are reused through `reindex_translation` (the two instances have the same `ℓ`); no definition or contract changed.
- Not in Run B: one executor implementing both a registry and an ordinary provider role (distinct from a provider creating a registry); a requester that reads answers and uses the returned endpoints, E3 delivery, acceptance and `system_composition` (Run C); external provisioning; Stop; decomposition; cleanup and return.

**Realization run C, proved 2026-12-07** (`Core/Runs/Composition.lean`). The whole composition of C6.4 on a concrete run, with a requester that reads the lookup and provisioning answers, records the returned endpoints and uses them; `system_composition` is applied to it. Five types, all Standard Programs: the User (C11.1), Root as the Generic Registry witness, the Generic Provider witness, and two concrete programs, the requester $A$ and the child $B$ (witness choices, not Core concepts):
- $A$'s data carries a RegistryRef `Endpoint(r)` and the list of endpoints it has recorded. Its intake reads any single message; an `ok [n]` answer to the request it is waiting for (`lookup(1)` in phase 1, `prov(1)` in phase 3) records $n$ and advances the phase. Its transitions: `lookup(1)` through $r$; `prov(1)` through the endpoint recorded from the lookup answer; E3 delivery by inheritance through the endpoint recorded from the provisioning answer (a dup across $r$, the transfer of the new end over the recorded endpoint, one `env` message carrying it).
- $B$'s data carries a RegistryRef and a flag. Its intake turns `Pending(h)` into `Endpoint(d)` when it reads `env(d)` through $h$; its one transition writes `lookup(1)` through its `Endpoint(d)`.
- Root's `Prov` allows, through Create only, a provider (kind 1) or a requester whose RegistryRef is an endpoint (kind 2, E1: Root creates $A$ with `Endpoint(e₂⁻)`, the far end of its spawn end, whose other end it keeps). The provider's `Prov` allows, for `prov(1)` only, a child with RegistryRef `Pending(h)` (E3). Environment interpretation: registry data has `Self` (E0); $A$'s and $B$'s data carry their RegistryRef; the User's and the provider's data have none (not E0).
- The run (20 CEM transitions from $M_0$): `u` writes `create(1,1)` and `create(2,2)` on $e_0^+$; Root creates $P$ (entry $1\mapsto e_1^+$) and $A$ (entry $2\mapsto e_2^+$, RegistryRef `Endpoint(e₂⁻)`); $A$ writes `lookup(1)` through $e_2^-$; Root answers by fresh binding across $e_1^+$ ($g^+$ to $A$, $g^-$ to $P$, `ok [g⁺]` on $e_2^+$); $A$ reads the answer, records $g^+$ and writes `prov(1)` through it; $P$ provisions $B$ with `Pending(f₅⁻)`, hands $f_5^+$ to $A$ over $g^-$ and answers `ok [f₅⁺]`; $A$ reads the answer, records $f_5^+$, duplicates across $e_2^-$, transfers the new end $d^+$ over $f_5^+$ (Root receives $d^-$) and writes `env(d⁺)` on $f_5^+$; $B$ reads `env(d⁺)` through $f_5^-$, records `Endpoint(d⁺)` and writes `lookup(1)` through $d^+$, which reaches Root.
- Applications of the general theorems: P-1 (`programs`); S-1 at the end of the run (`typed_run`, `type_stability_in`); contract P for the provider and contract R for Root at every prefix (`provider_satisfies_contract_throughout`, `registry_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout` and `GenericRegistry.satisfies_contract_throughout`); C6.4 steps 1–5 (`composed`, `system_composition`). The result, at the run's observation points ($j_L = 10$, $j_P = 15$, delivery at 17, acceptance at 19, $j = 20$): an accepted lookup executed before 10 connects $A$ and $P$ by the new channel $g$; a request through $g^-$ accepted by $P$ and executed between 10 and 15, while $A$ holds $g^+$, creates $B$ with data allowed by `Prov` and typed (S-2); at 20, $A$ holds $f_5^+$, $B$ holds $f_5^-$, and $B$ has persistent access to Root through $d^+$.
- The hypotheses of `system_composition` are checked on the run, not assumed: canonical names for every commit (`canonicalNames_all`); the ok-answers in the histories retained at 10 and 15, computed by evaluation (`histR10`, `histP15`); the lookup conditions (`lookup_conditions`: $A$ holds $e_2^-$ and $P$ holds $e_1^-$ at the lookup commit, and only the transfer of $g^+$ moves an endpoint, `movesR3`); the provisioning conditions (`provisioning_conditions`: at 14 ≥ 10, `Pending(f₅⁻)`, no `env` on $f_5^+$, only the handover transfer moves an endpoint, `movesP1`); the provider's commits conform to its type (`provider_conforms_each_commit`); retention of $g^+$, $f_5^+$, $f_5^-$, $d^-$, $d^+$ from their allocation (`keptByHolder_gp`, `keptByHolder_f5p`, `keptByHolder_f5n`, `keptByHolder_ddn`, `keptByHolder_ddp`, from `keptByHolder_of`); the delivery and its no-later-move condition (`delivery`, `undisturbed`); no other `env` on $f_5^+$ in $A$'s other commits (`noEnvironmentMessage_other_commits_A`, on `histA20`); $B$'s acceptance contract on its retained history at every prefix (`child_acceptance_throughout`, `child_accepts_environment`); $B$'s RegistryRef kept from its acceptance (`registryRef_kept`).
- Directly computed on the run: `created`, `arrivedL` (the lookup answer reaches $A$ on $e_2^-$), `arrivedP` (`prov(1)` reaches $P$ on $g^-$), `provisioned`, `arrivedA` (the provisioning answer reaches $A$ on $g^+$), `delivered`, `used` ($B$'s RegistryRef is `Endpoint(d⁺)`, it holds $d^+$, Root holds $d^-$, and $B$'s `lookup(1)` is on $d^-$).
- No definition or contract changed; the requester and the child are witness programs of this run. No restore in Run C (restores are in Run B).
- Not in Run C: one executor implementing both a registry and an ordinary provider role; external provisioning; Stop; decomposition; cleanup and return.

**Approved 2026-12-07 (15993ca).** The concrete application of `system_composition` establishes that the principal Core composition theorem is realizable; Run C is kept as a regression witness. Order of the witness extensions: (1) registry and ordinary provider roles in one executor, shown as one ordinary Standard Program satisfying both existing role contracts, with no composite executor type, role-composition mechanism or execution abstraction, the role policies independent, and registry Create, ordinary provisioning and external provisioning kept distinct; (2) external provisioning; (3) Stop, return, cleanup and decomposition. Design decisions are reported before formalization.

**Witness extension 1, stage 1: registry and ordinary provider roles in one executor, proved 2026-12-07** (decisions 1–3 approved the same day). No new concept: C5.1 already lets a registry accept ordinary provisioning for its provider part, and contract R already judges it (`Registry.Acceptance`: the provider part's `accepts`; `Registry.Result`: its `ProvisioningResult`).
- The Generic Registry witness (`Witness/GenericRegistry.lean`) now accepts ordinary provisioning. Intake queues a message accepted by `Registry.Acceptance` (`Allow` for registry requests, the provider part's `accepts` for provisioning requests that are not registry requests; the two policies stay independent). A new transition case executes an ordinary provisioning job with the Generic Provider witness's fragment (spawn, access grants, handover over $\rho$, `ok [g]`) when, on the transition's view, $\rho$ and the access endpoints are owned and the provider part's $\operatorname{Prov}$ allows the child with E0, E2 or E3; the table is unchanged (the child is handed over, not registered). Create is unchanged (no handover, registered, E0 or E1). The validity condition `Observable` gains the provider part's `accepts` (as in the provider witness).
- The statements of `GenericRegistry.satisfies_contract` and `GenericRegistry.satisfies_contract_throughout` are unchanged; their proofs gain the new case: consistency (`providerPart_steps_keep_owned`: the fragment moves only endpoints it allocates; the table and `Res` are unchanged), the addition assignment (a provisioning commit adds no entry; `Allow` is read off `Registry.Acceptance` for Create and Register), X1 (the fifth disjunct of `Registry.Result`, from the provider witness's effect).
- The provider witness's `provisioning_effect` is now a corollary of `provisioningSteps_effect`, the same proof generic in the data before and after the fragment, so that both witnesses use one fragment and one effect proof. Statement of `provisioning_effect` unchanged.
- `provider_of_registry` (`Contract/Proofs/Roles.lean`): contract R for a registry on a retained history gives contract P for its provider part on the same history, if the provider part's requests are not registry requests. Disjointness is a sufficient hypothesis of this theorem only, not a restriction on programs or execution; a role whose classes overlap is legal and its contract P is shown directly.
- Runs A–C: only mechanical proof updates (the acceptance at intake through `Registry.Acceptance`, one more transition disjunct, the third `Observable` field); no statement, hypothesis or execution changed. Their Root has no provisioning requests (`isRequest = False`), so the new case never applies there.

**Realization run D, done 2026-12-07** (`Core/Runs/CombinedRoles.lean`): registry and ordinary provider roles in one executor. The instance reuses run C's messages, types, User, encodings, environment interpretation and child program. It makes two witness choices, which are not Core concepts. Root's provider part allows Create of a requester and the ordinary provisioning of `prov(1)` with a child `Pending(h)`; its request classes are disjoint (`req` and `provReq` messages). A requester `A` writes `prov(1)` through its RegistryRef endpoint, to Root itself. Nine CEM steps from the bootstrap, no restore:
1. `u` writes `create(2,2)` on `e₀⁺`.
2. Root creates `A` (registered creation: entry `2 ↦ e₂⁺`, RegistryRef `Endpoint(e₂⁻)`).
3. `A` writes `prov(1)` through `e₂⁻`.
4. Root reads it through `e₂⁺` and provisions `B` (ordinary provisioning): data `Pending(f₅⁻)`, an access grant of `f₄⁺` (a dup across `e₀⁻`, so `u` holds `f₄⁻`), the handover of `f₅⁺` to `A` over `e₂⁺`, and the answer `ok [f₅⁺]`.

*Computed on the run:*
- `histR`: Root's retained history holds the Create (at 3) and the ordinary provisioning (at 8).
- `create_registered`: the Create adds `2 ↦ e₂⁺` to an empty table.
- `ordinary_unregistered`: the table is the same before and after the provisioning commit (only the sequence number advances), and no entry designates an endpoint of the child's channels.
- `provisioned`: `B` holds `e₃⁻`, `f₄⁺`, `f₅⁻`; Root holds `e₃⁺`, `u` holds `f₄⁻`, `A` holds `f₅⁺`.

*Applications of the general theorems:*
- P-1 (`programs`, with Root's `Prov` typed for both creation kinds), S-1 (`typed_run`).
- Contract R for Root at every prefix (`registry_satisfies_contract_throughout`, from `GenericRegistry.satisfies_contract_throughout`).
- Contract P for Root's provider part on the same retained histories (`provider_satisfies_contract_throughout`, from `provider_of_registry` with `request_classes_disjoint`). Both together: `roles_together`.
- V-1/V-2, exactly, for the ordinarily provisioned child with a non-empty grant (`child_exact`, from `provisioning_correctness`). The effect comes from `provisioningSteps_effect` on the registry's provider fragment (`provisioning_effect_R`).

V-2′ (`child_counterparts`) is not applied: its no-other-move hypotheses add nothing this run exercises, and the counterparts are computed (`provisioned`). The requester does not read the answer; reading and using answers is run C's.

**Approved 2026-12-07 (70c10c0): Run D and the external provisioning decisions X1–X4.**
- X1: contracts P and R are unchanged; no external-request occurrence and no model state are added. External input stays the program's nondeterminism (CEM K4), entering by Compute, so a retained history has no request occurrence for it. Contract P does not guarantee policy conformance of external provisioning; a concrete witness does. Its external commits are shown to have the existing `ProvisioningEffect` with $\rho=\mathsf{ext}$ and no handover, and the existing V-1/V-2 theorem applies.
- X2: witness choices for the Generic Provider: `Input := Msg`; a job's endpoint is `Option (Endpoint E)`; an external request is admitted when it is a provisioning request and queued with no acceptance check at intake; $\operatorname{Prov}$ with $\rho=\mathsf{ext}$ is judged at execution; no handover and no channel answer; a refused external job is dropped.
- X3: the same for the registry's provider part, after the standalone provider; an externally provisioned child is not registered. *Removed from the witness requirements by the final scope (2026-12-07):* the standalone provider realizes external provisioning; a registry may still provision externally (C5.1), and the registry witness does not implement it.
- X4: Run E. The provider's external ingress is a deployment-level exposure through the External API (CEM K4), not a property of every provider.
- Authentication and user-specific authorization of external input belong to the later SEL programs; no Core mechanism.

**Witness extension 2, stage 1: external provisioning in the Generic Provider witness, proved 2026-12-07.**
- `Witness/GenericProvider.lean`: the queue holds `Msg × Option (Endpoint E)`; the intake handler also takes an `ext m` event (admitted when `isRequest m`) and queues `(m, none)`; a new transition case executes an external job with `externalProvisioningSteps` (spawn, access grants; no handover, no answer) when the access endpoints are owned, $\operatorname{Prov}(\Lambda,\mathsf{ext},m,v,G)$ holds and the child's environment satisfies the clause with no handover end (no RegistryRef, `Self`, or `Endpoint(f_k)`); the external job may also be dropped. The queue invariant `JobsRead` constrains channel jobs only.
- `external_provisioning_effect` (from `externalProvisioningSteps_fresh` and `externalProvisioningSteps_effect`): a legal external fragment after an intake has the existing `ProvisioningEffect` with $\rho=\mathsf{ext}$, no handover and $N=[\,]$; the child holds exactly $\bar e$ and the grants' ends.
- Statements of `GenericProvider.satisfies_contract`, `GenericProvider.satisfies_contract_throughout`, `provisioning_effect`, `provisioningSteps_effect` and `GenericProvider.wellFormed` unchanged (only the queue's element type changed). The registry witness is unchanged. Runs A–D: mechanical updates only (the provider encodings carry `Option (Endpoint E)`, channel jobs as `some ρ`, one more disjunct wrap on the provider transitions and intake).

**Final completion scope (minimality review, approved 2026-12-07; replaces the gap-review plan of the same day).** Core's completion criterion is C0's: definitions, theorems, realizability. The general semantic definitions and contracts are kept unchanged. The witnesses are not required to implement everything the specification permits.

*Specification versus witnesses.*

| Functionality | Permitted by | Generic Provider witness | Generic Registry witness |
|---|---|---|---|
| ordinary provisioning, finite access grants, handover, refusal | C4.1, P | implemented | implemented (provider part, Run D) |
| external provisioning ($\rho=\mathsf{ext}$) | C4.1, C5.1 | implemented (`external_provisioning_effect`) | not implemented |
| Create, Register, Unregister, Lookup | C5.1, R | — | implemented |
| Create with access grants | C5.1 (C4.1 steps 1–2) | — | not implemented (Create gives no grants) |
| non-empty initial table | C5.1 RInit | — | implemented (Run B) |
| acting as a requester | C2.1, C3.4 operation scope | not implemented | not implemented |
| return, cleanup, ending; acting on $\mathsf{Stop}$ | C3.5, C3.6, K7 | not implemented ($\mathsf{Stop}$ is ignored) | not implemented ($\mathsf{Stop}$ is ignored) |
| environment acceptance ($\mathsf{Pending}$) | C6.1 | — | not implemented (run C's child does) |

Not implemented means only that the witness does not do it. The contracts allow it, and a program that does it is checked against the same contracts. Lifecycle policies, automatic return and cleanup, registry ending, service-replacement management and registry client behaviour belong to SEL or concrete systems where needed.

*Derivations recorded, no separate Lean theorem* (each with its hypotheses; nothing beyond them is claimed):
- **R-2 / V-0 for the standard programs.** Every transition fragment of the witnesses keeps every endpoint owned on the commit's view: `transition_keeps_owned`, `providerPart_steps_keep_owned`, and `grantSteps_keep_owned` for the provider's fragments, which transfer only endpoints they allocate. The witnesses contain no close and no return. With the DEM simulation (the view's endpoints are the executor's, D-4), the commit's realization, and Theorem 5.10 (others cannot take an executor's endpoints), the executor owns after each of its commits every endpoint it owned before. *Hypothesis:* the executor's commits follow the witness. It is not a consequence of contracts R or P.
- **Environment inheritance along a chain.** `composition_unit` concludes that $B$ has persistent access to $R$ at $j$ (any $j$ after acceptance up to which the retention hypotheses hold). Applied with $j$ at $B$'s later delivery commit, this gives exactly the next link's delivery-state hypothesis: $R$ owns $\bar d$, with $d$ the endpoint $B$ delivers through. So a finite chain follows by applying `composition_unit` once per link. *Hypotheses:* each link's `CompositionHypotheses` and `RunHypotheses`, canonical names, and the retention of every link's $d$, $\bar d$ and RegistryRef from its delivery on. Without them nothing is claimed.
- **Provider independence (E3).** In `CompositionHypotheses` the provisioning commit's child data says only $\mathsf{Pending}(h)$, and the registry $R$ of the conclusion is fixed by the delivery-state condition on the requester's commit. No parameter of the provider determines $R$. *Hypotheses:* those of `composition_unit`.
- **R-6:** CEM `owner_kept_along_segment`. **R-3:** $\operatorname{ent}$ is a function. **Stop safety, creation independence, dismantling:** K7, `terminate_refused_open_view`, D-I; these are safety only, with no eventual observation, cleanup or termination.
- **Admin-only configuration:** proved for the User–Root composition (`root_admin_only_configuration`, `request_provenance`, with $H_{admin}$). For the revised Root, only R-4 with $\operatorname{Allow}_r$ (additions through $e_0^-$).

*Remaining work:* Run E (external provisioning with exact initial capabilities, voluntary termination of the child through resource return, continued provisioning by the provider; done, below), then the closing review and the four gates. No further requirement, definition, theorem group or realization run is added.

Removed from the remaining witness requirements: lifecycle implementations, registry client behaviour, registry Create with grants, registry external provisioning.

**Realization run E, proved 2026-12-07** (`Core/Runs/ExternalProvisioning.lean`). External provisioning and independent decomposition. The instance reuses run C's messages, types, encodings, environment interpretation, User and Root, and run D's requester program. Two witness choices, not Core concepts:
- the provider's `Prov` allows, for the external request `prov(1)` only, a child whose RegistryRef is an endpoint among its granted ends (E2);
- the child program: its intake reads and ignores; in its first phase it returns owned endpoints by $\mathsf{xfer}\ e\ e$; in its second phase it commits $\mathsf{term}$.

The provider's external ingress is a deployment-level exposure through the External API (CEM K4), not a property of every provider. The run has 15 CEM transitions from $M_0$, with no restore:
- 1–5: as in run C.
- 6–7: the provider takes the external request `prov(1)` and provisions $X$ with one access grant: a dup across $e_1^-$, whose new end $f_4^+$ goes to $X$. $X$'s data names `Endpoint(f₄⁺)`. Nothing is handed over and no answer is written.
- 8–10: $X$ returns $e_3^-$, which goes to the provider, and $f_4^+$, which goes to Root.
- 11–13: $X$ releases, acquires under a fresh right with an empty, closed view, and commits $\mathsf{term}$.
- 14–15: the provider takes another external request and provisions $Y$ in the same way.

*Applications of the general theorems:*
- P-1 (`programs`) and S-1 (`typed_run`).
- V-1/V-2 for external provisioning, exactly (`external_child_exact`): the effect comes from `external_provisioning_effect` (`provisioning_effect_P`), with $\rho=\mathsf{ext}$, no handover and $N=[\,]$, and then `provisioning_correctness` is applied. $X$'s data was allowed by `Prov` and is a typed initial state. $X$ owns exactly $e_3^-$ and $f_4^+$, with no handover end.
- Contract P for the provider at every prefix (`provider_satisfies_contract_throughout`, from `GenericProvider.satisfies_contract_throughout`). Its two commits are external and write no ok-answer, so X1 constrains nothing in them. The witness's external behaviour is what `external_child_exact` shows.
- That $X$ owns nothing after its return (`child_owns_nothing`) is derived from `external_child_exact` and the two returns (`ownerOf_apply_transfer`). This gives the closed view that the `terminate` commit needs (`committable_X2`, D-I).

*Computed on the run:*
- `provisioned`;
- `returned`: each returned endpoint goes to the owner of its dual (Rule 5.6). Neither the provider nor Root learns from this that $X$ has ended or will end.
- `ended`: $X$ is no longer an executor and holds no right, while the provider is still live;
- `provisioned2`: the provider provisions again after $X$ ended;
- `histP`: the provider's retained history holds its two external commits.

No definition, contract or witness changed.

**Closing review, 2026-12-07: Core is closed.** The review is against C0's revised criterion: definitions, theorems and realizability, within the final completion scope.

*Definitions* (spec → Lean):

| Definition | Specification | Lean |
|---|---|---|
| Standard Program Model | C9 | `Core/StandardProgram.lean` (`StandardProgram`, `Intake`, `Translation`, `WellFormed`) |
| Interaction contracts X1, X2; X3 derived | C3.4–C3.6 | `Contract/Request.lean` (`AnswersGrounded`, `StopReserved`, `release_step`) |
| Provider contract P | C4.2 | `Contract/Provider.lean` (`ProvisioningEffect`, `childHeld`, `Contract`) |
| Registry contract R | C5.2 | `Contract/Registry.lean` (`Role`, `Contract`) |
| Environment clause, E3 delivery, acceptance, persistent access | C6.1, C6.2 | `Contract/Environment.lean` |
| Core runs, retained histories | C8.4 T1 | `Contract/Trace.lean` |
| Bootstrap | C7 | `M0` of every run |
| User, Root (legacy) | C11.1, C11.2 | `Core/Bootstrap.lean` |
| Generic Provider, Generic Registry (standard programs) | C4.1, C5.1; implemented scope in the table above | `Witness/GenericProvider.lean`, `Witness/GenericRegistry.lean` |
| External implementation contracts | C3.7 (a form) | — |

*Theorems* (C8.2, C8.4 → Lean or a recorded derivation → run):

| Guarantee | Lean, or derivation | Applied on a run |
|---|---|---|
| T1 Core runs on CEM | `coreRun_reachable` | every run (`coreRun`) |
| T2 realizability | `commit_applicable`, `prescribed_name_realizability` (inherited) | — |
| T3 open extensibility | the parametric form of every theorem below | every run, instance-specific programs |
| Program correctness P-1–P-7 | `programs_of_wellFormed`, `translation_read_handled`, `history_expansion`, `history_follows_graph`, `history_refines`, `history_preserves_invariant` | `programs` in every run; `Runs/ProgramRun.lean` |
| X1 policy conformance (R-4 shape) | `answer_accepted` | inside `system_composition` (run C) |
| X2 Stop | `StopReserved`; K7, `closed_observed_view_exact` (inherited) | the witnesses' hypotheses in every run |
| X3 release lemma | `release_step` | run E (returns computed: `returned`) |
| R-1 registry consistency | `registration_consistency` | run B (`registration_consistency_Q`) |
| R-2, V-0 retention | recorded derivation (`transition_keeps_owned`, `providerPart_steps_keep_owned`, `grantSteps_keep_owned`, Theorem 5.10) | — |
| R-3 local names | recorded (`entry` is a function) | — |
| R-4 additions | `additions_accepted`; contract R for the witness (`GenericRegistry.satisfies_contract`, `GenericRegistry.satisfies_contract_throughout`) | runs A–D (`registry_satisfies_contract_throughout`) |
| Admin-only configuration (User–Root) | `root_admin_only_configuration`, `request_provenance` (with $H_{admin}$) | `BootstrapRun` |
| R-5, R-5′ discovery | `discovery_correctness` | run B (`discovered_Q`), run C |
| R-6 binding retention | `owner_kept_along_segment` (inherited) | run C (PeerRetained in `lookup_conditions`) |
| V-1, V-2 typed provisioning, exact initial capabilities | `provisioning_correctness`, `Provider.childHeld_owner`; contract P for the witness (`GenericProvider.satisfies_contract`, `GenericProvider.satisfies_contract_throughout`) | runs A, B, D (`child_exact`, `registry_child_exact`), E (`external_child_exact`) |
| External provisioning | `external_provisioning_effect` | run E |
| V-2′ handover | `child_counterparts` | run C (inside `system_composition`) |
| Registry and provider roles in one executor | `provider_of_registry` | run D (`roles_together`) |
| Environment correctness (X4.1–X4.3) | `environment_delivery_correctness`, `persistent_access_of_retention`, `observed_ownership` | run C |
| C6.4 composition | `composition_unit`, `system_composition` | run C (`composed`) |
| Environment inheritance, recursive composition | recorded derivation: `composition_unit` per link | run C (one link); run B (a registry child) |
| Provider independence (E3) | recorded: read off `composition_unit`/`system_composition` | run C |
| Lifecycle independence, creation independence | K7, `closed_observed_view_exact` (inherited) | run E (`ended`, `provisioned2`) |
| Recovery | statements over journal prefixes; S-1 (`type_stability_in`) | run B (restore, Worker replacement); S-1 in every run |
| Bootstrap validity | CEM K8 | every run (`valid_M0`) |

*Realizability.* Runs A–E, each with the general theorems applied, show the following:
- the contracts are satisfiable together;
- concretely constructed systems meet the theorems' hypotheses, with every hypothesis of `system_composition` checked on run C;
- contract conformance and construction (A, B);
- system composition (C);
- role composition (D);
- external provisioning and independent decomposition (E).

*Specification versus witnesses.* The general semantics are unchanged. What the witnesses implement is stated in the table above. Functionality the specification permits but no witness implements is left to developers, SEL or concrete systems: Stop policies, return, cleanup and ending of standard programs, registry client behaviour, registry Create with grants, registry external provisioning.

*Gates on the closing commit:*
- `lake build` succeeds;
- `#print axioms` in `Checks.lean` shows only `propext` and `Quot.sound`;
- `lake env leanchecker Entelia` exits 0, under a 16 GiB memory limit;
- there is no `sorry`, `admit` or `axiom`.

*No open item remains within Core's scope.* Not changed: the Foundations, EM, DEM, SEM and CEM, the approved contracts, and every theorem statement. SEL formalization may start (`sel.md`), on Core's minimal contracts.

### C12.4 Four answers

**For C4.1, C5.1 and C6.1 (formerly C10.7).**

**RegistryRef, including $\mathsf{Pending}$.**
- **Why necessary.** Standard provisioning must give a new executor its environment (approved requirement), and a program must know which endpoint to use for lookups.
- **Why Core.** It is the standard provisioning contract.
- **Why not derived.** The CEM has no notion of a program's environment.
- **What it excludes.** A machine-level registry relation, implicit environments, an environment chosen by anyone other than the creator's policy or the requester, and environment-dependent work while pending.

**$\mathsf{Registry}[\operatorname{Allow},\operatorname{Prov},\mathrm{Res}]$.**
- **Why necessary.** C11.2 mixes Root's policy with the registry semantics, and registries created at run time are required (independent environments; the Session Provider's table).
- **Why Core.** It is a program contract.
- **Why not derived.** C11.2 is one instance. CEM's witness `RegistryProgram` registers the endpoint a request is read through and allows duplicate names.
- **What it excludes.** Registry kinds, a privileged Root, and registering reserved endpoints.

**The environment clause and E3 delivery.**
- **Why necessary.** The requester's environment must reach the child independently of the provider's.
- **Why Core.** It is the provisioning contract of C4.1 and the contract of programs that use a registry.
- **Why not derived.** C11.3 gives no environment.
- **What it excludes.** A provider handling the requester's capabilities (C6.6), and an every-executor registry invariant.

**R-2 and V-0** are derived from the protocols. They add no definition.

**For the contracts (formerly C11.6, part of the restriction review).** See C12.7.

### C12.5 Not included (design rule 0)

**From C4–C6 (formerly C10.9).**

- a global $\mathsf{RegistryOf}$;
- namespace identifiers;
- a mandatory hierarchy;
- an invariant that every live executor holds a registry endpoint;
- registry termination (ending is now derived: C3.6, C6.5);
- hierarchical or delegated lookup. It would need program transitions and asynchronous interaction, not a different $\operatorname{Allow}$. It is expressible later as a Standard Program, without a mechanism.

**From the contracts (formerly C11.7).**

- Administration, a superuser, relaying.
- A common ending state machine; an authorization model; forced termination; a global executor table; lifecycle coupling; garbage collection.
- Changing program code at run time; environment migration or re-delivery; hierarchical lookup; FIFO; global exactly-once.
- Signals other than $\mathsf{Stop}$; atomic replacement; detection or cleanup of dissolved or mis-delivered environments.

### C12.6 Approval records

**Generic Registry, Generic Provider and environments (formerly C10).**

**Status.**
- Proposed 2026-12-07. Revised the same day after review: environment delegation now happens after handover (C6.1, C6.6; **C6.6 approved 2026-12-07**), and ownership conditions are made exact (V-2). Second revision the same day: general registry initialization, creation versus delivery versus readiness, exact provenance and inheritance hypotheses, the scope of R-2, state-dependent reserved endpoints, the three request kinds, and environment framing (C6.1, C8.2).
- **Approved as a whole 2026-12-07**, with four precision corrections made afterwards: H2's interval, historical delivery versus persistent access, Provider independence scoped to E3, and R-1's hypothesis on the creating commit with Create choosing E0 or E1. Formalization follows C12.2.
- On approval: C5.1 replaces C11.2, with Root as its initial instance and the approved C11.2.1 and C11.2.2 as Root's parameters. C4.1 and C6.1 replace C11.3. C8.2 and C12.2 replace C8 and C12.1.
- Nothing below changes the Foundations, the EM, the DEM, the SEM, the CEM, C9 or C7.
- It adds none of the following: machine state, operations, transitions, a type hierarchy, a global registry table, namespace identifiers, or an every-executor invariant.
- Registry, Provider and Leaf are roles of ordinary programs. A program may play several roles, and no role is a type.

**Contracts (formerly C11).**

**Status.**
- **Approved 2026-12-07:**
  - the method and architecture (C2.1);
  - the purpose statement, now in C0;
  - reordering `core.md` into System Model, Programming Model and Interfaces, with a renumbering map. The reorder is done once these contracts are approved, so that labels move only once.
- **The minimal contracts, the top-level principles and the review criteria were approved 2026-12-07** with six final corrections, applied below: X1 associates answers with request occurrences and disjoint effect steps, several per commit, identifiably through a shared answer function; X2 has one shared class; the release lemma is about the step; X4 states retention from delivery; R separates discovery from fresh binding, keeps CanonicalNames as a hypothesis, and makes R-4 additions-only; P separates the exact set, the counterparts and retention, and refusal from unrelated effects. Operation scope is principle 7.
- **History of the contracts.** They are revised after two reviews of 6718b7f:
  - the precision corrections: X1 tied to requests and executions, voluntary ending, provenance, the four environment statements, the registry and provider contracts as executions, and Administration removed;
  - the minimality and semantic-preservation review, with the DEM's D11 and D12 as precedent. A restriction is kept only with its requirement, a counterexample without it, why a weaker condition is insufficient, and what it excludes (C12.7).
- Unchanged:
  - the Foundations, the EM, the DEM, the SEM, the CEM, C9 and C7;
  - the approved texts of C11.1, C11.2 and C4–C6, now witnesses. Their satisfaction of these contracts is proved separately; approved proofs are not read as proofs of new contracts.
  - every Lean proof.

### C12.7 Restrictions that remain, with their justification

| Restriction | Requirement | Counterexample without it | Why weaker is insufficient | Excludes |
|---|---|---|---|---|
| X1 policy conformance | request-driven operations respect the policy (R-4 shape) | a lookup or provisioning answered without an accepted request | none weaker gives the R-4 shape | ok-answers to the role's own requests without an accepted read and effect steps; nothing else |
| R1 consistency | R-1 | a dangling entry after the endpoint is given away | none weaker gives R-1 | giving away a designated endpoint without first dropping the designation |
| R2 additions | R-4 | unrequested entries | none weaker gives R-4 | entries added outside an accepted request |
| R3 fresh binding | repeated, independent binds (C5.2 R3) | handing over an existing endpoint uses up the registration or shares one channel among clients | discovery alone does not give independence | lookup answers that are not fresh bindings; other access protocols stay available as non-Core protocols |
| P "exactly" | V-2 equality | a child given capabilities the policy did not choose | inclusion only (the user required equality) | extra transfers to a child in its creating commit |

Removed after the review: shared retention; the ending path and $\mathsf{xfer}\ e\ e$ as definitions; no provisioning or lookup while ending; the self-channel lookup exclusion; the environment use condition and the race repair; required decoders for accepted work, designations and ending; the stop acceptance obligation; Administration.

## Renumbering maps (end of the former text, verbatim)

### Renumbering (2026-12-07, reorder)

Approved with C11 (now C2–C6). Definitions, theorems, hypotheses and approvals are unchanged; only labels and positions change.

The `sel.md` section numbers in this table are those of 2026-12-07; `sel.md` SEL24 maps later numbers.

| Before | Now |
|---|---|
| C0, C1 | C0, C1 |
| C2 (Standard Program Model), C2.1–C2.6 | C9, C9.1–C9.6 |
| C3.1–C3.3 | C3.1–C3.3 |
| C3.4 (external implementation contracts) | C3.7 |
| C4 (bootstrap) | C7 |
| C5 (User), C6 (Root), C6.1, C6.2 | C11.1, C11.2, C11.2.1, C11.2.2 (witnesses) |
| C7 (Generic Provider of 2026-12-06), C7.1 | C11.3, C11.3.1 |
| C8 | C8.1 |
| C9 | C12.1 |
| C10 status; C10.0; C10.1; C10.2; C10.3; C10.4; C10.5; C10.6; C10.7; C10.8; C10.9; C10.10 | C12.6; C6.0; C5.1; C4.1; C6.1; C6.3; C6.4; C8.2; C12.4; C6.6; C12.5; C12.2 |
| C11 status; C11.1; C11.2; C11.3 (orientation, X1, X2, X3; X4; R; P); C11.4; C11.5; C11.6; C11.6a; C11.7; C11.8 | C12.6; C2.1; C2.2; C3.4–C3.6; C6.2; C5.2; C4.2; C6.5; C8.3; C12.7; C2.3; C12.5; C12.3 |

### Renumbering (2026-12-07)

This map predates the reorder: its right-hand labels are those before the reorder. Compose it with the map above to get the current labels.

| Before | Now |
|---|---|
| `core.md` C0–C11, C-L1–C-L5 (former Core) | `cem.md` K0–K11, K-L1–K-L5 |
| former Core C4 (Root is not the Engine; $u$ is the entry point; the user executor), C5 (actual configuration) | C4 |
| SEL0, SEL1 (Core facts) | C0, C1 (and `sel.md` SEL0, SEL1) |
| SEL2, SEL3 | C2, C3 |
| SEL4 (general form), SEL4.1 | C3.4, `sel.md` SEL2.1 |
| SEL5, SEL6, SEL7 | C5, C6, C7 |
| SEL8, SEL9, SEL10, SEL11 | `sel.md` SEL3, SEL4, SEL5, SEL6 |
| SEL12: SEL-1–SEL-5, SEL-10, SEL-11 | C8: C-1–C-7 |
| SEL12: SEL-6–SEL-9 | `sel.md` SEL7: SEL-1–SEL-4 |
| SEL13: Phase I steps 1–6, SEL-L1–SEL-L7 | C9 steps 1–6, C-L1–C-L7 |
| SEL13: steps 7–9 | `sel.md` SEL8 |
