# Development history removed from the specifications (v0.1.1 publication)

This file holds development-history material removed from the specifications in `spec/` for the v0.1.1 publication, verbatim, by source file and section (headings inside quoted material are demoted one level).

## `spec/overview.md`, header

**Formal specification v0.1.1, in preparation (not released): Foundations, EM, DEM, SEM, CEM, Entelia-Core and Entelia-SEL. v0.1.0 (2026-12-08) released the models through Entelia-Core; v0.1.1 adds Entelia-SEL and consolidates the documents, with every lower model unchanged.** · Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

## `spec/overview.md`, §1.2 (pointer sentence, as worded before)

The reasons for the current EM and DEM are in [`../reports/2026-12-05-redesign-rationale.md`](../reports/2026-12-05-redesign-rationale.md).

## `spec/overview.md`, §4 Verification state (table as it was)

| Step | Work | State |
|---|---|---|
| 1 | Design principles | Done |
| 2 | Mathematical Foundations, specification and Lean | Done |
| 3 | EM specification, Lean, concrete run, review | Done ([`execution.md`](execution.md) E11); E-A3 optional, not proved |
| 3a | EM: Worker semantics (Executable, outcomes, robustness, conditional progress) | Done 2026-12-06 ([`execution.md`](execution.md) E12.6) |
| 4 | DEM specification, Lean, concrete run, review | Done ([`distributed.md`](distributed.md) D11) |
| 4a | DEM: preserving Executable; option 3 for `SideOK` | Approved 2026-12-06 ([`distributed.md`](distributed.md) D12). Done 2026-12-06: option 3 (Foundation, DEM: `SideOK` removed, D-I, every `LocalExecutionAtCount` under a held right committable), acquire requires `Executable`, the empty commit under every held right, D-W |
| 5 | SEM specification | Approved 2026-12-06; reduced the same day to specialization and conformance ([`specialized.md`](specialized.md) S10) |
| 6 | SEM Lean, concrete run, review | Done 2026-12-06 ([`specialized.md`](specialized.md) S8) |
| 7 | CEM specification (formerly Entelia-Core) | Approved 2026-12-06, rewritten after review ([`cem.md`](cem.md) K11) |
| 8 | CEM Lean, concrete run, review | Done and closed 2026-12-06 ([`cem.md`](cem.md) K10) |
| 9 | Entelia-Core specification and Lean | Restructured 2026-12-07 ([`core.md`](core.md)): reordered 2026-12-07 into System Model (C0–C8), Programming Model (C9), Interfaces (C10), witnesses and records (C11, C12); C9 closed; C2–C6 contracts approved; contracts, witnesses and realization runs A–E formalized; closed 2026-12-07 (C12.3); released in v0.1.0 |
| 10 | Core API specification | After the Core formal specification |
| 11 | Entelia-SEL specification, Lean, witnesses, acceptance runs | Done 2026-12-09 ([`sel.md`](sel.md) SEL20–SEL22); consolidated for v0.1.1, in preparation, not released |

## `spec/example-system.md`, §4 Status

These are design goals, not approved requirements of any formal model. Each component is specified when it is built. When a component needs a guarantee, the guarantee is stated on its program, over Core and SEL, under hypotheses, as in `sel.md` SEL20.

## `spec/foundations.md`, header

**Released in v0.1.0 (2026-12-08).** **Mathematical specification**

## `spec/foundations.md`, Remark 5.6a (removed wording)

Reference `(`distributed.md` D12, option 3)` and the sentence: "The relation only grows: every run of the earlier rules is a run."

## `spec/execution.md`, header

**Released in v0.1.0 (2026-12-08).** **Mathematical specification** · Depends on the verified Capability Channel Machine $\mathsf M_5$ ([`foundations.md`](foundations.md), `lean/Entelia/Foundation/`). Rationale: [`../reports/2026-12-05-redesign-rationale.md`](../reports/2026-12-05-redesign-rationale.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

The earlier EM, with thirteen result kinds, is in the Git history at `4ff51d2`. The Lean definitions of this specification are in `lean/Entelia/Execution/` (E10).

The first three are defined and proved (E1–E11). The journal is supporting structure: it records the executions that occur, and it is the basis of replay, restore, allocation identity, and the DEM's exact arrivals. $\mathsf{WorkerSemantics}$ (execution opportunities, the outcomes of a Worker's computation, robustness, conditional progress) is specified in E12, approved on 2026-12-06 and formalized (E12.6). It changes no operation and no existing execution.

## `spec/execution.md`, E2.4 heading

#### E2.4 Former kinds as executions

## `spec/execution.md`, E10 Lean plan (as it was)

### E10. Lean plan

| Stage | Work |
|---|---|
| E-L1 | Replace the earlier EM and DEM code: keep `Witness` (now `GlobalStep`); the rest stays in Git history at `4ff51d2` |
| E-L2 | Definitions on `GlobalStep`: actor, `Execution`, records, identities, $\operatorname{Id}$ and $\operatorname{CId}$ by replay, `Replay`, `LegalHistory`, commit, restore, `EMReachable`, $\operatorname{Valid}_E$; the statements of E8 as propositions |
| E-L3 | Per-step lemmas and their lifting: E-T1–T4, E-C, E-E1 |
| E-L4 | E-S1, E-S2, E-D1–D3, E-A1, E-A2, E-P; E-A3 only if it follows without additions |
| E-L5 | A concrete run (`Execution/Run.lean`): genesis; one execution that spawns, duplicates, computes and writes; a read and a transfer in one execution; close and reuse of a channel name; restore; reuse of the name in the next generation; leave. Every state is $\operatorname{Valid}_E$, the name carries three identities, and the discarded one never resolves again |
| E-L6 | Axiom audit, `leanchecker`, README |

Each stage ends with the gates of `CLAUDE.md`. E-L1 to E-L5 are done (`lean/Entelia/Execution/`, proofs in `Execution/Proofs/`, the run in `Execution/Run.lean`): every theorem of E8 is proved except the optional E-A3. E-S1 and E-D2 assume a valid $M_0$, as every theorem here does: a restore to the empty prefix returns to $M_0$.

## `spec/execution.md`, E11 Review (removed parts)

### E11. Review

The final review of the EM, against its purpose.

| No unnecessary definition or restriction | Each definition is used by a commit, a restore, $\operatorname{Valid}_E$ or a required theorem. Removed in review: the per-executor history projection, and `Live` and `Chan` in Lean, which are notation for $\operatorname{Id}_J(a)=\mathrm{cre}$ and $\operatorname{CId}_J(e)=r$. Nothing restricts $\mathsf M_5$ beyond one actor per commit. `emCommits` serves only the optional E-A3 statement. |

Statement corrections made while proving: E-T1, where a channel name can be closed and reallocated within one execution; E-S1 and E-D2, which were missing the valid-$M_0$ assumption; E-D3, which now states reuse safety across restores.

The EM is complete. Like the Foundation, it changes only for a demonstrated deficiency, never to simplify DEM proofs.

## `spec/execution.md`, E12 (removed or reworded process wording)

The EM defines how a given legal execution is applied. It does not define the relation between the machine and the Worker that produces executions: which executors must be executed, what each outcome of a Worker's computation means, and what survives a Worker's failure. This section was approved on 2026-12-06 and is formalized in Lean (E12.6).

**Preserved exactly.** No operation, resource rule, execution path, commit, replay or restore is redesigned. Every existing non-empty execution keeps its meaning, and this is stated as a theorem (E-SP).

- Only the empty execution, the new outcome "nothing to do", does.

**Considered and rejected: comparing with the actual context at the declaration.** Without $\bar V$, the declaration would be about the actual context when it is applied, and in the DEM that may contain changes the Worker never saw. Preventing that would need a condition on the empty commit that the Worker cannot check. $\bar V$ makes the declaration exactly what the Worker knows, so the commit needs no condition.

**Considered and rejected: a position $d$ in the empty record.** The earlier proposal named the context by the right's observation position and counted others' later records that change $V_a$. The counterexample above defeats it, and so does a self-transfer under option 3 of D12 (an endpoint the view lacks, given by $a$'s own commit).

**Considered and rejected: the fixpoint definition.** In it, any execution that left its context unchanged would remove its executor from $\operatorname{Executable}$. In the DEM, a non-empty execution computed on a stale view would then remove its executor from $\operatorname{Executable}$ on a context it never saw. Preventing that requires rejecting existing legal non-empty commits, which is an exception to D-T's no-restart property. Candidate management must not restrict existing commits.

- **Why necessary:** after a Worker fails between commit and acknowledgement, a resubmission of the same $w$ is in general legal on the new state: a write applied twice doubles its effect. Today's commit admits this.

The position alone is not enough: after $\lvert J\rvert=5\xrightarrow{\text{commit}}6\xrightarrow{\mathsf{restore}(5)}5$, a proposal computed at position $5$ would be accepted again. A commit keeps $\eta$ and extends $J$, and a restore sets $\eta+1$ (E6). So the basis strictly increases, lexicographically, along every run, and no new state or identity is needed. Rule 2:

- **What it excludes:** only proposals computed on another basis. As a relation on states, commit is unchanged: it is the old commit at the current basis. A Worker may propose the same steps again, computed on a new basis.

Labels "**Rule 2, $\operatorname{Executable}$.**", "**Rule 2, the empty execution.**", "**Rule 2, the context $\bar V$ in the empty record.**", "**Rule 2, the selection contract.**", the words "Honestly stated:", the heading "**Decisions.**" (E12.5) and "(decision 4)" (E12.6).

| the empty commit | `EmptyCommit`; `EMStep` is commit, empty commit or restore; `EMStepNonEmpty`/`emNonEmpty` is the EM before E12 |

## `spec/distributed.md`, header

**Released in v0.1.0 (2026-12-08).** **Mathematical specification** · Depends on the EM ([`execution.md`](execution.md)), used unchanged. Rationale: [`../reports/2026-12-05-redesign-rationale.md`](../reports/2026-12-05-redesign-rationale.md). Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

The earlier DEM, with roles, Start and Done/Fail jobs and attempts, is in the Git history at `4ff51d2`.

## `spec/distributed.md`, D3, D6, D9: references to a review

"(review 7.2)" after "Nothing is assumed about $\ell$"; "(review 7.1)" in D3 (what it cannot express), D6 (commit premise 3) and D9 (local view row).

## `spec/distributed.md`, D10 Lean plan (heading and status words)

### D10. Lean plan

| Stage | Work |

Each row ended with "Done."

## `spec/distributed.md`, D11 Review (removed parts)

### D11. Review

The final review of the DEM, against its purpose: the safe realization of EM executions under concurrent and distributed computation.

| The guarantees hold under the intended assumptions only | Exclusive rights, at most once and restore need nothing. The simulation needs a valid $M_0$. Transport needs fresh names. No hypothesis was added to make a proof go through, and $C$ is an arbitrary commutative monoid: the run uses the non-cancellative $(\mathbb N,\max,0)$. |

| No unnecessary definition, state or mode | Removed in review: the channel-identity snapshot of the view, since identities come from $\operatorname{CId}_J$ of the current journal; normalization of the view outside its endpoints, since $h^\Lambda$ is total and meaningful only on $O^\Lambda$, and neither observation nor local computation reads it elsewhere; the release flag of a commit, since commit and release are separate transitions and $\mathsf{term}$ ends the right by itself. Each remaining definition is listed in D9 with what needs it. |

| Foundation and EM are unchanged | No file under `Foundation` or `Execution` changed to make a DEM proof go through. The Foundation was changed once, by decision (D12, option 3: self-targets in Rules 4.12, 5.5, 5.6), with the EM and DEM proofs adapted. |

Statement corrections made while proving, all approved:
- $\operatorname{Rel}$ clause 4: a channel known at both ends has no arrivals. The earlier equality is not enough without cancellation.
- $\operatorname{Upd}^{\rho}$ constrains only the view's endpoints, so that it always exists.
- D8 no longer says without condition that a Worker never restarts: transport held when $\operatorname{SideOK}$ held. With option 3 (D12), $\operatorname{SideOK}$ is removed, and every $\operatorname{LExec}_n$ under a held right is committed (D-I, D-T at the DEM).
- D-V1 and D-V2 state $\operatorname{Valid}_E(k)$, and D-V2 states $a=\operatorname{Live}(k,\mathrm{cre})$; D-4 states a valid $M_0$.

The DEM is complete. SEM is the next model.

## `spec/distributed.md`, D12 Preserving Executable (the section as it was)

### D12. Preserving Executable

If E12 is adopted, the DEM preserves $\operatorname{Executable}$ and adds only its existing right:

$$\operatorname{Executable}_{\mathrm{DEM}}(e)=\{a\in\operatorname{Executable}_{\mathrm{EM}}(k_e)\mid \operatorname{Right}_e(a)=\bot\}.$$

- **What can be delegated.** These are the executors to which the DEM can delegate a new activation now. An executor in $\operatorname{Executable}_{\mathrm{EM}}(k_e)$ that holds a right is still to be executed, but it is already delegated, and its Worker continues.
- **No new state.** $\operatorname{Executable}_{\mathrm{EM}}$ is read from the journal, so it survives the loss of DEM or Worker local state: rights are lost, executability is not.
- **Quiescence.** $\operatorname{Executable}_{\mathrm{DEM}}(e)=\varnothing$ with no right held is the same as $\operatorname{Executable}_{\mathrm{EM}}(k_e)=\varnothing$ with no right held. It is a stop at the level of transitions: no acquire is possible, and no commit is possible without a right. Only a restore can follow. External input reaches the machine only through executors that never declare $()$, so a system with live external boundaries is never stopped.

**The existing semantics to keep.** A Worker computes on a view observed earlier. Changes by others since observation, such as arrivals and endpoints, stay outside the view, and a commit is realized on the later actual state with them kept exactly (D-T, D-4). Other executors' commits never force a Worker to restart.

None of this changes. A non-empty commit never affects $\operatorname{Executable}$ (E12.3), so every DEM commit that is applicable today stays applicable, and none of them can remove an executor from $\operatorname{Executable}$, whatever view it was computed on.

**The empty commit is accepted like any other.** A Worker that finds nothing to do on its view commits $()$ under its right. The record is $(a,(),\Lambda)$: the view $\Lambda$ the right holds, restricted to its endpoints, which is what the Worker processed. It is already in the journal's names: at observation they coincide, and after each commit `NextRight` stores the renamed view $\operatorname{Upd}^\rho(\Lambda',\Lambda'')$. No renaming is applied at the empty commit, and the right has no renaming component. The DEM checks nothing about the actual context. As an EM context (Definition 5.2), the record is $V$ with $\operatorname{Rep}(\Lambda,V)$: $V$ has the data of $\Lambda$, the endpoints $O^\Lambda$, and $h^\Lambda$ on them. The view observed at acquisition gives exactly the executor's context (`asContext_observe`).

Whatever differs between the actual context and $\Lambda$, arrivals or endpoints from others since observation, residuals left by the monoid (E12.3), or endpoints given to $a$ by its own commits under option 3 below, makes $a$ executable again by the EM's definition. No information is lost, and no condition the Worker cannot check is placed on its commit. The right already holds $\Lambda$, so the record needs no new state.

**Starting and continuing are separate.** $\operatorname{Executable}$ governs starting; the right governs continuing.

| Transition | Condition |
|---|---|
| acquire (the DEM delegates a new execution) | as today, and $a\in\operatorname{Executable}_{\mathrm{DEM}}(e)$ |
| non-empty commit | the right, $\operatorname{LExec}_n$ (D-T at the DEM) |
| empty commit | the right; the record carries the right's view $\Lambda$ as an EM context, $\operatorname{Rep}(\Lambda,V)$ (`empty_commit_applicable`) |
| release, revoke, restore | as today |

A commit under a held right is never checked against $\operatorname{Executable}$. An execution started while $a$ was executable is committed even if others' commits have since made $a$ not executable (E12.3). The DEM's projection to EM commits is unchanged.

Rule 2 for the acquire premise:
- **Why necessary:** without it, $\operatorname{Executable}_{\mathrm{DEM}}=\varnothing$ does not stop delegation, and an executor that declared it had nothing to do is activated again on the same context.
- **Why this model:** acquire, the delegation of a new execution, is a DEM transition. It realizes the EM's selection contract.
- **Why not derived:** acquire today requires only a live executor without a right.
- **What it excludes:** only acquiring an executor that declared $()$ on its unchanged current context. No existing DEM run is excluded: without empty records every live executor is executable.

**Boundaries correspond.** Only an empty commit removes $a$ from $\operatorname{Executable}$. It projects (D-1) to the EM's $(a,(),\bar V)$ with $\bar V=\Lambda$.
- Release and revoke change no EM state. An activation that ends without $()$ leaves $a$ executable, which is the safe direction.
- An activation with several commits projects to the same EM records, one by one.

**The EM's robustness, preserved.**

| EM contract (E12.4) | In the DEM |
|---|---|
| a failure does not change the committed state | a lost Worker's right is revoked; acquire, release and revoke project to no EM change (D-1) |
| an illegal execution is not applied | commit requires the realization of a locally legal execution (D-T) |
| atomic application | a DEM commit projects to one EM commit (D-1) |
| no silent removal from $\operatorname{Executable}$ | release and revoke are not boundaries; an empty commit declares on its view, and any difference from the actual context counts (D-W) |
| resumption from the committed state | the journal is the authority; a new activation observes it, and rights are DEM metadata |
| at most once (basis $(\eta,\lvert J\rvert)$) | a commit under right $x$ with number $n$ is applied at most once (D-3); the realized commit is an EM commit at the current basis |

**Results.**
- **D-W (no lost wakeup).** In every reachable DEM state, if $a$ is live and not in $\operatorname{Executable}_{\mathrm{EM}}(k_e)$, then $a$'s actual context equals the view, renamed to the journal's names, on which its last empty commit was declared. This is immediate from E12.3; what is proved (`held_view_is_context`) is that the right's view, restricted to its endpoints, is a context of $a$ in the journal's names, so that the comparison is meaningful (from D-4): the same data, endpoints $a$ owns, and their actual payloads up to the recorded arrivals.
- **D-E (a later observation).** Assume two contracts:
  - **Activation fairness:** an executor in $\operatorname{Executable}_{\mathrm{DEM}}$ from some point on is eventually activated.
  - **No right is held forever:** every right is eventually released or revoked. This does not require a program to terminate: a revoke needs no cooperation from the Worker.

  Then for every reachable state $e$ at which $a\in\operatorname{Executable}_{\mathrm{EM}}(k_e)$, with journal $J_e$, eventually one of these holds:
  - $a$ is no longer executable;
  - an activation of $a$ observes a journal of which $J_e$ is a prefix;
  - the journal no longer extends $J_e$, because a restore discarded a record of $J_e$. D-E then applies again from the restored state.

  It observes a context after the change, not every intermediate one: several changes may merge into one observation. D-E is a contract-conditional liveness statement; like E-F, it has no Lean statement, since Workers and their fairness are not modelled.
- **Commit progress.** D-T at the DEM gives an applicable commit for every non-empty $\operatorname{LExec}_n$ under a held right. Whether a commit is proposed is the Worker's choice.

**Core principle and its exact limit.** The principle is: a Worker's computation is checkable from what it observes, and a locally legal execution under a valid right is committable. Others' commits never cause a rejection.

$$\operatorname{ValidRight}\wedge\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\ \Longrightarrow\ \exists\,\text{commit}.$$

It is proved: D-T at the DEM for non-empty commits (with option 3), `empty_commit_applicable` for the empty commit. The paragraphs below record why option 3 was needed.

- $\operatorname{Executable}$ is the condition for delegation.
- The right is the authority to execute.
- The local view is the basis of checking.
- Realization is the DEM's responsibility.

Before option 3, the empty commit and every non-empty commit met this, except for one condition in the DEM, $\operatorname{SideOK}$ (D5). It is not checkable from the view. By D-T exactness it fails only for a hidden endpoint: an endpoint that became $a$'s after observation. It fails in two cases:

- **$\mathsf{term}$ while $a$ actually owns an endpoint.** $\mathsf M_5$ reduces an executor only when it owns no endpoint. A realization would have to drop the endpoint, against linearity.
- **$\mathsf{dup}$ or $\mathsf{xfer}$ along $q$ whose other end $\bar q$ became $a$'s.** The machine resolves the target to the complementary owner of $q$ (Rule 5.6), which is now $a$ itself, not the executor the Worker saw. The step would be legal with another meaning.

The cause is in the Foundation, not the DEM. Rule 5.6 is a push: $o'=o[p\mapsto b]$, without $b$'s participation. So an executor's ownership changes by others' steps, and the legality of its own $\mathsf{term}$, and the meaning of its own $\mathsf{dup}$ and $\mathsf{xfer}$, depend on what it cannot observe. No DEM definition can remove this without breaking $\mathsf M_5$ legality or changing the meaning of a step.

Three ways out, a decision for the user:
1. **State the principle with its exact limit.** It holds except when a hidden endpoint makes the step illegal or changes its meaning in $\mathsf M_5$. The Worker then re-observes, and the endpoint is in its new view. This is the present DEM, unchanged.
2. **Receiver-participating transfer (rule 4).** An endpoint is transferred into the channel and becomes the receiver's only by a step of the receiver. Then an executor's ownership changes only by its own steps, and $\operatorname{SideOK}$ always holds, $\mathsf{term}$ included. It adds an in-transit state to $\mathsf M_4$/$\mathsf M_5$ and changes their rules and proofs, then the EM and the DEM.
3. **Self-transfer and self-duplication, and a local condition on $\mathsf{term}$ (rule 4).** Described below. It keeps the state space and changes only two premises of the Foundation.

**Option 3 in detail.** Done in the specification (D3, D5, D6) and in Lean: `Foundation/CapabilityMachine.lean`, `Distributed/LocalExecution.lean` (`applyLocalStep`, `Closed`, `LocalExecutionAtCount`), `Distributed/Realization.lean` (`SideOK` removed), `Distributed/Proofs/ClosedViews.lean` (D-I), `Distributed/Proofs/Transport.lean`.

*Foundation.* Rules 5.5 and 5.6 take the premise $o(q)=a$ instead of $a\sim_q b$, with $b:=o(\bar q)$ and $b=a$ allowed. Rule 4.12 drops "distinct", so that 5.5 stays an instance of it (Theorem 5.8). Nothing else changes: Definition 5.3 ($\sim$, with $a\ne b$) stays for Theorem 5.11 and Corollary 5.13, which are restated for $b=a$. The relation $\to_5$ only grows: every existing run stays a run. Co-located channels already exist in $\mathsf M_5$ (Rule 5.6 with $p=q$, Rule 4.14), so the new steps add no new kind of state: self-transfer leaves $o$ unchanged, self-duplication adds a channel with both ends at $a$.

*Local steps.* $\mathsf{dup}(q,f,\sigma)$ and $\mathsf{xfer}(p,q)$ need only $q\in O^\Lambda$ (and $p\in O^\Lambda$, $f$ fresh in the view). Their local effect branches on the view:

| Step | $\bar q\in O^\Lambda$ | $\bar q\notin O^\Lambda$ |
|---|---|---|
| $\mathsf{xfer}(p,q)$ | ownership unchanged | $p$ removed |
| $\mathsf{dup}(q,f,\sigma)$ | both ends of $f$ added | $f^\sigma$ added |

Since $O^\Lambda\subseteq O_a$ (D-4), $\bar q\in O^\Lambda$ means $\bar q$ is actually $a$'s, so the first column is exact. In the second column the actual result is whatever $o(\bar q)$ is, possibly $a$; the view has a subset, which `ViewRelated` allows. The payload clause concerns only observed endpoints, and a new channel has payload $0$ and no arrivals. So the $\mathsf{dup}$ and $\mathsf{xfer}$ clauses of `SidePath` become true and are removed. `ViewRelated` and `arrivals` are unchanged. In the proof invariant `TransportInvariant` (not machine state), `peer` and `mine` are replaced by exactness, required only while a $\mathsf{term}$ is still to come: every actual endpoint of $a$ is the image of one in the view. It starts from $\operatorname{TermCond}$, and a $\mathsf{dup}$ or $\mathsf{xfer}$ keeps it, since its target is $a$ exactly when $\bar q$ is in the view.

*Fresh names.* No change. `LocalView.KnowsChannel` and the injectivity of $\rho$ concern only the endpoints in the view.

*$\mathsf{term}$.* Its condition cannot be removed by any change of meaning: reducing an executor that owns an endpoint drops the endpoint. The local condition uses only the right and the view:

$$\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')\iff\operatorname{LExec}(\Lambda,\hat w,\Lambda')\wedge\bigl(\mathsf{term}\in\hat w\Rightarrow n=0\wedge\forall p\in O^\Lambda.\ \bar p\in O^\Lambda\bigr).$$

Why it suffices: at $n=0$ the view is the observation at $j$, so $O^\Lambda=O_a(k_j)$. If every channel of $a$ has both ends at $a$, no other executor holds an end of a channel to $a$. Then no step of another executor after $j$ changes $d_a$, $O_a$ or $h(\bar p)$ for $p\in O_a$: a transfer or duplication towards $a$ needs such an end, and a write to $h(\bar p)$ needs $\bar p$. A restore ends the right. So at the commit the actual context of $a$ equals the view, every step is realized exactly, and $O^{\Lambda'}=\varnothing$ gives $O_a=\varnothing$. Channels with both ends at $a$ are allowed, so $(\mathsf{read},\mathsf{read},\mathsf{close},\mathsf{term})$ is allowed. There is no half-closed channel (Rule 4.14 removes both ends), so the condition needs no other case.

*What it excludes.* A $\mathsf{term}$ at $n>0$, or from a view with a channel to another executor, is rejected even when the DEM before option 3 accepted it. This is forced, not a choice of this condition: two DEM states can give $a$ the same right and view and differ only in whether another executor transferred an endpoint to $a$ after $j$; $\operatorname{SideOK}$ accepts the $\mathsf{term}$ in one and rejects it in the other. So no condition checkable by the Worker accepts every $\mathsf{term}$ that DEM accepted. Reachable resource states are preserved, existing atomic traces are not: a single commit that gives away $a$'s last outside endpoints and terminates is no longer one commit. Nothing becomes unreachable: an execution that gives away $a$'s outside endpoints is committed, the right is released, and a fresh right (Executable, since $a$'s last record is not empty) commits the $\mathsf{term}$ at $n=0$ if the new view is closed. If others keep giving $a$ endpoints, $a$ does not terminate, which is $\mathsf M_5$'s own rule.

Rule 2 for the $\mathsf{term}$ condition:
- **Why necessary.** Under the core principle, legality must be decided from the right and the view; $\mathsf{term}$ is the one step whose $\mathsf M_5$ legality depends on endpoints the view may lack.
- **Why the DEM.** Stale views exist only in the DEM. In the EM the view is the actual context and $\mathsf{term}$ needs only $O_a=\varnothing$.
- **Why not derived.** $\operatorname{LExec}$ checks $O^{\Lambda'}=\varnothing$, which is not $O_a=\varnothing$ once others may have acted.
- **What it excludes.** The commits described above, and nothing without $\mathsf{term}$.

*Consequence for E12.* With option 3, $a$'s own commit can give $a$ an endpoint its view lacks (the second column above). A position-based $\operatorname{Executable}$ would then miss it, and a review found a second counterexample independent of option 3 (residuals in a non-cancellative monoid). E12.3 now records the processed context in the empty record, which handles both: the endpoint is in the actual context and not in $\Lambda$, so $a$ stays executable, and a fresh right observes it.

*Rule 4.* Inside $\mathsf M_5$ alone, the restriction $a\ne b$ causes no problem: the view is exact, and the premise is checkable from it. The deficiency appears against the core principle: it makes the meaning of $\mathsf{dup}$ and $\mathsf{xfer}$ depend on whether $\bar q$ is $a$'s, which a stale view cannot show. That is the case for the change, for the user to accept or not.

**Decisions.** (7) The empty commit is accepted under a valid right, with no condition on the actual context, and its record carries the right's view $\Lambda$. (8) Acquire requires $a\in\operatorname{Executable}_{\mathrm{DEM}}(e)$. Commits are never checked against $\operatorname{Executable}$. (9) Option 3: self-transfer and self-duplication in the Foundation, the local $\mathsf{term}$ condition, and the empty record carrying the processed context (E12.3). All done: the Foundation part (`foundations.md` Rules 4.12, 5.5, 5.6), the DEM part of option 3 (D3, D5, D6, D-I), the acquire premise and the empty commit (D6), D-W, in specification and Lean.

## `spec/specialized.md`, header

**Released in v0.1.0 (2026-12-08).** **Pure specialization and conformance (S10); authority, requests and the system's programs are the CEM's ([`cem.md`](cem.md)) and Entelia-Core's ([`core.md`](core.md)).** · Depends on the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(approved)** carry the four answers of the design rules (why necessary, why this model, why not derived, what it excludes). The earlier SEM draft (standard Providers on a Root and EM-level authorization) is in the Git history at `4ff51d2`. It depends on concepts that no longer exist and is not restored.

## `spec/specialized.md`, S2, S3: approval markers

"(approved)" on S2.1, S2.2, S2.4, S3 and on "No $\operatorname{Supports}(w,\tau)$, no Worker registry, no scheduling semantics"; "(approved as the reading of S2.1–S2.2)" on S2.3.

**S2.4 The empty execution (approved).** E12 makes declaring $()$ the program's decision: a program that must run again without a change to its context does not declare it (E12.3, S6). $\mathcal B_\tau$ ranges only over non-empty local executions, so conformance (S3) says nothing about the empty commit. $\mathcal B_\tau\subseteq\mathit{View}\times(\mathit{LocalExecution}\cup\{()\})$, and the empty commit $(a,(),\Lambda)$ under $\mathrm{Right}(\mathrm{cre})=(w,x,n,\Lambda,j)$ conforms when $(\Lambda,())\in\mathcal B_\tau$. Clauses 2–4 hold for $()$ trivially; clause 1 applies.

## `spec/specialized.md`, S8 Lean plan (status words)

### S8. Lean plan

| Stage | Work |

| S-L4 | Axiom audit, `leanchecker`, review. Done 2026-12-06: only `propext` and `Quot.sound`; `leanchecker` exits 0; no `sorry`, `admit` or `axiom` |

"Done:" in rows S-L1–S-L3; "No definition beyond the specification was needed." (S8.1)

## `spec/specialized.md`, S9 Review notes (removed bullets)

### S9. Review notes

- **Review corrections (2026-12-06).** Clause 2 no longer says that a program ends its executor under a fresh right: committable executions are the intersection of $\mathcal B_\tau$ with $\operatorname{LExec}_n$, with no progress assumed beyond it. The safety-preservation criterion (S0) separates the unconditional structural safety of the models below from the SEM's guarantees, which alone depend on conformance.
- **Moved to Entelia-Core.** The authority component and its clause (formerly S2.4), the request convention (formerly S2.5), the interfaces of Provider, Auth, Agent, Tool and users (formerly S5), and the S-4 counterexample. They were input to the Core specification, not decisions; the Core rewrite of 2026-12-06 left authority, authentication and requests to programs (now [`cem.md`](cem.md) K11).

## `spec/specialized.md`, S10 Decisions (as it was)

### S10. Decisions (2026-12-06)

1. **The SEM is pure specialization and conformance.** It keeps the instance $(C,\ell,\mathcal T,\operatorname{dec})$, types $(S_\tau,\operatorname{Init}_\tau,\mathcal B_\tau)$, dispatch, type stability, typed creation, conformance, the empty execution, and the realization through the DEM. Authority, requests and the system's programs move to Entelia-Core. This supersedes the earlier decisions on authority (clause 5, adopted) and on requests (an SDK convention): both are now Core questions.
2. **The empty execution (S2.4): adopted.** $\mathcal B_\tau$ decides when a program declares $()$; conformance covers the empty commit.

Earlier approvals: the SEM instance, executor types, dispatch, no Worker registry (S2.1–S2.3), conformance (S3), S-1–S-3.

## `spec/cem.md`, header

**Released in v0.1.0 (2026-12-08).** **A common execution environment, not a set of system programs (K11). Formerly named Entelia-Core; the system composition model is now Entelia-Core ([`core.md`](core.md)), and this document's labels changed C→K (C0–C11 → K0–K11, C-L1–C-L5 → K-L1–K-L5).** · An instantiation of the SEM ([`specialized.md`](specialized.md)), over the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), all used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(approved)** carry the four answers of the design rules (why necessary, why this model, why not derived, what it excludes). Items marked **(derived)** add no definition: they say how existing semantics are used.

## `spec/cem.md`, K2–K5: approval markers and notes

"(approved)" on K2.1, K2.2, K2.3, K3.1, K3.2 and K5.

- **Prescribed-name realizability.** Every legal local execution under a held right, $\operatorname{LExec}_n(\Lambda,\hat w,\Lambda')$, canonical or not, is committable with these names. Its local names are renamed as before (D5), so the DEM's applicability (D-T) is not weakened. To prove in the Lean.

**The actual system's initial configuration** (two ordinary executors, the user executor $u$ and Root, with one channel; approved 2026-12-06) is Entelia-Core's bootstrap (`core.md` C7), moved there unchanged on 2026-12-07. G1–G6 hold for every CEM initial configuration.

## `spec/cem.md`, K10 Lean plan (status rows)

### K10. Lean plan

| Stage | Work |

"**Done:**" in rows K-L1–K-L4.

| K-L5 | Axiom audit, `leanchecker`, review. **Done:** after the review's corrections (decoder in both directions, access to the actual registry kept through the provider's end, G3 over the whole run, the registry program of K9 with request messages, a typed run of SEM types with S-1 where a non-conforming executor is broken), a repeated independent review, `#print axioms` (only `propext`, `Quot.sound`) and `leanchecker` |

## `spec/cem.md`, K11 Decisions (as it was)

### K11. Decisions (2026-12-06)

1. **Data (K2.1): adopted**, first for authentication. Kept after the rewrite for message provenance (G5).
2. **Computation unrestricted, open types (K2.2, K2.3): adopted.** System types were removed by the rewrite.
3. **Allocation names from rights (K3.1): adopted**, as a contract on the CEM Runtime, applying to every commit.
4. **Canonical names (K3.2): adopted** after a review found that conformance cannot fix local names (`ConformingCommit` reads only the view). It is an SDK convention, assumed only by the guarantees that depend on name preservation. Prescribed-name realizability holds for every legal local execution.
5. **Termination (K7): limit accepted.** A non-conforming executor cannot be forced to end (Rule 4.15). The Foundation is unchanged.
6. **Rewrite (2026-12-06), from reviews.** CEM is a common execution environment: data, open programs, a uniform execution contract, interfaces and an initial configuration. Registration, discovery, provisioning, connection and termination are compositions of ordinary programs (K6, K9).

7. **Review of the rewrite (2026-12-06): corrections, no new concept.** G5 is stated over the replayed history and for occurrences (a restore can make a read occurrence readable again). G6 assumes typed creation only for spawns that create executors of $A$, whoever creates them. Termination follows DEM D3 ($n=0$, closed view) and D-I. The registry records endpoints, not channels, and discovery connects to the current owner of the dual. Initial empty payloads are a hypothesis of G5 only; exposure of entry executors is an External API configuration. Lifecycle limits (K7) are safety, not liveness. The K-L4 run covers the whole lifecycle.

8. **Initial configuration $\{u,r\}$ (2026-12-06): adopted** (now Core's bootstrap, `core.md` C7). Two ordinary executors and one empty channel; only $u$ is exposed; types and programs are parameters. The User Worker's right is ordinary. Since commits under a held right do not observe new arrivals (DEM D-V2), a Worker that must see an answer releases and reacquires its right; no refresh operation or special right. Committed external input survives a restore only within the retained journal prefix; an acknowledgement confirms that a commit was applied, not that it is irreversible.

**Removed by the rewrite (design rule 0: no requirement established at the CEM level):**
- **Principal identity.** An observable identity assigned by a trusted creator, with K3.1 names as identities. A program that needs to identify peers keeps its own table (K9).
- **Authentication by channel and `bound` messages.** Root wrote $\mathsf{bound}(e,\iota)$ to tell an executor whom a channel belonged to, and a theorem Core-A authenticated principals. Programs can build it from K1 and G5.
- **The trusted lineage $A_{\mathrm{sys}}$.** The executors of $M_0$ and every system-typed executor they created. Each guarantee now names its conforming set, as in the SEM.
- **System types Root and Provider.** They are now concrete programs (K9) and roles.
- **CEM-level authorization.** A policy is part of a program.
- **External authentication note (old K4.2).** Its content is now K4 and K9: external credentials are a program's concern and a hypothesis on its Worker (S6).

**Rejected alternative (recorded): creation in two commits.** Allocate in one commit, then record and hand over from the updated view in the next. It splits an atomic step, and an activation that ends in between leaves an abandoned allocation that cannot be recognised later. Superseded by K3.1 and K3.2.

## `spec/sel.md`, header

**Provenance.** This document states the approved specification only. Its development (the revision 1–5 proposals and drafts, every review round, the four answers given for each definition, the formalization staging and the final verification) is kept in `reports/`: the revision 5 draft [`../reports/2026-12-08-sel-revision-5-draft.md`](../reports/2026-12-08-sel-revision-5-draft.md) (cited as "record D*n*"), the interface audit [`../reports/2026-12-09-sel-interface-audit.md`](../reports/2026-12-09-sel-interface-audit.md), the revision 4 draft and reviews, and the development history [`../reports/development-history.md`](../reports/development-history.md). Section numbers changed in the v0.1.1 consolidation; the map from earlier numbers is in SEL24.

Items marked **(derived)** add no definition: they show how Core and CEM semantics give the result. Core's definitions, contracts and theorem statements are fixed (v0.1.0); nothing here changes them. A definition that SEL adds ends with four answers: why it is necessary, why it belongs to SEL, why it is not derived, and what it excludes.

## `spec/sel.md`, SEL0, SEL4, SEL5.5, SEL20, SEL21.6: wording

- registry migration (deferred);

#### SEL5.5 Member migration (registry migration deferred)

"registry migration is deferred (SEL0)" (SEL5.5); "registry migration (deferred, SEL5.5)" (SEL21.6); "(L1, `Tool.effectClass`)" (SEL4); "optional, not stated in L1" (SEL20 summary, SEL-A).

## `spec/sel.md`, SEL21.7 Gates (removed sentence)

Non-interference: `git diff v0.1.0` on the Lean sources of Foundations, EM, DEM, SEM, CEM and Core is empty, and their specifications change only editorially (no definition, rule, theorem statement or label).

## `spec/sel.md`, SEL24 Records (as it was)

### SEL24. Records

**Development.** SEL was specified in five revisions (2026-12-06 to 2026-12-09) and approved as revision 5 on 2026-12-09; the interface realization gaps named in that approval (registry `create`, the Auth-to-MCP credential flow, Workspace narrowing and attachment, Model invocation versus provisioning) were closed the same day. Every proposal, review round, correction, decision and the four answers for each definition are in `reports/` (revision 4 proposal, draft and reviews S1, S2; revision 5 proposal and draft, cited as record D*n*; the interface audit; the development history). This document was consolidated for v0.1.1: sections reordered, process notes removed, correspondence tables merged; no definition, contract, hypothesis or theorem statement changed.

**Removed under design rule 0.** Entelia's own authentication, roles, policy language; a Session type or program; Session lifecycle and configuration in SEL; Workspace, Sandbox, Model, MCP, human interaction, Workflow as standard types; a generic Environment type; a Subagent type; an external-effect framework; exactly-once.

**Theorem labels.** SEL-1–SEL-21 and SEL-A are stable across revisions since revision 3 (revision 1's SEL-3 is the definition $\operatorname{KeyedGrounded}$ in T1/A2; its SEL-4, SEL-5, SEL-6 are SEL-3, SEL-4, SEL-5).

**Section map, revision 5 (as approved, 2026-12-09) → this document.**

| Revision 5 | This document |
|---|---|
| SEL0 (with the revision 5 amendments) | SEL0 |
| SEL1 External authorization | SEL2 |
| SEL2 Session (SEL2.1, SEL2.2, SEL2.3) | SEL7 (SEL7.1, SEL7.2, SEL7.3) |
| SEL3 Call protocol | SEL3 |
| SEL4 Tool | SEL4 |
| SEL5 Agent | SEL13 |
| SEL6 Discovery | SEL8 |
| SEL7 Workspace | SEL11 |
| SEL8 Attachment and Sandbox | SEL12 |
| SEL9 Configured provisioning | SEL6 |
| SEL10 Execution patterns | SEL17 |
| SEL11 Standard configuration | SEL18 |
| SEL12 Theorems | SEL20 |
| SEL13 Formalization (L1–L5, runs S1–S3); SEL13.5 | SEL21 (the revision 4 run plans S1–S3 were replaced by SEL22's criteria) |
| SEL13.6 Acceptance criteria | SEL22.1 |
| SEL13.7.1 Witnesses; SEL13.7.1a Observation | SEL21.3; SEL21.4 |
| SEL13.7.2 Runs; SEL13.7.2a Interface realization | SEL22.2 |
| SEL13.7.3, SEL13.7.4 | records (revision 5 draft D18) |
| SEL13.7.5 Limitations; SEL13.7.6 Gates | SEL21.6; SEL21.7 |
| SEL14 Example System | SEL23 |
| SEL15 Records | SEL24 |
| SEL16 Interfaces | SEL1 |
| SEL17 Standard environment (SEL17.1–SEL17.6) | SEL5 (SEL5.1–SEL5.6) |
| SEL18 Auth Service | SEL9 |
| SEL19 User Interaction | SEL10 |
| SEL20 Pure standard Agent | SEL14 |
| SEL21 External functionality | SEL15 |
| SEL22 Model and Tool patterns | SEL16 |
| SEL23 Confinement | SEL19 |

Lean comments and the records cite revision 5's numbers where they were written before this map; the map translates them. Earlier maps (revision 3 → 4; revision 5 draft D*n* → revision 5) are in the revision 5 draft and the git history of this file.

## DESIGN_PRINCIPLES.md, §11 Working Procedure

Current order of work:

| Step | Work | Scope |
|---|---|---|
| 1 | Fix the design principles | All models |
| 2 | Rewrite the EM specification | Executor, lifecycle, composition, history |
| 3 | Complete the EM in Lean | Definitions, theorems, concrete witness |
| 4 | Review and settle the EM | Semantics, minimality, axiom audit |
| 5 | Rewrite the DEM specification | Execution rights, context, commit, recovery |
| 6 | Complete the DEM in Lean | Contracts, safety, recovery, concrete witness |
| 7 | Verify the whole | Refinement, build, axiom audit |
| 8 | Design SEM | From the requirements established then |

