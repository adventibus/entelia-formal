# Track A: operational sufficiency and restorable points

**Proposal, revision 3, 2026-12-15, base `30b7ff2` (v0.1.1).** Revision 2 was approved by the
user's review as the scope of **v0.1.2** (Track A only), and implemented on
`feature/restorable-points` (§10). It follows `CLAUDE.md` rule 2: the four answers are given for
every new definition (§5).

History:
- Revision 1 (`95baefa`): forgotten points $F$ and $\mathsf{forget}$; summary; D-R1–D-R4.
- Revision 2 (`22bea61`): the review of the three-track plan (A, B, C). The changes:
  - sufficiency, not minimality;
  - D-R2 compares observable results, not only states;
  - the boundary at the current point is made explicit;
  - $F$ and $R$ are proved equivalent;
  - the size bound is a separate result, with its limits stated;
  - the incremental-arrivals proof obligations are listed case by case;
  - acceptance runs A1–A4;
  - no interface is introduced for future models;
  - Tracks B and C are assessed under rule 0 (§9).
- Revision 3 (this one): the approval review of revision 2. The version is v0.1.2, not v0.2.0;
  D-R2 is stated as a representation transition with soundness and completeness, defined with no
  journal-reading function; D-R4 is worded as what the representation keeps, not a bound; the
  statements of E-B and D-3 stay unchanged; the abstract transitions still use $J$, only the
  Store does not need it; upper-model preservation is reported only once proved. §10 records
  what was built.

## 0. Summary

The journal $J$ plays two roles, and the models never separate them:

1. **Historical witness.** $J$ is the logical explanation of every state. Identities, replay,
   provenance (G5), type stability (S-1) and SEL's retained histories are all stated over it.
2. **Storage.** By DEM D7, "the DEM state $e$ is the Store's content", and $e$ contains all of
   $J$. Restore may go to any $i\le\lvert J\rvert$.

So the Store must keep every record ever committed, empty commits included, on every run, even
when the live state is bounded.

This proposal separates three kinds of information:

| Kind | Content | Who needs it |
|---|---|---|
| Execution state | $\Sigma(k)$, $\mathrm{Right}$, $\mathrm{Issued}$, the arrivals of held rights | every forward transition |
| Recovery state | a summary $\Sigma_i$ for each restorable point $i$ | restore |
| Historical witness | $J$ | the theorems only; no transition reads it |

The Store must keep the first two. The third stays logical, and every theorem of every model is
still stated over it.

**Guiding principle:** executing a resource must not require keeping information unrelated to its
future semantics or to recovery states that are explicitly kept.

**The change:**
- **New in the DEM:** one piece of metadata, the forgotten points $F$, and one transition,
  $\mathsf{forget}(i)$. Restore requires $i\notin F$.
- **Unchanged:** the EM's semantics. No step, commit, identity, legality, right, view or
  realization rule changes. Foundation, SEM, Core and SEL are unchanged.
- **Today's DEM is the instance $F=\varnothing$.**

It is a generalization, not a feature: global in effect, minimal in placement. It stands on its
own: whatever Track B concludes, it keeps its value (§9).

## 1. Is this an actual problem? (rule 0)

**Purpose and guarantee.** The DEM preserves committed state durably and recovers from the loss of
DEM or Worker local state (`DESIGN_PRINCIPLES.md` §2). D7 states the guarantee as a contract on
the Store: each transition is one atomic, durable change of $e$.

**The deficiency.**
- $e=(k,\mathrm{Right},\mathrm{Issued})$, with $k=(M,J,\eta)$.
- Every commit, the empty commit of E12.3 included, appends to $J$. Only a restore shortens it.
- So a Store that meets D7 holds $\lvert J\rvert$ records, which is unbounded on any unbounded run,
  even when the live state is bounded.

`DESIGN_PRINCIPLES.md` §4 forbids assuming finite representations. Here the model does the
opposite: it rules them out.

**Measured** (entelia `docs/plans/history-lifecycle.md` §7; entelia-sel `docs/plans/f3-audit.md`,
F.4):
- 100 sessions, each created, used and ended one after another, with about 50 live executors:
  275 MB.
- One 200-turn conversation: 643 MB of history.
- 2,000 turns: a 382 MB logical journal for 390 KB of data.

**Not this problem.** Each record carries an executor's whole data, and the services' data grows
per session (SEL4 T0″). These concern the size of the live state, and Track C (§9.2) addresses
them. This proposal removes the obligation to keep history.

## 2. Who reads $J$

| Reader | Where | Needs | Class |
|---|---|---|---|
| `replay M0 J` $=M$ | E5 | the fold's result | execution state |
| `identities M0 J` ($\operatorname{Id}_J$, $\operatorname{CId}_J$) | E4.2; commit, empty commit, acquire | the fold's result | execution state |
| `lastDeclaredContext cre J` | E12.3 `Executable`; acquire | the last record of each live identity, if empty | execution state |
| `Basis` $=(\eta,\lvert J\rvert)$ | E12.4, D-3 | two numbers | execution state |
| `observe k a` | D6 acquire | $M$ | execution state |
| `arrivals J obs cre κ p` | D4; commit (`Realize`) | per held right and endpoint, the writes since observation | execution state |
| `Restore i` | E6, D6 | the replay, identities and declarations of the prefix | recovery state |
| `LegalHistory`, E-D1, E-D3, G3, G5, S-1, `retainedHistory` | the theorems | the whole history | historical witness |

The Engine already works this way: its tables hold the execution state, and its checkpoints hold
the state and the declared contexts (entelia `crates/entelia-engine/src/engine/stored.rs`). The
models do not yet say that this is enough.

## 3. The EM: auxiliary summary, no change of semantics

- **Summary (auxiliary).**
  $\Sigma(M_0,J)=(\operatorname{Replay}(M_0,J),\operatorname{Id}_J,\operatorname{CId}_J,\bar V_J,\lvert J\rvert)$.
  $\bar V_J$ is `lastDeclaredContext` restricted to identities live in $\operatorname{Id}_J$. For
  $k=(M,J,\eta)$: $\Sigma(k)=(\Sigma(M_0,J),\eta)$.
- **Freshness stays where it is.** It is $(\eta,\lvert J\rvert)$, $\operatorname{Id}_J$ and
  $\operatorname{CId}_J$ in the EM, and $\mathrm{Issued}$ in the DEM. No abstract freshness
  interface is introduced for later models: a common structure is extracted once two models have
  proved it, not before.
- **E-Σ1 (folds factor).** For $J=J_1J_2$, each component of $\Sigma(M_0,J)$ is the fold over
  $J_2$ started from $\Sigma(M_0,J_1)$, with indices from $\lvert J_1\rvert+1$.
- **E-Σ2 (summary sufficiency).** Assume $\Sigma(k_1)=\Sigma(k_2)$. Then:
  - $\operatorname{Commit}(k_1,a,w,k_1')$ holds exactly when $\operatorname{Commit}(k_2,a,w,k_2')$
    does, with the same new record, and then $\Sigma(k_1')=\Sigma(k_2')$;
  - the same holds for $\operatorname{EmptyCommit}$;
  - $\operatorname{Executable}$ and $\operatorname{Basis}$ agree.
- **E-Σ3 (restore).** The summary after $\mathsf{restore}(i)$ is $(\Sigma(M_0,J_{\le i}),\eta+1)$.

## 4. The DEM: restorable points

### 4.1 State and transitions

- **State.** $e=(k,\mathrm{Right},\mathrm{Issued},F)$ with
  $F\subseteq\{0,\dots,\lvert J\rvert\}$, and $e_0=(k_0,\bot,\varnothing,\varnothing)$.
- **Transitions.** Acquire, release, revoke, commit and the empty commit are unchanged, and keep
  $F$. Two rows change or are new:

| Transition | Premise | Effect on $F$ |
|---|---|---|
| $\mathsf{restore}(i)$ | $i\le\lvert J\rvert$, **$i\notin F$** | $F:=\{f\in F\mid f<i\}$ (indices above $i$ will be reused by the next generation's records) |
| $\mathsf{forget}(i)$ (new) | $i\le\lvert J\rvert$ | $F:=F\cup\{i\}$; nothing else changes |

- **Why $F$ in the state.** With $F$, the commit rules stay literally unchanged, which is what keeps
  the change orthogonal.
- **The sparse form.** The derived set of restorable points
  $R=\{0,\dots,\lvert J\rvert\}\setminus F$ is what a Store keeps.

**D-R0 (the two forms are equivalent).** In every reachable state, $R$ evolves as:

| | $R$ |
|---|---|
| initial | $\{0\}$ |
| commit, empty commit ($N=\lvert J\rvert$) | $R\cup\{N+1\}$ |
| $\mathsf{forget}(i)$ | $R\setminus\{i\}$ |
| $\mathsf{restore}(i)$, $i\in R$ | $R\cap\{0,\dots,i\}$ |
| acquire, release, revoke | unchanged |

And $F$ is recovered as $\{0,\dots,\lvert J\rvert\}\setminus R$. So either form can be used in
the specification. The Store keeps $R$.

**The current point.** These are three different things:

- **The current state.** It is always kept: it is $\Sigma(k)$, the execution state.
- **Restoring to the current point.** This is not a no-op: it increments $\eta$ and ends every
  right. It is allowed exactly when $\lvert J\rvert\notin F$.
- **Forgetting the current point.** This is allowed, and makes $\mathsf{restore}(\lvert J\rvert)$
  refused.

The current point is **not** restorable implicitly. Treating it so would be a different machine
from the one above, and the specification says which one it is.

### 4.2 D7, restated

The Store's content is a representation $\operatorname{Rep}(e)$ that determines:

- $\Sigma(k)$, $\mathrm{Right}$, $\mathrm{Issued}$ and $R$;
- for each restorable point $i<\lvert J\rvert$, the summary $\Sigma_i=\Sigma(M_0,J_{\le i})$;
- for each held right $(w,x,n,\Lambda,j)$, the accumulated arrivals $\mathcal A(p)$ for each
  endpoint $p$ of $\Lambda$.

Each transition is one atomic, durable change of $\operatorname{Rep}(e)$. The historical witness
$J$ is not Store content.

How a Store holds $\Sigma_i$ is not specified: a checkpoint, a checkpoint plus records, or records
from $M_0$. Neither is how it shares structure between summaries.

**Recovery (D12, the robustness table).** "The journal is the authority" becomes "the execution
state is the authority". After a Worker failure, a revoke or a restore, recovery reads nothing
below the current point.

### 4.3 Results

**D-R1 (forget changes no EM state).** $\mathsf{forget}$ leaves $k$, $\mathrm{Right}$ and
$\mathrm{Issued}$ unchanged. D-1 extends to it, so these hold unchanged: E-S, E-D, D-2–D-5, D-4,
D-V and D-T.

The basis results (E-B, D-3) are about EM commits and restores. $\mathsf{forget}$ is an EM stutter:
it changes neither $\eta$ nor $\lvert J\rvert$. So "every transition strictly increases the basis"
is stated for commits and restores only. G3 freshness is unchanged.

**D-R2 (operational sufficiency).** Let $e_1$ and $e_2$ be reachable, with
$\operatorname{Rep}(e_1)=\operatorname{Rep}(e_2)$. For every label $l$: if
$e_1\xrightarrow{l/o}e_1'$, then $e_2\xrightarrow{l/o}e_2'$ with the same observable result $o$
and $\operatorname{Rep}(e_1')=\operatorname{Rep}(e_2')$. Rep equality is symmetric, so the
statement holds in both directions. The observable result $o$ is what the DEM and the CEM's Engine
API (K4) already expose:

| Transition | $o$ |
|---|---|
| acquire | enabled or not; the observed view |
| commit, empty commit | applied or not; the realized steps $t$, the renaming $\rho$, the continued right |
| release, revoke | the right ended |
| restore | enabled or not; the restored execution state |
| forget | the new $R$ |
| (query) | $\operatorname{Executable}_{\mathrm{DEM}}$ |

Reading past records, and audit, are not in its scope.

This is **sufficiency, not minimality**. It proves that the DEM is realized exactly without the
historical witness. It does not claim that $\operatorname{Rep}$ is the smallest such
representation, and nothing here needs that claim.

**D-R3 (full history is an instance).** The runs without $\mathsf{forget}$ are exactly today's DEM
runs, with $F=\varnothing$ throughout.

**D-R4 (size).** A separate result from D-R2:

$$\operatorname{size}(\operatorname{Rep}(e))\le\operatorname{size}(\Sigma(k))+\sum_{i\in R,\ i<\lvert J\rvert}\operatorname{size}(\Sigma_i)+\operatorname{size}(\mathrm{Right})+\operatorname{size}(\mathcal A)+\operatorname{size}(\mathrm{Issued})+\operatorname{size}(R)+c.$$

Here $c$ covers the numbers $\eta$ and $\lvert J\rvert$, whose sizes are logarithmic. Its scope:

- **What it shows.** Its terms are computed from $\Sigma$, the retained summaries, and the rights,
  arrivals, $\mathrm{Issued}$ and $R$. None of them grows with the number of records. The
  obligation to store raw history is gone.
- **What it does not show.**
  - Bounded storage for a program whose live state grows without bound.
  - Bounded storage for a deployment that keeps an unbounded number of restorable points.
  - The bound is for full summaries. Structural sharing between summaries is an implementation
    matter.
- **$\mathrm{Issued}$, at two levels.**
  - In the DEM it is an abstract set, and its size is a term of the bound.
  - A realization that issues right identities in order represents it as a counter. That is shown
    on the concrete run, not added to the DEM.

### 4.4 Incremental arrivals: the proof obligations of D-R2

$\mathcal A$ must agree with D4's
$\operatorname{arrivals}(J,j,\mathrm{cre},\operatorname{CId}_J,p)$ after every transition. The
monoid is arbitrary and commutative, possibly not cancellative, so $\mathcal A$ is only ever
extended by $+$ and never decreased.

| Case | Update | To prove |
|---|---|---|
| acquire | $\mathcal A:=0$ on the observed endpoints | D4 at $j=\lvert J\rvert$: an empty sum |
| a commit by another actor | $\mathcal A(p):=\mathcal A(p)+\operatorname{writesTo}(\bar p,r)$ | the drop index is $\max(j,\operatorname{alloc}(p))$, and $\operatorname{alloc}(p)\le\lvert J\rvert$ for an endpoint already in the view |
| the right's own commit | own records contribute $0$; $\mathcal A$ is carried to $\Lambda''$ through $\rho$ | renaming: $\mathcal A''(\rho\,p)=\mathcal A(p)$ |
| a spawn or dup allocating a known name | the new endpoint gets $0$ (`zeroAt`) | its allocation index is $\lvert J\rvert+1$, so D4's sum is empty |
| an endpoint leaving the view (transfer, close) | the entry is dropped | D4 is only required on $O^\Lambda$ |
| a name reused after a close | as for allocation | E-E1: while $a$ owns an end, no other executor removes its channel, so $\operatorname{CId}$ of a viewed endpoint is fixed |
| release, revoke, $\mathsf{term}$ | the right and its $\mathcal A$ go | — |
| restore | every right ends; $\mathcal A=\varnothing$ | D-5 |
| forget | unchanged | D-R1 |

The renaming and name-reuse rows are the only parts that are not mechanical. They are proved first
(stage A2), and the statement is fixed only after that (rule 7).

## 5. The four answers

**$F$ (or, equivalently, $R$) and $\mathsf{forget}$**
- **Why necessary.** Without them, $\mathsf{restore}(i)$ is enabled for every
  $i\le\lvert J\rvert$. A Store that realizes the DEM must then determine
  $\operatorname{Replay}(M_0,J_{\le i})$ for every $i$, which in general is all of $J$. With them,
  D-R2 and D-R4 can be stated.
- **Why this model.**
  - The Store and durability are the DEM's (D7).
  - The EM is the synchronous reference machine. Its history is logical, and any prefix may be
    restored there.
  - $F$ is DEM metadata, like $\mathrm{Right}$ and $\mathrm{Issued}$: never journaled or replayed,
    and read by no EM premise.
- **Why not derived.** Which past points a realization can still rebuild is a decision taken over
  time. Nothing in $k$, $\mathrm{Right}$ or $\mathrm{Issued}$ determines it.
- **What it excludes.** Only restores to forgotten points. The excluding transition is optional:
  with no $\mathsf{forget}$, nothing is excluded (D-R3).

**$\Sigma$, $\mathcal A$ and $\operatorname{Rep}$**
- They are auxiliary: they name values the models already compute (D4's arrivals included), and
  add no semantic commitment.
- They are needed to state D-R2 and D-R4.

**Rejected**
- **A horizon $H$.** It is the special case $F=\{0,\dots,H-1\}$, so a separate concept would be a
  second name for one meaning.
- **A per-record "transient" flag.** It would change the EM record for a choice that belongs to
  realizations. "Temporary" means that the points a record serves are forgotten. The records a
  Store needs then follow from $\operatorname{Rep}$.
- **Specifying nothing.** Since E6 is a relation, an Engine may already decline restores, but D7
  would still make $J$ Store content.
- **$F$ in the EM.** It would make the EM model storage.
- **A freshness interface for later models.** See §3.

## 6. Above the DEM

- **CEM (K4).**
  - The Engine API is exactly the DEM transitions, so it gains $\mathsf{forget}$.
  - $\mathsf{restore}(i)$ with $i\in F$ is refused and changes nothing.
  - Who may forget is not a model concern, as for restore.
- **SEM, Core, SEL.**
  - Their guarantees are about runs and the historical witness, and restores appear in them only
    universally. So they cover runs with $\mathsf{forget}$.
  - No statement requires a particular point to stay restorable. This is checked statement by
    statement in stage A4 (§8).
- **Engine and deployment (not Formal).**
  - Which points to forget is policy: a window of recent points, save points, an operator horizon.
  - A temporary executor's records go once no restorable point needs them.
  - Logs kept for inspection or audit are an Engine policy, apart from $F$.
  - The pending entelia `journal-retention-proposal.md`: its `retain --before H` is a sequence of
    $\mathsf{forget}$.

## 7. Acceptance runs (rule 8)

| Run | Scenario | Property |
|---|---|---|
| A1 | A bounded-state executor run repeatedly, with old points forgotten | at two states far apart, $\operatorname{Rep}$ differs only in $\lvert J\rvert$ and $R$'s current element; the raw history kept does not grow |
| A2 | A right held across many commits by others, with arrivals | the commit realized from $\mathcal A$ equals the one realized from $J$ (D4) |
| A3 | Name reuse after a close, and several restores, one of them to a forgotten point (refused) | no confusion of identities or arrivals; the refused restore changes nothing |
| A4 | $C=(\mathbb N,\max,0)$, non-cancellative | the read residual is kept exactly, from $\mathcal A$ |

They extend `Distributed/Run.lean`. Its run already uses $(\mathbb N,\max,0)$ and a restore that
ends two rights.

## 8. Stages and approvals

Each stage is approved on its own, in the order of rule 3. Lean module names are decided when a
stage starts; they do not shape the model.

| Stage | Content | Adds | Approval |
|---|---|---|---|
| A1 Summary sufficiency | E-Σ1–E-Σ3 | auxiliary definitions and lemmas, no semantics | can start on your go-ahead |
| A2 Incremental arrivals | §4.4, against D4/D5 | auxiliary definition and lemmas | can start on your go-ahead |
| A3 Restorable representation | $F$, $\mathsf{forget}$, restore's premise, D7, D-R0–D-R4, runs A1–A4, K4 | **semantics** (DEM state and transition) | after A1 and A2 are proved and the boundary conditions reviewed |
| A4 Preservation | every SEM, Core and SEL statement that mentions restore, re-checked | nothing | with A3 |

Version: A3 changes D1, D6 and D7 of the closed v0.1.0 models. The approval review chose
**v0.1.2** for Track A. No version or tag changes without your instruction.

## 9. Tracks B and C: assessment

### 9.1 Track B (history independence, selective restore)

**Rule 0.**
- The motivating problem is that a restore is global: rolling back one session rolls back every
  session.
- No established requirement asks for per-session or selective restore: not entelia-app
  `production.md`, not the SEL target, not the gate.
- The storage problem does not need it: Track A removes the history obligation with a linear
  journal.
- So Track B is a research question, not a work item. It does not enter the models until a
  requirement is stated.

**If it is opened, the order is the review's:**
1. **Strict commutation of M5 executions on disjoint closed components.** A theorem derived from
   Foundation's frame properties, with no new definition. It is about resource states only, not
   about history or identity.
2. **Semantic commutation** (the same channel, `xfer`, `dup`, observation). This is a separate
   question, with counterexamples required. It must also be settled whether it can be stated over
   EM journals, or only over DEM traces. The EM gets no views or rights to make it provable.
3. **Event identities.**
   - Freshness is proved from the transitions, as E-D3 is today, never assumed.
   - The CEM's $(x,n,i)$ names are a candidate realization, not an EM concept.
   - The generation may stay as the freshness mechanism.
   - Basis-based rejection of stale proposals (E12.4) is re-examined separately.
4. **History equivalence.** It needs replay coherence, extension congruence (a commit on a class is
   independent of the representative) and identity coherence.
5. **Cuts.** They are defined on equivalence classes. Restore to a kept cut and restore to the
   closure of an arbitrary event set are different contracts. The second may need more metadata
   than Track A's $\operatorname{Rep}$, and its sufficiency is proved anew.

Track A's linear summary is not claimed to be sufficient for a partial-order history.

### 9.2 Track C (lifetimes in Core and SEL)

This uses the existing models; it is not a Formal change. Its work belongs in entelia-sel
(`docs/plans/state-lifecycle.md`, F.4), where it has partly started: a session's own executors end
with it, and the SEL4 T0″ proposal. Points to carry there:

- **Lifetime.** Each piece of logical state is owned by an executor whose lifetime matches it.
  Short executors are not a goal in themselves.
- **Provider and invocation independence is not automatic.** A provider that keeps the spawn
  channel, passes new endpoints, or reads results stays dependent. Only a lifecycle pattern with
  stated sufficient conditions gives independence, after handover. Core C6.4–C6.5 composition
  and creation independence are the basis.
- **A one-shot invocation ends by the existing rules.** The steps are:
  1. provision;
  2. execute;
  3. complete;
  4. discharge its obligations, retry obligations included;
  5. detach: give back its endpoints;
  6. `term`, under the Foundation's and the DEM's termination conditions;
  7. physical reclamation, by Track A.

  A retry obligation that outlives the invocation moves to another live owner. It must not
  accumulate in the provider.
- **Branching from a past context.** No established requirement asks for it. If one appears,
  it is a typed initialization, $\operatorname{BranchInit}_\tau(h,c,d)$, of an Agent's program
  relation: a legal `spawn` with new capabilities obtained by lookup or provisioning. It is not an
  Engine sanitization of data. It is Formal only if it is an interoperability contract between
  Agents.

## 10. Implementation (v0.1.2, `feature/restorable-points`)

The approval review's work order, as done. Every stage passed the Lean gates of `CLAUDE.md`
(build; `Checks.lean` reports only `propext` and `Quot.sound`; `lake env leanchecker Entelia`
exits 0; no `sorry`, `admit` or `axiom`).

| Stage | Commit | Content |
|---|---|---|
| 1 EM summary | `abc6428` | `Execution/Summary.lean`, `Proofs/Summary.lean`: E-Σ1 (`summarize_append`), E-Σ2 (`commit_iff_summary`, `emptyCommit_iff_summary`, `executable_iff_summary`, `basis_summary`, `summarize_after_commit`), E-Σ3 (`restore_iff_summary`). No EM definition changed. |
| 2 Incremental arrivals | `4864b03` | `Distributed/Arrivals.lean`, `Proofs/Arrivals.lean`: `arrivalsStep` (§4.4, one record at a time), `arrivals_append_single` on live channels, `realizationWalk_congr` and `realize_iff_with` (the realization reads arrivals only at the view's endpoints). |
| 3 Restorable points | `df3c0d1` | `DEMState.forgotten`, `Label.forget`, `DEMStep.forget`; restore requires $i\notin F$ and keeps $\{f\in F\mid f<i\}$. `Proofs/Restorable.lean`: D-R0 per transition, D-R1 (`forget_keeps`, `forget_keeps_basis`), D-R3. The `forget` case added to every proof by cases on a DEM or CEM transition. |
| 4 Sufficient representation | `824698d` | `Representation`, `Represents`, `RepStep` (no journal in any premise or effect); `representation_complete`, `representation_sound`, `representation_sufficient` for reachable states, with the appended record as the observable result. |
| 5 Preservation, 6 Acceptance runs | `c5dc70c` | No SEM, CEM, Core or SEL statement changed: their diffs are the `forget` case in proofs and the new field in the restore states of their runs. `RestorableRun.lean`: A2/A4 (arrivals $3$ kept exactly by every representation, payload $5+3=5$; the commit as a representation transition), A3 (restore to a forgotten point refused, a second restore accepted, generation $2$), A1 (one saved summary when earlier points are forgotten); `represented_of_reachable`, `saved_only_current`. |
| 7 Publication | this commit | `spec/execution.md` E13; `spec/distributed.md` D0, D1, D4, D6, D7, D8, D9, D10, D12, new D13; `spec/cem.md` K4; `spec/overview.md`; `DESIGN_PRINCIPLES.md`; the paper; the glossary; `docs/releases/0.1.2.md` (draft, unreleased). |

| 8 Locality and forgetting under a held right | the commit after `7e8e152` | `Proofs/ViewOrigin.lean`: `own_commit_view_origin` (after an own commit every view endpoint was in the view or is on a channel the commit allocated). `Proofs/Locality.lean`: `RepresentsOnViews`, `Representation.AgreeOnViews`, `repStep_agree`, D-R2 on views, `representsOnViews_drop_arrivals`. Run: every point up to the current one forgotten while two rights are held; restore to the current point refused; the held right commits, its arrival from a representation on views; the new point the only restorable one. D12's quiescence wording corrected (revoke and forget can follow, and a restore only to a restorable point). No new semantic primitive. |

**Differences from the proposal.**

- *The representation's arrivals.* `Represents` requires agreement with D4 at every endpoint of
  a live channel. The locality follow-up (stage 8) proves that agreement at the endpoints of held
  views suffices (`RepresentsOnViews`, D-R2 on views), and that an ended right's arrivals can be
  dropped.
- *Observable results.* D-R2 is proved with the appended record (its realized steps included) as
  the observable result, for every label but restore, plus representation of the target. The
  observed view of an acquire and the continued right are components of the representation, so
  they agree by `Represents.right`.
- *D-R4.* Stated structurally: `Representation` has no journal component; `saved_only_current`
  shows the case of one saved summary. No size function is defined.
- *A1, name reuse in A3.* The run shows one saved summary after forgetting; it does not run a
  bounded-state executor over many commits, and name reuse after a close is exercised by the EM
  and DEM runs already, not again with forgotten points.

