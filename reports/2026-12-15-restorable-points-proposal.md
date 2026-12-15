# History and what the Store keeps: restorable points

**Proposal, 2026-12-15, `docs/retention-proposal`, base `30b7ff2` (v0.1.1).** A proposal only:
`spec/` and Lean are unchanged. It follows `CLAUDE.md` rule 2: the four answers are given for every
new definition (§4), and nothing is written into the models before approval.

## 0. Summary

The journal $J$ plays two roles, and the models never separate them:

1. **History.** $J$ is the logical explanation of every state. Identities, replay, provenance (G5),
   type stability (S-1) and the retained histories of SEL are all stated over it.
2. **Storage.** By DEM D7, "the DEM state $e$ is the Store's content", and $e$ contains all of
   $J$. Restore may go to any $i\le\lvert J\rvert$.

As a result the Store must keep every record ever committed, empty commits included, on every run.
That holds even when the live state is bounded. This proposal separates the two roles:

- **History stays as it is.** $J$ remains logical history, and every theorem of every model is
  still stated over it. Nothing in the EM changes.
- **The Store keeps a representation.** It keeps the current *summary* of the history and a
  summary at each *restorable point*. One new piece of DEM metadata, the set $F$ of *forgotten
  points*, and one new DEM transition, $\mathsf{forget}(i)$, say which points are no longer
  restorable.
- **Two new theorems:**
  - D-R1: forgetting changes no EM state.
  - D-R2: the DEM is determined by its Store representation, whose size depends on the live
    state and the number of restorable points, not on $\lvert J\rvert$.

**It is a generalization, not a feature.** Today's DEM is exactly the instance $F=\varnothing$:
no run, transition or theorem is lost. The change is orthogonal to execution:

- no step, commit, identity, legality, right, view or realization rule changes;
- the only premise that changes is restore's ($i\notin F$).

It is global in effect, because every model inherits the split. Its placement is minimal: one
model, the DEM, which owns the Store (D7).

## 1. Is this an actual problem? (rule 0)

**Purpose and guarantee.** Entelia runs programs in a safe distributed execution environment
(`overview.md` §1). The DEM's responsibilities include "preserving committed state durably" and
"recovering from the loss of DEM or Worker local state" (`DESIGN_PRINCIPLES.md` §2). D7 states
the guarantee as a contract on the Store: each transition is one atomic, durable change of $e$.

**The deficiency.**
- $e=(k,\mathrm{Right},\mathrm{Issued})$ with $k=(M,J,\eta)$.
- Every commit, including the empty commit of E12.3, appends to $J$.
- Only a restore shortens $J$.

So a Store that meets D7 holds $\lvert J\rvert$ records, which is unbounded on any unbounded run.
Take a system whose live state stays bounded: a Session server where every session ends, or an
executor that wakes, finds nothing and declares $()$. The model still requires storage that grows
without limit. Nothing in the model lets a realization keep less and still be a realization.

This is a mathematical gap, not an implementation preference. The required representation is
infinite, and `DESIGN_PRINCIPLES.md` §4 already says not to assume finite representations. The
gap is the opposite: the model rules finite ones out.

**Measured** (entelia `docs/plans/history-lifecycle.md` §7; entelia-sel `f3-audit.md`, F.4):
- 100 sessions, each created, used and ended one after another, with live executors bounded at
  about 50: the store grows to 275 MB.
- One 200-turn conversation: 643 MB of history.
- At 2,000 turns: a 382 MB logical journal for 390 KB of data.

**Not this problem.** Each record carries an executor's whole data (`comp`), and the shared
services' data grows per session (SEL4 T0″). Both concern the size of the *live state*. This
proposal bounds history, and those bound state. The two are independent.

## 2. Who reads $J$, and what for

Every place the models read the journal:

| Reader | Where | Needs | Class |
|---|---|---|---|
| `replay M0 J` $= M$ | E5, $\operatorname{Valid}_E$ | the fold's result, $M$ | summary |
| `identities M0 J` ($\operatorname{Id}_J$, $\operatorname{CId}_J$) | E4.2; premise of commit, empty commit, acquire | the fold's result: a map on current names | summary |
| `lastDeclaredContext cre J` | E12.3 `Executable`; acquire | per live identity, the last record if empty | summary |
| `Basis` $=(\eta,\lvert J\rvert)$ | E12.4, D-3 | two numbers | summary |
| `arrivals J obs cre κ p` | D4; premise of commit (`Realize`) | per held right and endpoint, the writes since observation | per held right |
| `observe k a` | D6 acquire | $M$ only | summary |
| `Restore i`: `replay M0 (J.take i)`, `J.take i` | E6, D6 | the replay, identities and declarations of the prefix | **per restorable point** |
| `LegalHistory`, E-D1, E-D3, G3, G5, S-1 `creationData`, `retainedHistory` | theorems of the EM, CEM, SEM, Core and SEL | the whole history | **proof only**: no transition reads them |

So:
- Every forward transition reads $J$ only through a fold over it, its **summary**, plus the
  arrivals of held rights.
- Restore reads the summary of a prefix.
- Only theorems read the whole history, and theorems are about runs, not about what a Store holds.

The Engine already works this way. Its tables (`executor`, `channel`, `right`) hold the summary,
and its checkpoints hold the state plus the declared contexts (entelia
`crates/entelia-engine/src/engine/stored.rs`). The models do not yet say that this is enough.

## 3. The generalization

### 3.1 EM: no change of semantics; auxiliary definitions and lemmas

- **Summary (auxiliary).**
  $\Sigma(M_0,J)=\bigl(\operatorname{Replay}(M_0,J),\ \operatorname{Id}_J,\ \operatorname{CId}_J,\ \bar V_J,\ \lvert J\rvert\bigr)$,
  with $\bar V_J(\mathrm{cre})=\mathtt{lastDeclaredContext}\ \mathrm{cre}\ J$ for identities live in
  $\operatorname{Id}_J$. For $k=(M,J,\eta)$: $\Sigma(k)=(\Sigma(M_0,J),\eta)$.
- **E-Σ1 (folds factor).** For $J=J_1J_2$, each component of $\Sigma(M_0,J)$ is the corresponding
  fold over $J_2$ started from $\Sigma(M_0,J_1)$, with indices from $\lvert J_1\rvert+1$.
  `replayFrom`, `identitiesFrom` and `lastDeclaredContext` are already folds, so the proofs are
  inductions.
- **E-Σ2 (forward transitions read the summary only).** If $\Sigma(k_1)=\Sigma(k_2)$, then:
  - $\operatorname{Commit}(k_1,a,w,k_1')$ implies $\operatorname{Commit}(k_2,a,w,k_2')$, where
    $k_2'$ appends the same record and $\Sigma(k_1')=\Sigma(k_2')$;
  - the same holds for $\operatorname{EmptyCommit}$;
  - $\operatorname{Executable}$ and $\operatorname{Basis}$ agree.
- **E-Σ3 (restore reads the prefix's summary).** The summary after $\mathsf{restore}(i)$ is
  $(\Sigma(M_0,J_{\le i}),\eta+1)$.

These lemmas commit to nothing new: the definition of $\Sigma$ is only a name for values the
models already compute. The EM keeps restore to any committed prefix. Restore remains a logical
possibility of the reference machine.

### 3.2 DEM: forgotten points

- **State.**
  $e=(k,\mathrm{Right},\mathrm{Issued},F)$, with $F\subseteq\{0,\dots,\lvert J\rvert\}$ the
  **forgotten points**, and $e_0=(k_0,\bot,\varnothing,\varnothing)$. The **restorable points**
  are $\{0,\dots,\lvert J\rvert\}\setminus F$.
- **Transitions (D6).** Acquire, release, revoke, commit and the empty commit are unchanged, and
  they keep $F$. Two rows change or are new:

| Transition | Premise | Effect |
|---|---|---|
| $\mathsf{restore}(i)$ | $i\le\lvert J\rvert$, **$i\notin F$** | as today; $F:=\{f\in F\mid f<i\}$ |
| $\mathsf{forget}(i)$ (new) | $i\le\lvert J\rvert$ | $F:=F\cup\{i\}$; nothing else changes |

- **Why restore cuts $F$ at $i$.** Above $i$, indices are reused by the records of the next
  generation. They are new points, so nothing is forgotten about them.
- **D7 (restated).** The Store's content is a representation of $e$ that determines:
  - the summary $\Sigma(k)$;
  - $\mathrm{Right}$, $\mathrm{Issued}$ and $F$;
  - for each restorable point $i<\lvert J\rvert$, the summary $\Sigma(M_0,J_{\le i})$;
  - for each held right, the arrivals since its observation, per endpoint of its view.

  Each transition is one atomic, durable change of that representation. The logical history $J$
  is not Store content: the theorems speak about it, and the Store does not hold it. How a Store
  holds a prefix summary (a checkpoint, a checkpoint plus records, or the records themselves) is
  not specified.
- **Recovery (D12, the robustness table).** "Resumption from the committed state: the journal is
  the authority" becomes "the summary is the authority". A new activation observes $M$, and
  $\operatorname{Executable}$ reads $\operatorname{Id}$ and $\bar V$. Recovery after a Worker
  failure, a revoke or a restore therefore needs no record below the current point.

### 3.3 Results

| ID | Statement |
|---|---|
| D-R1 Forget is not an EM transition | $\mathsf{forget}$ leaves $k$, $\mathrm{Right}$ and $\mathrm{Issued}$ unchanged. D-1 extends: every transition leaves $k$ unchanged or is an EM transition. So every reachable DEM state still has a $\operatorname{Reach}$-able EM state, and E-S, E-D, D-2–D-5, D-4, D-V and D-T hold as they are. |
| D-R2 The Store representation determines the DEM | Let $\operatorname{Rep}(e)$ be the content listed in D7. If $\operatorname{Rep}(e_1)=\operatorname{Rep}(e_2)$ and $e_1\xrightarrow{l}_D e_1'$, then $e_2\xrightarrow{l}_D e_2'$ for some $e_2'$ with $\operatorname{Rep}(e_1')=\operatorname{Rep}(e_2')$, and acquire gives both the same view. So the DEM is realized by a Store that holds only $\operatorname{Rep}(e)$. That content is bounded by the live summary, times one plus the number of restorable points, plus the views and arrivals of held rights. $\lvert J\rvert$ appears only as a number. |
| D-R3 Full history is the instance $F=\varnothing$ | The runs without $\mathsf{forget}$ are exactly today's DEM runs, with $F=\varnothing$ throughout. |
| D-R4 Fresh bases and identities | $\mathsf{forget}$ changes neither $\eta$ nor $\lvert J\rvert$ nor $\mathrm{Issued}$. E-B (strictly increasing bases), D-3 (at most once) and G3 (freshness) hold across forget, with unchanged proofs. Indices and generations are never renumbered. |

**Arrivals.** For D-R2, arrivals must update incrementally:

$$\operatorname{arrivals}(J\,r)=\operatorname{arrivals}(J)+\text{the contribution of }r.$$

A channel allocated in $r$ starts at $0$, as `zeroAt` already says. So a held right with an old
observation position pins no records. The Store keeps one accumulated value per endpoint of its
view.

### 3.4 Above the DEM

- **CEM (K4).**
  - The Engine API is "exactly the DEM transitions", so it gains $\mathsf{forget}$.
  - $\mathsf{restore}(i)$ with $i\in F$ is refused and changes nothing.
  - Who may forget, and when, is not a model concern, as for restore.
  - The ingress rule already says that input "survives a restore only within the retained journal
    prefix"; nothing more is needed.
- **SEM, Core, SEL: no change.** Their guarantees are over runs and the logical history
  ($J_t$, $\operatorname{retainedHistory}$, G5), and restores appear only universally ("after a
  restore …"). A run with $\mathsf{forget}$ has fewer restores, so every statement covers it.
  None of these models requires a particular point to stay restorable.

## 4. The four answers

**$F$ (forgotten points) and $\mathsf{forget}$**
- **Why necessary.** Without them, $\mathsf{restore}(i)$ is enabled for every $i\le\lvert J\rvert$.
  Any Store that realizes the DEM must then determine $\operatorname{Replay}(M_0,J_{\le i})$ for
  every $i$, which in general means all of $J$. With them, D-R2 can be stated: a Store of size
  independent of $\lvert J\rvert$ realizes the DEM.
- **Why this model.**
  - The Store and durability are the DEM's (D7).
  - The EM is the synchronous reference machine, in which history is logical and any prefix may be
    restored. Putting $F$ there would make the EM model storage.
  - $F$ is DEM metadata, like $\mathrm{Right}$ and $\mathrm{Issued}$: never journaled or replayed,
    and read by no EM premise.
- **Why not derived.** Which past points a realization can still rebuild is a decision taken over
  time. Nothing in $k$, $\mathrm{Right}$ or $\mathrm{Issued}$ determines it.
- **What it excludes.**
  - Only restores to forgotten points.
  - No commit, acquire, release or revoke, and no restore to a point that has not been forgotten.
  - The excluding transition is optional, so with no $\mathsf{forget}$ nothing is excluded (D-R3).

**$\Sigma$ and $\operatorname{Rep}$**
- Auxiliary: they name values the models already compute, and add no semantic commitment
  (`DESIGN_PRINCIPLES.md` §3, "proof auxiliaries").
- They are needed to state D-R2, the bounded-Store claim, which cannot be stated without them.

**Rejected alternatives**
- **A horizon $H$ ("no restore below $H$").**
  - It is the special case $F=\{0,\dots,H-1\}$.
  - The general form also allows keeping save points below the horizon while forgetting the points
    between them, which is the "retainable versus temporary" choice.
  - A separate horizon would be a second concept for one meaning.
- **A per-record "transient" flag in the record or the steps.**
  - It would change the EM record and replay, for a choice that belongs to realizations.
  - "Temporary" means "the points this record's history serves are forgotten". $F$ already
    expresses that, and the records the Store needs follow from $\operatorname{Rep}$.
- **Keeping restore everywhere and specifying nothing.**
  - E6 is a relation, so an Engine may decline restores even now (entelia
    `journal-retention-proposal.md` §8.1).
  - But D7 would still make $J$ Store content, and no theorem would say that keeping less is a
    correct realization. The gap of §1 would stay.
- **Making the EM state include $F$.** Rejected, see "Why this model".

## 5. What this means for the Engine and SEL (not Formal; for orientation)

- **Policy is outside the models.** Which points to forget is a deployment or SEL policy: a
  window of recent points, save points at session-turn ends or hourly, an operator horizon.
  The models give the contract; the policy chooses the points.
- **Records follow from the points.**
  - A record is needed only to rebuild a restorable point's summary from an earlier summary.
    A checkpoint at that point removes the need.
  - So a temporary executor's records go once no restorable point needs them: Model calls,
    Sandbox runs, the steps inside an Agent's turn, empty commits.
- **Logs kept for inspection or audit are not a model concept.** No transition reads them. Such
  retention is an Engine and deployment policy, apart from $F$.
- **The pending horizon proposal maps onto this one.** In entelia
  `journal-retention-proposal.md`, the operation `retain --before H` is a sequence of
  $\mathsf{forget}$. Its `beyond_retention` answers (`outcome`, inputs, outputs) are Engine API
  matters above K4. A refused restore is K4's.

## 6. Changes, when approved

Specification:
- `spec/distributed.md`:
  - D1: the state;
  - D6: the transitions table and the restore premise;
  - D7: restated as in §3.2;
  - D8: D-R1–D-R4;
  - D9: what each definition is for;
  - D10: the Lean correspondence;
  - D12: the recovery row.
- `spec/execution.md`: a short section on the summary (E-Σ1–E-Σ3), marked auxiliary.
- `spec/cem.md` K4: $\mathsf{forget}$ in the Engine API; a refused restore.
- `spec/overview.md` and `DESIGN_PRINCIPLES.md` §2:
  - the DEM keeps "a representation of" committed state;
  - "any committed prefix can be restored" stays the EM's statement, and the DEM's restorable
    points are named.
- Glossary (`reports/naming/proposal.md` §2): **restorable point** / **forgotten point** /
  **forget**. They are distinct from **retained history** (the commits of one executor in $J$)
  and from Core's R-2 "retention" (a Registry property). The word "retention" is not used for $F$.

Lean:
- `Execution/Summary.lean` and `Execution/Proofs/Summary.lean` (E-Σ1–E-Σ3).
- `Distributed/Machine.lean`: a field `forgotten : Nat → Prop`, the label `forget`, the restore
  premise.
- In every DEM proof by cases on the transition, the new `forget` case follows from D-R1.
- `Distributed/Proofs/Representation.lean`: D-R2, with the incremental arrivals lemma.
- `Distributed/Run.lean` (rule 8):
  - a forget;
  - a refused restore to a forgotten point;
  - a restore to a kept point after a forget;
  - D-R2 applied at a state where two different journals share one representation.
- `Checks.lean`, and the four gates.

Risk: D-R2's arrivals lemma is the only part that is not mechanical, because channel names are
reused after a close. E-E1 (no other executor removes a channel whose end $a$ owns) should cover
it, and this is to be confirmed in Lean before the statement is fixed (rule 7).

## 7. Decisions for approval

1. Approve the split: $F$ and $\mathsf{forget}$ in the DEM; $\Sigma$ and $\operatorname{Rep}$
   auxiliary; EM semantics unchanged.
2. Approve that $\mathsf{forget}$ is a transition of the Engine API (K4), like restore. The
   alternative is a Store-internal action outside the API.
3. Version: this changes D1, D6 and D7 of the closed v0.1.0 models, so the next release would be a
   minor version (v0.2.0). No version or tag changes without your instruction.
