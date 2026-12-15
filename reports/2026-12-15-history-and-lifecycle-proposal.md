# Tracks B and C: state restoration, composition, resource lifetime and bounded history

**Proposal, revision 4, 2026-12-15, branch `docs/tracks-b-c`, base `develop` at `5092933`.**

Revisions:
- **Revisions 1–2** (`262b94c`, `ed4b82b`) proposed deleting history: record stamps, restore to a
  cut, retainable rights.
- **Revision 3** (`1cf7a43`) replaced deletion with state restoration as a new execution. Per the
  user's direction, Foundation, EM and DEM stay as they are after Track A.
- **Revision 4** (this one) answers the user's review of revision 3:
  - the storage target is stated under conditions, and D13 is a sufficiency theorem, not a
    minimality theorem (§1.1);
  - the watermark is a realization theorem, kept apart from the abstract DEM (§1.1);
  - the hypotheses of B1(c), B2, B3 and C-L1–C-L4 are corrected (§2, §3);
  - the acceptance run is corrected (§2);
  - the T0′ `intent` question is added (§3).

  It also adds the user's goal of **bounded historical recoverability**: a retention horizon, and
  queries of the retained history (§1.2).

This is a proposal only. `spec/` and Lean are unchanged, and nothing enters the models before
approval (`CLAUDE.md` rule 2). v0.1.2 stays unreleased until Tracks A, B and C are complete.

## 0. Summary

**What Entelia is.** Entelia is a general-purpose, resource-oriented distributed execution system
in which logical executors persist independently of their physical realization (overview §1). It
does not keep every past computation forever, and it does not remember only the present. It
remembers, exactly, the part of the past it has promised to keep.

**The three roles.** They are kept separate:

| Role | What it is | Kept |
|---|---|---|
| **Journal** | the logical history: $M=\operatorname{Replay}(M_0,J)$ by legal executions | in the mathematics |
| **Store** | a sufficient representation of every promised transition, observation and query (D13) | only what is promised |
| **Program data** | the meaning of past states: versions, transcripts, pending obligations | by the program, as long as it chooses |

**Two different functions.** They are not equivalent and are not substituted silently:

| Function | Meaning | Where |
|---|---|---|
| Historical rollback of part of the system | its discarded executions never happened | **not proposed** (appendix) |
| Global restore to a retained point | the whole system returns to a retained state | the EM's existing restore, within the horizon |
| State restoration of one program | its earlier state becomes its new current state, and its later executions stay | an ordinary commit of the program (§2) |

**What revision 4 contains:**
- **Machine.** No change beyond Track A. No new Foundation definition, and no new EM or DEM
  transition.
- **Track A.**
  - The storage target, stated under conditions.
  - Two realization theorems for the Store: the issued watermark, and the horizon representation.
  - One proposed Engine API contract: queries of the retained history.
- **Track B.** Core/SEL theorems for state restoration, branching and removal, built from existing
  operations.
- **Track C.** SEL contracts and Core theorems for when information and resources may go.

## 1. Track A: storage and bounded history

### 1.1 The storage target, under its conditions

**Target.**
$$S_{\mathrm{store}}=O(S_{\mathrm{live}}+S_{\mathrm{retained}}+S_{\mathrm{obligations}}+S_{\mathrm{metadata}})$$

It holds **under these conditions**:
- the retained points and the active views (their data, payloads and arrivals) have bounded total
  size;
- the data and obligations each program keeps are bounded, which is the program's own contract;
- counters such as the journal length, the generation and the issued watermark may grow
  logarithmically.

Growth a program asks for is its own, and the Engine never removes it. D13 proves that the
representation is **sufficient**. It says nothing about minimality or physical size. The target is
about a realization, and §1.2 makes it concrete.

**Checked against the D13 representation** (`Representation.lean`, `Summary.lean`):

| Part | Bounded by | Evidence |
|---|---|---|
| `current.M` | live executors and channels | the state itself |
| `current.identities` | live names | `identitiesStep`: `terminate` and `close` set the entry to `none` |
| `current.declarations` | live executors | defined through `identities` (`Summary.lean:30`) |
| `current.length`, `generation` | logarithmic counters | — |
| `saved` | retained points | `forget` sets `none` |
| `right`, `arrivals` | active activations | ended by `release`, `revoke` and `restore` |
| `issued` | **every right ever issued**, as a set | `X → Prop`, extended by `acquire` |
| $F$ | not stored | the representation keeps only `saved` |

**The issued watermark, a realization theorem.** The abstract DEM issues any fresh $x$, and it
stays so. A sequential realization, with $X=\mathbb N$ and identities issued in increasing order,
keeps $\mathrm{Issued}=\{x\mid x<\mathrm{next}\}$ as one counter.
- **Lemma `issued_watermark`:** in that realization, D-3 and D-R2 hold with the counter in place of
  the set.
- It is a statement about that realization only. It says nothing about every DEM realization.

### 1.2 Bounded historical recoverability: the retention horizon

**Representation.** The Store keeps:
- a horizon $H\le N=\lvert J\rvert$;
- the summary $\Sigma_H$;
- the records $J_{(H,N]}$;
- the explicitly retained earlier points: their summaries, as in D13's `saved`.

Then for every $i\in[H,N]$:
$$\Sigma_i=\operatorname{Fold}(\operatorname{summaryStep},\Sigma_H,J_{(H,i]}).$$
This follows from `summarize_append_single`, by induction on the suffix.

**Mapping to D13.**

| D13 operation | In the horizon representation |
|---|---|
| A point in $[H,N]$ | restorable without a saved summary |
| A point below $H$ that was not retained | forgotten |
| Moving $H$ forward to $H'$ | the forgets of every $i<H'$ that is not retained, together with folding $\Sigma_{H'}$ |
| A restore to $i\in[H,N]$ | $\Sigma_i$ by the fold, then $J_{(H,i]}$ is kept |
| A restore to a retained point $i<H$ | its saved summary, then $H:=i$ and an empty suffix |

So the horizon is a realization of the existing D13 transitions. It adds no semantics.

**Theorem `horizon_represents`.** The horizon representation satisfies `Represents` for every
reachable DEM state whose forgotten points are exactly those below $H$ that were not retained. By
D-R2, it is sufficient.

**Queries: an Engine API contract.** D13 promises transitions and observations, not queries of the
past. Bounded recoverability adds two read-only queries, over the retained window only:

| Query | Result | Defined for |
|---|---|---|
| `history(i, j)` | the records $J_{(i,j]}$ | $H\le i\le j\le N$ |
| `state_at(i)` | $\Sigma_i$ | $i\in[H,N]$ or retained |

- **Correctness.** Each result equals the value computed from the logical journal. This is a
  corollary of `horizon_represents`.
- **Isolation.** These queries reveal every executor's data and payloads, so they belong to the
  Engine's control interface, as restore and forget do (CEM K4). Executors never get them.
  Executor observation stays $(d,O,h\vert_O)$ (D-O). An executor that wants its own past keeps it
  in its own data (§2).
- **Restoring one executor from a past state** is not a query result applied by the Engine. It is
  the program's own commit (§2, B1).

**Not fixed by the model.** The horizon's position, retention counts, durations and byte budgets
are deployment policy. Audit history beyond the window is also deployment policy, realized from
the DEM run, which contains every transition, restores included.

## 2. Track B: state restoration and composition (Core, SEL)

No Session, Agent or "transient" concept enters any model. Each statement is a theorem over
existing operations, under hypotheses on the program. Programs that do not meet the hypotheses are
not restricted (SEL boundary).

**B1, restoring state as a commit.** Let a program's data be $d=(s,q)$, with its saved states kept
in its data. Let its program relation allow a compute $(s_t,q_t)\to(s_k,q_t)$.
- **(a)** The restore is one atomic commit of one actor. No other executor's data, endpoints or
  payloads change. This follows from `apply (.compute a d')`, which inserts only at $a$.
- **(b)** E-S, D-3, D-4 and Track A hold unchanged, because it is an ordinary commit.
- **(c)** The records in $q_t$ survive the restore. **Hypothesis:** after the restore, the program
  keeps following T0′, I0′ and the caller discipline over $q$. Under that hypothesis, at-most-once
  on request keys (SEL-3, I2) holds across the restore: a completed or released key is never
  executed again by the program.
- **Scope of (c).** External effects keep the existing contract (T3, K4). B1(c) does not promise
  that an effect is never physically repeated outside what the contract states.

**B2, what a compute cannot restore.** These are the program's obligations:
- **Endpoints.** Those held at $k$ but since closed or transferred come back only through ordinary
  protocols. Those acquired after $k$ stay until the program closes them or keeps them.
- **Stale references.**
  - In the CEM, names are never reused (G3). So a reference in $s_k$ to a channel that has since
    closed fails. It never refers to a new channel (`stale_name_never_aliases`).
  - This is separate from the EM's **global** restore. That restore makes the old channel itself
    live again, in a restored prefix. There, the reference names the same channel, not a reused
    name.
- **External effects** are not undone (K4). T3 declares any uncertainty.

**B3, branching.** A new executor initialized from a saved state $s_k$ is an ordinary spawn with
typed initialization.
- **Independence, precisely:** after creation, no private computation of the parent changes the
  child's data (C6.5, creation independence). Later restores of the parent do not change it either
  (B1(a)).
- **Not claimed:** independence of behaviour. Through channels the parent hands over, the two may
  still interact.

**B4, removal.** $\{A,B\}\to\{B\}$ is built from the existing unregister, close and terminate
operations (Core reconfiguration). The counterparts' cooperation is a hypothesis. What A passed to
B earlier stays in B. That is the intended behaviour.

**B5, the SEL pattern** (optional, in the style of SEL17). An Agent's data is
$(\mathrm{Current},\mathrm{Versions},\mathrm{Pending})$. Selecting an earlier version, branching a
conversation and deleting a conversation are B1, B3 and B4. It is an optional pattern under its own
hypotheses, never a requirement on Agents.

**Acceptance run (rule 8).** In a concrete CEM run with two sessions:
- **A's side:**
  - A restores an earlier version (B1);
  - A branches (B3);
  - A's original conversation is removed (B4).
- **B's side:**
  - B commits concurrently throughout;
  - A's operations change none of B's data, B's endpoints or the payloads B owns, except through
    B's own commits;
  - B's activations continue.
- **Shared services:** they may change as part of A's ending, for example a registry entry of A's.
- **At-most-once:** a retry of a key A had released before its restore is refused (B1(c)).
- **Bounded history (§1.2):**
  - the run moves the horizon forward;
  - `state_at` and `history` answer inside the window;
  - a global restore inside the window succeeds;
  - a global restore below the window is refused.

## 3. Track C: resource and information lifetime (SEL, Core)

**C1, the formal SEL catches up with entelia-sel** (`chore/executor-packages` at `549080c`):
- **T0′** (approved 2026-12-14, implemented): a Tool removes entries below a caller end's release
  bound $\mathrm{low}$. Those entries include `intent` entries.
  - **Open question, to settle in C1:** a released `intent` takes with it T3's declaration of an
    uncertain external effect.
  - **Proposed reading:** a release by the caller waives that declaration for keys below
    $\mathrm{low}$, and accepts the uncertainty. This is stated in T0′ as a caller obligation:
    release only keys whose uncertainty it has handled.
  - The alternative is to keep `intent` entries below $\mathrm{low}$ until they are settled. Your
    decision.
- **T0″** (proposed in entelia-sel, not implemented): the settled entries of a closed caller end are
  removed. Taken into the formal SEL only if it is approved there.
- **I0′.** U's ingress entries are retired by acknowledgement, through a per-session release
  watermark. A retry of a released key is refused. This matches entelia-sel F.4 (2026-12-15).
- T1–T3, SEL-3 and SEL-21 are proved again under these changes.

**C2, lifetime theorems** (Core/SEL, each under its stated hypotheses):
- **C-L1, session end.** A session can end its own executors when:
  - its requests are all released;
  - it holds no live call;
  - every endpoint it owns has been handed back or closed;
  - the payloads to close are empty;
  - the counterparts cooperate.

  This uses the existing termination rules (K7, a closed view). Releasing requests alone is not
  enough.
- **C-L2, invocation independence.** A provider that, after handover, holds no end of the
  invocation and keeps no data that depends on it is unaffected by the invocation's later
  executions.
- **C-L3, retry responsibility.**
  - Unsettled `intent`s may stay with a shared provider. Nothing forbids that.
  - Moving them to another owner requires the receiver's contract that it takes them over: it
    settles them or declares them, as T3 does. A write alone is not enough.
  - The theorem states when a transfer preserves T3.
- **C-L4, retained states.**
  - Dropping a saved state or transcript is an ordinary commit. It changes no other executor's
    state (B1(a)).
  - Whether other programs rely on that information being provided later is a separate condition.
    It is their contract with the program that keeps the information, not a property of the drop.

## 4. The four answers

**`issued_watermark` and `horizon_represents` (§1).** Realization theorems; neither adds a
definition to the DEM.
- **Why necessary.** The storage target fails for `issued` as a set. D13's `saved` keeps one
  summary per point, and bounded history needs one summary plus a window.
- **Why this model.** Both concern the DEM's Store representation.
- **Why not derived.** The abstract DEM issues any $X$. D-R2 is stated for `Representation`, not for
  the horizon form.
- **What they exclude.** Nothing in the DEM. The realizations themselves are concrete choices.

**`history` and `state_at` (§1.2).** An Engine API contract of the CEM.
- **Why necessary.** Bounded historical recoverability, the user's goal: inspect what can be
  restored.
- **Why this model.** The Engine API is the CEM's. The DEM has no queries.
- **Why not derived.** No interface exposes the retained journal.
- **What it excludes.** Executor access to these queries, for isolation. Queries outside the window
  are refused.

**B1–B4 and C-L1–C-L4.** Theorems under stated hypotheses; none adds a definition. Their hypotheses
are program properties: the $(s,q)$ split, saved states kept in data, continued discipline,
handover conditions and the receiver's contract.

**T0′, T0″, I0′ (C1).** Contract changes.
- **Why necessary.** Live state grows with every call and request, and the implementation already
  follows T0′.
- **Why this model.** They are interoperability contracts of standard programs.
- **Why not derived.** T0 and I0 forbid removal.
- **What they exclude.** Re-execution of a released key, which is refused. T0′ also excludes a T3
  declaration for released `intent`s, as §3 reads it.

## 5. Stages

Rule 3 applies: DEM realization first, then CEM, Core, SEL; one model at a time.

| Stage | Model | Content | Approval |
|---|---|---|---|
| A+ | DEM (realization) | `issued_watermark`, `horizon_represents`; §1's tables in D13 | your go-ahead |
| A+ API | CEM | `history`, `state_at` in the Engine API (K4); their correctness corollary | after A+ |
| B-Core | Core | B1(a)(b), B2 (`stale_name_never_aliases`), B3, B4 | your go-ahead |
| C1 | SEL | T0′ with the `intent` reading decided, T0″ if approved, I0′; T1–T3, SEL-3, SEL-21 again | your go-ahead and the `intent` decision |
| B-SEL, C2 | SEL, Core | B1(c), B5, C-L1–C-L4 | after B-Core and C1 |
| Integration | all | the acceptance run of §2; storage figures of the realization | after the above |
| R | all | whole verification, documents, release v0.1.2 | your "release" |

## Appendix: why historical rollback of part of the system is not a machine feature

These are the findings of revisions 1–2, checked against the definitions at `5092933`.

1. **A recorded read and a write do not commute on a shared payload.** `read` stores an absolute
   residual. In $(\mathbb N,\max,0)$ with $h(p)=5$: write 3, then read $(0,5)$, gives $0$. The
   other order gives $3$. Both orders are legal.
2. **Identities are positional** (`allocated g i n`). Removing a record changes the identities that
   later records allocate.
3. **EM names are reused after a close.** Dropping a close can make a kept allocation illegal.
4. **`compute a d'` records the whole new data.** Two records of one actor cannot commute without a
   new record format, effect plus witness. A shared registry chains every session that uses it.
5. **Rights.** Equal contexts are not enough to keep a right in a non-cancellative monoid. A
   discarded arrival leaves the payload unchanged and the accumulated arrivals wrong.
6. **Effect algebra.** Composing computations does not give a computation: $\ell=\{(n,n+1)\}$
   allows $(0,1)$ twice but not $(0,2)$. Frame witnesses are not unique: in $(\mathbb N,\max,0)$,
   data 5 with $f=0$ gives 0, and with $f=5$ gives 5.

Rolling back part of the system would make Entelia a causal-consistent reversible machine, in the
line of reversible Erlang. That needs dependence tracking, effect-and-witness records and a new
replay semantics, over an arbitrary monoid, arbitrary computation and capability transfer.

No established requirement asks for it. Fault tolerance is already given by:
- revoke and reacquire;
- resuming from the last commit;
- at-most-once commits;
- Track A's Store.

State restoration and bounded recoverability, which are asked for, need none of it.
