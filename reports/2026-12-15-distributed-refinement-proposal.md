# Distributed realization of the DEM: proposal (for approval)

Status: proposal. Nothing here is committed to `spec/` or `lean/` until approved.

**Already done, verified and pushed** on `feature/distributed-realization`:
- `44178ea`: `commits_commute` and its concrete run.
- `0db8404`: spec D14 now states D-A1–D-A6. The rejected definitions of `4ce0e1a` (`Parts.lean`,
  `DistributedExecution.lean`) are removed.

Gates, each run separately:
- build: 192 jobs;
- axioms: 946 reports, only `propext` and `Quot.sound`;
- gaps: none;
- `leanchecker`: exit 0.

This document proposes the rest of the finalization directive (§5–§9). It also reports two
obstructions found while deriving it (§2).

---

## 1. Findings derived from the existing DEM (no new definition)

**F1. Reads inside commits tolerate concurrent writes.** This follows from D-A4 and D-A5.
- A commit's realization reads its payloads through the right's arrivals.
- A write by another commit, placed anywhere after the right's observation, becomes an arrival.
- The realized read then keeps it as remainder: the record is shifted, and the local execution is
  unchanged.
- So reads and writes of different commits never need an order between them.
- The steps that do need an order are ownership changes, allocation and close on a shared channel
  (`KeepsShift`).

**F2. Observations do not tolerate concurrent writes.**
- D6's acquire sets the right's view to $\operatorname{Observe}(k)$, the exact current state, and
  starts the arrivals at 0.
- A write placed before the acquire must therefore be in the view.
- A write placed after it is an arrival.
- So an acquire that does not know a commit changing its view must come **before** that commit in
  the selected history. This is an ordering requirement that does not come from knowledge.

**F3. Positions belong to the selected history, not to parties.**
- An acquire's observation position is the length of the selected history at its place in it.
- An allocation's identity is `allocated η i n`, where `i` is its record's position.
- A party needs neither number:
  - arrivals are additive, so the cut is the history's (D-A1, D-A2);
  - D-A6 clause 4 shows that identities correspond per allocation occurrence.
- A distributed event therefore refers to an identity it allocated by **occurrence**: the event
  and the step index. The selected history then maps each occurrence to its identity.
- In the CEM the actual names are already position-free: they are $(x,n,i)$ (K3.1).

**F4. Restorable points are cuts of the selected history.**
- Each commit makes its prefix restorable; `forget` removes points, and has no other effect.
- Prefixes that no party keeps are forgotten in the witness run by inserting `forget` transitions.
  This is legal (D-R1) and is exactly the retention semantics.
- A point that *is* kept must be a prefix of the selected history (§2.2).

## 2. Obstructions (counterexamples)

### 2.1 Observation cycle: local legality does not imply global legality

Setup:
- Executors $a$ and $b$.
- Commit $X_1$ (by $c$) writes into $a$'s incoming payload; commit $X_2$ (by $d$) writes into $b$'s.
- Acquire $Q_1$ of $a$ knows $X_2$ but not $X_1$.
- Acquire $Q_2$ of $b$ knows $X_1$ but not $X_2$.
- Knowledge is a strict partial order, and every event is legal on what it knows.

Each of the four events is legal on its own part. Yet no DEM run has these events with these
views:
- $Q_1$'s view lacks $X_1$, so by F2, $Q_1 \prec X_1$;
- $Q_1$ knows $X_2$, so $X_2 \prec Q_1$;
- symmetrically, $Q_2 \prec X_2$ and $X_1 \prec Q_2$;
- together this is a cycle: $Q_1\prec X_1\prec Q_2\prec X_2\prec Q_1$.

This is the write-skew pattern. Any refinement theorem needs the condition below; the example
shows the condition is necessary, not only sufficient.

> **Observation acyclicity.** The relation "knows", together with "$Q\to X$ for an acquire $Q$
> and a commit $X$ that changes $Q$'s view and is unknown to $Q$", is acyclic.

### 2.2 Kept points must form a chain

Two parties keep the cuts $\{A\}$ and $\{B\}$ of concurrent commits $A$ and $B$. No linear
history has both cuts as prefixes. So the cuts kept as restorable points must form a chain under
inclusion, and each must be closed under knowledge. This is the only place where the history
order of commits that do not conflict is constrained.

### 2.3 Competition for one right

- Two acquires of the same identity that do not know each other cannot both be in a legal run: the
  second needs the right to be free.
- A commit concurrent with a revoke of its own right is likewise ordered by the right item.
- Conflicts on a right are ordinary conflicts (§3.3), not a new mechanism.

## 3. Proposed definitions (D14, distributed executions), with the four answers

All of these sit in the DEM, beside D13's representation. They add no state, transition, label
or model.

### 3.1 Items of a representation

Items are the coordinates of D13's `Representation`, read as a function. The items are:
- the owner and payload of an endpoint;
- the data and liveness of an executor;
- the right of an identity;
- the arrivals of a held right at one endpoint of its view;
- the issue of a right identity $x$;
- the saved summary at a restorable point.

The current length, the generation and the identities are positions (F3), not items.

Following the review's suggestion, a part is `Part := Item → Prop` (as in E14's `Domain`). Two
representations agree on a part when they agree on each of its items. There is no fixed partition
and no merge operation: parts compose by any representation agreeing with both, and they may
overlap.

### 3.2 Effects on items: overwrite, additive, shift-tolerant read

These are lemmas about the existing transitions, not new semantics (corrections ② and F1). For
each transition and item, the effect is one of:
- **additive**: a write to a payload, an increment to arrivals (D-A2), an issue added to `Issued`;
- **shift-tolerant read**: a read in a commit's realization (D-A4);
- **overwrite**: everything else, including every acquire, release, revoke, ownership change,
  allocation, close, restore and the right of a commit.

The classification is a sufficient condition. Two effects that the table calls conflicting may
still commute in a given state; nothing is restricted by it.

### 3.3 Distributed execution

`DistributedExecution`: a finite set of events with a strict partial order **knows**. Each event
has:
- a DEM label, with commits carrying the local execution and the locally realized record;
- its pre-part and post-part: values on the items it reads or changes;
- identities it allocates, referred to by occurrence.

It is **valid** from a representation $r_0$ of a reachable state when:
1. **Local legality.** Each event is the representation's transition on its pre-part. For a
   commit this means the realization from the arrivals held in the pre-part.
2. **Information.** On each item it reads, the pre-part's value equals the value of the last
   known overwrite (or $r_0$), plus the additive contributions of known events that this
   overwrite does not know.
   - This fixes the rule of the rejected D14, which took the last writer's value and so lost
     read-modify-write.
3. **Conflicts.** Two events with conflicting effects on an item (§3.2) are ordered by knowledge,
   and the later one reads the earlier one's result.
4. **Observation acyclicity** (§2.1).
5. **Kept points.** The kept cuts form a chain of knowledge-closed sets (§2.2).
6. **Restore.** A restore knows every event before it and is known by every event after it. Each
   restore-free segment is valid from the restored representation.
7. **Issue.** Two acquires that do not know each other issue different $x$.

Nothing requires parties to know the whole state, a global count, or the order of unrelated
commits.

### 3.4 Four answers

**Why necessary.**
- The directive asks for a theorem whose premise is a set of events with partial information,
  not a run (§6).
- D13 and D-A1–D-A6 speak about runs and pairs of commits. No existing definition describes many
  events, partial knowledge and partial states together.

**Why in the DEM.**
- Items, arrivals, rights and the representation are the DEM's.
- Locality of steps stays in the EM (E14).
- Rule 3 and §3 of the directive both place this in the DEM. The CEM only instantiates it (§5).

**Why it cannot be derived.**
- `DEMReachable` and `RepStep` are single-sequence relations.
- `AgreeOn`/`RepresentsOnViews` compare two representations, not many partial ones.
- Knowledge and the conditions of §3.3 relate events to each other, which no current definition
  does.

**What it excludes.**
- It excludes executions with:
  - an observation cycle (§2.1);
  - unordered conflicting overwrites (§2.3);
  - kept cuts that are not a chain (§2.2);
  - restores that are not global points;
  - unordered acquires of the same issue $x$.
- Each exclusion has a counterexample showing the DEM itself refuses it.
- It does not exclude any monoid, any program, overlapping parts, any assignment of events to
  parties, or the replacement of parties.
  - Replacing a party is a new party whose events know the old party's events.
  - Replacing a Worker is revoke, then acquire with a new $x$.

## 4. Theorems proposed

| Name | Statement |
|---|---|
| `commits_commute_shared` | D-A6 with shared reads and writes on both sides: each record shifted by the other's writes when it comes second. This checks whether D-A6's asymmetric hypothesis is only a convenience (rule 7). |
| `effects_commute` | Two valid unordered events with non-conflicting effects commute up to shifts. |
| `segment_refines` | A valid restore-free segment from $r_0$ admits a DEM run (with `forget` inserted for unkept points) that is an order of its events. The run has:<ul><li>each commit's record equal to its local record shifted by the writes of earlier events it does not know;</li><li>each acquire's view equal to its local view;</li><li>each occurrence mapped to its identity;</li><li>the final representation agreeing with every event's post-part on its items.</li></ul>No global run is assumed. |
| `segment_refines_all` | The same holds for every order extending knowledge and observation constraints, under the same hypotheses (the stronger form, stated separately). |
| `refines` | Composition across restores. |
| `observation_cycle_refused` | §2.1: no DEM run contains that cycle's events with those views. |
| `kept_cuts_chain` | §2.2: kept points of a run form a chain. |
| storage | Each event uses only its pre-part, a part of a `RepresentsOnViews` representation. Knowledge relations are proof witnesses: no party keeps the history or every past dependency. Released rights' arrivals are dropped (D-R2 on views). |

## 5. CEM (directive §8)

`segment_refines` is lifted to CEM runs with prescribed names (K3.1). Occurrences map to the
prescribed names $(x,n,i)$, which are position-free, so CEM parties never need positions.

The construction witness is an execution with two managing parties, each holding a part of the
representation. It covers:
- independent acquires and commits;
- a shared channel with arrivals;
- competition for one identity;
- the replacement of a Worker and of a managing party;
- a stale commit;
- a kept chain of points with a global restore.

Safety only. Liveness, durability, availability and performance are stated as not proved.

## 6. Witnesses (directive §9)

- **Positive:** the CEM run of §5.
- **Negative:**
  - the observation cycle (§2.1);
  - incomparable kept cuts (§2.2);
  - concurrent acquires of one identity;
  - E14's read/write order counterexample (a shared payload where the order is meaningful);
  - a concurrent close against a write (`KeepsShift` fails).

## 7. Cleanup (directive §10)

- Move `writesTo`, `shiftReads`, `KeepsShift`, `ShiftedOn`, D-A4 and D-A5 to the EM (`Execution/`,
  spec E14 as E-F6/E-F7). These are facts about executions; §3 of the directive places locality
  there.
  - This is a mechanical move: no statement changes.
  - It moves a definition downward. It is listed here for approval (rule 1): the reason is
    placement, not to make a proof easier.
- Afterwards: glossary, paper, correspondence tables, release notes.

## 8. Decisions requested

1. Approve the definitions of §3 (items as `Item → Prop` parts, effects as lemmas,
   `DistributedExecution` with conditions 1–7), or correct them.
2. Approve observation acyclicity (§2.1) and the chain of kept cuts (§2.2) as the conditions,
   given their counterexamples.
3. Approve the EM move of §7.


---

## 9. Review of `c58251d` and the revised design

The review approved §3 with corrections, observation acyclicity as a sufficient condition, kept
cuts with a narrower scope, and the move of §7 (done in `d485fc9`). The corrections and how this
design meets them:

| Correction | Revision |
|---|---|
| ① acyclicity is not necessary | §2.1 stands as a counterexample to "local legality suffices". The condition used is the exact one, **observation neutrality** (9.3, condition 4). Acyclicity is only one way to obtain it (no unknown write precedes an acquire). |
| ② items must not lose information | No item list is defined. The information of an event is a DEM state (9.2), so the last declared context, the endpoint sets and everything else that `Executable`, acquire and `terminate` read are there, derived from the journal and the resource state as in the DEM. No state component is added. |
| ③ composition must be exact | There is no per-item merge rule. Each commit's record in a run is the DEM's own realization at that place: the realization walk from the arrivals of the run's journal at the right's observation. Its relation to the party's local record is derived (`realizationWalk_shift`, D-A4), not assumed. F1 is corrected below. |
| ④ final state vs post-parts | The conclusion compares only what the selected history determines: the run's legality, each acquire's view, each commit's local execution and its record up to the derived shift, and the final state of the run. Intermediate post-parts are not compared. |
| ⑤ one combined order | The premise has one order, a list of the events. Knowledge, observation neutrality, exact identities and exact points are all conditions relative to that list. A linear extension is a premise; legality in it is the conclusion. |

**F1 corrected.** What is proved: under E-F7's conditions a writer and a reader commute, with
the reader's remainder shifted (D-A6). Reads of a commit placed after concurrent writes keep
**only the arrivals after the right's observation** as remainder. A write placed before the
observation is in the observed payload, or is absorbed by it. In $(\mathbb N,\max,0)$, with
payload 5, a write of 3 is absorbed, and a later read that consumes 5 leaves 0, not 3. So
concurrent writes do not, in general, commute with reads by shifting all of them.

### 9.1 Placement

Everything below is DEM (`Distributed/DistributedExecution.lean`, `Distributed/Proofs/Refinement.lean`).
The EM gains one lemma: E-F6 and E-F7 combined, an execution that reads on shifted channels and
only writes on channels whose payloads are unrelated.

### 9.2 Definitions

- **Event.** A DEM label with the party's choices: for an acquire, the executor name and the view
  the party observed; for a commit, the actor, the local execution, the renaming $\rho$ and the
  updated view. A record is not part of an event.
- **Selected order.** A list of events, and a Boolean relation `knows i j` on its positions with
  `knows i j → i < j`, transitive.
- **Run on a set.** For positions $S$, `runOn S n` applies, from $s_0$, the events at positions
  $<n$ in $S$, in list order. Each event's effect is the DEM transition's result:
  - an acquire's view is `observe`;
  - a commit's record is the realization from the run's arrivals, with the event's $\rho$;
  - the right is `NextRight`.

  This is a total function. No legality is assumed.
- **Information.** `info j := runOn (known j) j`: the run of the events $j$ knows, the semantic
  content of what its party has received. It is not what a party stores.

### 9.3 Validity of a restore-free segment from a reachable $s_0$

1. **Local legality.** Each event is a DEM transition on its information. For an acquire, the
   party's view is `observe` there.
2. **Rights.** Two events on the same right identity are related by knowledge (§2.3).
3. **Compatibility of unknown pairs.** For $i<j$ with $i$ not known by $j$, on the channels both
   records touch, the steps are reads and writes only. Their executors are disjoint; they create
   no common name; they issue different $x$.
4. **Observation neutrality.** For an acquire $j$ and every unknown earlier $i$: $i$ changes no
   owner or data of $j$'s executor, and the writes of the unknown events to $j$'s incoming
   payloads are absorbed: $\Lambda.\mathrm{incoming}(p)+\sum\mathrm{writes}=\Lambda.\mathrm{incoming}(p)$.
5. **Exact identities.** If $j$'s executor or a channel of its view was allocated by a known
   commit $i$, every commit before $i$ is known by $j$. Published identities are never reassigned.
6. **Exact points.** A `forget(i)` knows every commit at positions $\le i$.

Kept cuts are then prefixes of one history, so they form a chain by construction (§2.2 holds in
the conclusion).

### 9.4 Theorems

- `segment_refines`: for a valid segment, `runOn all` is a DEM run from $s_0$, and each event is
  its transition there, with:
  - acquire views equal to the party's;
  - commit records equal to the local records with the reads shifted by the unknown writes after
    the right's observation;
  - each identity equal to the party's.

  The proof is by strong induction for every knowledge-closed set at once. `info j` is itself a
  DEM run, so D-4 holds in both runs, and the payloads a commit reads are related through
  `ViewRelated`, not through a tracked state.
- `refines`: segments composed across restores. A restore knows every earlier event, so its
  information is the selected history's prefix exactly.
- Witnesses: the CEM construction and the negative examples of §2 and §6.

## 10. Implementation plan (working notes)

**Observations behind the proof**
- A commit's legality in the global run needs only:
  - its right, up to the observation position;
  - its actor's identity;
  - the arrivals at its view, related by the unknown writes after the right's observation;
  - owners on the channels it touches;
  - payloads at the endpoints it reads, related through `ViewRelated` in both runs, since both
    are DEM runs by the induction hypothesis;
  - full agreement on the channels it spawns, duplicates, transfers on or closes.
- Write steps never read a payload.
- Unknown pairs that touch a common channel only read and write there. So owners and liveness
  agree on every channel a known event touches. Payloads agree on channels no unknown event
  touches.

**Stages**
- **L1 (EM).** `ShiftedAt D R Δ`: owners, liveness and data agree on `D`; payloads are shifted
  by `Δ` at the endpoints `R` only. `shift_path_at` holds when every read is at an `R` endpoint
  and every spawn, duplicate or close is on a channel with both endpoints in `R` and `Δ = 0`
  there.
- **L2 (DEM definitions).**
  - `Event`: acquire, release, revoke, commit (actor, `lw`, local record `t`, `ρ`, updated view),
    empty commit, forget.
  - `rerealize`: the record from `lw` with `t`'s allocation choices and the given arrivals.
  - `runOn`, `info`, `Knows` (Boolean, transitive, forward), `ValidSegment` (§9.3).
- **L3 (proofs).**
  - (a) The journal of `runOn S` is the records of `S`'s commits in order; the position of an
    event's record.
  - (b) Arrivals in `runOn S` equal arrivals in `runOn T`, plus the writes of `S \ T` after the
    cut.
  - (c) The relation between `runOn S m` and `runOn (known j) m`, for the target `j`.
  - (d) Transfer of each kind of event.
  - (e) Strong induction over knowledge-closed sets: `segment_refines`.
- **L4.** Restores.
- **L5.** Witnesses.
- **L6.** CEM.
- **L7.** Documents.

**Invariant of the proof** (target event `n`)
- Setting:
  - `S` is a knowledge-closed set with `S n`; `T := knows · n`. `T` is closed by transitivity, and
    `T ⊆ S` below `n`.
  - `G m := runOn S m` and `I m := runOn T m`.
  - Every event of `S \ T` is unknown to every later event of `T` (transitivity), so `Compatible`
    applies to these pairs too.
- `Rel_n(m)` has seven components:
  - **R1, journals.** There is a mask `L`: `I.J` is `keepOn G.J L` up to read remainders
    (`eraseRecord`). The dropped records come from events of `S \ T`.
  - **R2, rights.** Rights of identities that no dropped event acts on are equal, except the
    observation position, which corresponds through `countTrue (L.take ·)`.
  - **R3, issued.** Equal on identities not issued by dropped events.
  - **R4, owners.** Equal on the relevant channels: those the steps of later `T`-commits touch,
    and `TouchesAt (info n) e_n`. Relevance only shrinks as `m` grows.
  - **R5, payloads.** Equal on relevant channels that no dropped record touches.
  - **R6, data.** Equal on the executors of later `T`-events and of `n`.
  - **R7, acquire target.** The endpoints owned by `a_n` are the same in both runs. The incoming
    payloads differ by a sum of unknown writes, which the per-event absorption condition makes
    invisible. (Per-event absorption is sufficient, not exact; see ①.)
- **One commit-transfer lemma** serves both every known commit `k < n` and the target:
  - `ShiftedAt D_k R_k Δ_k` holds between `I k` and `G k`, where `D_k` is `k`'s channels and
    executors, `R_k` its read endpoints plus the channels no dropped record touches, and
    `Δ_k` the dropped writes after `k`'s cut.
  - The payloads at the read endpoints come from `ViewRelated` in both runs, which are DEM runs
    by the induction hypothesis.
  - The record of `G` is the shift of the record of `I` (`rerealize`, `realizationWalk_shift`).
