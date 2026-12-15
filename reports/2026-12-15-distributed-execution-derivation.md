# Distributed executions: what the existing DEM already determines

Answer to the review of `4ce0e1a` (D14 definitions). The review holds: D14 cannot be kept as it is.
This report confirms the defect against the Lean text. It then derives, from the existing DEM
(`representationAppend`, `arrivalsStep`, `arrivals`, `ViewRelated`, `RepresentsOnViews`,
`CommitApplicable`), the three structures that `ValidExecution` has to follow:

- the locality and composition of arrivals;
- the split between conflict and semantic compatibility;
- the split between information dependency and history order.

Nothing below adds state, a transition or a label to the DEM. Section 5 lists the theorems about
the existing DEM to prove first, and section 6 the D14 changes they lead to. Those changes are
proposed for approval (rule 2).

## 1. The defect, located

`representationAppend` updates every held right `B`:

```
arrivals' B p = arrivalsStep (r.arrivals B) rtB.observedAt r.current.length B κ' rec p
              = if max obsB (allocIndex (κ' p.channel)) ≤ len then r.arrivals B p + δ_rec(B, p) else 0
δ_rec(B, p)   = if rec.actorIdentity = B then 0 else writesTo p.dual rec.steps
```

So A's commit computes B's new arrivals from four things:

- B's old arrivals;
- B's right (whether B holds one, and its `observedAt`);
- the length;
- the allocation index.

D14's `transitionChanges` lists `arrivals B e` as changed, but `transitionReads` reads none of
these four. Validity condition `sources` constrains only what an event reads. So the value of
`arrivals B e` in A's pre-representation is arbitrary, and A's post value, `old + δ`, is arbitrary
as well. Condition `conflicts` then orders B after A, and `sources` makes B read that arbitrary
value.

The review's instance shows the result. The monoid is (ℕ, max, 0), B has observed 5, A writes 3,
and B reads. The DEM ends with payload 3, but `ValidExecution` also admits the end state 0. The
fault is a read-modify-write update classified as an overwrite.

The opposite fix, making every commit read every right's arrivals and position, is also wrong. It
would order every commit with every holder of a right on the channels it changes. The DEM does
not need that, as section 2 shows.

## 2. Arrivals: locality and composition (derived)

**A1. Arrivals are a sum over a multiset of records.** By definition,

```
arrivals J obs B κ p = Σ { δ_j(B, p) | j ∈ J after max(obs, allocIndex(κ p.channel)) }
```

with the sum in the commutative monoid C. The value depends on the set of records after the
bound, counted with multiplicity, not on their order.

**A2. The update is a translation except at a channel the record allocates.** (Corrected after
review: `allocIndex ≤ obs` does not hold in general. A right that spawns or duplicates keeps a view
containing channels allocated after its observation, as `own_commit_view_origin` allows.) What
holds:
- `obs ≤ len` (the right was observed within the journal);
- every channel already known has `allocIndex ≤ len`;
- a channel the record itself allocates has `allocIndex = len + 1`.

So the guard of `arrivalsStep`, `max(obs, allocIndex) ≤ len`, decides between two cases:

```
arrivals' B p = arrivals B p + δ_rec(B, p)     unless rec allocates p's channel
arrivals' B p = 0                              if rec allocates p's channel
```

`δ_rec(B, p)` depends only on the record: its actor identity and its writes to `p.dual`. It does
not depend on any state of B. Only view endpoints carry meaning (`RepresentsOnViews`).

**A3. Increments, not overwrites.** A commit's effect on another right's arrivals is the increment
`δ_rec`. Increments commute with one another because C is commutative, and applying one reads
nothing. Only the right's owner *reads* its arrivals: its commit realizes with `h = arrivals B p`.
Acquire *resets* them to 0. Release and revoke drop them.

**A4. The observation position is a cut of the chosen history, not of knowledge.**
`observedAt` decides which records count: those after the observation and after the channel's
allocation, in the legal history being considered. (Corrected after review: a commit that B's
party does not know need not come after B's observation in that history.) So arrivals are the sum
of the relevant writes after observation and allocation in the chosen legal history, not the sum
of the commits B does not know. A comparison that ignores the numeric `observedAt` must keep this
cut.

**A5. Payloads at held view endpoints split.** `ViewRelated` (D4) is an invariant of reachable
states:

```
payloadOf M p.dual = Λ.incoming p + arrivals J obs B κ p        (p ∈ view of B's right)
```

So the payload at a held view endpoint is not an independent item. It is the sum of the view part,
held in B's right, and the arrival part, a sum of increments.
- A write by another actor to `p.dual` is an increment of the arrival part.
- A read by B's commit takes the view part and leaves the arrival part (`read(q, v, h)` with
  `h = arrivals`).
This is the separation the review asks for: a write's contribution against the existing arrivals,
already present in D4.

## 3. Conflict against semantic compatibility (derived)

With A3–A5, consider a commit by B and a commit by A, where A only writes to duals of B's view
endpoints.

- **What each touches.** B's commit reads its right and its arrivals; it does not read A's
  contribution. A's commit increments B's arrivals and the payload's arrival part.
- **Why both orders are legal.** `CommitApplicable` gives B's local execution an applicable commit
  at every reachable state where B holds the right. So B's commit is legal whether or not A's
  increment came first.
- **What differs.** In A;B, B's record reads `h = a + δ_A`. In B;A it reads `h = a`, and A's write
  then adds `δ_A`. The records differ only in the read remainder. The resulting states agree, as
  the review's instance shows: payload 3 in both orders.

So the pair is **compatible but not independent at the record level**. Two consequences for D14:

- **An event is a local execution, not a record.** It carries the label, which already contains
  the right's local execution `lw`. The record is not part of the event: a linearization
  determines it (`RealizeWith` at that point).
- **Access kinds are sufficient conditions, not a classification of effects.** They are derived
  from the transitions, and an effect outside them stays unclassified (and ordered). Each item may
  be accessed in one of three ways: *read* (value), *increment* (by an amount fixed by the event), or *set* (overwrite). Then:
  - increments commute with increments;
  - an increment of `arrivals B p` commutes with B's commit, which is the theorem C3 below;
  - increment against set or read of the same item in any other way conflicts, and so does set
    against read or set.

This is compatibility in D5's sense, derived from `CommitApplicable` and A3. It is not assumed.

## 4. Information dependency against history order (derived)

Restore is excluded, so the length only grows. Two different needs follow.

- **Forget.** `forget i` requires `i ≤ length`, a lower bound. If it holds on the party's
  representation, it holds at the event's place in every linearization that respects its
  knowledge. Forget also sets `saved i := none`. The commit that creates position `i` sets
  `saved i`, so that commit must come before the forget in every linearization. Forget therefore
  needs to know the commit at position `i`, or `i ≤ r₀` length. It needs no ordering with any
  other commit.
- **Allocating commit.** It carries its own position in the identities it allocates. In every
  linearization, its position equals one plus the number of commits before it. So every other
  commit must lie on a fixed side of it in all linearizations. That is an *order*, not knowledge:
  the allocating commit needs to know how many commits precede it, not what they changed.

The fix is two relations:

- `knows`: information flow. Conditions `sources` and `conflicts` use it.
- `precedes`: the history order. It is a strict order on commits that contains `knows` between
  commits, and it is total between an allocating commit and any other commit. Positions are
  assigned along it.

Linearizations are those of `knows ∪ precedes`. Non-allocating commits stay unordered with each
other unless they conflict. Their positions differ between linearizations, but positions are
compared only through `length`, `saved` and `observedAt`, and A4 and the result statement treat
those up to position.

## 5. Theorems on the existing DEM to prove first

These are statements about existing definitions. They introduce nothing new.

| | Statement | From |
|---|---|---|
| C1 | `arrivals` is invariant under any permutation of the records after the bound (with allocations at or before the bound) | `arrivals`, `arrivals_snoc` |
| C2 | in a reachable representation, at a view endpoint of a held right, `representationAppend` adds `δ_rec` to its arrivals | `arrivalsStep`, `held_view_live`, `ViewRelated` |
| C3 | a commit by B and a commit by A ≠ B whose only shared items are increments of B's arrivals (writes to duals of B's view endpoints) commute: both orders are `RepStep`s and the results agree on views and up to positions | C2, `CommitApplicable`, `representation_sound`, D2 (`executions_commute`) |
| C4 | without restore the length is monotone, and `forget i` is legal after any extension | `RepStep` |

C3 is the real content: the DEM-level commutation that D5 needs. If C3 fails, the counterexample
says which pairs must stay ordered, and the definitions follow from that (rule 7).

## 6. D14 changes this leads to (for approval, after C1–C4)

1. **`Part := PartItem → Prop`.** The review's simplification. `Subset`, `Disjoint`, `Holds` and
   `single` become set operations. The meaning is unchanged.
2. **`arrivals B c` is read only by B's own commit.** Another right's commit *increments* it by an
   amount fixed by its record. It is never set by anyone except B's acquire (reset). Agreement on
   it is agreement of the sum over known increments.
3. **Payloads at held view endpoints** are not separate items (A5). Their value is the view part
   plus the arrival part.
4. **`transitionAccess`** replaces `transitionReads`/`transitionChanges`: each item gets read,
   increment or set. A commit's increments on other rights' arrivals are derived from its local
   execution's writes.
5. **`Event`** drops `record`. The record is produced by the linearization.
6. **The observation cut** (corrected after review): the numeric `observedAt` may be left out of a
   comparison, but the relation between the observed view and the arrivals that actually happened
   after it, in the chosen legal history, is kept. Arrivals are never determined by knowledge.
7. **`ValidExecution`:**
   - `conflicts` uses the access kinds (§3);
   - `ordered` and `positions` are replaced by `precedes` (§4);
   - forget needs to know only the commit at its position;
   - `noRestore` and `generation` stay.
8. **D7 statement** (corrected after review): it does not require each event's intermediate
   `post` state to survive reordering. Swapping A and B changes the payload right after each
   commit. What is preserved is the semantic effect of each execution and the actual observation
   results. Whether every linearization must be legal is not made a condition of distributed
   executions in general.

Open point: the allocation order in 7 could be dropped only by comparing identities up to
renumbering of record indices. That changes the EM identities (rule 3), so it is not proposed.

## 7. Results of C1–C4 (proved, `lean/Entelia/Distributed/Proofs/`)

No EM, DEM or CEM definition changed. All results hold for any commutative monoid.

| | Theorem | File |
|---|---|---|
| C1 | `arrivals_perm`: arrivals are invariant under any permutation, with multiplicity, of the records after the bound | `Additivity.lean` |
| C2 | `representationAppend_arrivals`: appending a record adds `increment rec cre p` to each held right's arrivals, or, if the record allocates `p`'s channel, sets them to 0. The bounds it assumes hold in reachable states (`represented_positions`). No right: unchanged (`representationAppend_arrivals_unheld`) | `Additivity.lean` |
| C3 (EM) | `shift_path`: on a domain containing the footprints, an execution from `M` is one from `M` with payloads increased by `Δ`, once each read keeps `Δ` more as remainder; the results are shifted alike. Exact condition (`KeepsShift`): the execution does not close, spawn or duplicate a channel with a shifted endpoint (close needs a zero payload; a new channel starts at zero) | `Shift.lean` |
| C3 (EM) | `writes_commute`: two executions with footprints in domains sharing no executor. On the shared channels the first only writes, and the second only reads and writes. Then the second, with its reads shifted by the first's writes, follows the first; the first, unchanged, follows the second; and both orders reach the same state | `WriteCommutation.lean` |
| C3 (DEM) | `realizationWalk_shift`, `realizeWith_after_writes`: realizing a local execution with arrivals increased by `Δ` at the resources it reads is the same walk with its reads shifted by `Δ`. So B's commit after A's realizes B's unchanged local execution with B's arrivals plus A's writes to the duals of B's endpoints (C2's increment), and it ends in the state A reaches after B | `WriteCommutation.lean` |
| C4 | `repStep_length_le`: without restore the length never decreases. `forget_after`: a legal forget stays legal on any representation at least as long | `Additivity.lean` |

What C3 establishes and what it does not:
- **Established.** The intermediate states differ (`read_write_order` in D2 is the unshifted
  case). The final state is the same. The local execution is unchanged. Only the record's read
  remainders differ, by exactly the increments C2 adds to the arrivals. This is §3's
  "compatible but not independent at the record level", now a theorem at the EM and realization
  level.
- **Not yet stated.** The comparison of the two resulting *representations*. Identities, saved
  summaries and `observedAt` carry positions, which differ between the orders. Stating this needs
  a comparison "up to position" that respects A4's cut. That comparison is a new definition, so it
  belongs to the D14 revision and needs approval first (rule 2).

## 8. Comparing the two orders: existing definitions suffice

Review condition: compare only the components a theorem needs, do not identify different
histories, and check `RepresentsOnViews` and `AgreeOn` before proposing any equivalence.

**Finding: no new equivalence is needed.** A commit never changes `observedAt`: `NextRight`
keeps the right's `obs`, and only acquire sets it. Take a reachable state `s` with journal `J`,
and the commits of A and of B in either order: `s →A s₁ →B s₁₂` and `s →B s₂ →A s₂₁`. Then
`J₁₂ = J ++ [recA, recB']` and `J₂₁ = J ++ [recB, recA]`. Here `recA` is the same record in both
orders, and `recB'` is `recB` with its reads shifted (`realizeWith_after_writes`).

| Component | Relation between `s₁₂` and `s₂₁` | Expressed with |
|---|---|---|
| Resource state `k.M` | equal (`writes_commute`) | `=` |
| Rights (holder, number, view, `observedAt`) | equal: the views are the local results and `obs` is unchanged | `=` on `DEMState.right` |
| Issued identities, generation | equal | `=` |
| Arrivals of each held right at its view endpoints | equal (A4's cut is kept, not replaced) | existing `arrivals J obs cre κ p`, by C1 on the suffix `[recA, recB]`, plus the fact that a channel allocated by one of the two commits gets no write from the other |
| Allocated identities | per allocation occurrence: an identity allocated by A's step `n` is `allocated η (len+1) n` in `J₁₂` and `allocated η (len+2) n` in `J₂₁`, and likewise for B with the positions exchanged; every other identity is equal | existing `identities M0 J`, as an explicit clause; no new relation |
| History, saved summaries, `forgotten` | not compared: each is exactly the one its own history gives | existing `Represents` / `RepresentsOnViews` of each state |

At the representation level, nothing new is needed either.
`representationOnViews_complete` / `_sound` give, for each order, a `RepStep` run whose result
represents that order's DEM state, with that order's own history and saved summaries. The prefix
states `J ++ [recA]` and `J ++ [recB]` are different and stay different, so restore keeps its
meaning.

**Proposed theorem (`commits_commute`, no new definition).** Assume:
- `s` is reachable;
- A ≠ B hold rights and have local executions `lwA`, `lwB`, realized at `s` by `wA`, `wB`;
- `wA` and `wB` meet `writes_commute`'s condition (no shared executor; on shared channels `wA`
  only writes, `wB` only reads and writes).

Then:
1. Applicability: both orders are DEM runs, with the same local executions `lwA` and `lwB`.
2. The final resource states are equal.
3. The rights and issued identities are equal, and the arrivals of every held right agree at its
   view endpoints.
4. The identities correspond per allocation occurrence as in the table. Each order's history and
   saved summaries are those of its own journal; the reachability and representation theorems
   already give this.

Hypotheses on the realized paths: realizations are existential, so the condition is stated on the
pair `(wA, wB)` chosen at `s`. In the other order, `wA` is reused unchanged, and `wB` becomes
`shiftReads (writes of wA) wB`.

## 9. Result: `commits_commute` (proved, no new definition)

`lean/Entelia/Distributed/Proofs/CommitCommutation.lean`.

**Hypotheses.**
- `s` is reachable.
- `creA ≠ creB` hold rights, with local executions `lwA` and `lwB` realized at `s` by `tA` and `tB`.
- The footprints lie in domains `D₁` and `D₂` that share no executor, and that contain their actors
  and the channels of their views.
- On the channels both domains name, `tA` only writes and `tB` only reads and writes.

**Conclusions.**
1. **Applicability, same local executions.**
   - `s →A s₁ →B s₁₂`, with B realized by `shiftReads (writes of tA) tB` from B's arrivals plus
     A's increment.
   - `s →B s₂ →A s₂₁`, with A realized by `tA` unchanged: A reads nothing B writes, so the shift is
     the identity on `tA`.
2. **Same execution effect.** `s₁₂` and `s₂₁` have the same resources, rights (including
   `observedAt`), issued identities, forgotten points and generation.
3. **Arrivals.** Every held right has the same arrivals at every endpoint in both histories. Each
   is computed from its own history and its own observation cut.
4. **Identities.** Every channel and executor identity is the same in both histories, or it is the
   same allocation occurrence, numbered `len+1` in one history and `len+2` in the other.
   - `swap_channel` also shows that a channel one commit allocates is untouched by the other.
   - The histories differ, and each keeps its own saved summaries.

The key lemmas are:
- `identitiesPath_channel_reindex` / `_executor_reindex`: one record's identities at positions `i`
  and `i'`;
- `identitiesPath_*_untouched`: steps that never create, close or end a name keep its identity;
- `arrivals_two_{old,mid,new}`.

**Non-vacuous** (`CommitCommutationRun.lean`).
- At the concrete run's state `s3`, right 1 writes 3 on `0⁻` and right 0 reads 5 from `0⁺`, in
  `(ℕ, max, 0)`. That is the review's counterexample setting.
- `commits_commute_on_run`: both orders are reachable, with equal resources and rights and
  different journals.
- `shifted_record`: the record the run actually commits in step 4–5 order (`t0a`, remainder 3) is
  exactly the shift of right 0's execution at `s3` (`t0`, remainder 0).
