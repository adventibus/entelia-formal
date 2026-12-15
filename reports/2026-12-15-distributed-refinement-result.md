# Distributed refinement: result, review response, next step (2026-12-15)

Branch `feature/distributed-realization`. This report follows the proposal and plan in
`2026-12-15-distributed-refinement-proposal.md`.

## 1. What is proved

`segment_refines` (`lean/Entelia/Distributed/Proofs/Refinement.lean`, commit `556fcf2`) states:
from a reachable state, the events of a valid restore-free segment, applied in the selected order,
form a DEM run.
- Each event is the DEM transition of its label.
- An acquire's view agrees with the one its party observed.
- Each commit's record is realized from the arrivals of that run.

Axioms: only `propext` and `Quot.sound`. All gates were run separately: build, `Checks.lean` (962
reports), no gaps, and `leanchecker` exits 0.

How the proof works:
- **Induction.** It runs over the position of an event, for every knowledge-closed set of events
  at once (`goodRun_closed`, `runRel_upto`).
- **The run relation (`RunRelAt`).** It relates the run on a closed set to the run of what an
  event knows (its information), on the names, rights, records, identity and declared context the
  event and the known events after it depend on. It is maintained through three kinds of step:
  - an event the target does not know: its writes stay pending (`runRel_dropped`);
  - a known event: in a commit the dropped arrivals shift its reads (`commit_shift`,
    `runRel_kept`);
  - the target itself: its transition carries over from its information (`target_step`).

## 2. What the proof shows the conditions are

Each condition of `ValidSegment` used by the proof corresponds to a structure the models already
have. None is a mechanism.

| Condition | Existing structure it uses | Exact or conservative |
|---|---|---|
| `Compatible.right` | exclusivity of rights (D-1) | exact: two events on one right must be ordered |
| `Compatible.executors`, `.channels` | EM locality: the footprint `φ` (E14), per channel | conservative only below EM granularity (see below) |
| `Compatible.issue` | freshness of issued identities | exact |
| `neutral` | additivity of writes (`writesTo`) with exact read legality (D3) | exact for arbitrary continuations of the right (see below) |
| `identity` | positional executor identities (E-history) | exact (see below) |
| `point` | positional restorable points (D13) | exact after the fix below |

- **`identity`.** Identities carry the journal position of the record that creates them. Suppose
  a commit unknown to `j` precedes the record that creates `j`'s executor. Then that record's
  position, and so the identity, differs between `j`'s information and the run. `j`'s right and
  its identity check then name another identity, and the event is not a transition.
  Counterexample: two parties. A commits a compute step, unseen by B. B's event acts for an
  executor created by a later commit that B knows. B's identity has position `i` in its
  information and `i + 1` in the run.
- **`neutral`.** The DEM fixes an acquired view as `observe` of the actual state, and a local
  read is legal only when the view's incoming payload equals `u + v` exactly. An unknown write
  that is not absorbed changes the incoming payload, so a later read or empty commit by the same
  right is illegal.
  Counterexample: `C = ℕ`. A write of `1` that the acquiring party does not see makes its
  `read p 0 0` illegal.
- **`Compatible.channels` (per channel).** The EM's locality (`footprint`, E14) is per channel.
  The per-channel rule is the granularity at which the existing locality holds. A finer condition
  would first need a finer locality theorem of the EM. It is inherited, not introduced.
- **`point` (fixed).** It now counts record positions after the initial journal:
  `s0.k.J.length + commitsBefore es k < i`. Before the fix, `forget i` inside the initial journal
  required knowledge of new commits. That was stronger than the DEM's own condition (review §4).

## 3. Response to the 2026-12-15 review

- **Do not formalize a distributed implementation.** No state, transition or primitive was
  added. Here is how each new notion relates to the models:
  - `Event`, `runOn` and `info` are notation for sequences of existing DEM transitions.
  - `ValidSegment` is the hypothesis of a theorem about those transitions.
  - `RunRelAt` and `PairRel` are proof relations.
- **Partial representation ⇒ ValidSegment.** This is the next step (§4). The proof exposes the
  property it needs:
  - `target_step` is a locality property of a single DEM transition. The transition carries
    over from one state to another when they agree on what it depends on: its right, the owners,
    payloads and data at its footprint, its identity and declared context. They may differ by
    records that only read and write there, with absorbed writes.
  - So an event needs a representation of its information only at its own dependencies, not
    the whole history.
- **Cleanup items.** These go to the documentation stage:
  - fold `ShiftedOn` into `ShiftedAt`;
  - minimize the proof relations;
  - write the specification's D15 and its correspondence table.

## 4. Next step: from what a party keeps to the segment

1. **Representations decide `local_step`.** If `r` represents `info j` on views
   (`RepresentsOnViews`), the event's transition at `info j` is the `RepStep` of `r` with the
   event's record. This reuses `representationOnViews_sound` and `_complete`, with no new
   structure.
2. **Locality of a transition.** State `target_step` on its own, for any two related reachable
   states, without `es`/`knows`, as the DEM property behind distributed realization.
3. **Cross-party conditions.** For each remaining condition, check whether it follows from DEM
   structure. In particular, `Compatible.executors` for executors acting under a right may follow
   from right exclusivity plus identity injectivity. Drop it from the hypotheses where it does.
4. **Remaining from the plan:**
   - L4, restore composition;
   - L5, witnesses, positive and negative;
   - L6, the CEM lift;
   - L7, documents.
