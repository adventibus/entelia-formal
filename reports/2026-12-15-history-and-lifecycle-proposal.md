# Tracks B and C: state restoration, composition and resource lifetime

**Proposal, revision 3, 2026-12-15, branch `docs/tracks-b-c`, base `develop` at `5092933`.**

Revisions:
- **Revision 1** (`262b94c`) and **revision 2** (`ed4b82b`) proposed history deletion: record
  stamps, restore to a cut, and retainable rights.
- **Revision 3** follows the user's direction of 2026-12-15:
  - Track B's requirement is **independent restoration of a program's state, as a new
    execution**, not the deletion of history;
  - Foundation, EM and DEM stay as they are after Track A;
  - the findings of revisions 1–2 are kept in the appendix, as the reason history deletion is not a
    machine feature.

This is a proposal only. `spec/` and Lean are unchanged, and nothing enters the models before
approval (`CLAUDE.md` rule 2). v0.1.2 stays unreleased until Tracks A, B and C are complete.

## 0. Summary

**What Entelia is.** Entelia is a general-purpose, resource-oriented distributed execution system
in which logical executors persist independently of their physical realization (overview §1).
Keeping every past computation forever is not its goal.

**The three roles.** Kept separate throughout:

| Role | What it is | Kept |
|---|---|---|
| **Journal** | the logical history: it explains that the current state was reached by legal executions ($M=\operatorname{Replay}(M_0,J)$) | in the mathematics |
| **Store** | a sufficient representation: what realizes every promised transition and observation (D13) | only what is promised |
| **Program data** | the meaning of past states: versions, transcripts, pending obligations | by the program, as long as it chooses |

**Two different functions** (revision 2 §2, appendix):

| Function | Meaning | Where |
|---|---|---|
| Historical rollback | the discarded executions never happened | **not proposed**; the EM keeps only its global prefix restore |
| State restoration | an earlier state becomes the new current state; the executions that happened stay | an ordinary commit of the program (§2) |

They are not equivalent and are not substituted silently. The requirement is the second one, by
the user's decision.

**Results of revision 3:**
- **Machine.** No change beyond Track A. Rule 0 discards every new machine definition of
  revisions 1–2: stamps, $\operatorname{Cut}$, $\mathsf{restore}(C)$, retainable rights, the effect
  algebra and history equivalence.
- **Track A.** One addition: the storage bound of §1, checked against the representation.
- **Track B.** Core and SEL theorems: restore, branch and remove, built from existing operations.
- **Track C.** SEL contracts and Core theorems for when information and resources may go.

## 1. Track A: the storage target, checked

**Target.** A store's size depends on live resources, retained past information, open obligations
and fixed metadata, not on how long the system has run:
$$S_{\mathrm{store}}=O(S_{\mathrm{live}}+S_{\mathrm{retained}}+S_{\mathrm{obligations}}+S_{\mathrm{metadata}}).$$
Growth that a program asks for (data it keeps creating, history it chooses to retain) is its own,
and the Engine never removes it.

**Checked against the D13 representation** (`Representation.lean`, `Summary.lean`):

| Part | Bounded by | Evidence |
|---|---|---|
| `current.M` | live executors and channels | the state itself |
| `current.identities` | live names | `identitiesStep`: `terminate` and `close` set the entry to `none` |
| `current.declarations` | live executors | defined through `identities` (`Summary.lean:30`) |
| `current.length`, `generation` | $O(\log)$ counters | — |
| `saved` | non-forgotten points, the retained part | `forget` sets `none` |
| `right`, `arrivals` | live activations | `release`, `revoke` and `restore` end them |
| **`issued`** | **grows with every right ever issued** | `X → Prop`, extended by `acquire` |
| $F$ | not stored | the representation keeps only `saved` |

**The one gap is `issued`.** D-3 needs every issued right identity to be refused forever. As a set,
it grows with the number of acquisitions.
- **Proposed witness, not semantics (rule 5):** a concrete realization with $X=\mathbb N$ that issues
  right identities in increasing order, so $\mathrm{Issued}=\{x\mid x<\mathrm{next}\}$, a single
  counter.
- **Lemma to prove** (`issued_watermark`): in such a realization, D-3 and D-R2 hold with the counter
  in place of the set.

The DEM's definition stays abstract. This is a witness lemma, like the CEM's canonical names.

**Not the Store's business.** Audit history: a full record of executions, including restores. It is
a deployment policy realized from the DEM run, which contains every transition. Recent-history
windows are also policy, realized through `forget`.

## 2. Track B: state restoration and composition (Core, SEL)

No Session, Agent or "transient" concept enters any model. Each statement below is a theorem over
existing operations, under hypotheses on the program. Programs that do not take part are not
restricted (SEL boundary).

**B1, restore as a commit (Core).** Let a program's data be $d=(s,q)$, with saved states among
the data it keeps. Suppose its program relation allows a compute $(s_t,q_t)\to(s_k,q_t)$. Then:
- **(a)** the restore is one atomic commit of one actor, and every other executor's context is
  unchanged. This follows from `apply (.compute a d')`, which inserts only at $a$.
- **(b)** E-S, D-3, D-4 and Track A hold unchanged, since it is an ordinary commit.
- **(c)** every SEL guarantee stated over $q$ holds across the restore, because $q_t$ is kept:
  at-most-once on request keys (SEL-3, I2), release bounds (T0′) and pending `intent`s. So a
  restored session never re-executes a request it already completed or released. This is stronger
  than the EM's prefix restore, which places dropped entries outside the guarantee.

**B2, what a compute cannot restore** (stated as program obligations, not machinery):
- **Endpoints.** Those held at $k$ but since closed or transferred come back only through ordinary
  protocols. Those acquired after $k$ stay until the program closes or keeps them.
- **Stale references.** In the CEM, names are never reused (G3), so a reference in $s_k$ to a
  channel that has since closed fails. It can never refer to a newer channel. Lemma: a
  `stale_name_never_aliases` corollary of G3.
- **External effects** are not undone, as K4 states for every restore. T3 declares any
  uncertainty.

**B3, branching (Core).** A new executor initialized from a saved state $s_k$ is an ordinary spawn
with typed initialization. It is independent of its parent after creation (C6.5, creation
independence), and its parent's later restores do not affect it, by B1(a).

**B4, removal (Core).** $\{A,B\}\to\{B\}$ is a composition of the existing unregister, close and
terminate steps (Core reconfiguration), with the counterparts' cooperation as hypotheses. A's
earlier effects on $B$ stay in $B$. That is the intended behaviour, not a leak.

**B5, the SEL pattern (optional, SEL17 style).** An Agent's data
$(\mathrm{Current},\mathrm{Versions},\mathrm{Pending})$. Selecting an earlier version, branching a
conversation and deleting one are B1, B3 and B4. It is an optional pattern under its own
hypotheses, never a requirement on Agents.

**Acceptance run (rule 8):** in a concrete CEM run,
- two sessions;
- session A restores an earlier version (B1) while session B commits concurrently;
- A then branches (B3);
- A's original conversation is removed (B4);
- B's data, endpoints and identities are unchanged throughout;
- a retry of a key A had released before the restore is refused (B1(c)).

## 3. Track C: resource and information lifetime (SEL, Core)

**C1, catching up the formal SEL with entelia-sel** (`chore/executor-packages`):
- **T0′** (approved 2026-12-14, `57ddb6b`): a Tool drops entries below a caller end's release
  bound.
- **T0″**, if approved in entelia-sel (`f196ea6`): the settled entries of a closed caller end are
  dropped. Obligation (d) is the CEM link: no read after close, names never reused.
- **I0′:** U's ingress entries are retired by acknowledgement, through a per-session release
  watermark. A retry of a released key is refused, never re-executed. This matches entelia-sel F.4
  (2026-12-15).
- T1–T3, SEL-3 and SEL-21 are proved again under T0′/T0″/I0′.

**C2, lifetime theorems (Core/SEL):**
- **C-L1, session end.** A session whose requests are all released, and which holds no live call,
  can end its own executors under the existing termination rules.
- **C-L2, invocation independence.** A provider that, after handover, holds no end of the
  invocation and keeps no data depending on it is unaffected by the invocation's later executions.
- **C-L3, retry responsibility.** When an invocation ends, its unsettled `intent`s are discharged or
  transferred to a live owner by an explicit write. They never stay in a shared provider.
- **C-L4, retained states.** Saved states and transcripts (B5) are program data. Their retention is
  the program's contract. Dropping them is an ordinary commit, and nothing else depends on them,
  because of B1(a).

**At-most-once under the EM's global restore** stays as in v0.1.1: it is stated over the retained
history, and an entry dropped by a global restore is outside the guarantee. The release watermark
adds no new case (revision 2 §5.2).

## 4. The four answers

**`issued_watermark` (§1).** A witness lemma; it adds no definition to the DEM.
- **Why necessary.** The storage target fails for `issued` as a set.
- **Why this model.** `issued` is the DEM's, and the witness belongs to a concrete DEM realization.
- **Why not derived.** The abstract DEM allows any $X$.
- **What it excludes.** Nothing in the DEM. The witness realization issues identities in
  increasing order.

**B1–B4 and C-L1–C-L4.** Theorems under stated hypotheses, with no new definition. Their
hypotheses (the $(s,q)$ split, saved states in data, handover conditions) are program properties.
Programs that do not meet them are not excluded from execution.

**T0′, T0″, I0′ (C1).** Contract changes.
- **Why necessary.** Live state grows with every call and request, and the implementation already
  follows T0′.
- **Why this model.** These are interoperability contracts of standard programs.
- **Why not derived.** T0 and I0 forbid removal.
- **What they exclude.** Re-execution of a released key, which is refused. A retry after release
  gets "released", not the result.

## 5. Stages

Rule 3 applies: Core before SEL, one model at a time.

| Stage | Model | Content | Approval |
|---|---|---|---|
| A+ | DEM (witness) | `issued_watermark`; the storage table of §1 in D13 | your go-ahead |
| B-Core | Core | B1(a)(b), B2's stale-name lemma, B3, B4 | your go-ahead |
| C1 | SEL | T0′, T0″ if approved, I0′; T1–T3, SEL-3, SEL-21 again | your go-ahead (beside B-Core) |
| B-SEL, C2 | SEL, Core | B1(c), B5, C-L1–C-L4; the acceptance run of §2 | after B-Core and C1 |
| R | all | whole verification, documents, release v0.1.2 | your "release" |

## Appendix: why history deletion is not a machine feature

These are the findings of revisions 1–2, checked against the definitions at `5092933`.

1. **A recorded read and a write do not commute on a shared payload.** `read` stores an absolute
   residual. In $(\mathbb N,\max,0)$, with $h(p)=5$: write 3 then read $(0,5)$ gives $0$; the other
   order gives $3$. Both orders are legal.
2. **Identities are positional** (`allocated g i n`). Removing a record changes the identities that
   later records allocate.
3. **EM names are reused after a close.** Dropping a close can make a kept allocation illegal.
4. **`compute a d'` records the whole new data.** Two records of one actor cannot commute without a
   new effect-and-witness record format. A shared registry chains every session that uses it.
5. **Rights.** Equal contexts are not enough to keep a right in a non-cancellative monoid. A
   discarded arrival leaves the payload unchanged but the accumulated arrivals wrong.
6. **The effect algebra.** Composing computations does not give a computation:
   $\ell=\{(n,n+1)\}$ allows $(0,1)$ twice but not $(0,2)$. Frame witnesses are not unique: in
   $(\mathbb N,\max,0)$, data 5 with $f=0$ gives 0, and with $f=5$ gives 5. So replay would need
   recorded witnesses and transport proofs.

Historical deletion would make Entelia a causal-consistent reversible machine, in the line of
reversible Erlang. That needs dependence tracking, effect-and-witness records and a new replay
semantics, against an arbitrary monoid, arbitrary computation and capability transfer. No
established requirement asks for it. Fault tolerance is already given by revoke, reacquire, the
last commit, at-most-once commits and Track A's Store. State restoration, which the requirement
does ask for, needs none of it.
