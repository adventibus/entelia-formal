# Bounded history and information lifetime

**Proposal, revision 12, 2026-12-15, branch `feature/bounded-history`, base `develop` at `5092933`.**

Revisions:
- **Revisions 1–2** (`262b94c`, `ed4b82b`) proposed deleting history: record stamps, restore to a
  cut, retainable rights.
- **Revisions 3–5** (`1cf7a43`, `72c8023`, `ee29244`):
  - replaced that with state restoration as a new execution;
  - added bounded history;
  - aligned with the Engine's retention design.
- **Revision 6** follows the user's review of revision 5:
  - **the formal model is established on its own terms, not fitted to the Engine;**
  - the proposal is reduced to the two questions that need new results (§0);
  - everything else is cited as an application of existing results (§3);
  - the record query needs the kept records themselves, which a summary does not give (§1.3);
  - the base summary is the existing `Summary`, and generation and issued identities stay separate
    components (§1.2);
  - the SEL revision separates three responsibilities (§2).

- **Revision 7** (§6) follows the user's review of the formalization at `3a2ad60`. That review found the
  SEL part short of revision 6 on four points:
  - released keys accumulate;
  - retirement is not tied to the client;
  - closed ends are not reclaimed;
  - no standard program uses release.
  Release bounds are done (`e4162c2`). The other three need the decisions in §6.
- **Revision 8** (`11b66dd`) follows two reviews of `ba02de5`: contract generalizations, witness
  corrections and the general form of `ClosedNotHeld` (§7).
- **Revision 9** (this one) follows the review of `11b66dd`, which agreed with revision 8 and asked
  that the name problem of §7.6 be solved in the contract, not by requiring canonical names:
  §7.6 now changes what `ClosesChannel` means. Nothing in §7 is formalized yet.
- **Revision 10** (`caf33f4`) added a second sufficiency track, concurrent realization (§8).
- **Revision 11** (this one) replaces §8 after four reviews of `caf33f4`. The scope becomes
  distributed realization of one CEM, by several realizing parties as well as several Workers. It
  starts from decomposing states and transitions, not from commuting executions. Disjointness is
  only a sufficient condition. The central result is a refinement that a serial realization does
  not trivially satisfy.
- **Revision 12** (this one) follows the review of `c89ab4b`, which agreed with revision 11 and
  asked for four amendments:
  - R1 keeps the transitions' nondeterminism;
  - R2 separates the frame property from changes to shared information;
  - R3's EM and DEM parts go to their own models;
  - R5 derives the existence of one order instead of assuming it, and separates the meaning of
    `observedAt` from storing it.

  Nothing in §8 is formalized.

The user approved the direction and asked for the formalization to start. The four answers are in
§4. Stage 1 (§5) is the first to be formalized.

## 0. The two questions

1. **Bounded history.** Can the existing execution and restore contracts be realized exactly from
   a bounded part of the past?
2. **Information lifetime.** Can a program remove information it no longer needs while the existing
   safety and interaction contracts still hold?

Everything else follows from existing results. Nothing changes in Foundation, EM or SEM. No model,
transition or renaming is added.

| Model | Change |
|---|---|
| Foundation, EM, SEM | none |
| DEM | realization theorems for D13 (§1) |
| CEM | the Engine interface's contract for retained history and its queries, stated in K4 (§1.3) |
| Core | one composition witness built from existing results (§3) |
| SEL | T0 and I0 revised in place, with T1–T3, I1, I2, SEL-3 and SEL-21 re-proved (§2) |

## 1. Bounded history (DEM, CEM)

### 1.1 The horizon is a policy of D13, not a new state

D13 defines the restorable points $R=\{0,\dots,\lvert J\rvert\}\setminus F$. A **horizon** $H$ is the
case
$$H\le\lvert J\rvert,\qquad F=\{f\mid f<H\},\qquad\text{so}\qquad R=\{H,\dots,\lvert J\rvert\}.$$
- **$H\le\lvert J\rvert$ is part of the policy.** D13 also allows forgetting the current point. The
  horizon policy chooses to keep it restorable.
- **Moving the horizon forward** is not one transition. It is a finite path of existing `forget`
  transitions: theorem `horizon_advance`.
- **Every other transition keeps the horizon** (`horizon_step`).
  - A commit extends $J$ and keeps $F$.
  - A restore is enabled only at $i\notin F$, so $i\ge H$. Then $F\cap\{f<i\}=F$ and
    $\lvert J'\rvert=i\ge H$.
  - So the horizon never moves back, and no transition needs a point below it.
- **No point below $H$ is kept on its own.** D13 itself still allows any set of forgets. A program
  that needs an old state keeps it in its own data (§3).

### 1.2 The horizon representation

The Store keeps:
- **the base** $\Sigma_H=\Sigma(M_0,J_{\le H})$: the existing `Summary`, which is
  $(M,\mathrm{identities},\mathrm{declarations},\mathrm{length})$;
- **the kept records** $J_{>H}=\operatorname{drop}\,H\,J$;
- **the other components of D13's `Representation`, unchanged:**
  - the current summary;
  - the generation;
  - the rights;
  - the issued identities;
  - the accumulated arrivals.

  They are not part of the base. A restore to a point in the window does not restore issued
  identities: D6 keeps $\mathrm{Issued}$.

**Theorem `horizon_represents`.** In a state with a horizon $H$ and a legal journal, D13's `saved`
equals the fold of the kept records from the base:
$$\mathrm{saved}(i)=\begin{cases}\operatorname{Fold}(\operatorname{summaryStep},\Sigma_H,(\operatorname{drop}\,H\,J)_{<i-H}) & H\le i\le\lvert J\rvert\\ \text{none} & \text{otherwise.}\end{cases}$$
It is an application of the existing `summarize_append` (E-Σ1) to $J_{\le i}=J_{\le H}\cdot(\operatorname{drop}\,H\,J)_{<i-H}$,
with prefix legality from `legalFrom_take`. So D-R2 applies to the horizon representation.

The theorem is about this policy only: contiguous restorable points. It is not a realization of D13
under arbitrary forgets.

### 1.3 Queries need the kept records, not only summaries

**D-R2 does not cover queries of records.** It is a sufficiency theorem for execution and
restore. Two different records can leave the same summary. With $(0,0)\in\ell$, the records with
steps $[\mathsf{compute}(a,0)]$ and $[\mathsf{compute}(a,0),\mathsf{compute}(a,0)]$ give:
- the same state;
- the same identities;
- the same declarations;
- the same length.

So $\Sigma_1=\Sigma_2\not\Rightarrow J_1=J_2$.

**What a record query needs.** The horizon representation keeps the records themselves:
$J_{\mathrm{kept}}=\operatorname{drop}\,H\,J$. Theorem `horizon_records`: for
$H\le\mathrm{from}\le\mathrm{to}\le\lvert J\rvert$, the kept records in $(\mathrm{from},\mathrm{to}]$
are exactly the logical journal's.

**The CEM's interface contract, stated in K4:**

| Operation | Answer |
|---|---|
| reading records in $(\mathrm{from},\mathrm{to}]$, with $H\le\mathrm{from}$ | exactly $J$'s records (`horizon_records`) |
| the state at $i$, with $i\ge H$ | $\Sigma(M_0,J_{\le i})$ (`horizon_represents`) |
| restore to $i\ge H$ | D6 |
| any of these below $H$ | refused; nothing changes. For a restore this is D13's refusal of a forgotten point |
| forget | realized as horizon advances (`horizon_advance`) |

- **Isolation.** These are control-interface operations, like restore and forget, never available
  to executors. Executor observation stays $(d,O,h\vert_O)$ (D-O).
- **What the CEM does not add.** No interface names, field names or Engine mechanisms such as
  guards, receipts or archives. Those belong to the Engine's realization of this contract.

### 1.4 Issued identities: a sequential realization

The abstract DEM issues any $x\notin\mathrm{Issued}$, and it stays so. A **sequential realization**
uses $X=\mathbb N$ and issues $x=\mathrm{next}$ at every acquire. Theorem `issued_watermark`:
- in every state of such a run, $\mathrm{Issued}=\{x\mid x<\mathrm{next}\}$;
- that set is preserved by every transition, restore included;
- so a representation may store the counter in place of the set.

It is a statement about that realization, not about every DEM realization.

**Storage, under conditions.** With the horizon and the watermark, the representation's size
depends on:
- the live state;
- the window $J_{>H}$;
- the active views;
- logarithmic counters.

That holds when those are bounded. D13 states sufficiency, not minimality.

## 2. Information lifetime (SEL)

**The deficiency.** T0 forbids removing any entry, and I0 forbids removing any ingress entry. So
live state grows with every call and every request. A revised T0 must still exclude
$\mathsf{intent}\to\mathsf{done}(r_1)\to\text{removed}\to\mathsf{done}(r_2)$ for the same key:
removing a result must never let the key run again.

**Three responsibilities**, kept apart. They are clauses of the existing contracts, not new
objects:

| Responsibility | Holds | Ends |
|---|---|---|
| **Provide the result** of a key | the Tool, for its caller end | when the caller releases the key, by its release bound |
| **Refuse re-execution** of a key | the Tool, for every key ever accepted on the caller end | never, for the end's lifetime; kept as the release bound itself, a watermark, not the entries |
| **Account for external uncertainty** of an `intent` | as T3 states it | see below |

**T3, as it stands.** T3 makes an uncertain answer **justified**. It does not promise that every
uncertainty is eventually resolved or reported. The revision keeps that distinction:
- removing an `intent` below the release bound removes the Tool's record of the uncertainty;
- it does not falsify an answer already given.

**The decision for you.** Whether a caller's release below an unsettled `intent` is allowed:
- **(a)** allowed: the caller's release states that it no longer needs an answer, uncertain or not.
  T3 then concerns only keys at or above the bound;
- **(b)** not allowed: an `intent` is kept until it is settled, whatever the bound.

entelia-sel's approved T0′ is (a).

**The revisions, in place:**
- **T0.** Entries below a caller end's release bound may be removed. A key below the bound is
  refused, never executed. Whether an `intent` may be removed is decided by (a) or (b).
- **T0, closed ends.** When a caller end is closed, its settled entries may be removed. Nothing is
  ever created for a closed end, and names are never reused (G3).
- **I0.** U's ingress entries are retired by the client's acknowledgement, through a per-session
  release bound. A retried released key is refused.
- **To re-prove:**
  - T1–T3, SEL-3 and SEL-21 under the new T0;
  - I1 (dispatch only from a live, unreleased entry) and I2 (retry) under the new I0.

The change in meaning ("no entry is removed" no longer holds) goes in the release notes.

## 3. What follows from existing results (Core, no new theory)

| Need | Existing basis |
|---|---|
| Restore a program's own state | M4 compute and EM commit: `apply (.compute a d')` changes only $a$'s data |
| An old reference after a close | M5 ownership; CEM G3, names never reused |
| Branch from a saved state | spawn, SEM typed creation, CEM K7 |
| Remove an executor or a conversation | Core C6.5, graceful dismantling |
| End an executor | CEM K7, DEM D-I, a closed view in a fresh activation |

These are safety results under the program's own choices and the counterparts' cooperation. None
is turned into a liveness claim.

What is new is **one non-vacuous composition witness** (rule 8): a concrete Core run in which a
program:
- restores its own earlier state by a commit;
- branches by a spawn;
- dismantles the original;

while a second executor commits concurrently, and none of its data, endpoints or owned payloads
changes except through its own commits.

## 4. The four answers

**`HorizonAt` (§1.1).** A predicate on DEM states that names the policy; it adds no state or
transition.
- **Why necessary.** It states the bounded-history question (§0.1).
- **Why this model.** Restorable points and $F$ are the DEM's (D13).
- **Why not derived.** No existing definition names "$F$ is exactly the points below $H$".
- **What it excludes.** Nothing in the DEM. It is a hypothesis of the realization theorems only.

**`horizonSaved`, `horizon_represents`, `horizon_records`, `horizon_advance`, `horizon_step`
(§1.2, §1.3).** A function and theorems, with no new semantics.
- **Why necessary.** Without them, D-R2 says nothing about the base-plus-window form, and nothing
  about records.
- **Why this model.** They are about D13's representation.
- **Why not derived.** They are the derivations themselves, from `summarize_append`.
- **What they exclude.** Nothing.

**`SequentialIssue`, `issued_watermark` (§1.4).** A predicate on a run with $X=\mathbb N$, and its
invariant.
- **Why necessary.** `issued` as a set grows with every acquisition.
- **Why this model.** Issued identities are the DEM's.
- **Why not derived.** The abstract DEM allows any $X$.
- **What it excludes.** Nothing. Runs that do not issue sequentially are not covered by the
  theorem.

**The K4 contract (§1.3).**
- **Why necessary.** Bounded history changes what the interface answers below $H$.
- **Why this model.** The interfaces are the CEM's.
- **Why not derived.** K4 states transitions, not record or state queries.
- **What it excludes.** Executor access to those queries, and answers below $H$.

**T0 and I0 (§2).**
- **Why necessary.** Live state grows without bound.
- **Why this model.** Interoperability contracts of standard programs.
- **Why not derived.** T0 and I0 forbid removal.
- **What they exclude.** Re-execution of a released key, which is refused. Under (a), a T3 record
  for a released `intent`.

## 5. Stages

Rule 3 applies: one model at a time.

| Stage | Model | Content | State |
|---|---|---|---|
| 1 | DEM | `HorizonAt`, `horizon_step`, `horizon_advance`, `horizonSaved`, `horizon_represents`, `horizon_records`, `SequentialIssue`, `issued_watermark`; D13 text | **started** |
| 2 | CEM | the K4 contract of §1.3 | after stage 1 |
| 3 | SEL | T0 and I0 in place; T1–T3, I1, I2, SEL-3, SEL-21 again | after your (a)/(b) decision |
| 4 | Core | the composition witness of §3 | after stage 3 |
| R | all | gates, documents, release notes, release v0.1.2 | your "release" |

## 6. Revision 7: the rest of information lifetime (SEL)

State at `e4162c2`:
- **Done.** T0 and I0 allow removal under release and retirement; SEL-3 item 6 holds and SEL-16
  keeps one dispatch per key. Release bounds are formalized: `Tool.ReleaseBound`,
  `UserExecutor.RetireBound`, nondecreasing under T0/I0, and a Tool's bound passes a key only after
  a read release (`releaseBound_monotone`, `releaseBound_grounded`, `retireBound_monotone`).
- **Core run F.** B now holds one right through all of A's steps (`b_holds_right`).

Three points remain. Each changes a contract clause, so each has its four answers and, where there
is a real choice, a decision.

### 6.1 Retirement grounded in the client (I0)

**The deficiency** (rule 0). Revision 6 says ingress entries are "retired by the client's
acknowledgement". The formalization made retirement U's own policy. U may then remove a status the
principal has not yet observed. The safety result (no second dispatch) holds either way. What is
missing is who may end the obligation to keep the status.

**A second deficiency found while checking it.** An input that dispatches nothing (a delegation, or
an acknowledgement itself) is recorded as `Accepted` and, under the current I0, never removed. Such
control inputs accumulate even when every dispatched entry is retired.

**Proposal.**
- I0 gains: a key becomes retired only in a commit that admits an acknowledgement covering it. That
  input is `BoundAuthorized` for the principal, like every admitted input, and its decision is
  $\mathsf{acknowledge}(\kappa)$ (or, with ordered keys, "every key below $n$"). It is a new field
  `acknowledge : Key → Q` of `UserExecutor`, as `delegate` is.
- A retired key's entry may be removed, `Accepted` included: removing an accepted input is the
  principal's cancellation of it.
- The acknowledgement must be visible in committed data, because an input is otherwise visible
  only as a record entry. Two forms:
  - **(i)** the acknowledgement is an ordinary keyed input with its own entry; it may retire its
    own key in a later commit. Simple, but each acknowledgement leaves an entry until a later one
    retires it.
  - **(ii)** U keeps the last acknowledgement input in its data (a field `acknowledgement : C →
    Option Inp`); a key newly retired at the end of a commit is covered by it, and it is new in
    that commit. No entry per acknowledgement.

**Decision (§6.1).** (i) or (ii); recommended **(ii)** with a bound: one input and one number,
nothing accumulates.

**Four answers.**
- **Why necessary.** Without it, U alone ends the principal's ability to observe a status, and
  control inputs are never reclaimed.
- **Why this model.** The ingress record and its principal are SEL7.3's.
- **Why not derived.** I0 says nothing about who retires.
- **What it excludes.** Retirement by U alone. A deployment that wants time-based retention must
  have the principal (or a delegate) acknowledge, or keep entries.

### 6.2 Closed ends (T0)

**The deficiency** (rule 0). The usual caller makes one channel per call (SEL3, key uniqueness by
`dup`). Each such end leaves its result and its released keys behind for ever. Revision 6 says
settled entries of a closed end may be removed; the formalization left it out.

**Why it is not immediate.** A Tool may introduce an entry for a call it read in an earlier commit
(T0 allows the read and the intent in different commits). After the end's channel is closed, a
stale read could still introduce an entry for a key whose result was removed: a re-execution. The
release set prevented this; after removal nothing would.

**Proposal.**
- **T0, new entries.** A new entry for $(\bar c,\kappa)$ requires that the Tool holds $\bar c$
  in the commit's view. This is the one new restriction.
- **T0, closing.** In a commit whose local execution closes $\bar c$'s channel (the Tool holds
  both ends; the caller handed its end back), the `done` entries and the released keys of
  $\bar c$ may be removed. `intent` entries stay: an unsettled responsibility follows its own
  contract, not the end's lifetime (the user's decision on closed ends).
- **SEL-3, new item.** After a commit that closes $\bar c$'s channel, no later commit introduces
  an entry for $\bar c$, provided no later view of the Tool holds $\bar c$. On a CEM run that
  proviso is a theorem: a closed name never becomes live again (G3, names never reused). The
  history statement keeps it as a hypothesis, and a CEM lemma discharges it.

**Four answers** (for the new-entry restriction).
- **Why necessary.** Without it, removing a closed end's entries allows re-execution from a stale
  read.
- **Why this model.** It is a clause of the Tool record (SEL4).
- **Why not derived.** T0 allows an entry for an end the Tool no longer holds.
- **What it excludes.** A Tool introducing an entry for an end it has given away or closed. Every
  current witness introduces entries only in the commit that reads the call, through an end it
  holds.

**Decision (§6.2).** Approve the restriction and the closing clause.

### 6.3 Standard programs that use release (rule 8)

**The deficiency.** The existing Tool and User witnesses never release (`released = False`). The
new runs are small linked histories, not full CEM runs of a standard program.

**Proposal**, no new definition:
- **A release-honouring Tool witness.** Ordered keys; a release bound per end (`ReleaseBound`);
  it reads `call` and release messages, removes results below the bound, refuses calls below it,
  and reclaims an end it closes. Proved T0–T3 on every linked history, as the current witness is.
  The current witness and every run on it stay unchanged.
- **A User executor witness with acknowledgement** under §6.1, proved I0–I4.
- **One CEM run**:
  - a caller calls, receives the result and releases;
  - a duplicate of the call is read and refused;
  - the caller hands its end back and the Tool closes it, removing what it kept;
  - the principal acknowledges a dispatched status, which is retired.

### 6.4 Stages

| Stage | Content | State |
|---|---|---|
| 7a | release bounds | done (`e4162c2`) |
| 7b | §6.1 I0 with acknowledgement (form (ii)), cancellation, SEL-16 again | done |
| 7c | §6.2 T0 closing and new-entry restriction, SEL-3 item 7 | done; restriction revised, §6.5 |
| 7d | §6.3 witnesses and the CEM run | done: `Witness/ReleasingTool.lean`, `Witness/AcknowledgingUser.lean`, `Runs/ReleaseLifetime.lean`, `Runs/AcknowledgedCancellation.lean` |
| R | documents, release notes, gates; release v0.1.2 | your "release" |

### 6.5 Corrections made while formalizing

Following the review of revision 7:
- **6.1.** The acknowledgement is a new input of the commit that retires (it differs from the
  view's last acknowledgement) and is `BoundAuthorized` for the principal, like every admitted
  input. A removed `Accepted` entry is a cancellation: a retired key is never dispatched
  (`retired_never_dispatched`).
- **6.2, the restriction.** Revision 7 proposed "a new entry needs $\bar c$ held in the view".
  A retained history is linked by data only, so ownership in a view is not a fact of the history,
  and the queueing Tool witness records calls read in earlier commits. The restriction is instead
  "a new entry needs that no earlier commit of the retained history closed $\bar c$'s channel".
  It is a fact of the history, it is exactly what reclaiming needs, and the witnesses meet it
  because they close no channel.
- **6.2, restore.** The review noted that G3 forbids reallocation, not a restore bringing a channel
  back. With the restriction on the retained history, no CEM lemma is needed: a restore that
  drops the closing commit drops the close from the retained history too.
- **6.2, release bounds.** `releaseBound_monotone` now holds along commits that do not close the
  end's channel: monotone over the end's lifetime.

## 7. Revision 8: generalizations after the review of `ba02de5`

Two reviews of `ba02de5` judge Foundation through DEM final and ask for three kinds of change:
contract clauses that fix a realization choice (§7.1, §7.2), wording that claims more than is
proved (§7.3, §7.4), and witness corrections (§7.5). While working on the first review, the
hypothesis `ClosedNotHeld` of the releasing Tool's theorem turned out to be false on some CEM runs,
because T0's `ClosesChannel` reads local names (§7.6). No new abstraction, layer or model is proposed. Nothing here is formalized: each item waits
for the user's decision.

### 7.1 I0: several acknowledgements in one commit (contract, rule 2)

**Problem.** I0 grounds a newly retired key in *the* acknowledgement recorded in data
(`acknowledgement : C → Option Inp`, the last one). A commit that admits two acknowledgements
whose key sets do not nest cannot meet it, unless the program makes up one combined
acknowledgement. What I0 needs is only

$$\mathrm{Retired}'\setminus\mathrm{Retired}\subseteq\{\kappa \mid \text{some acknowledgement admitted in the commit, authorized for the principal, acknowledges }\kappa\}.$$

**Proposal.** Replace the field with a predicate `acknowledged : C → Inp → Prop`, the
acknowledgements recorded in the data. Clause 5 of `RecordMonotone` becomes: if $\kappa$ is
retired at the end of the commit and not in the view, some $m$ with `acknowledged d' m` and not
`acknowledged d m` acknowledges $\kappa$ and is `BoundAuthorized` for the view's principal and
delegations. Keeping only the last one is the witness's choice: `acknowledged d m := ack d = some m`.

**Four answers.**
- *Why necessary:* the current clause excludes correct programs that admit several
  acknowledgements in one commit.
- *Why this model:* it is SEL7.3's own contract; nothing below SEL changes.
- *Why not derivable:* the contract sees only data, so the grounding must be recorded there.
  That is why I0 keeps the acknowledgement at all; only its arity is a choice.
- *What it excludes:* nothing the current clause admits. A program that does not clear old
  acknowledgements keeps them, which is its own representation choice.

**Affected.** `Session.lean` (field, clause 5), `IngressRecord.lean` (`retired_step`,
`record_introduced`, SEL-16 (ii)), `Witness/UserExecutor.lean`, `Witness/AcknowledgingUser.lean`,
`Runs/IngressRetirement.lean`, `Runs/AcknowledgedCancellation.lean`, `spec/sel.md` I0 and its
table row, the paper's User executor paragraph.

### 7.2 T0: removal at or after the close (contract, rule 2)

**Problem.** T0 clauses 1 and 3 allow removing an end's settled entries and dropping its released
keys only in the commit that closes the end's channel (`ClosesChannel cm cb`). Removing them in a
later commit is equally safe: after the close no new entry is allowed for the end, so nothing the
caller relies on is lost by waiting. The clause fixes the time of removal, which is a realization
choice.

**Proposal.** In clauses 1 and 3, replace "this commit closes $\bar c$'s channel" by "a commit of
the retained history at or before this one closes $\bar c$'s channel", the form SEL-3 item 2
already has ($\exists i\le k$). The new-entry restriction (no earlier close) is unchanged.

**Four answers.**
- *Why necessary:* the current clause excludes a Tool that closes now and reclaims later
  (batching, a background cleanup), which is safe.
- *Why this model:* SEL4 T0.
- *Why not derivable:* the clause itself names the commit.
- *What it excludes:* nothing the current clause admits. Removal is still allowed only for ends
  whose channel was closed in the retained history, so a restore that drops the close drops the
  permission with it.

**Affected.** `Tool.lean` (clauses 1, 3), `Proofs/ToolRecord.lean` (`EndBlocked`,
`removed_next`, `done_forward`, `entry_forward`), `Proofs/ReleaseBound.lean`
(`releaseBound_monotone`: monotone while no close is in the retained history), the releasing
Tool witness, `spec/sel.md` T0 text.

### 7.3 Release and external effects (wording only)

`spec/sel.md` SEL3 says a released key is "never executed again". What is proved is narrower and
stays so:
- a released key never takes a new entry (SEL-3 item 6), so no new invocation is recorded for it;
- a recorded result is never changed, only removed (T0, SEL-3 item 2): a key has at most one result;
- an `intent` recorded before the release may still complete: that is the end of an existing
  invocation, not a new one.

Whether an external effect is performed again is the existing external hypotheses' ($H_{\mathcal
F_T}$, $H_{\mathrm{NR}}$), not a consequence. The SEL3 Release paragraph, the release notes and
the paper are reworded to say exactly this. No definition changes.

### 7.4 CEM K4: what is served, not which policy serves it (wording only)

Three scopes are independent: which points can be restored (D13), which past states can be
observed, and which records can be read. K4 currently ties them to the horizon and says "a point
that is not restorable has none", which claims more than the model needs.

**Proposal.** K4 states only the correctness of what the Engine API serves:
- a record served for position $i$ is $J[i]$;
- a state served for point $i$ is $M_i=\operatorname{Replay}(M_0,J_{\le i})$;
- a restore is to a restorable point only (D13).

Which reads are served is the implementation's. The horizon is one realization, and D-R6
(`horizon_records`) shows what it can serve: records after $H$, and the state at every restorable
point by folding kept records into the base. K4 also separates the resource state $M_i$ from the
summary $\Sigma_i$ that represents it (E13). No state, transition or definition changes.

### 7.5 Witness corrections

- **One bound per end (releasing Tool).** A release prepends `(c̄, max(low, n))` to the bound list,
  so the list grows with the number of releases, though only the first entry is read. Correction:
  replace the end's entry (`setLow`), and prove that the list has at most one entry per end
  (`(low.map Prod.fst).Nodup`), kept by every handler and transition. The contract proofs do not
  change, because they read the bound only through `lowOf`.
- **Close only without open intents (releasing Tool, witness choice).** The witness may close a
  channel while an `intent` for one of its ends remains. Its completion replies through that end,
  so the intent can never complete and stays for good. Correction: the witness closes $e$ only
  when no end of $e$ has an `intent`. This is not proposed for T0: the general contract keeps
  allowing a Tool to close with unsettled intents, which it must keep.
- **Representation.** Lists read by their first entry, a queue, one transition per commit and the
  last acknowledgement are witness choices. They stay: witnesses are concrete programs whose state
  is encoded in messages with decidable equality, so that CEM runs check them (rule 8), and no
  contract depends on them. Their module comments list them as choices, and the spec's witness
  table says the contracts are stated without them.

### 7.6 `ClosesChannel` closes the actual channel (contract, rule 2)

**Problem.** `Tool.ClosesChannel cm cb` is `close cb.channel ∈ cm.steps`: it reads the commit's
*local* names. A local name is the actual channel name until the commit allocates it: a spawn or
dup of a name the view does not know at that point is realized under a fresh name (D5: the
renaming $\rho$ starts as the identity and changes only at allocation steps; the close is realized
as $\mathsf{close}(\rho\,e)$). So a commit can satisfy `ClosesChannel cm cb` while $\bar c$'s actual
channel stays live: transfer $\bar c$ away, spawn under the local name $\bar c.\mathrm{channel}$,
close it. This breaks T0 in both directions:
- **removal** (clauses 1, 3): the record and bound of an end whose channel is still live may be
  removed, although the end can come back;
- **new entries** (clause 5): a later commit may not record a call on a channel that was never
  closed, if its name equals a local name closed earlier;
- and `ClosedNotHeld` fails on such runs.

Requiring canonical names (K3.2) of every program would hide this. K3.2 is a convention offered to
programs, not a condition on them, so it is not used.

**Proposal.** `ClosesChannel cm cb` holds when the commit closes $\bar c$'s actual channel, stated on
the local execution: some step $i$ is $\mathsf{close}\ \bar c.\mathrm{channel}$, and no step
before $i$ allocates that name:
$$\exists i,\ \hat w[i]=\mathsf{close}\ \bar c.\mathrm{channel}\ \wedge\ \forall j<i,\ \operatorname{localAllocatedName}(\hat w[j])\neq\bar c.\mathrm{channel}.$$
In a legal local execution, the close needs both ends held at step $i$. Within a commit, ends are
gained only by allocation, so both ends of $\bar c$'s channel were in the commit's view: it is the
channel the Tool held.
Under these conditions, $\rho$ is the identity on $\bar c.\mathrm{channel}$ up to step $i$, so the
realized step is $\mathsf{close}\ \bar c.\mathrm{channel}$ of the actual channel. This is a lemma on
the realization walk, `close_realized_actual`. A view holds actual names (D-V: the view after a
commit is renamed by the final $\rho$), so "$\bar c$" means the same end in every view of the
history.

**Four answers.**
- *Why necessary:* with local names, T0 admits removing the record of a live channel, and forbids
  entries on channels that were never closed.
- *Why this model:* it is T0's own predicate (SEL4). Local naming, D5 and K3.2 are unchanged.
- *Why not derivable:* T0 is stated on the retained history (views and local steps), which does
  not record $\rho$. The condition has to be stated on the local execution, and the lemma
  connects it to the realized step.
- *What it excludes:* only a "close" of a name the same commit allocated before the close, that
  is, of a different channel than the one $\bar c$ belongs to. Ends transferred away are not
  reclaimed by their former holder, as the earlier review asked. No program is required to use
  canonical names.

**Consequence: `ClosedNotHeld` on every CEM run.** With the actual-channel meaning, the theorem
needs no canonical names. Its hypotheses are a CEM run (`RunHypotheses`) from an initial state
with initial names (`InitialNames`, the condition of G3), and its statement is the retained history
of any executor at any prefix of the run. The proof:
1. the closing commit closes the actual channel $e$ (`close_realized_actual`), so $e$ is not live
   after it;
2. a held view owns only live ends (`HeldViewsRelated`), and views hold actual names. So a later
   retained view holding an end of $e$ means $e$ is live in the replay of a journal that still
   contains the close (the closing commit is retained, so a restore in between kept it);
3. a name live after its close was allocated after it. But it was live before the close, so it is
   initial (never allocated, `InitialNames`) or was allocated before; and the realized names of
   every CEM commit are prescribed, so no name is allocated twice (`commit_at_most_once`,
   `alloc_once`, CEM G3). No canonical names are needed: prescribed names are a property of every
   CEM commit's realization, canonical names one of its local execution.

The releasing Tool's theorem keeps `ClosedNotHeld` as a hypothesis on histories, and the run
theorem discharges it on every CEM run. With §7.2, removal at or after an actual close is safe
because the channel cannot come back in the retained history.

**Affected.** `Tool.lean` (`ClosesChannel`), `Proofs/ToolRecord.lean` (only through the predicate),
`Statements.lean` (SEL-3 items 2, 7), the witnesses' `close_not_mem_*` lemmas (they show no close,
so they are unchanged), the releasing Tool witness (its commits allocate nothing), a new realization-walk lemma, the new run theorem
(`closedNotHeld_run`), `spec/sel.md` T0 and the correspondence table.

### 7.7 Stages

| Stage | Content | Depends on | Status |
|---|---|---|---|
| 8a | §7.1 I0 several acknowledgements | approval | done, `83634e8` |
| 8b | §7.2 T0 removal at or after the close | approval | done, `f4e81d6` |
| 8c | §7.3, §7.4 wording | none | done, `f6293b1` |
| 8d | §7.5 witness corrections, runs adapted | 8a, 8b | done, `9cbb9b3` |
| 8e | §7.6 `ClosesChannel` on the actual channel; `ClosedNotHeld` on every CEM run | approval, 8b | done (`closed_not_held_run`, `Proofs/ClosedEnds.lean`) |

Each stage ends with the gates, one commit and a push to `feature/bounded-history`. No release,
merge or tag.

## 8. Revision 11: distributed realization sufficiency (EM, DEM, CEM)

### 8.0 Goal and principle

**Requirement (the user's plan, 2026-12-15).** Several realizing parties (Engines) and Workers
together realize **one** CEM. When parties or Workers are added or replaced, the semantics stay
those of that one CEM. Not only Workers are distributed: the parties that issue rights, apply
commits and serve observations are too.

**Principle.** The formal work does not define a distributed system. It establishes **the
conditions under which the existing semantics can be realized in a distributed way**, and derives
them from the existing structure before anything new is defined. EM, DEM and CEM stay the
reference semantics. No primitive, state component, transition or model layer is added.
Foundation, SEM, Core and SEL are unchanged. Like D13's storage result, this extends what the
existing model is shown to admit. The Engine's architecture does not feed back into the model.

**Three sufficiency results, each removing one constraint:**

| Result | Constraint it removes | Status |
|---|---|---|
| Storage sufficiency | keeping the whole past | D13, D-R5–D-R7 (Track A) |
| Concurrent sufficiency | applying every change physically in series | this section |
| Distributed sufficiency | a single party that manages execution | this section |

**Not claimed.** Exact journal prefixes, positional identities and global restore need an agreed
order. The coordination that fixes it remains, and the results say exactly where (§8.4 R5).
Availability under failure or partition and actual scale-out are implementation questions. No
server, network protocol, lock, heartbeat or consensus algorithm enters the model.

### 8.1 What the existing structure already gives

| Structure | Where | Use |
|---|---|---|
| Resources compose (payloads in a commutative monoid, ownership per endpoint) | Foundations M0–M5 | partial states compose |
| Context sufficiency; private isolation; structural and component locality | Def 5.2 `context_sufficiency`, Thm 5.10–5.12 | locality of local operations |
| One actor per execution | EM E2.2 | a commit's effect is one actor's path |
| A right is per executor (`acquire` needs `right cre = none`); revoke needs nothing | DEM D6 | rights decompose by executor identity |
| Observation and arrivals are separate (`ViewRelated`: payload = local incoming + arrivals) | DEM D4, D5 | a prepared candidate survives others' commits |
| Other commits keep a held view related; every legal candidate commits | D-V1, D-T | candidates commit in any order without recomputation |
| A representation of the DEM state (`Represents`, kept arrivals, horizon) | D13, D-R6 | representations other than one Store |
| Sequential issue of right identities (`SequentialIssue`) | D-R7 | one realization of `issued` among others |
| Channel names prescribed from rights, independent of journal order | CEM K3.1, G3 | names allocated without ordering |

### 8.2 What is not put into the general model

| Notion | Where it belongs |
|---|---|
| A fixed partition of resources, executors or rights among parties | a realization's choice; overlap, replication and changes of responsibility are allowed |
| Which party serves which executor or Worker | implementation |
| Disjoint footprints | a sufficient condition for compatibility, never the definition of what may run in parallel |
| A partial order of records | one way to construct the existing linear history, not a new history semantics |
| A scheme for issuing identities (regions $P\times\mathbb N$, counters) | a realization, proved fresh like `SequentialIssue` |
| A coordinator or consensus | implementation |

Two requirements apply to the theorems themselves:
- **No all-orders requirement.** A distributed execution must be explained by *one* legal CEM run.
  Order-dependent executions are legal and must stay so.
- **Non-triviality.** A refinement to the CEM alone is satisfied by a realization that serialises
  everything. The results must also give a **concrete construction** in which independent
  acquires and commits proceed on partial states, without access to the whole state.

### 8.3 Corrections kept from revision 10

- **Realizations commute, recorded steps do not.** A recorded `read p u v` fixes the remainder
  $u$. With fixed global steps, a write and a read on one payload do not commute (Appendix,
  finding 1). Re-realizing the same *local* executions in each order does commute, through
  arrivals.

  For example, in $(\mathbb N,\max,0)$ let $h(p)=5$ and let the reader's view hold incoming $5$. A
  writes $3$ to $h(p)$. B reads $v=5$ locally, leaving local remainder $0$:
  - B's read realized after A's write: $h=5$, the read leaves $0+\alpha=3$, so $h=3$;
  - B's read realized first: it leaves $0$, then A's write gives $h=3$.

  Both orders end with $h=3$. This is the kind of compatibility the results must capture, beyond
  disjointness.
- **Order lives in identities and the journal.** Executor identities `allocated g i n` and journal
  positions depend on the order; channel names do not. Executors never see identities (a view has
  none); rights and the control plane do.

### 8.4 The five results

Each is stated over the existing definitions. New definitions are proof-level or realization-level
notions (§8.6).

- **R1 Locality.** For each transition label $t$, a restriction $\pi_t(S)$ of the DEM state,
  derived from the semantics rather than added to it. The statement is a **correspondence of
  transitions, not a function**: the DEM allows several legal outcomes of one label (the
  realization's choices of new executor names and of the target of a dup or transfer, the
  `NextRight` and `Commit` outcomes). If $\pi_t(S)=\pi_t(S')$, then for every $S\xrightarrow{t}T$
  there is $S'\xrightarrow{t}T'$ with $T$ and $T'$ agreeing on what $t$ changes, and each equal to
  its source elsewhere; and conversely. No outcome is made unique. The restriction includes every
  condition of legality, not only touched resources. For example:
  - `terminate` reads the absence of owned endpoints;
  - `acquire` reads `right cre`, `Executable` (the actor's context against its last empty commit),
    freshness of $x$, the actor's data, owned endpoints and payloads, and the journal length it
    records as `observedAt`;
  - `restore` reads the whole journal and ends every right.

  Positional information (journal length, record index) is separated from resource information,
  so R5 can say which transitions need it. Proof by cases on `DEMStep`, with the EM part built on
  `LegalStep`, `ExecutionPath`, `applyPath` and context sufficiency.
- **R2 Composition.** Partial DEM states and a partial composition $S_1\oplus S_2$, defined only
  when they agree where they overlap and no resource or right is claimed twice. Overlap (shared
  or replicated information) is allowed, so two cases are kept apart:
  - **Frame property.** If $S_1\xrightarrow{t}S_1'$, $\pi_t$ lies in $S_1$, and $t$ changes nothing
    that $S_2$ also holds, then $S_1\oplus S_2\xrightarrow{t}S_1'\oplus S_2$ for every compatible
    $S_2$. This covers acquire, release, revoke, commit and forget, when their changes are in
    $S_1$'s exclusive part.
  - **Changes to shared information.** If $t$ changes information that $S_2$ also holds,
    composition after the step needs $S_2$ updated to agree (some $S_2'$ with $S_1'\oplus S_2'$
    defined, and equal to the composed step's result). Such a step is a point of coordination, and
    R5 counts it as one.

  Where information is placed or replicated stays free; the theorem only says what must agree.
  Restore is global by D-5.
- **R3 Compatibility.** Two results, in their own models:
  - **EM: fixed executions.** Two fixed global step paths with disjoint footprints are legal in
    both orders, with the same resource state. This is the EM's commutation theorem; a write and a
    read on one payload fall outside it (§8.3).
  - **DEM: re-realized candidates.** A relation `Compatible` on pairs of DEM candidates (labels
    with their local executions): both orders are legal, with each candidate re-realized in its
    order (arrivals, fresh names), and lead to DEM states equal up to the order of their records
    and identities. It is proved for:
    - disjoint footprints, through the EM theorem;
    - shared payloads accessed through arrivals (§8.3);
    - acquires of different executors with distinct right identities.

  Disjoint ⇒ Compatible, and not conversely. The counterexamples are order-dependent pairs: a
  transfer and a dup of one channel, two acquires of one executor, and a restore against
  anything.
- **R4 Representation.** A distributed representation is a family of partial states with
  composition, generalizing `Represents`. Each part carries:
  - its resources;
  - the rights it holds, at most one per executor overall;
  - the arrivals of those rights;
  - its issuance region for right identities.

  The parts compose to a state that represents the DEM state. Every transition with $\pi_t$ in one
  part is realized on that part alone: acquire, release, revoke, commit and forget. Rights stay
  exclusive per executor. A right's end (release, revoke, a restore) leaves no commit through it.
  Issuance from disjoint regions $P\times\mathbb N$ is fresh without a global counter, as long as
  no region is reused.
- **R5 Refinement.** Local legality of each part's transitions does not by itself give a global
  legal order, so validity must not assume one. A **valid distributed execution** is defined
  without reference to a global run:
  - each part applies transitions legal on its partial state;
  - each part acts only on information it holds or has received;
  - shared information changes as in R2;
  - positions are fixed where R1 says they are needed.

  From it, a **dependency relation** on its events is defined:
  - successive events of one right;
  - an event and the events whose effects it observed (a view, its arrivals, a received change);
  - competition for one executor's right (an acquire after the release, revoke or restore that
    ended the previous right);
  - pairs that are not `Compatible` on overlapping information, in the order their parts
    exchanged it;
  - the order already fixed for served positions and identities.

  **The central proof** shows that this relation is acyclic, because each event depends only on
  events already known to its part, so the knowledge order is well-founded. It then shows that
  every linearization of it is a legal CEM run, and that all of them agree up to reordering
  `Compatible` pairs. Every valid distributed execution is explained by **one** legal CEM run with:
  - the same right exclusivity;
  - the same observations (every view served is the view of that run at a commit boundary);
  - the same commit answers;
  - the same identities and journal, assigned in the fixed order;
  - the same restores.

  The run is constructed from the parts' compatibility and local transitions, not assumed. R5
  also states exactly what needs the order:
  - journal positions and executor identities of spawned executors, before such an executor can
    be acquired (a right is keyed by identity) and before a position is served;
  - `observedAt`, unless the right's arrivals are kept by the representation (D13);
  - restore and its prefix.

  Channel names do not need the order (K3.1). An identity or position already served is never
  changed.

  **`observedAt` keeps its meaning.** In the semantics it is the journal position at which the
  right's view was observed, and the right's arrivals are the writes after it. Whether a
  realization *stores* the number is a separate question: with the right's arrivals kept (D13), it
  need not. But the refinement must show that the observation is a **consistent cut**: the
  observed effects are closed under dependency. A linearization then puts exactly the observed
  commits before the acquire, or, where R1 allows, places an unobserved commit after it when the
  commit's effects do not touch the view. That defines `observedAt` in the constructed run.

### 8.5 Stages

| Stage | Model | Content |
|---|---|---|
| D1 | EM | decomposition and composition of resource states; EM locality and frame property (R1, R2 for the EM) |
| D2 | EM | commutation of fixed executions with disjoint footprints; counterexample of a recorded read and a write on one payload (R3, EM part) |
| D3 | DEM | locality of every DEM transition, with positional information separated (R1) |
| D4 | DEM | partial DEM states, composition, frame property for acquire, release, revoke, commit, forget (R2) |
| D5 | DEM | compatibility of re-realized DEM candidates: disjoint, shared payloads through arrivals, acquires; order-dependent counterexamples (R3, DEM part) |
| D6 | DEM | distributed representation: resources, rights, arrivals, issuance regions (R4) |
| D7 | DEM | refinement: validity without a global run; the dependency relation, its acyclicity, and every linearization a legal DEM run; observations as consistent cuts and `observedAt` of the constructed run; persistence boundary and restore preserved; what needs the order (R5) |
| D8 | CEM | prescribed names under distributed realization; G3 for every fixed order; R5 for the CEM |
| D9 | runs | witnesses (rule 8): two parts committing independently and composed; a cross-part interaction through a shared payload; competition for one executor's right; a Worker and a part replaced; a restore |

Rule 3 is kept: D1–D2 (EM specification, Lean, review), then D3–D7 (DEM), then D8 (CEM).

### 8.6 Four answers for the new definitions

The definitions are the restriction $\pi_t$, partial states with $\oplus$, `Compatible`, and the
distributed representation with its validity.
- *Why necessary:* locality, composition and refinement cannot be stated without them. Executor
  identity or resource disjointness alone are not the right notions (§8.2, §8.3).
- *Why these models:* $\pi_t$ and composition of resource states in the EM, where steps and
  `applyPath` live; partial DEM states, compatibility and representation in the DEM, where
  rights, arrivals and the journal live; the CEM only instantiates them.
- *Why not derivable:* the Foundations give locality per local operation (Def 5.2, Thm 5.10–5.12)
  and the DEM gives one representation (`Represents`). None of them composes partial states or
  relates several representations to one run. Each new notion is defined from the existing
  transitions, by cases and restriction.
- *What they exclude:* nothing in the semantics. They constrain no execution. An execution
  outside `Compatible` keeps its meaning and is ordered by the refinement like any other.

### 8.7 Order with the other work

After revision 9's stages 8a–8e, on its own branch from `develop`
(`feature/distributed-realization`), once the user approves this section. Like Track A, it ends
with runs and the gates; no release without the user's decision.

## Appendix: why rolling back part of the system is not a machine feature

These are the findings of revisions 1–2, against the definitions at `5092933`.

1. **A recorded read and a write do not commute on a shared payload.** In $(\mathbb N,\max,0)$
   with $h(p)=5$: write 3, then read $(0,5)$, gives $0$. The other order gives $3$.
2. **Identities are positional** (`allocated g i n`).
3. **EM names are reused after a close.** Dropping a close can make a kept allocation illegal.
4. **`compute a d'` records the whole new data.** Two records of one actor cannot commute without a
   new record format.
5. **Equal contexts are not enough to keep a right** in a non-cancellative monoid.
6. **Composing computations does not give a computation:** $\ell=\{(n,n+1)\}$ allows $(0,1)$ twice
   but not $(0,2)$. Frame witnesses are not unique in $(\mathbb N,\max,0)$.

Rolling back part of the system would make Entelia a causal-consistent reversible machine. No
established requirement asks for it. Fault tolerance is already given by:
- revoke and reacquire;
- resuming from the last commit;
- at-most-once commits;
- D13's Store.
