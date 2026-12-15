# Tracks B and C: independent history and logical lifecycle

**Proposal, revision 2, 2026-12-15, branch `docs/tracks-b-c`, base `develop` at `5092933`.**

History:
- Revision 1 (`262b94c`).
- Revision 2 (this one) answers the user's review of revision 1:
  - right retention under selective restore is derived from D-4 and the activation's history, not
    from equal contexts (§3.4, with the counterexample);
  - prefix restore stays as it is, and selective restore is a second transition (§3.4);
  - the cut's read set includes facts of absence and the empty commit (§3.3);
  - same-actor dependence is a safe default, not a claim that such records never commute (§2.4);
  - the scope of at-most-once under restore and release is defined (§5.2);
  - session independence is derived from the cut, as a property of the composition (§3.6);
  - the version stays 0.1.2, as the user decided (§8).

This is a proposal only. `spec/` and Lean are unchanged. It follows `CLAUDE.md` rule 2: the four
answers come before any new definition (§6), and nothing enters the models before approval.

It follows Track A (`2026-12-15-restorable-points-proposal.md`), which is merged into `develop`
and not released. The user's direction is that v0.1.2 is published only when Tracks B and C are
complete as well.

## 0. Summary

Track A answered how much of the past must be kept. It did not answer how the past is structured.
The model still has one global, linear journal, and its restore is global:

| Part | Definition | Effect |
|---|---|---|
| `Commit` | `k'.J = k.J ++ [⟨k.η, cre, w, none⟩]` | every commit is appended to one global sequence |
| `Restore` | `k' = ⟨replay M0 (J.take i), J.take i, η+1⟩` | every restore cuts that sequence to a prefix |
| DEM restore | `right := fun _ => none` | every right of every executor ends |
| Identities | `allocated g i n`, with `i` the record's position | identities depend on the global order |

The problem has four separate parts:

| Part | Question | State |
|---|---|---|
| Resource semantics | what is owned and what may change | M0–M5, fixed |
| Historical semantics | which executions depend on which, and which past states can be recovered | **open: Track B** |
| Durable representation | what must be kept to execute and to recover | done for a linear history (Track A) |
| Logical lifecycle | when the obligation to keep a piece of information begins and ends, and who holds it | **open: Track C** |

**Findings that shape the design** (§2), each checked against the current definitions:

1. A recorded read does not commute with a write on the same payload. The read step stores an
   absolute residual. In $(\mathbb N,\max,0)$ both orders are legal and the results differ.
2. Identities are positional. A selective restore that keeps a later record of another executor
   would change that executor's identity.
3. In the EM, names are reused after a close. Dropping a close can make a kept allocation illegal.
   The CEM never reuses names, so there it cannot happen.
4. M5 gives no general guarantee that two records of one executor commute, so they are treated as
   dependent by default. A shared stateful executor,
   such as a Tool record under T0, a registry queue or a Model service, chains every session that
   uses it. Selective restore at the EM level therefore cascades through such services.
   Independent recovery of a session needs Track C's composition, not only Track B's machine.
5. Track A's accumulated arrivals cannot subtract an arrival that a restore removes, because the
   monoid need not be cancellative. Its saved summaries are prefix states, and a selective
   restore's state is not a prefix state. Track A's sufficiency must be proved again.
6. The formal SEL is behind the implementation. SEL4 T0′ (a release watermark) was approved and
   implemented in entelia-sel on 2026-12-14, and T0″ (reclaiming closed caller ends) is proposed
   there. `spec/sel.md` still says "no entry is removed".

**Proposal.**
- **Track B:** a selective restore that generalizes prefix restore.
  - Its premise is a contract: every kept record sees, in the restored history, the same state
    of what it reads as it saw originally.
  - It needs stable record stamps for identities.
  - In the DEM, $\mathsf{restore}(i)$ is unchanged and $\mathsf{restore}(C)$ is added. Under
    $\mathsf{restore}(C)$ a right is kept only when its activation's history is untouched
    (retainable, D-SR1), not merely when its executor's context is equal.
- **Track C:** the formal SEL catches up with T0′/T0″ and acknowledgement-based retirement (I0).
  A composition theorem then states when a session is a recovery unit: its state is owned by
  session-scoped executors, and shared services keep no session-dependent state.
- **Nothing in Foundation changes.** No Agent, Session or "transient" concept enters Foundation,
  the EM or the DEM.

## 1. Is this an actual problem? (rule 0)

**Track B.**
- **Requirement.** The user now states independent per-session restore as an explicit
  requirement: rolling back one user's session must not roll back, or interrupt, the independent
  work of other sessions.
- **Deficiency.** The EM's restore is a prefix of the global journal (E6), and the DEM's restore
  ends every right (D6). Both are proved and closed. No legal transition of the current models
  restores one session while another session's later commits stay. So the deficiency is real
  against the stated requirement. It is not hypothetical.
- **What is not yet established.** Restore to an arbitrary event set, and branching from a past
  context. Neither is proposed (§7).

**Track C.**
- **Requirement.** Storage must not grow with the number of sessions ever run (the original
  storage problem), and at-most-once and retry guarantees must stay (SEL-3, SEL-21).
- **Deficiency.** T0 and I0 forbid removing any entry, so live state grows with every call and
  every request, even with Track A. entelia-sel measured this (`docs/plans/state-lifecycle.md`,
  F.1, rows 1–9). It also adopted T0′, which the formal model does not contain, so the
  implementation follows a law the formal SEL does not have.

## 2. Findings

### 2.1 Literal records do not commute on a shared payload

`read p u v` requires $h(p)=u+v$ and sets $h(p):=u$. `write` by the owner of $p$ sets
$h(p):=h(p)+x$. In $C=(\mathbb N,\max,0)$, with $h(p)=5$, writer $a$ and reader $b\ne a$:

| Order | Legal | $h(p)$ after |
|---|---|---|
| write 3, then read $(0,5)$ | $\max(5,3)=5=\max(0,5)$ | $0$ |
| read $(0,5)$, then write 3 | yes | $3$ |

So "two executions of different executors that are legal in both orders commute" is **false**. A
commutation theorem needs a footprint condition. The DEM's realization already solves the related
problem, a read re-based on later arrivals, by transport ($u+\alpha(p)$, D5), not by literal
swapping.

### 2.2 Positional identities

`identitiesFrom` numbers records by position, and a spawn in record $i$ creates
$\mathrm{allocated}(g,i,n)$. If a restore drops record 5 of session A and keeps record 7 of session
B, then B's record moves to position 6. Every identity it allocated changes, and so do the rights
keyed by them. A selective restore needs identities that do not depend on positions.

### 2.3 Name reuse in the EM

Record 3, of A, closes channel $e$. Record 6, of B, spawns on the fresh name $e$. Drop record 3,
and $e$ is still live, so record 6 is illegal. In the EM a kept allocation depends on the close that
freed its name. The CEM's canonical names $(x,n,i)$ are never reused (G3), so this dependency is
absent there.

### 2.4 One executor, one sequence

Every step of $a$ reads or writes $a$'s data: `write` requires $d+v$ and leaves $d$; `read` adds
$v$. M5 gives no general guarantee that two records of one actor commute. Some do, for example
computations on parts of the data that do not interact. But nothing in the model says which. So
**the safe default is to treat records of one actor as dependent**. That is a conservative choice of
the dependence witness (E-SR4), not a law of the model. A finer witness may be proved later, under
its own hypotheses, without changing the cut contract.

Take a shared Model service that served A's call and then B's call, with today's SEL contracts.
Its data changes with every call (T0 entries), so its records really do depend on each other:
- dropping A's call drops the service's later records;
- dropping those drops B's reads of their replies.

A per-session restore of A cascades to B unless the shared service keeps no state that depends on
A's calls after the restore point. That is a property of composition, Track C (§5.3), not of the
machine.

### 2.5 Track A under selective restore

- **Arrivals.** If a removed record wrote to an endpoint in B's view after B's observation, B's
  accumulated arrivals would have to lose that write. $C$ may be non-cancellative, so the
  accumulator cannot be reduced. Either B's right ends, or the arrivals are recomputed.
- **Summaries.** A selective restore's state is $\operatorname{Replay}(J_C)$ for a subsequence
  $J_C$. It is generally not equal to $\Sigma(J_{\le i})$ for any $i$. Saved prefix summaries
  are not enough. The Store must keep enough to rebuild the affected part.

### 2.6 Formal SEL behind the implementation

entelia-sel, on branch `chore/executor-packages`, not on its default branch:
`docs/spec/proposals/tool-record-release.md` (T0′, approved 2026-12-14, implemented)
lets a Tool drop entries below a caller end's release bound. `tool-record-closed.md` (T0″,
proposed) lets it drop the settled entries of a closed caller end. Both have Lean drafts
(`ToolRelease.lean` at `57ddb6b`, `ToolClosed.lean` at `f196ea6`) that compile against v0.1.1 and that
entelia-formal does not contain.

## 3. Track B design

Track A's distinction stays: the journal is the logical history, and the Store keeps a sufficient
representation. Track B changes what a history is allowed to forget in a restore.

### 3.1 Foundation: derived commutation (no change to M0–M5)

- **B-F1, separated components.** Let $M$ split into two closed parts: every executor is in $A$ or
  in $B$, and every channel with an end owned in $A$ has both ends owned in $A$. Let
  $\varepsilon_A$ and $\varepsilon_B$ be legal paths of an actor in $A$ and an actor in $B$, with
  disjoint allocated names. Then each is legal after the other, and
  $\operatorname{Apply}(\operatorname{Apply}(M,\varepsilon_A),\varepsilon_B)=\operatorname{Apply}(\operatorname{Apply}(M,\varepsilon_B),\varepsilon_A)$.
- **B-F2, footprints.** The same holds without closed parts when the footprints are disjoint. A
  step's footprint is what it reads or changes:
  - the actor's data;
  - for a write or read, the payload coordinate $h(p)$;
  - the owners it consults or changes ($p$; $q$ and $\bar q$ for `dup` and `xfer`);
  - the names it allocates or frees.

  The footprint is evaluated along the path.
- **B-F3, the counterexample of §2.1** as a Lean lemma, so the footprint condition is shown to be
  necessary for a payload shared by a write and a read.

These are derived results. B-F2 needs the footprint as an auxiliary definition (§6). Foundation
definitions are not touched (rule 4).

### 3.2 EM: stable record stamps

- **Change.** A record carries its stamp $\mathrm{st}=(\eta,\lvert J\rvert+1)$, assigned when it
  is committed. Identities are computed from stamps, not from positions:
  $\mathrm{allocated}(g,i,n)$ with $(g,i)=\mathrm{st}$.
- **Linear histories are unchanged.** In every history reachable without selective restore, the
  stamp equals (generation, position). So identities, and every theorem of the EM and of the models
  above it, are unchanged in content. This is a theorem to prove: a correspondence lemma
  `stamp_eq_position` on prefix-only runs, not an assumption.
- **Freshness.** A new record's stamp has the current generation. After any restore the generation
  increases, so it differs from every kept stamp and every discarded one. Identity safety (E-D3)
  is proved again over stamps.

### 3.3 EM: selective restore

$$\frac{C\subseteq\{1..\lvert J\rvert\}\qquad \operatorname{Cut}(J,C)}{(M,J,\eta)\xrightarrow{\mathsf{restore}(C)}_E(\operatorname{Replay}(M_0,J_C),\ J_C,\ \eta+1)}$$

$J_C$ is the subsequence of $J$ at $C$, with its stamps kept.

**The read set of a record.** These are the facts its legality and its effect depend on, positive
facts and facts of absence:

| Step or record | What it reads |
|---|---|
| `compute` | the actor's data |
| `write`, `read` | the actor's data; the owner of the endpoint; the payload $h(p)$ |
| `spawn` | the parent's data; that the child name is not in $\operatorname{dom}$ and the channel name is not in $L$ (absence) |
| `duplicate` | the owners of $q$ and $\bar q$; that the new channel name is not in $L$ (absence) |
| `transfer` | the owners of $p$, $q$ and $\bar q$ (the target) |
| `close` | the owners of both ends; both payloads are $0$ |
| `terminate` | that the actor owns no endpoint: the owner of every live endpoint (absence) |
| an empty commit | the actor's identity and its whole context (E12), which the declared context is compared with |
| every record | its actor's identity ($\operatorname{Id}_J(a)=\mathrm{cre}$) |

The read set is evaluated in the state before the record, step by step along the record.

**$\operatorname{Cut}(J,C)$, the contract.** For each kept record $j$, every fact in its read set
has the same value before $j$ in the replay of $J_C$ as before $j$ in the replay of $J$.
Consequences to prove:
- **E-SR1.** $J_C$ is a legal history, every kept record is the same execution, and its actor's
  context before and after it is the same in both histories.
- **E-SR2.** Every prefix is a cut, so the EM state of prefix restore is the case $C=\{1..i\}$.
  E-D1 and E-D2 follow for it.
- **E-SR3.** E-S and E-D hold after a selective restore. Identities of kept records are unchanged
  (§3.2), and a discarded identity never resolves again.
- **E-SR4, a sufficient condition.** The closure of a set of records under *dependence* is a cut.
  Dependence is a conflict on read sets along the replay (one record changes a fact the other
  reads, absence included), plus same-actor order as the safe default (§2.4). It is a witness the
  Engine can compute, not part of the premise (rule 5).

**What E-SR1 does not give.** Equal actor contexts for each kept commit preserve per-commit
properties: SEM conformance of that commit, and T1–T3 of that commit's state change. They do not by
themselves preserve properties stated over histories or over Worker observation:
- SEL clauses that refer to "an earlier commit of the retained history" (T0's read of `call`);
- the DEM's views and arrivals (§3.4);
- Core's retained-history contracts.

Each is proved separately at its own model (B4, B5, C2), never assumed from E-SR1.

**Not proposed.** Restore to an arbitrary event set that is not a cut, and equivalence classes of
histories (traces). A cut is stated on one journal. The quotient by commutation is needed only if
a requirement asks for reordering, and none does (§7).

### 3.4 DEM: rights and arrivals under selective restore

**Equal contexts are not enough to keep a right.** In $C=(\mathbb N,\max,0)$:
- a right of $b$ observes $5$ at $p$;
- a record of A, later discarded, writes $3$ into the payload $b$ reads at $p$, after the
  observation;
- the payload is $\max(5,3)=5$ before the restore and $5$ after it.

So $b$'s context is the same in both states. But the activation's recorded arrivals were $3$
before and are $0$ after. Its view is still related by chance, but a Store holding accumulated
arrivals (Track A) holds $3$, which no longer belongs to any record. Context equality therefore
cannot be the retention condition.

**The retention condition is derived from D-4 and the activation's history.** A right
$(w,x,n,\Lambda,j)$ of $\mathrm{cre}$, with executor $a$, is **retainable** under
$\mathsf{restore}(C)$ when:
1. $a$'s identity is $\mathrm{cre}$ in both histories, and no record of $a$ is discarded, so the
   activation's own commits, and the $n$ they counted, are all kept;
2. no discarded record has a read-set conflict, as in §3.3, with $a$'s data, with the ownership
   of an endpoint of $\Lambda$, or with a payload $h(\bar p)$ for $p\in O^\Lambda$, whether before
   or after the observation;
3. the observation position $j$ is mapped to $J_C$, as the number of kept records among the first
   $j$. Equivalently, the observation is a stamp.

Theorem to prove: **D-SR1.** Under 1–3, $\operatorname{Rel}(\Lambda,j_C,k_C,\mathrm{cre})$ holds,
and D4's arrivals over $J_C$ after $j_C$ equal the arrivals over $J$ after $j$. So D-4 holds for
the retained right, and its accumulated arrivals (Track A) stay exact with no subtraction.
Condition 2 is what excludes the counterexample above. Every right that is not retainable ends.

- **D-3 and at-most-once.** A retained right keeps $x$ and $n$, and its activation's commits are
  all kept. A proposal under $(x,n)$ was either applied in the kept history or not at all. So D-3
  holds. To prove it, the stated condition is $\eta$ increasing and $\mathrm{Issued}$ kept.
- **The relation to the existing restore.** The DEM keeps $\mathsf{restore}(i)$ exactly as it is:
  every right ends, and D-5 and every theorem about it are unchanged. Selective restore is a second
  transition, $\mathsf{restore}(C)$. At the EM level, $\mathsf{restore}(\{1..i\})$ has the same
  effect as $\mathsf{restore}(i)$ (E-SR2). At the DEM level they differ, and the difference is
  stated, not hidden. $\mathsf{restore}(\{1..\lvert J\rvert\})$ discards nothing: it retains every
  right and only increments $\eta$. $\mathsf{restore}(\lvert J\rvert)$ ends every right. A
  realization that wants the global fence uses the latter.
- **Restorable cuts.** Track A's $F$ generalizes to the cuts the Store can still rebuild. This must
  be designed, not assumed: either restorable cuts are a subset of what saved summaries and kept
  records can rebuild, or the Store keeps per-coordinate versions. D-R2 is proved again for the
  new transition (§2.5).

### 3.5 SEM and CEM

- **SEM.** Conformance of kept commits is preserved (E-SR1). S-1 holds after a selective restore
  for every type.
- **CEM.**
  - The Engine API gains $\mathsf{restore}(C)$.
  - Canonical names make §2.3 vacuous: a lemma shows that name freeing never creates a dependence
    in a CEM run.
  - The CEM's $(x,n,i)$ names are a candidate realization of stamps for allocations.

### 3.6 Core and SEL: the session as a recovery unit

The model does not get a Session concept. Session independence is a property of a whole
composition, not of an executor. It is derived from the cut contract, not stated beside it.

- **B-S1.** Let $S$ be a set of executors, the session's, and let $D$ be the records of $S$ after
  point $t$. If the dependence closure (E-SR4) of $D$ contains only records of $S$, then
  $J\setminus D$ is a cut. So $S$ is restored to $t$ while every record outside $S$, and every
  retainable right (§3.4), stays.
- **What can carry dependence out of $S$.** The closure must be shown to stay inside $S$ along
  each path:
  - **messages:** an outside record reads a write of $S$;
  - **allocation:** an outside record uses a channel or an executor that a record of $D$ created,
    or a name that $D$ freed;
  - **capabilities:** an endpoint transferred out of $S$, or a duplicate whose peer end is outside
    $S$;
  - **shared data:** a shared executor whose data, after $t$, depends on $S$'s requests (§2.4);
  - **provisioning:** a provider's record of a child it made for $S$, and the registry's tables;
  - **external effects:** these are not undone in any case (K4); B-S1 only says no other
    session's are touched.
- **One-shot invocations are not independent automatically.** C-L2 states the conditions:
  handover complete, no end kept by the provider, no provider data depending on the invocation,
  and the result delivered only to $S$.

## 4. Track B: what is reused from Track A

Kept, and proved again where needed:
- `summaryStep` and `summarize`, over stamped records;
- `realize_iff_with` and `realizationWalk_congr`, which do not depend on history structure;
- `own_commit_view_origin`, which is per commit;
- restorable points: they become restorable cuts;
- the representation and D-R2: its sufficiency is proved anew for selective restore (§3.4).

Track A's results stand as stated: they are about the current linear restore, which stays a
special case.

## 5. Track C design (the formal SEL and Core contracts)

### 5.1 SEL4 T0′ and T0″ in the formal model

- **T0′.** It brings the approved release law into `spec/sel.md` and `lean/Entelia/SEL/`: a Tool
  drops entries below a caller end's release bound `low`. The Lean draft is `ToolRelease.lean`.
- **T0″.** If the user approves it in entelia-sel: the settled entries of a closed caller end are
  dropped; `intent` entries are never dropped, and nothing is created for a closed end. The Lean
  draft is `ToolClosed.lean`.
- **Preservation.** T1–T3, SEL-3 and SEL-21 are proved again under T0′/T0″. Obligation (d) of T0″
  is CEM's "no read after close, names never reused", which links to G3.

### 5.2 I0: acknowledgement-based retirement

- **The rule.** U's ingress record keeps an entry until the client releases its key, by a
  per-session release watermark as T0′. This matches entelia-sel F.4, decided 2026-12-15: a session
  ends "after `end` and the release of every request".
- **I2 retries.** A released key is refused, never re-executed. A retry after release gets
  "released", not the result. That is the contract's weakening, and it is stated explicitly.

**The scope of at-most-once under restore.** In every restored state, prefix or cut, the caller's
release watermark and the service's record come from one consistent history. A prefix is one
history. In a cut, the service's read of the release depends on the caller's write of it. So for
a key $\kappa$ the restored state is one of three:

| Restored to a point | The service's record of $\kappa$ | A retry gets |
|---|---|---|
| after the release and the removal | removed, below the watermark | refused ("released") |
| after the result and before the release | `done(q,r)` | the recorded $r$, no re-execution |
| before the execution | none | a new execution |

Only the last row executes again. That is exactly today's contract: "an entry dropped by a restore
is outside the guarantee" (I0, SEL4). Its external effect, if any, is repeated, and T3 declares the
uncertainty where an `intent` was kept. So the watermark adds no new case. At-most-once stays
stated over the retained history, restores included, as in v0.1.1.

Preventing duplicate external effects across a restore would need durable state that restores do
not roll back, like the DEM's $\mathrm{Issued}$, but for program keys. That is not proposed: no
requirement asks for it, and it would put program state outside the EM.

### 5.3 Session-scoped state and invocations

These are composition statements over existing operations (spawn, write, transfer, close,
terminate), with no new kind of executor:

- **C-L1, session end.** A session whose requests are all released and that holds no live call can
  end all of its own executors under the existing termination rules. This is Core/SEL's form of
  F.4's `retire` order. It is a theorem about the composition, with its retention hypotheses.
- **C-L2, invocation independence.** A provider that, after handover, holds no end of the
  invocation and changes no data depending on it is independent of the invocation's later records.
  This is the hypothesis B-S1 needs. It builds on Core C6.5's creation independence.
- **C-L3, retry responsibility.** When an invocation ends, its unsettled retry obligations
  (`intent`) are either discharged or transferred to a live owner, such as the caller, by an
  explicit write. They never stay in a shared provider. T3's uncertain result applies to what
  cannot be settled.
- **C-L4, external effects under session restore.** As today (K4): a restore does not undo
  external effects, and T3 declares uncertainty. B-S1 adds only that other sessions' effects are
  not touched.

## 6. The four answers

**Footprint (B-F2), auxiliary.**
- **Why necessary.** §2.1 shows that commutation is false without a condition. B-F2 and the cut
  contract need it.
- **Why this model.** It is about M5 steps only. It is stated next to the Foundation's paths as an
  auxiliary EM-level definition on `GlobalStep`. Foundation's definitions are not touched.
- **Why not derived.** No existing definition names the coordinates a step reads.
- **What it excludes.** Nothing. It is a description, not a restriction.

**Record stamp (§3.2), an EM change.**
- **Why necessary.** §2.2: without it, a selective restore changes kept identities.
- **Why this model.** Identities are the EM's (E4).
- **Why not derived.** After a selective restore, the position no longer determines the commit
  time.
- **What it excludes.** Nothing. On prefix-only histories it equals (generation, position)
  (`stamp_eq_position`).

**Selective restore and $\operatorname{Cut}$ (§3.3), an EM change.**
- **Why necessary.** It is the stated requirement (§1).
- **Why this model.** Restore is the EM's. The DEM inherits it.
- **Why not derived.** Prefix restore cannot keep later records.
- **What it excludes.** Restores whose kept records would see different inputs. Prefix restore is
  kept as a special case.

**$\mathsf{restore}(C)$ and retainable rights (§3.4), the DEM.**
- **Why necessary.** Ending every right defeats the independence requirement.
- **Why this model.** Rights are the DEM's.
- **Why not derived.** It needs the activation's history (its own commits, its observation, the
  arrivals since), not only the current state (§3.4's counterexample).
- **What it excludes.** Nothing for $\mathsf{restore}(i)$, which is unchanged. For
  $\mathsf{restore}(C)$, every right that is not retainable ends.

**T0′/T0″, I0′, C-L1–C-L4 (Track C), SEL and Core contracts.**
- **Why necessary.** Live state grows with sessions (§1). The implementation already follows T0′.
- **Why this model.** These are interoperability contracts of standard programs (SEL) and
  composition theorems (Core).
- **Why not derived.** T0 forbids removal.
- **What it excludes.**
  - T0′: re-execution of a released key, which is refused.
  - I0′: a retry after release gets "released", not the result.
  - C-L1–C-L4: nothing; they are theorems under hypotheses.

## 7. Not proposed, and why

- **Trace equivalence classes and reordering of the journal.** No requirement asks to reorder
  history. Cuts on one journal meet the session requirement. Mazurkiewicz traces would add a
  quotient that every later model would have to respect.
- **Restore to the closure of an arbitrary event set.** "Undo this one call and everything that
  depended on it" is a different contract from restoring a session. No requirement asks for it.
- **Branching from a past context.** There is no requirement. If one appears, it is a typed
  initialization of a new executor, a legal spawn, not a restore (restorable-points proposal §9.2).
- **Semantic commutation declared by types** (for example, a registry whose operations on
  different keys commute). It could let shared stateful services stay shared under session restore.
  It is an SEM-level relation with its own counterexamples, and it is considered only if C-L2's
  composition proves insufficient in practice.
- **A transient executor kind or a lifetime flag** in any model. Lifetime is ownership plus the
  existing termination rules (§5.3).

## 8. Stages and approvals (rule 3: one model at a time)

| Stage | Model | Content | Adds | Approval |
|---|---|---|---|---|
| B1 | Foundation (derived) | B-F1, B-F2, B-F3 in Lean | auxiliary footprint | on your go-ahead |
| B2 | EM spec | stamps, $\operatorname{Cut}$, selective restore, E-SR1–E-SR4 | **EM semantics** | after B1 |
| B3 | EM Lean, review | `stamp_eq_position`, E-SR1–E-SR4, the E-S/E-D/E-D3 re-proofs, a concrete run (a two-session interleaving, one session restored, the other's identities, data and payloads unchanged; and the §2.3 counterexample refused) | — | — |
| B4 | DEM spec, Lean | `restore(C)` beside `restore(i)`; retainable rights and D-SR1, with the §3.4 counterexample as a run; observation under removal; restorable cuts; D-R2 again | **DEM semantics** | after B3's review |
| B5 | SEM, CEM | preservation; CEM names make name-freeing dependence vacuous; Engine API | — | with B4 |
| C1 | SEL | T0′ (and T0″ if approved), I0′; T1–T3, SEL-3, SEL-21 again | **SEL contracts** | can run beside B1 (independent model) |
| C2 | Core/SEL | C-L1–C-L4, B-S1; a run with two sessions sharing a Model through invocations, one session restored | theorems | after B4 and C1 |
| R | all | whole verification, documents, release | — | your "release" |

**Version.** 0.1.2, as the user decided, covering Tracks A, B and C. Nothing is tagged until the
user's "release".

**Order** (the user's review): Foundation commutation (B1), EM (B2–B3), DEM activation
independence (D-SR1) and the representation re-proof (B4), SEM/CEM (B5), Core/SEL lifecycle (C1,
C2), whole verification (R). C1's retirement contracts may run beside B1.

**Risks.**
- **Track A's sufficiency.** Re-proving it for selective restore (B4) may need more Store content
  than a set of saved summaries. Per-coordinate versions, or keeping the records of affected
  regions, are both open. The proof decides which.
- **The cost of B3's re-proofs.** E-D3 and identity safety are among the largest proofs.
  `stamp_eq_position` lets most of them be transported, not redone.
- **B-S1 may be narrow.** With today's shared services, its hypotheses fail (§2.4). Its value
  depends on C2's composition being adopted in entelia-sel.
