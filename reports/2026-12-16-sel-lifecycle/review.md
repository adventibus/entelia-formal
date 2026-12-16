# Lifecycle and observation in the SEL contracts

**Status:** approved 2026-12-16 for implementation on a feature branch, with conditions; what was
built, and where it differs from this proposal, is in [`audit.md`](audit.md). This text is the proposal as
approved; its two drafts are in Git (4d0ed90) and are superseded by `Comparison.lean`.

**Scope.** Every retention clause of SEL (SEL3–SEL15) was read. Foundations, EM, DEM, SEM, CEM and
Core need no change.

## 1. Findings

| | Clause | Finding |
|---|---|---|
| F1 | SEL10 `IdentityKept`, `ResponseAdmitted` (first part) | Keep every identity and resolution for the executor's life, while T0 lets the call's own record entry go. A service cannot reclaim what its Tool contract lets it reclaim. |
| F2 | SEL10 `status` | Stores again what the record says: pending is `intent(q)`, resolved is `done(q, r)`. Only the responder `u` is new. F1 exists because this copy has its own retention rule. |
| F3 | SEL10, missing clause | Nothing forbids a commit that drops a pending status while its intent stays: the question could then never be resolved. Likewise, a recorded call with no identity may be given one later. |
| F4 | SEL11 W0 | Keeps every scope entry for the executor's life, also after its channel is closed. The Workspace package in entelia-sel forgets the scopes of closed ends, so it does not satisfy W0 today. |
| F5 | SEL11 `Workspace.tool` | Fixes "no key is ever released". A Workspace that honours releases, as every Tool in entelia-sel does, is not an instance. |
| F6 | SEL10 (b), "BoundAuthorized for `u`" | Stated in the text; the mechanized theorem gives only `Allow(u, c, respond ι)`. The stronger form follows from existing contracts. |
| F7 | SEL10 `Ask.responders`, `observers` | Finite lists supplied with the question. An asker that does not restrict who may answer cannot say so. |
| F8 | Observation through another executor | SEL10 `Visible` speaks of the service's own data. What a User executor shows is its own record of messages it read. No statement links the two. |

Read and found sound: T0–T3, I0–I4 and `ResultsGrounded`, the registry's forward, member, offer and
consent records, SEL6, SEL8, SEL9, SEL13, SEL15.

**A general lifecycle concept is not needed.** Two retention laws exist: T0 (the caller releases, or
the channel closes) and I0 (the principal acknowledges). Their authorities differ, so a common
definition would be a schema with both conditions as parameters, and would yield no theorem that is
not already proved. F1, F4 and F5 arise where a service departs from T0, and are repaired by
returning to it.

## 2. Proposed changes

### P1. SEL10: the record entry is the lifecycle (F1, F2, F3)

- Remove `status`, `ResolvesPending`, `ResultFromIdentity`, `StatusFromRecord`, `IdentityKept`.
- Add one field, `responder(s, c̄, κ)`. Pending and resolved become readings of the entry.
- `KeptWithEntry`: while the call's entry is recorded, its identity does not change; while its result
  is, neither does its responder.
- `ResponseAdmitted`: a commit that introduces `done(q, r)` for a call has the call's identity `ι`
  in its view, records a responder `u ∈ A`, and admits the response directly or delegated, as today.
- `IdentityAllocated`, `IdentityInjective`: as today, the latter for recorded calls.

How long anything is kept is then T0's alone, and an intent is never removed.

1. *Why necessary.* F1: SEL10 excludes safe reclamation, so a long-lived service grows with every
   question it ever answered. F3 is a gap.
2. *Why this model.* Identities and responders are SEL10's own.
3. *Why not derived.* The current clauses contradict the removal. After the change the rest is
   derived; nothing is assumed about removed identities.
4. *What it excludes.* Nothing that was allowed: `contract_of_old` proves that a history satisfying
   the old contract satisfies the new one (from creation data with an empty record, class
   non-repeatable).

Proved in the draft, over a run with canonical names:
- `identity_unique`: two calls ever recorded under `ι` in a retained history are the same call,
  also after removal. It comes from the freshness of channel names (CEM G3), with no tombstone.
- `response_correctness`: SEL-18 (a), (c) and `u ∈ A`, **over the whole retained history, with no
  "while retained"**. These were derived in prose; they become mechanized.

### P2. SEL11: scopes and results follow T0 (F4, F5)

- W0: a scope entry is kept, or removed once its end's channel is closed (`Tool.ClosedBy`); a new
  entry needs that no earlier commit closed it.
- `Workspace` takes the release messages and released keys as fields, as `Tool` does.

1. *Why necessary.* As P1, and the implementation already relies on it.
2. *Why this model.* Both are SEL11's own clauses.
3. *Why not derived.* W0 contradicts the removal; `Workspace.tool` fixes the two fields.
4. *What it excludes.* Setting a scope for a channel closed earlier. With canonical names no such
   commit exists, since a name is never allocated again.

Proved in the draft: `set_once`, the one part of SEL-6 that used the old W0. The other parts use it
only for an entry present in both states.

### P3. SEL10 (b): who the delegated responder is (F6, F7)

- Theorem, no new definition: `delegated_responder_bound`. A delegated responder is the User
  executor's principal, or held a delegation for responding to `ι` when that executor admitted the
  response. From `DelegatedResponseGrounding` and I0.
- `responders` and `observers` become predicates on users; a list is an instance. They are the
  asker's restriction. The User executor's policy is its own, and the theorem above states it. Both
  hold; neither is dropped.

1. *Why necessary.* Without it a service whose question names no responders meets `u ∈ A` only by an
   invented list.
2. *Why this model.* `Ask` is SEL10's.
3. *Why not derived.* A finite list cannot express "no restriction".
4. *What it excludes.* Nothing.

### P4. Observation through another executor (F8)

- `Announced`: a message of a class is written only in a commit where what it says holds.
- `Observed`: a fact new in an executor's data was read in that commit.
- Theorem `observed_fact_held`: a fact in the observer's data held in a strictly earlier retained
  commit of another executor. It stays true after the authority removes its record.

With P1, two resolutions of one `ι` in an observer's data are equal, so "never changes" needs no
clause. An observer may lag: nothing says a record that still shows a question pending is current.
The direct `Visible` stays.

1. *Why necessary.* The product shows prompts from the User executor's data; nothing in SEL relates
   them to the service.
2. *Why this model.* SEL contracts relate programs; Core's message provenance is the proof.
3. *Why not derived.* Provenance gives the message, not that its content was true or that the
   observer recorded only what it read. These are the two program obligations.
4. *What it excludes.* Only programs claiming the theorem are bound by them.

## 3. Compared with the request in entelia-sel (SEL-03 §5)

| Asked | Here |
|---|---|
| `IdentityKept′`, `ResolvedKept′` | P1 `KeptWithEntry` |
| `RemovedStaysRemoved` as a clause | a theorem, `identity_unique` |
| removal when `ι` is closed | not a ground for removing the entry: T0 speaks of the call's channel `c̄`, not `ι`. The current implementation already waits for T0's release |
| SEL-18 "while the identity is retained" | not weakened |
| `MirrorGrounded`, `MirrorMonotone` | P4; the second is derived for resolutions |

## 4. Left as it is

- **An abandoned question keeps its intent.** T0 never removes an intent, so a withdrawn question
  stays recorded for the service's life. Removing it would weaken T0 for every Tool, where an intent
  is an effect that may have happened. Growth is one entry per abandoned question, and ends with the
  service.
- **Provider administration** needs nothing: SEL6 `Ok` already reads the provider's view.

## 5. Not yet shown

- No history in which a service reclaims under P1 or P2 has been built. The change needs one for
  each, and for P4, before it is complete (rule 8).
- The existing User Interaction witness and run, and the Workspace ones, have not been ported.
- `scope_attenuation` has not been re-proved whole under P2.

## 6. Work if approved

In order, one commit per stage with all gates: P1 with its witness, run and a reclamation run; P2
likewise; P3; P4 with a run of service, User executor and reclamation; then `spec/sel.md`, the paper,
`Checks.lean` and an audit of every changed statement. A release is a separate decision.
