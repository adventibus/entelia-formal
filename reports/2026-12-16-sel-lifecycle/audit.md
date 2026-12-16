# Audit: lifecycle and observation in the SEL contracts

Branch `feature/sel-lifecycle`, against v0.1.2 (`develop` f85c0ff). Not merged, not released.

## 1. Verification

`reports/naming/audit/gates.sh`: build, `Checks.lean` (1025 axiom reports, only `propext` and
`Quot.sound`), no `sorry`/`admit`/`axiom`, `leanchecker Entelia` exit 0. `Comparison.lean`, outside the
build, checks with the same axioms. The paper builds without undefined references.

Foundations, EM, DEM, SEM, CEM, Core, and SEL's `Statements.lean`, `Tool.lean` and `Session.lean` have no
difference from v0.1.2.

## 2. Contract changes

| | v0.1.2 | Now |
|---|---|---|
| SEL10 state | Tool record and a separate status per identity | the Tool record; beside an entry its identity and responder |
| SEL10 clauses | T0–T3, `IdentityAllocated`, `IdentityInjective`, `ResultFromIdentity`, `StatusFromRecord`, `IdentityKept`, `ResponseAdmitted`; `ToolFits` apart | T0–T3, class non-repeatable, `IdentityAllocated`, `IdentityInjective` (recorded calls), `KeptWithEntry`, `ResponseAdmitted` |
| Removed | | `Ask`, `Status`, `ResolvesPending`, `ToolFits`, `ResultFromIdentity`, `StatusFromRecord`, `IdentityKept` |
| SEL10 question | finite lists of responders and observers | any data, read by `mayRespond` and `mayObserve` |
| SEL11 W0 | a scope is kept for ever | kept, or removed once its channel is closed; none set for a channel closed earlier |
| SEL11 Tool | no key is ever released | the release messages and released keys are parameters, as for every Tool |

**Different from the proposal's wording.** P3 said that `responders` and `observers` become predicates in
the question. A question travels in a message, and messages need decidable equality, which predicates
do not have. So the question is plain data and the service reads it through two relations.

## 3. Nothing that was allowed is excluded

`Comparison.lean` holds the v0.1.2 definitions verbatim and proves, for histories of v0.1.2:

- `contract_of_old`: the old User Interaction contract implies the new one (from creation data with an
  empty record, class non-repeatable, which `ToolFits` required);
- `visible_of_old`: what was visible is visible;
- `workspace_of_old`: the old Workspace contract implies the new one, on a run with canonical names and
  initial names. The added clause of W0 excludes no such run: no closed channel's name is allocated
  again (`closed_not_allocated`).

## 4. No required safety property is weakened

The new contracts accept more histories: those that reclaim. So what matters is what is still proved.

| Property | v0.1.2 | Now |
|---|---|---|
| SEL-3, SEL-4, SEL-16, `ResultsGrounded`, all of Core | proved | same statements, same proofs |
| SEL-6, all parts | `ScopeAttenuation` | the same proposition, re-proved whole under the new W0 |
| SEL-18 (a), (c): asked before, resolved once | derived in prose | `interaction_correctness`, over the whole retained history, removed entries included |
| One identity, one call | while kept | `identity_unique`, across executors and after removal |
| SEL-18 (b) at the service | a clause | a clause, and a conclusion of `interaction_correctness` |
| SEL-18 (b) delegated | `delegated_response_grounding` | the same theorem, and `delegated_response_authorized` |
| Pending requests are never removed | T0 | T0, unchanged |

Given up on purpose: a service need not remember an identity or its outcome after the caller released
the result.

## 5. The conditions of the approval

1. **P1.** Section 4. The proofs use name freshness (CEM G3); no list of removed identities exists.
2. **P2.** `scope_attenuation` whole.
3. **P3.** `ResponseProvenance` states: the User executor `creU`; its commit that wrote the response,
   strictly before the read; its admission commit `cma`, at or before that write; the input, its
   credential and decision; and that the responder was its principal or held a delegation in the view of
   `cma`. **Session binding:** every executor that owned the writing end at the write is `creU`. That
   this end belongs to a given Session's User executor is a retention hypothesis of the composition
   (Core C6.2), as for every endpoint; the theorem does not supply it.
4. **P4.** Historical fact: `Resolves` in a retained commit. Current authoritative state: `Records`.
   Observed state: the observer's `record`. External visibility: `Visible`. `ObservedFactHeld` is general;
   `observed_resolution` instantiates it with the service as source and `ι` as identity. The theorems
   say that a fact held, never that it still holds.
5. **Abandoned questions.** T0 unchanged; section 7.
6. **Runs.** Existing ones ported. New, both CEM runs:
   - `InteractionRelease` (21 transitions): delegated response, outcome told to the User executor,
     release, reclamation. `resolved_once`, `authorized_by_delegation` and `shown_outcome_grounded` are
     the general theorems applied after the service forgot the interaction.
   - `ScopeRelease` (11): a narrowed scope removed with its channel; SEL-6 applied after it; removal
     before the close, and a scope for a closed channel, refused.

   In both, the executors are given by their data and contracts, not as typed programs. The typed
   programs are the witnesses, which are ported but reclaim nothing themselves. A Standard Program that
   reclaims exists for the Generic Tool (`Witness/ReleasingTool.lean`), not for these two services.
7. **Documents.** `spec/sel.md`, the paper and `Checks.lean` updated.
8. **Assumptions.** New theorems assume what the existing ones of their kind do: a run, canonical names,
   linked histories, the programs' contracts. P4 adds its two program obligations, `Announced` and
   `Observed`, and binds only programs that claim the theorem.

## 6. Simpler

Five User Interaction definitions and two types are replaced by two definitions (`KeptWithEntry`,
`Admits`) and one field. In
`UserInteraction.lean` 99 lines replace 122; in its witness 192 replace 315. No retention law was added: T0 and I0 remain the only two.

## 7. Open

- **Longevity: abandoned questions.** A question nobody answers keeps its intent for the service's life.
  Growth is one entry per abandoned question. Two directions, neither studied yet: a cancellation that is
  a legitimate result of the question, authorized by the asker, so that T0 applies to it as it stands; or
  a bounded life of the service. Removing an intent is not one of them.
- **Conformance of the implementation.** The Workspace of entelia-sel (`develop` d12ea52) forgets the
  scopes of closed ends. It does **not** conform to v0.1.2, whose W0 forbids that. Its conformance to the
  contract here has not been checked and is not claimed.
- **Not checked.** SEL-03 R3 treats an accepted response that is never dispatched as done. Whether the
  User executor's contract (I0, `ResultsGrounded`) allows that reading was not examined.
