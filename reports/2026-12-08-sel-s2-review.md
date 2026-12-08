# SEL-S2: second specification review of the revision 4 draft

**2026-12-08, `docs/sel-spec`, base `9adda28`.** Second semantic review of [`2026-12-08-sel-revision-4-draft.md`](2026-12-08-sel-revision-4-draft.md) against Core v0.1.0, the CEM and the approved SEL L1 definitions, following the review of the same day (ten points, P0–P2). The SEL-S1 corrections F1–F15 ([`2026-12-08-sel-s1-review.md`](2026-12-08-sel-s1-review.md)) are kept. Core, the CEM and the lower models are not changed, and no requirement is added. No Lean before approval.

**Sources checked directly.**
- Foundations Rule 5.5 (`Foundation/CapabilityMachine.lean`, `duplicate`): a fresh channel between the duplicator and the owner of the dual, with no link to the channel duplicated across.
- Core: `Provider.ProvisioningEffect`, `childHeld` and `AccessGrant` (`Core/Contract/Provider.lean`); `EnvironmentClause`, `ProvisioningEnvironment`, `AcceptsEnvironment`, `EnvironmentDelivery` and `PersistentAccess` (`Core/Contract/Environment.lean`); `ProvisioningCorrectness`, `ChildCounterparts`, `EnvironmentDeliveryCorrectness`, `DeliveryUndisturbed`, `NoOtherMove`, `NoMoveAfter`, `RegistryRefKept` and `persistent_access_of_retention` (`Core/Contract/Statements.lean`); contract R's removal rule (`Core/Contract/Registry.lean`: "Removals are free").
- SEL L1: `Session.allow`, `Agent.Stuttering`, `Tool.effectClass`.

## 1. Findings

Each finding gives the claim checked, a counterexample, whether there is a real deficiency against the model's purpose (rule 0), and the resolution. Existing definitions are tried first.

### F16 (P0). Workspace scopes and Core's lookup and grants do not compose

**Claim checked.** Revision 4 run S3: "The Agent … looks up the Workspace service …, narrows its Workspace endpoint".

**Counterexample.**
1. The Session holds an endpoint $c$ to the service $W$, with $\mathit{scope}(\bar c)$ defined.
2. The Agent's lookup is executed: R-5 is a fresh binding, so the Session dups across $c$ and transfers the new end.
3. By Rule 5.5, $W$ receives a fresh end of a fresh channel. $W$ did not allocate it, so W0 gives it no scope.
4. Every operation, narrowing and attachment through it is refused (W2).

The same happens to the Session itself. The Session Provider's grants are V-2 access grants (`AccessGrant`: a dup across an owned $k$, then a transfer), so the Session's Workspace end is unscoped too. The draft's S3 path is not realizable.

**Deficiency.** Real. Q3 (scoped shared workspaces) is unreachable in the draft's standard configuration.

**Rejected alternatives.**
- *A dup inherits its scope.* $W$ does not observe the dup (Rule 5.5 records no parent), and every connection holder could then mint access $W$ never granted. Fail-closed would mean nothing.
- *Issuance through an unscoped connection on a credential.* No established requirement, and it moves authority from endpoints to bearer data.

**Resolution with existing definitions.** Separate a **service connection** (any end whose dual $W$ owns) from **scoped access** (a connection whose dual has a recorded scope). Scoped access is created only by $W$ and moves only by transfer (Rule 5.6, which keeps the endpoint):
1. A requester asks a configured provider, found by lookup, for a Workspace service on $w$ with root scope $\sigma_0$.
2. The child starts with $\mathit{scope}=\{h\mapsto\sigma_0\}$ for its handover end $h$. The requester receives $g=\bar h$ by V-2′: the first scoped access.
3. Holders narrow (W1) and transfer the narrowed end to executors whose dual end they hold, for example a child after its handover (Core C4.2).

No new program, operation or contract. The only new obligation is the name link of F26: without it nothing says the root scope is on $h$.

**Consequences, recorded in SEL7:**
- Lookups and grants of a Workspace service give connections that W2 makes useless; a registry lists and binds the *provider*.
- A service created before a Session cannot be scoped into it through SEL2.1.
- Sharing a resource across Sessions uses several services on one $w$, which is $H_W$'s.
- Which resource a requester gets is the provider's $\operatorname{Ok}$, which does not see $u$. Per-user separation is by provider names in $D_{SP}$.

S3 is rewritten on this path. The Workflow, an ordinary program, holds the root end, so the Session witness needs no workspace behaviour.

### F17 (P0). W2 and W3 constrain committed results, not invocations

**Counterexample.**
1. A Worker of $W$ performs an out-of-scope write in Compute.
2. Its activation is revoked before commit.
3. The retained journal has no violating $\mathsf{done}$, so W2 holds, but the file changed.

Likewise, W3 (on ok-replies) misses a credential issued in Compute and never recorded or replied.

**Deficiency.** Real. A read-only scope is supposed to bound the workspace, not only the records.

**Resolution.**
- W2 and W3 are restated as conditions on *introduced results*: W3 now constrains the introduction of $\mathsf{done}(\mathsf{attach}(\sigma'),k)$ rather than the reply.
- SEL-6 says it is about committed results.
- Invocations get a Worker hypothesis, **$H_{\mathrm{scope}}$** (§2): an operation is started, or a credential issued, only on a view where the scope check passes.

Like $H_{\mathrm{NR}}$, it has no Lean definition. Folding it into $H_W$ would mix the resource's assumption with the Worker's behaviour.

### F18 (P0). Session listing: acceptance, and completeness against an undescribed entry

**Problems.**
- The draft gave the Session listing (D1) but no listing acceptance. `Session.allow` covers only lookup.
- D1's completeness ranged over $\operatorname{dom}\Delta'$, so an entry with no description could be omitted while D1 still held. S1's claim "the listing shows exactly the allowed names" did not follow.
- Contract R makes removals free, and nothing preserves $\Delta$. So an invariant $\operatorname{dom}\Delta=\operatorname{dom}D$ would have to be maintained by every commit.

**Resolution.**
- **Completeness over the table.** Listed pairs carry $\Delta_\bot(n)\in\mathrm{Desc}\cup\{\bot\}$, and completeness ranges over $\operatorname{dom}D'$. No invariant on $\operatorname{dom}\Delta$ is needed, for Sessions or for general registries. A client can conclude absence from the table itself.
- **Session listing acceptance.** A new policy, $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$, with the same endpoint condition as $\operatorname{Allow}_{\mathrm{Session}}$ (§2). It is kept separate from contract R's $\operatorname{Allow}_{\mathrm{Session}}$, which is not extended. The third Session policy, external input, is revision 3's obligation, unchanged.
- **Descriptions.** The Session's initial descriptions are $\Delta_{SP}|_A$, in policy clause 3.
- **SEL-7 for Sessions.** The table gains no entry (`additions_accepted`), so every listed name is allowed. Equality with $A$ needs "no removal": a witness property computed in S1, not claimed in general.

### F19 (P0). $H_A^{\mathrm{step}}$ does not make a Worker release

**Counterexample.** An Agent's Worker commits a call to the Model Tool and then holds the right, computing nothing. None of $H_A^{\mathrm{step}}$'s three items is violated, and no other Worker can activate the Agent.

**Deficiency.** Real against Q12: a waiting logical Agent must not occupy a Worker.

**Resolution.** **$H_A^{\mathrm{act}}$** (§2): when the harness can take no step from the committed state and the view's arrivals, the Worker commits the empty execution (rest) unless already at rest, and releases.
- Not a DEM legality condition and not a time limit.
- Several commits per activation stay allowed while steps remain.
- Consequence: a waiting standard Agent holds no right, and D-W wakes it.

### F20 (P0, wording). The read exception of $H_A^{\mathrm{step}}$

Item 1 ("neither invokes nor waits for an external service") contradicted item 3 (direct reads of an attached workspace allowed). Item 1 now names item 3 as its one exception, and item 3 says those reads have no effect.

### F21 (P1). A1's stuttering admits arbitrary outputs

`Agent.Stuttering` requires only $h'=h$. A stuttering commit may write calls, spawn and transfer.

**Deficiency against an established requirement:** none.
- SEL-5 claims only the work state.
- A2 ties task replies to the harness.
- SEL-4 for the Agent's own calls uses the caller discipline (A3), not the calls' origin.

No guarantee is stated that would need harness-generated outputs. Under rule 0, A1 and L1 are unchanged; SEL5 now says explicitly what A1 does not claim, and the Limits repeat it.

### F22 (P1). Outstanding calls mixed message occurrences and logical calls

**Problems.**
- Two writes of $\mathsf{call}(7,q)$ and one read of $\mathsf{reply}(7,\mathsf{ok}(r))$: one call or two?
- Is $\mathsf{uncertain}$ a resolution?
- What happens to calls through an end the Agent transferred?

**Resolution: notations local to SEL-10** (not contracts):
- **logical call** $(c,\kappa)$: repeated occurrences are one call, the same request under (C3);
- **resolved**: an ok-reply read;
- **reported uncertain**: an uncertain reply read, and no ok-reply read. This is not a resolution: T3 allows $\mathsf{uncertain}$ while an intent is open, and the asynchronous pattern can still introduce and reply the result later;
- $\operatorname{Outstanding}_a(h)$: the logical calls not resolved in $h$;
- $\operatorname{Awaitable}_a(h,t)$: the outstanding calls whose end $a$ owns at $t$.

The wakeup claim of SEL-10 item 2 now requires that $a$ owns $c$ when the reply is written. An end $a$ received may carry replies to earlier holders' calls; those are not $a$'s.

### F23 (P1). "A restore that drops the intent commit puts the call back" is false

**Counterexample.** T0 allows the read of the call in commit $k_1$ and the intent in a later commit $k_2$. A restore to the prefix ending at $k_1$ drops the intent and keeps the read. The call was consumed and is not pending again.

**Resolution.** The recorded derivation now ties pendingness to the read:
- dropping the commit that reads the call, with its write retained, makes the call pending again;
- dropping only the intent does not.

The Generic Tool witness reads the call and introduces the intent in one commit, so for it both happen. T0 is unchanged.

### F24 (P1). Credential provenance: historical, retained, active

**Problem.** $H_K$ said "a committed read", and a restore may drop it. The external runtime may keep the attachment while the retained journal has no read.

**Resolution.**
- $H_K$ is about a read in a commit applied at some trace index $t'$.
- SEL-8 is stated at the read's $t'$, over $J_{t'}$ and $\mathcal H_S(t')$. Its conclusion (issued within the scope of the end used) is a fact of the trace that a later restore does not falsify; that restore only removes it from the retained journal.
- SEL8 now has a three-row table: historical issuance, retained issuance, active attachment.

Removing or re-validating attachments after a restore would be a further implementation contract. There is no established requirement for it, so none is added (rule 0).

### F25 (P1). SEL-9 abbreviated the Core hypotheses

SEL-9 now lists, in Lean form, the hypotheses of each Core statement it applies:
- `ProvisioningCorrectness`: run, commit, effect, canonical names, children typed, SEM conformance.
- `ChildCounterparts`: `NoOtherMove` on the provider ends, the duals $\bar k$ and $\bar\rho$; `NoMoveAfter` on $g$.
- `EnvironmentDeliveryCorrectness`:
  - the requester's canonical names and commit;
  - `EnvironmentDelivery` and `DeliveryUndisturbed`;
  - $R$ owns $\bar r_0$, or $R=A$;
  - $b$ owns $\bar g$ at the delivery;
  - $\bar g$ unmoved, for $b$'s part.
- `persistent_access_of_retention`: `HoldsDuring` both ends from the delivery; the RegistryRef premise, from `RegistryRefKept` after acceptance; $b$ exists.

Readiness needs `EnvironmentAcceptanceContract` and an accepting commit. Nothing says $b$ ever accepts. No new theorem.

### F26 (P1). $v=\operatorname{init}_\tau(\mathit{def})$ cannot hold under E3

Under E3 Core's environment clause requires $\rho E.\mathrm{registryRef}\ v=\mathsf{pending}(h)$, with $h$ the handover end allocated in the provisioning commit. $\mathit{def}$ is written by the requester before that, so $\operatorname{init}_\tau(\mathit{def})$ cannot contain $h$. The draft's policy was unsatisfiable with its own default. The Workspace root scope on $h$ (F16) has the same need.

**Resolution.** It mirrors the Session Provider's approved `TableGranted`:
- $\operatorname{Prov}_{\mathrm{cfg}}$ requires $v=\operatorname{init}_\tau(\mathit{def},N)$ for *some* $N=(\bar e,\vec f,h)$, the child's own initial ends. These are the same arguments Core's `EnvironmentClause` receives. `Prov` cannot see allocated names.
- A new effect obligation, **`InitLinked`** (§2), requires $N$ to be the child's actual ends.

### F27 (P2). One effect class per Tool

`Tool.effectClass` is one class per Tool, and a Workspace service mixes reads and writes. Taking the most demanding class is sound:
- reads also record intents;
- a read interrupted by a failure is answered $\mathsf{uncertain}$ and repeated by the caller under a new key.

This costs commits, not a guarantee. A per-request class would change approved L1 with no guarantee depending on it, so it is not proposed (rule 0). SEL4 records the rule. SEL7's restore paragraph, which had assumed per-operation classes, is corrected.

## 2. Additions and changes, with the four answers

| Item | Why necessary | Why this model | Why not derived | What it excludes |
|---|---|---|---|---|
| $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$ (SEL2.2) | D1 is parameterized by an acceptance; the Session needs one for listing to be grounded (F18) | Session is SEL's; D1 is SEL's | `Session.allow` is contract R's lookup policy; R does not cover listing | listing through table entries (service-side ends); a combined Session policy; changes to `Session.allow` |
| D1 completeness over $\operatorname{dom}D'$ with $\mathrm{Desc}_\bot$ (SEL6; changes an unapproved draft definition) | with completeness over $\operatorname{dom}\Delta'$ an undescribed entry may be hidden, so absence cannot be concluded (F18) | listing is SEL's | Core has no enumeration | an invariant between $\Delta$ and $D$; mandatory descriptions |
| $H_{\mathrm{scope}}$ (SEL7) | W0–W3 bound committed results only; an uncommitted out-of-scope operation or credential is otherwise unconstrained (F17) | the Workspace service is SEL's; a Worker hypothesis like $H_{\mathrm{NR}}$ | no contract can constrain an invocation that is never committed | out-of-scope invocations and issuances; nothing about the resource ($H_W$) |
| $H_A^{\mathrm{act}}$ (SEL10) | $H_A^{\mathrm{step}}$ lets a Worker hold a right across a wait (F19); Q12 | the standard Agent's external implementation contract (C3.7) | the DEM lets a right be held until revoked; A1 and $H_A^{\mathrm{step}}$ say nothing on release | holding a right across a wait; it does not require release after each commit, a time limit or a DEM rule |
| $\operatorname{Prov}_{\mathrm{cfg}}$ with $N$, and `InitLinked` (SEL9) | under E3 the draft's policy is unsatisfiable; the Workspace root scope must be on the requester's handover end (F16, F26) | configured provisioning is SEL's; the approved `TableGranted` is the same pattern | `Prov` cannot see allocated names; Core's clause links only the RegistryRef | initial data naming ends other than the child's own initial ends |
| logical, resolved, outstanding, awaitable calls (SEL-10) | notation of a derived statement (F22) | SEL-10 is SEL's | — | adds no contract; excludes nothing |

Workspace connection versus scoped access (F16), the provenance table (F24), the SEL-9 hypotheses (F25), the restore wording (F23) and the A1 and effect-class clarifications (F21, F27) add no definition.

## 3. Proposals of the review not adopted, and why

- **Separate standard program for access issuance (F16):** not needed; the provider, narrowing and transfer compose.
- **Scope inheritance by dup:** rejected (F16).
- **Strengthening A1 for the standard Agent's outputs (F21):** no guarantee needs it.
- **Per-request effect classes (F27):** no guarantee needs it.
- **A contract to remove or re-validate attachments after restore (F24):** no requirement.
- **$\operatorname{dom}\Delta=\operatorname{dom}D$ for Sessions (F18):** replaced by completeness over the table, which needs no preservation argument.

## 4. Theorem statements after the review

Exact statements in the draft, SEL12.

| | Change |
|---|---|
| SEL-1 | (H1) is `SessionProvider.ProvisioningEffect`, explicitly including `TableGranted`; item 2 includes $\Delta_T$; item 4's endpoint part from `TableGranted` |
| SEL-2 | unchanged |
| SEL-3 | items 2 and 5 exclude a commit that ends the Tool; empty history stated |
| SEL-4 | unchanged |
| SEL-5 | the sequence excludes a final ending commit; the current state requires existence |
| SEL-6 | initial scopes $\Sigma_0$ from the initial record; items 3–4 on introduced results; actual effects recorded under $H_{\mathrm{scope}}$, $H_W$ |
| SEL-7 | complete over the table with $\Delta'_\bot$; Session case with $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$, names $\subseteq A$, equality not claimed (removals free) |
| SEL-8 | at the read's trace index $t'$; historical versus retained; external part under $H_K$, $H_W$, $H_S$ |
| SEL-9 | the Core hypotheses in full, in four parts (provisioning, counterparts, delivery, readiness and persistent access); `InitLinked` |
| SEL-10 | logical, outstanding and awaitable calls; wakeup only for awaitable calls; item 3 adds $H_A^{\mathrm{act}}$ |

Lean status unchanged: SEL-3, SEL-4 and SEL-6 are Lean; the others are derived.

## 5. Correspondence: review points to changes

| Review point | Finding | Draft location |
|---|---|---|
| 1 Workspace composition | F16 | SEL7 (access, state, the access path), SEL9 (`InitLinked`), SEL11 step 9, run S3 |
| 2 Workspace effects | F17 | SEL7 W2, W3, $H_{\mathrm{scope}}$; SEL-6 |
| 3 Discovery | F18 | SEL2.2 listing part, SEL6 definitions and D1, SEL-1 item 2, SEL-7 |
| 4 Activation discipline | F19, F20 | SEL10 $H_A^{\mathrm{step}}$ item 1, $H_A^{\mathrm{act}}$; SEL-10 item 3; run S2 |
| 5 Agent A1 | F21 | SEL5 "What A1 does not claim"; Limits |
| 6 Outstanding calls | F22 | SEL-10 notations, item 2 |
| 7 Tool restore | F23 | SEL12 recorded derivations; L3 Generic Tool |
| 8 Attachment | F24 | SEL8 $H_K$ and provenance table; SEL-8 |
| 9 Configured provisioning | F25, F26 | SEL9 policy and `InitLinked`; SEL-9 |
| 10 Effect classes | F27 | SEL4 note; SEL7 Restore |
| §13 theorem remarks (SEL-1, SEL-3, SEL-5) | — | SEL12 |

## 6. Joint realizability and non-vacuity

| Run | Paths | Hypotheses checked on the run |
|---|---|---|
| S1 | Session provisioning for two users and a refusal; Agent provisioning with E3 (Self); listing through the Agent's delivered end; lookup; Tool call | `TableGranted`; canonical names; $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$ (delivered end, not an entry); (C2), (C3), (C3′); no removals by the witness |
| S2 | the Agent's call, rest and release; the asynchronous Model Tool with a revoke; the Agent revoked mid-activation; an uncertain Sandbox call; a restore | T0–T3 on the witness; activations as $H_{\mathrm{NR}}$ and $H_A^{\mathrm{act}}$ permit; (C2), (C3); awaitable calls |
| S3 | Workflow provisioned by the Session; Workspace service from the configured provider, root scope on the Workflow's handover end; narrowing and transfer to the Coding Agent, the Sandbox and the reviewer; attachment; negative cases | `InitLinked`; V-2′'s `NoMoveAfter`; X4.1's `DeliveryUndisturbed` and ownership; W0–W3 on the witness; activations as $H_{\mathrm{scope}}$ and $H_K$ permit |

Every theorem is applied in a run whose hypotheses hold:
- S1: SEL-1, SEL-2, SEL-7;
- S2: SEL-3, SEL-4, SEL-5, SEL-10;
- S3: SEL-6, SEL-8, SEL-9.

The Worker hypotheses are met by the runs' activation sequences, which is all a run can exhibit of them.

## 7. Decisions requested

1. **Workspace access** (F16): service connection versus scoped access; the access path through a configured provider, the initial scope on the handover end, narrowing and transfer; no scope inheritance and no credential issuance through connections.
2. **$H_{\mathrm{scope}}$** (F17) and SEL-6 stated on committed results.
3. **Listing** (F18): completeness over the table with $\mathrm{Desc}_\bot$; $\operatorname{Acc}^{\mathrm{list}}_{\mathrm{Session}}$; SEL-7's Session case as stated.
4. **$H_A^{\mathrm{act}}$** (F19) and the $H_A^{\mathrm{step}}$ wording (F20).
5. **A1 and effect classes unchanged** (F21, F27).
6. **SEL-10's notations** (F22), the restore wording (F23), the provenance distinction (F24).
7. **$\operatorname{Prov}_{\mathrm{cfg}}$ with $N$ and `InitLinked`** (F26); SEL-9 as restated (F25).

On approval, the draft replaces `spec/sel.md` and L1's extension starts (SEL13).
