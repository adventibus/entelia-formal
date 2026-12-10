# SEL-S1: specification review of revision 3, L1 and the revision 4 proposal

**Review record, 2026-12-08, on `docs/sel-spec`. Not an approval; no Lean.** First stage of the SEL formalization plan (SEL-S1 review, SEL-S2 specification closure, then L1–L5). It checks the approved revision 3 ([`spec/sel.md`](../spec/sel.md)) against the approved L1 definitions (`lean/Entelia/SEL/`), checks the revision 4 proposal ([`2026-12-08-sel-revision-4-proposal.md`](2026-12-08-sel-revision-4-proposal.md)) against Core and CEM v0.1.0, and records counterexamples and the resulting decisions. The specification text that follows from it is the revision 4 draft, [`2026-12-08-sel-revision-4-draft.md`](2026-12-08-sel-revision-4-draft.md), proposed to replace `spec/sel.md` on approval.

Method: CLAUDE.md rules 0–2 and 7, `DESIGN_PRINCIPLES.md` §0. For each item: is the requirement established; what guarantee is needed; can Core, CEM or revision 3 already give it; if not, the smallest addition, with the four answers. Lower models are fixed (v0.1.0).

## 1. Revision 3 against L1

L1 (`ea1cf05`, corrections `d6816fc`) matches revision 3 clause by clause (correspondence table, `spec/sel.md` SEL7). Checked again:

| Revision 3 | L1 | Result |
|---|---|---|
| SEL1 $\operatorname{Authorized}$; invalid credential | `Authorized`, `not_authorized_of_invalid` | agrees |
| SEL2.1 $A(u,c,\Lambda)$; policy clauses 1–4; one grant per distinct endpoint; table names exactly $A$ | `SessionProvider.AllowedName`, `prov` (`G.Nodup`, `g ∈ G ↔ …`, `(T.map fst).Nodup`, `n ∈ T ↔ AllowedName`, `registryRef = self`) | agrees |
| SEL2.1 effect obligation, `TableGranted` | `SessionProvider.ProvisioningEffect`, `TableGranted` | agrees |
| SEL2.2 $\operatorname{Allow}_{\mathrm{Session}}$ | `Session.allow` | agrees |
| SEL3 classes, $\operatorname{KeyedGrounded}$ | `Call.Protocol`, `KeyedGrounded` | agrees; ok-replies only |
| SEL4 T0–T3, states decode | `Tool.Contract` | agrees |
| SEL5 A1–A2, selection with multiplicity | `Agent.Contract`, `Advancing` (`(pend ++ rest).Perm`) | agrees |

No inconsistency. Two facts to carry into L2, not defects: the Tool record is keyed by the service end's *name*, so SEL-3 needs canonical names (no reuse of a name for another channel, CEM G3) to speak about one channel; and the Session's external-input obligation (SEL2.2) has no L1 definition yet (it is an L3 witness obligation, as recorded at L1 approval).

## 2. The revision 4 proposal against Core v0.1.0: findings

Each finding states the claim, a counterexample or the missing hypothesis, and the decision proposed for the draft.

**F1. Workspace W0/W1: a service cannot control which ends it gets (counterexample; correction).** The proposal requires that every service end has a recorded scope (W0) and that a new service end is made only by the service's own narrowing dup (W1). Foundations Rule 5.5: *an owner of either endpoint may initiate duplication*; the new channel's other end goes to the owner of the complementary end. So an Agent $A$ holding $c$ into the Workspace service $W$ can dup across $c$: $W$ now owns a new end $f^-$ that $W$ never created and has no scope for. Likewise a transfer of an existing end to $W$ (Rule 5.6) gives $W$ an end with no scope. W0 and W1 as stated are not contracts a service can meet. *Decision:* the scope record is partial; a scope is recorded only by the service's own commits (initial ends in $\operatorname{Init}$, narrowing ends at their creation); **fail-closed**: a request read through an end with no recorded scope gets no operation, no narrowing and no credential (W2′). Core's topology rules stay free. What remains true: scopes follow capabilities (an end transferred by its holder keeps the service-side scope, which is how a narrowed endpoint is delegated).

**F2. Narrowing hands over by the dup itself (precision).** The narrowing dup across the service's end $\bar c$ gives the new end to the owner of $c$ at that step (Rule 5.5), as Core's lookup does (R-5). It is an actual M5 ownership change, not a name written in data; the reply names the caller's new end only so that the caller can use it (meaningful under canonical names). If $c$ was transferred after the call was written, the new end goes to the current holder of $c$; the statement is R-5's shape.

**F3. Scope record and channel creation are different events (precision).** SEL-6 must be stated on the record (which scopes are recorded, for which ends, by which commits), with "fixed once set" and canonical names so that an end's name denotes one channel. A recorded scope for an end the service no longer owns is harmless: requests are read through ends it owns.

**F4. External effect order is not commit order (counterexample; correction).** The proposal says pattern-A operations through one service "are applied in commit order". The external operation happens in Compute during an activation, before its commit; under $H_{\mathrm{NR}}$ item 3 an invocation already under way when the activation is revoked continues, and the replacement activation may start another. Two external writes can therefore take effect in the order opposite to their records, or one without any record. *Decision:* SEL claims the order of *records* (commits are totally ordered in the journal); the order of external effects is $H_W$'s. The per-object linearizability assumption stays an assumption.

**F5. Listing: soundness is not discovery (requirement check; addition).** D1 constrains only the returned entries: a registry that always returns the empty list conforms, and a client can never conclude that something is absent. Q6 (find what exists before binding, user-established 2026-12-08) needs the listing to be the matching part of the committed table. *Decision:* D1 is sound **and complete** with respect to the filter, over the table committed at the replying commit. A registry that must hide entries from some clients does it by authority structure (a separate registry), not by partial listings; this is consistent with SEL2's per-user Sessions.

**F6. Listing does not make a later lookup succeed (counterexample; correction).** The proposal's SEL-7 says "a later lookup of $n$ succeeds while the table is unchanged". A lookup need not be accepted ($\operatorname{Allow}_{\mathrm{Session}}$ refuses lookups through a table entry), need not be processed at all (applicability is not progress), and connects to the owner of $\bar q$ at the dup, who may have changed (R-5 versus R-5′). *Decision:* SEL-7 is listing soundness and completeness only; what a lookup does, if executed, is R-5.

**F7. "Outstanding calls" are a history fact, not a state fact (precision).** SEL-10(ii) says that after failure or restore the Agent's outstanding calls are "those of retained commits". A1 does not require $h$ to record calls, so the state may not know them. What holds: the calls written by retained commits are in the journal, and a reply to one, if committed, is read only through the caller's end (G5). *Decision:* SEL-10 states outstanding calls from the retained history (writes of $\mathsf{call}$ through the Agent's ends with no read reply), and says nothing about $h$ beyond SEL-5. That a harness keeps them in $h$ is its own business; $H_A^{\mathrm{step}}$ does not need it.

**F8. "A call and the read of its reply are in different activations" needs hypotheses (counterexample; correction).** If the Agent owns both ends of the channel (a self-channel, Remark 5.6a), it can write the call, read it, write a reply and read the reply in one commit; and the claim is false for a reply the Agent wrote itself. *Decision:* SEL-10(i) assumes the reply occurrence read through $c$ was written by a commit of another executor $S$ (G5 gives its writer), $S$ satisfies keyed grounding on $\bar c$, and the call occurrence $S$ read was written by the Agent ((C3′)). Then the replier's commit is after the Agent's writing commit, and the Agent's read is in an activation acquired after the replier's commit (D-V1: arrivals after acquisition are not observed under the same right). Stated over the DEM run, derived.

**F9. Contract K is about Workers, not commits (classification).** "Every credential with which $b$ configures its implementation was read in an attach reply" constrains what a Worker does outside the model (configuration is Compute and external interaction). Like $H_{\mathrm{NR}}$ it is an **implementation hypothesis** $H_K$, not a commit contract. What is a commit fact: the reply $b$ read was written by the service and grounded (SEL-4); SEL-8 combines the two.

**F10. Sandbox runtime and restore (precision).** Runtime identity keyed by the Sandbox's creation identity is unique across restores (CEM G3: `allocated_name_never_reallocated`, `restore_allocates_nothing`). A restore that drops the Sandbox's creation leaves its external runtime in place; a later Sandbox gets a different identity and never adopts it. Removing orphaned runtimes is the implementation's cleanup, under $H_S$. The draft says so; nothing is claimed about runtime lifecycle atomicity.

**F11. Asynchronous Tools that do not declare rest are executable (precision).** §4.6(b) step 3: a Tool with outstanding operations does not declare rest, so it stays executable and Workers may acquire it repeatedly to poll. This is legal and loses nothing, but polling cost is implementation policy; a boundary executor turning completion notices into messages is the alternative. No change to the contract; the draft states it as a pattern, not a requirement.

**F12. Configured provisioning keeps Core's E3 hypotheses (precision).** SEL-9 as "derived from `provisioning_correctness` and X4.1" must carry X4.1's hypotheses: the delivery commit's facts, no move of $\bar g$ in the delivery commit, acceptance by the child (H2), and retention (H3) for persistent access. Provisioning success (V-1/V-2) and environment readiness (acceptance) are separate commits and separate conclusions. A provider grants only endpoints it holds (V-2: $G\subseteq O^\Lambda$); a requester's endpoint reaches the child only by a later transfer after the handover.

**F13. Session configuration (requirement check; nothing added).** Revision 3's Session refuses register and Create. The review asks whether a Session's table must change at run time. No user-established requirement asks for it. Dynamic environment construction (Q7, Q9) is already given by Core: a requester provisions a registry from a provider (Create, `core.md` C5.1, R-1 for run-time registries) and frames its children with it (E3 framing, C6.1), or grants endpoints by transfer. *Decision:* no Session configuration contract (rule 0); recorded as a derivation.

**F14. Authorization revocation, Session ending, external restore (no change).** Revision 3 already excludes revocation (fixed relations per run) and leaves ending to the Example System; restore of external resources is not claimed (Tool effect classes, Workspace, Sandbox). Kept.

**F15. Standard profiles (requirement check; nothing added).** Deployments that use some SEL contracts and not others need no definition: every SEL contract is a hypothesis of the theorems that use it, and a deployment simply has the executors it creates. Recorded as a remark (SEL11), not as semantics.

## 3. Items checked and kept

- **SEL-4** as approved: keyed grounding fixes request content and, with (C3′), the caller; not the occurrence. The cases the review lists (same key twice, key reuse with different content, transfer of $c$, change of service holder, repeated replies, restore-dropped history, a new call after restore) are covered by (C1)–(C3′) over $J_t$ and SEL-3, as SEL6 of revision 3 states.
- **SEL-3** distinguishes the current map from the retained history (T0). Kept.
- **Tool effect classes and $H_{\mathrm{NR}}$**, with the §4.6(b) precision (observation or completion by a committed reference is not an invocation). Kept.
- **Model, MCP, delegation, workflows, Skills, instructions, memory, graph engineering** stay derivations (proposal §3); no new types.
- **Session Provider stays a Generic Provider**, not a registry (revision 3 decision): no requirement asks it to answer lookups.

## 4. Proposed additions, with their four answers

Only these add definitions or hypotheses; everything else in the draft is revision 3, a derivation, or a correction above.

| Item | Why necessary | Why SEL | Why not derived | What it excludes |
|---|---|---|---|---|
| Descriptions $\Delta$ in registry entries and the Session table (SEL6) | Q6: choosing a service before binding | registries and clients written independently must agree | Core entries have no descriptions | schemas, ranking, global directories |
| Listing contract D1, sound and complete (SEL6; F5) | Q6; soundness alone allows the empty answer | same | Core has no enumeration; contract R leaves other messages free | partial listings as a hiding mechanism; freshness across registries |
| Workspace contract W0–W3 with fail-closed W2′ (SEL7; F1–F4) | Q3: one scope respected by every access path | Agents, Tools, Sandboxes agree on narrowing and attachment | Core has no sub-capability of a service; SEL4 no scopes | storage technology; revocation of scopes or credentials; coupling restore to the resource; effect order beyond $H_W$ |
| $H_K$ attachment hypothesis (SEL8; F9) | Q4: direct access bounded by what was given in Entelia | Sandbox/Tool–Workspace agreement | configuration of an implementation is outside the model | credentials from initial data or Skills |
| Sandbox: runtime configuration and $H_S$ (SEL8; F10) | Q4 | Agent–Sandbox agreement | it is SEL4 plus $H_K$ plus a configuration | container technology; runtime atomicity with commits |
| $\operatorname{Prov}_{\mathrm{cfg}}$ policy shape (SEL9; F12) | Q7 | standard definition shape | $\operatorname{Prov}$ is free in Core | per-executor provider kinds; configuration languages |
| $H_A^{\mathrm{step}}$ (SEL10) | Q12 | the Agent's external implementation contract (C3.7) | A1 cannot tell a step-local step from an in-activation loop | in-activation loops as *standard* Agents (they stay legal) |

## 5. Decisions requested

1. F1: fail-closed scopes (W2′) instead of W0/W1 as proposed.
2. F5: listing complete as well as sound.
3. F6, F7, F8: the corrected SEL-7 and SEL-10 statements.
4. F9: contract K reclassified as the hypothesis $H_K$.
5. F13, F15: no Session configuration contract and no profiles.
6. The section renumbering of the draft (SEL6–SEL15; map in its SEL15), theorem labels SEL-1–SEL-10 unchanged.
7. Questions 1–7 of the revision 4 proposal (§10), as answered in the draft: scopes a parameter preorder; $H_W$ per-object linearizability for shared workspaces; one $\operatorname{Prov}_{\mathrm{cfg}}$ shape, E3 by default; descriptions in the Session table; $H_A^{\mathrm{step}}$; the $H_{\mathrm{NR}}$ precision.

After approval: the draft replaces `spec/sel.md`, then L1 extension (descriptions, listing, Workspace scopes, $\operatorname{Prov}_{\mathrm{cfg}}$), L2 (SEL-3, SEL-4, SEL-6), L3 witnesses, L4 runs S1–S3, L5 closing review with the four gates.
