# Core minimality review (2026-12-07)

*Historical design record.* M1–M3 were approved on 2026-12-07 as the final completion scope of Core. Core was closed at `d904c95` after Run E and the closing review (`spec/core.md` C12.3); the closure was approved the same day. The superseded stage-0 draft and the registry stash mentioned below were discarded on approval.

This review replaces the gap review of the same day; its plan (stages 0–7, Runs E/F) is
withdrawn. Baseline: `ca697ed`, all gates green. The stage-0 specification draft (lifecycle and
requester text) was never committed. It is kept, superseded, at
`/tmp/claude-1000/-home-jaeyun-workspace-entelia-entelia-formal/8f64183b-e246-4107-a732-1b106774b7ee/scratchpad/stage0-spec-superseded.patch`.
The registry external-provisioning work is in `stash@{0}`.

## 1. Purpose properties against what exists

| Property | Basis | Status |
|---|---|---|
| Independence (parametric over conforming programs) | T3 form of every theorem; contracts mention no peer internals (C2.3) | done |
| Registration consistency | R-1 `registration_consistency`; Run B (run-time registry, non-empty table, restore) | done |
| Discovery: fresh, independent connection | R-5/R-5′ `discovery_correctness`; Runs B, C | done |
| Creation: policy-conforming child, exact initial capabilities | V-1/V-2 `provisioning_correctness`, V-2′ `child_counterparts`, `childHeld_owner`; Runs A, B, D | done |
| Composition with environment | `composition_unit`, `system_composition`; Run C | done |
| Extensibility | T1 `core_run_reachable`, T3; CEM G1–G6 hold for every set of types | done |
| Execution and lifecycle independence | K7, `term_refused`, D-I, restore over prefixes (lower models); S-1 | inherited; one representative run missing (§3) |

No requirement, definition or guarantee needed for the purpose is missing.

## 2. Reductions to the previous plan

| Previously planned | Decision | Reason |
|---|---|---|
| Lifecycle part in both witnesses (Stop policy, ending, cleanup, return, term) | dropped | Core needs Stop's meaning (X2), returnability (`xfer e e`, `release_step`) and safe close/term (Rule 4.14, D-I, K7), all already defined or inherited. Policies belong to SEL or the Example System. |
| Registry acting as a requester (client behaviour) | dropped | Role composability is a property of the contracts: X1 is scoped to the role's own requests, and R/P constrain nothing else (C3.4 operation scope). No Core theorem needs a run of it. |
| Registry Create with access grants | dropped from the witness | Grants are realized by the provider witness and by the registry's ordinary provisioning (Run D). C5.1 still allows them; the witness is one implementation (C2.1). |
| Registry external provisioning (stash) | dropped; stash to be discarded | The provider witness realizes external provisioning (`ext_effect`). The registry's provider part uses the same fragment. |
| R-2/V-0 Lean proofs | no Lean | They are properties of the standard programs (their transfers move only endpoints allocated in the commit), not Core guarantees. Wherever a theorem needs retention, it is a hypothesis (X4.2, R-5′, `system_composition`). C8.2 is reworded accordingly. |
| Environment inheritance by induction | no Lean; recorded as iteration | The conclusion of `composition_unit` (B's persistent access to R) gives, at B's later delivery commit, exactly the next link's delivery-state hypothesis (`OwnerIs … creR r0.dual` with `r0 = d`). The chain is repeated application with each link's own hypotheses. |
| C-2 for the revised Root | no Lean | Administration is a property of a particular composition (C6.5). It is proved for the User–Root composition (`root_config`, `core_provenance`). For the revised Root, R-4 with `Allow_r` gives additions only through e₀⁻. Nothing more is claimed. |
| Runs E (composition/reconfiguration) and F (lifecycle/decomposition) | replaced by one small Run E | General theorems cover sharing, framing, the fixed point, local names, reconfiguration and recursion (X4.1, R-5, R-3, `composition_unit`). |

These belong to SEL or the Example System where needed: Stop acceptance policies, automatic
return and cleanup, registry ending, service-replacement management, a registry client module,
and per-case environment runs.

## 3. Remaining work (finite)

1. **Spec (text only, one commit).**
   - C0 completion criterion restated: Core is complete when its contracts and standard
     programs are defined, the general theorems hold under their stated hypotheses, and
     representative runs realize contract conformance, system composition, external
     provisioning and independent decomposition.
   - C12.3 step 5 and the C8.4 "Existence" row reduced to Runs A–E.
   - C8.2: the Retention row becomes a property of the standard programs. The policy row:
     admin-only configuration is the legacy User–Root proof; the revised Root has R-4.
     Inheritance and recursion are recorded as iteration of `composition_unit`. Provider
     independence (E3) is read off `system_composition`.
   - Stale text: C12.1 open point 1 (closed by R-1 / Run B); C8.1 C-3 "service binding"
     (withdrawn by R-6); the C12.3 step-4 record "`In := Empty`"; the C12.2 scenario table
     (superseded); C3.7 approved as a form; the X3 record (registry external provisioning not
     in the witness).
   - C5.1's remark that ending a registry needs an extended program is consistent as it
     stands: Core's standard registry does not end, and such programs are SEL or the Example
     System.
   - CLAUDE.md updated.
2. **Run E** (`Core/RunE.lean`), with no witness change. From the bootstrap:
   - Root creates the provider.
   - The provider, exposed at deployment level (CEM K4), provisions a child from an `ext`
     request with an access grant (E2). Apply `ext_effect` and `provisioning_correctness` with
     ρ = ext.
   - That child, a scripted leaf, returns every endpoint it holds by `xfer e e`. In a fresh
     activation from a closed view it commits `term`.
   - The provider then provisions another child: the creator continues after the child ends.
   - Applications: P-1, S-1, `provider_run`. Computed: the returns go to the owners of the
     duals (`release_step`), the ended child is not live, and the provider's later commit.
3. **Closing review and the four gates.** C12 correspondence table: requirement → Lean name →
   run.

## 4. Decisions requested

- **M1.** The reductions of §2, including discarding `stash@{0}`.
- **M2.** The restated C0 completion criterion and the reduced C12.3/C8.4/C8.2 rows.
- **M3.** Run E as above, as the single remaining run.
