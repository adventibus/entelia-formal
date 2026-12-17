/-
  Entelia Machine Foundation — Verification Witnesses & Axiom Dependency Audit
  1. Concrete Non-Vacuity Execution Suite exercising all rules of `M5` (and projections to `M0`)
  2. Exhaustive `#print axioms` audit across every Validity, Refinement, Characteristic
     Guarantee, and Derived Corollary theorem
-/

import Entelia

namespace Entelia.Foundation.Checks

/-! ## 1. Concrete Execution Witnesses (Non-Vacuity of All Rules) -/

/-- Simple concrete private computation relation on `Nat`: increment by 1. -/
def incRel (d d' : Nat) : Prop := d' = d + 1

/-- Valid initial `M5` configuration with a single executor `0` holding payload `10`
    and no channels. -/
def initSeed : State5 Nat Nat Nat :=
  ⟨({ L := ∅,
      o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp),
      h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp) },
    FinMap.single 0 10),
   fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)⟩

/-- Witness 1: Full lifecycle trace from `initSeed` to `emptyState5` exercising:
    - Rule 5.4 (`Spawn`): `0[6 + 4]` spawns `1[4]` along channel `0` (`o(0⁺) = 0, o(0⁻) = 1`)
    - Rule 4.8 (`Private computation`): `0` computes `10 ↦ 11`
    - Rule 4.9 (`Write`): `0` writes `5` into `0⁺` (`11 = 6 + 5 ↦ 6`, `h(0⁺) = 5`)
    - Rule 4.10 (`Read`): `1` reads all `5` from `0⁺` (`5 = 0 + 5 ↦ 0`, `d₁ = 4 + 5 = 9`)
    - Rule 5.6 (`Endpoint transfer`, self-transfer `p = q`): `0` transfers `0⁺` across `0⁺` to `1`
    - Rule 4.15 (`Executor reduction`): `0` has `O_0 = ∅` and is eliminated
    - Rule 4.14 (`Empty channel reduction`): co-located empty channel `0` on `1` is reduced
    - Rule 4.15 (`Executor reduction`): `1` now has `O_1 = ∅` and is eliminated, reaching `emptyState5`! -/
theorem concrete_full_lifecycle_to_empty :
    (machine5 Nat Nat incRel).Steps initSeed emptyState5 := by
  -- Step 1: Spawn `1[4]` from `0[6 + 4]` along channel `0`
  have hLook0 : initSeed.val.2.lookup 0 = some (6 + 4) := rfl
  have hFresh1 : (1 : Nat) ∉ initSeed.val.2.dom := by decide
  have hFreshE0 : (0 : Nat) ∉ initSeed.val.1.L := FinSet.not_mem_empty 0
  have r1 : RawStep5 incRel initSeed.val
      (initSeed.val.1.addChannelOrient .pos 0 0 1, initSeed.val.2.insert 1 4) :=
    .spawn .pos hLook0 hFresh1 hFreshE0
  let s1 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid initSeed.property r1⟩

  -- Step 2: Private computation at `0`: `10 ↦ 11`
  have hLook0_s1 : s1.val.2.lookup 0 = some 10 := rfl
  have r2 : RawStep5 incRel s1.val (s1.val.1, s1.val.2.insert 0 11) :=
    .compute hLook0_s1 rfl
  let s2 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s1.property r2⟩

  -- Step 3: Write `5` by `0` into `0⁺` (`11 = 6 + 5`)
  have he0_s2 : (0 : Nat) ∈ s2.val.1.L := FinSet.mem_insert.mpr (Or.inl rfl)
  let e0Pos_s2 : LiveEndpoint s2.val.1.L := ⟨⟨0, .pos⟩, he0_s2⟩
  have hOwn0Pos_s2 : s2.val.1.o e0Pos_s2 = 0 := rfl
  have hLook0_s2 : s2.val.2.lookup 0 = some (6 + 5) := rfl
  have r3 : RawStep5 incRel s2.val
      (s2.val.1.updatePayload e0Pos_s2 (s2.val.1.h e0Pos_s2 + 5), s2.val.2.insert 0 6) :=
    .write hOwn0Pos_s2 hLook0_s2
  let s3 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s2.property r3⟩

  -- Step 4: Read `5` by `1` from `0⁺` (`5 = 0 + 5`)
  let e0Pos_s3 : LiveEndpoint s3.val.1.L := ⟨⟨0, .pos⟩, he0_s2⟩
  have hOwnDual_s3 : s3.val.1.o (LiveEndpoint.dual e0Pos_s3) = 1 := rfl
  have hh0Pos_s3 : s3.val.1.h e0Pos_s3 = 0 + 5 := rfl
  have hLook1_s3 : s3.val.2.lookup 1 = some 4 := rfl
  have r4 : RawStep5 incRel s3.val
      (s3.val.1.updatePayload e0Pos_s3 0, s3.val.2.insert 1 (4 + 5)) :=
    .read hOwnDual_s3 hh0Pos_s3 hLook1_s3
  let s4 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s3.property r4⟩

  -- Step 5: Self-transfer (`p = q = 0⁺`) from `0` to `1`
  let e0Pos_s4 : LiveEndpoint s4.val.1.L := ⟨⟨0, .pos⟩, he0_s2⟩
  have hOwn0Pos_s4 : s4.val.1.o e0Pos_s4 = 0 := rfl
  have hDual_s4 : s4.val.1.o (LiveEndpoint.dual e0Pos_s4) = 1 := rfl
  have r5 : RawStep5 incRel s4.val (s4.val.1.reassign e0Pos_s4 1, s4.val.2) :=
    .transfer hOwn0Pos_s4 hOwn0Pos_s4 hDual_s4
  let s5 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s4.property r5⟩

  -- Step 6: Executor reduction of `0` (`O_0 = ∅`)
  have h0InDom_s5 : (0 : Nat) ∈ s5.val.2.dom := by
    rw [FinMap.mem_dom_iff_exists]; exact ⟨6, rfl⟩
  have h0Empty_s5 : s5.val.1.ownedEndpoints 0 = ∅ := by
    ext p
    simp only [SharedState.mem_ownedEndpoints_iff, FinSet.not_mem_empty, iff_false]
    rintro ⟨hp, hop⟩
    have hp0 : p.channel = 0 := by
      rcases FinSet.mem_insert.mp hp with h | h
      · exact h
      · exact False.elim (FinSet.not_mem_empty _ h)
    cases p with | mk ch sg =>
    subst hp0
    cases sg
    · change (1 : Nat) = 0 at hop; cases hop
    · change (1 : Nat) = 0 at hop; cases hop
  have r6 : RawStep5 incRel s5.val (s5.val.1, s5.val.2.erase 0) :=
    .terminate h0InDom_s5 h0Empty_s5
  let s6 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s5.property r6⟩

  -- Step 7: Empty channel reduction of co-located channel `0` on `1`
  have he0_s6 : (0 : Nat) ∈ s6.val.1.L := he0_s2
  have hoEq_s6 : s6.val.1.o ⟨⟨0, .pos⟩, he0_s6⟩ = s6.val.1.o ⟨⟨0, .neg⟩, he0_s6⟩ := rfl
  have hhPos_s6 : s6.val.1.h ⟨⟨0, .pos⟩, he0_s6⟩ = 0 := rfl
  have hhNeg_s6 : s6.val.1.h ⟨⟨0, .neg⟩, he0_s6⟩ = 0 := rfl
  have r7 : RawStep5 incRel s6.val (s6.val.1.removeChannel 0, s6.val.2) :=
    .close he0_s6 hoEq_s6 hhPos_s6 hhNeg_s6
  let s7 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s6.property r7⟩

  -- Step 8: Executor reduction of `1` (`O_1 = ∅` since `L = ∅`)
  have h1InDom_s7 : (1 : Nat) ∈ s7.val.2.dom := by
    rw [FinMap.mem_dom_iff_exists]; exact ⟨9, rfl⟩
  have h1Empty_s7 : s7.val.1.ownedEndpoints 1 = ∅ := by
    ext p
    simp only [SharedState.mem_ownedEndpoints_iff, FinSet.not_mem_empty, iff_false]
    rintro ⟨hp, _⟩
    rcases FinSet.mem_erase.mp hp with ⟨hne, hp'⟩
    rcases FinSet.mem_insert.mp hp' with hEq | hEmp
    · exact hne hEq
    · exact FinSet.not_mem_empty _ hEmp
  have r8 : RawStep5 incRel s7.val (s7.val.1, s7.val.2.erase 1) :=
    .terminate h1InDom_s7 h1Empty_s7
  let s8 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s7.property r8⟩

  -- Verify `s8 = emptyState5` via `empty_state5_unique`
  have hs8EmptyPriv : s8.val.2 = ∅ := by
    ext x
    by_cases hx1 : x = 1
    · subst hx1; rfl
    · by_cases hx0 : x = 0
      · subst hx0; simp [s8, s7, s6, s5, s4, s3, s2, s1, initSeed, hx1]
      · simp [s8, s7, s6, s5, s4, s3, s2, s1, initSeed, hx1, hx0]
  have hs8Eq : s8 = emptyState5 := empty_state5_unique hs8EmptyPriv

  have st1 : (machine5 Nat Nat incRel).Step initSeed s1 := r1
  have st2 : (machine5 Nat Nat incRel).Step s1 s2 := r2
  have st3 : (machine5 Nat Nat incRel).Step s2 s3 := r3
  have st4 : (machine5 Nat Nat incRel).Step s3 s4 := r4
  have st5 : (machine5 Nat Nat incRel).Step s4 s5 := r5
  have st6 : (machine5 Nat Nat incRel).Step s5 s6 := r6
  have st7 : (machine5 Nat Nat incRel).Step s6 s7 := r7
  have st8 : (machine5 Nat Nat incRel).Step s7 s8 := r8
  rw [← hs8Eq]
  exact .step st1 (.step st2 (.step st3 (.step st4 (.step st5 (.step st6 (.step st7 (.single st8)))))))

/-- Witness 2: Concrete projection of the entire 8-step `M5` run down to `M0` via `m5_refines_m0`,
    and concrete witness of Duplication + Transfer (`derived_connection`, Corollary 5.13). -/
theorem concrete_run_projects_to_m0 :
    (machine0Of4 Nat Nat incRel).Steps
      ((id ∘ (id ∘ (id ∘ embed5to3))) initSeed)
      ((id ∘ (id ∘ (id ∘ embed5to3))) emptyState5) :=
  (m5_refines_m0 Nat Nat incRel).steps concrete_full_lifecycle_to_empty

theorem concrete_derived_connection_witness :
    ∃ (t : State5 Nat Nat Nat) (f : Nat) (hf : f ∈ t.val.1.L),
      Connected t.val.1 2 ⟨⟨f, .pos⟩, hf⟩ 1 ∧
      Connected t.val.1 1 ⟨⟨f, .neg⟩, hf⟩ 2 := by
  -- Spawn `1` along `e = 0` and `2` along `e = 1` from `initSeed`, then apply `derived_connection`
  have r1 : RawStep5 incRel initSeed.val
      (initSeed.val.1.addChannelOrient .pos 0 0 1, initSeed.val.2.insert 1 5) :=
    .spawn .pos (d := 5) (v := 5) rfl (by decide) (FinSet.not_mem_empty 0)
  let s1 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid initSeed.property r1⟩
  have r2 : RawStep5 incRel s1.val
      (s1.val.1.addChannelOrient .pos 1 0 2, s1.val.2.insert 2 5) :=
    .spawn .pos (a := 0) (d := 5) (v := 5) rfl
      (by decide)
      (by decide)
  let s2 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s1.property r2⟩
  have hp : (0 : Nat) ∈ s2.val.1.L := FinSet.mem_insert.mpr (Or.inr (FinSet.mem_insert.mpr (Or.inl rfl)))
  have hq : (1 : Nat) ∈ s2.val.1.L := FinSet.mem_insert.mpr (Or.inl rfl)
  have hConnP : Connected s2.val.1 0 ⟨⟨0, .pos⟩, hp⟩ 1 := ⟨rfl, rfl, by decide⟩
  have hConnQ : Connected s2.val.1 0 ⟨⟨1, .pos⟩, hq⟩ 2 := ⟨rfl, rfl, by decide⟩
  rcases derived_connection incRel s2 hConnP hConnQ (by decide) with
    ⟨t, f, hf, _, _, _, hCB, hBC⟩
  exact ⟨t, f, hf, hCB, hBC⟩

/-! ## 2. Comprehensive Axiom Dependency Audit -/

-- Supporting Resource Algebra
#print axioms ResourceConfiguration.single_zero_ne_empty
#print axioms ResourceConfiguration.disjoint_single_iff

-- M0: Refinement Composition & Invariant Pullback
#print axioms Refines.trans
#print axioms Refines.pullback_invariant
#print axioms SimulatesStar.pullback_invariant

-- M1: Execution Decomposition & Realization
#print axioms m1_realizes_m0
#print axioms m1_refines_m0

-- M2: Dispatcher Realization, Execution Frame & Coordinate Equivariance
#print axioms m2_realizes_m1
#print axioms m2_refines_m1
#print axioms step2_frame_and_lifecycle
#print axioms step2_equivariant

-- M3: Concurrent Realization, Private Isolation & Execution Independence
#print axioms m3_realizes_m2
#print axioms m3_refines_m2
#print axioms private_data_isolation
#print axioms private_execution_independence
#print axioms private_allocation_independence

-- M4: Validity Preservation, M4 ≼ M3, Linear Ownership, Data-Space Decomposition & Directed Access
#print axioms step4_preserves_valid
#print axioms m4_refines_m3
#print axioms m4_linear_ownership
#print axioms m4_unique_live_owner
#print axioms m4_paired_channel_endpoints
#print axioms payloadDecomposition
#print axioms readable_inter_writable_eq_self
#print axioms write_uniform_in_outgoing_buffer
#print axioms read_requires_complementary_ownership

-- M5: Validity Preservation, M5 ≼ M4, Linear Ownership, Private Isolation, Context Sufficiency,
--     Structural Locality & Disjoint-Configuration Component Isolation
#print axioms step5_preserves_valid
#print axioms m5_refines_m4
#print axioms m5_linear_ownership
#print axioms m5_paired_channel_endpoints
#print axioms m5_private_isolation
#print axioms context_sufficiency
#print axioms structural_locality_new_channel
#print axioms structural_locality_transfer
#print axioms component_isolation

-- M5 Derived Operations & Additional Corollaries
#print axioms component_isolation_steps
#print axioms derived_connection
#print axioms empty_state5_unique
#print axioms empty_terminal

-- §6 Transitive One-Step Refinement Chain & Atomic Execution Model Safety Inheritance Bridge
#print axioms m5_refines_m3
#print axioms m5_refines_m2
#print axioms m5_refines_m1
#print axioms m5_refines_m0
#print axioms m0_invariant_to_m5
#print axioms simulation_inherits_m5_inductive
#print axioms simulation_inherits_m5_invariant
#print axioms simulation_inherits_component_isolation

-- Concrete End-to-End Execution Witnesses
#print axioms concrete_full_lifecycle_to_empty
#print axioms concrete_run_projects_to_m0
#print axioms concrete_derived_connection_witness

end Entelia.Foundation.Checks

/-! ## Atomic Execution Model definition checks (`spec/execution.md`)

The theorems are stated as propositions in `Entelia.Execution.Statements` and
`Entelia.Distributed.Statements`. Proved: every Atomic Execution Model theorem of the theorems on atomic
execution except the optional reverse refinement, and every Distributed Execution Model theorem of the view
relation, realization and the guarantees of distributed execution. -/

#print axioms Entelia.Execution.legalStep_rawStep5
#print axioms Entelia.Execution.legalPath_steps
#print axioms Entelia.Execution.legalPath_valid

-- Step lemmas
#print axioms Entelia.Execution.commit_identities
#print axioms Entelia.Execution.execution_isolation
#print axioms Entelia.Execution.creation_by_spawn
#print axioms Entelia.Execution.removal_by_actor
#print axioms Entelia.Execution.capability_gain
#print axioms Entelia.Execution.context_monotonicity

-- Theorem proofs
#print axioms Entelia.Execution.initial_validity
#print axioms Entelia.Execution.commit_refines_m5
#print axioms Entelia.Execution.executor_provenance
#print axioms Entelia.Execution.validity_preserved
#print axioms Entelia.Execution.reachable_valid
#print axioms Entelia.Execution.replay_correct
#print axioms Entelia.Execution.restore_correct
#print axioms Entelia.Execution.identity_safety
#print axioms Entelia.Execution.identitiesPath_channel_untouched
#print axioms Entelia.Execution.identitiesPath_channel_reindex
#print axioms Entelia.Execution.identitiesPath_executor_untouched
#print axioms Entelia.Execution.identitiesPath_executor_reindex
#print axioms Entelia.Execution.restriction_reachable

-- Concrete run: concrete run
#print axioms Entelia.Execution.Run.run
#print axioms Entelia.Execution.Run.run_valid
#print axioms Entelia.Execution.Run.name_reuse
#print axioms Entelia.Execution.Run.discarded_unresolved
#print axioms Entelia.Execution.Run.final_identities

-- Worker semantics: semantic preservation, executability after a commit, no silent removal, at most one commit per basis, and the concrete run with an empty commit
#print axioms Entelia.Execution.existing_steps_preserved
#print axioms Entelia.Execution.emptyCommit_journal_only
#print axioms Entelia.Execution.resource_states_preserved
#print axioms Entelia.Execution.executable_after_commit
#print axioms Entelia.Execution.executable_after_empty_commit
#print axioms Entelia.Execution.other_declaration_kept
#print axioms Entelia.Execution.no_silent_removal
#print axioms Entelia.Execution.basis_increases
#print axioms Entelia.Execution.transition_bases_distinct
#print axioms Entelia.Execution.applied_at_most_once
#print axioms Entelia.Execution.Run.run8_valid
#print axioms Entelia.Execution.Run.executable6
#print axioms Entelia.Execution.Run.not_executable7
#print axioms Entelia.Execution.Run.executable8
#print axioms Entelia.Execution.summarize_append_single
#print axioms Entelia.Execution.summarize_append
#print axioms Entelia.Execution.commit_iff_summary
#print axioms Entelia.Execution.emptyCommit_iff_summary
#print axioms Entelia.Execution.executable_iff_summary
#print axioms Entelia.Execution.restore_iff_summary

/-! ## Distributed Execution Model proofs (`spec/distributed.md`: the Lean formalization of distributed
execution) -/

#print axioms Entelia.Distributed.observation_suffices
#print axioms Entelia.Distributed.em_projection
#print axioms Entelia.Distributed.projects_to_em_reachable
#print axioms Entelia.Distributed.exclusive_rights
#print axioms Entelia.Distributed.at_most_once
#print axioms Entelia.Distributed.restore_ends_rights
#print axioms Entelia.Distributed.other_commit_keeps_related
#print axioms Entelia.Distributed.viewRelated_observe
#print axioms Entelia.Distributed.own_commit_keeps_related
#print axioms Entelia.Distributed.held_views_related
#print axioms Entelia.Distributed.termination_condition_necessary
#print axioms Entelia.Distributed.local_execution_realizable
#print axioms Entelia.Distributed.closed_observed_view_exact
#print axioms Entelia.Distributed.commit_applicable
#print axioms Entelia.Distributed.empty_commit_applicable
#print axioms Entelia.Distributed.finiteViewsInvariant_of_reachable
#print axioms Entelia.Distributed.held_view_is_context
#print axioms Entelia.Distributed.asContext_observe
#print axioms Entelia.Distributed.Run.run
#print axioms Entelia.Distributed.Run.not_cancellative
#print axioms Entelia.Distributed.Run.both_held
#print axioms Entelia.Distributed.Run.arrival_hidden
#print axioms Entelia.Distributed.Run.arrival_kept
#print axioms Entelia.Distributed.Run.stale_rejected
#print axioms Entelia.Distributed.Run.retried_rejected
#print axioms Entelia.Distributed.Run.renamed
#print axioms Entelia.Distributed.Run.terminate_ends_right
#print axioms Entelia.Distributed.Run.restore_ends
#print axioms Entelia.Distributed.Run.held_related
#print axioms Entelia.Distributed.Run.terminate_refused_open_view
#print axioms Entelia.Distributed.Run.terminate_refused_continued
#print axioms Entelia.Distributed.Run.self_targets
#print axioms Entelia.Distributed.Run.closed_exact
#print axioms Entelia.Distributed.Run.step17
#print axioms Entelia.Distributed.Run.not_executable3
#print axioms Entelia.Distributed.Run.acquire_refused
#print axioms Entelia.Distributed.allocIndex_append_single
#print axioms Entelia.Distributed.arrivals_append_single
#print axioms Entelia.Distributed.realizationWalk_congr
#print axioms Entelia.Distributed.realize_iff_with
#print axioms Entelia.Distributed.forget_keeps
#print axioms Entelia.Distributed.forget_keeps_basis
#print axioms Entelia.Distributed.forgottenWithin_of_reachable
#print axioms Entelia.Distributed.restorable_init
#print axioms Entelia.Distributed.restorable_commit
#print axioms Entelia.Distributed.restorable_forget
#print axioms Entelia.Distributed.restorable_restore
#print axioms Entelia.Distributed.restore_restorable
#print axioms Entelia.Distributed.restorable_rights
#print axioms Entelia.Distributed.nothing_forgotten_without_forget
#print axioms Entelia.Distributed.represents_append
#print axioms Entelia.Distributed.repStep_agree
#print axioms Entelia.Execution.basis_summary
#print axioms Entelia.Execution.summarize_after_commit
#print axioms Entelia.Distributed.representation_complete
#print axioms Entelia.Distributed.representation_sound
#print axioms Entelia.Distributed.representation_sufficient
#print axioms Entelia.Distributed.represents_init
#print axioms Entelia.Distributed.executable_dem_iff_representation
#print axioms Entelia.Distributed.represented_of_reachable
#print axioms Entelia.Distributed.saved_only_current
#print axioms Entelia.Distributed.own_commit_view_origin
#print axioms Entelia.Distributed.representationOnViews_complete
#print axioms Entelia.Distributed.representationOnViews_sound
#print axioms Entelia.Distributed.representationOnViews_sufficient
#print axioms Entelia.Distributed.representedOnViews_of_reachable
#print axioms Entelia.Distributed.representsOnViews_drop_arrivals
#print axioms Entelia.Distributed.arrivals_perm
#print axioms Entelia.Distributed.representationAppend_arrivals
#print axioms Entelia.Distributed.representationAppend_arrivals_unheld
#print axioms Entelia.Distributed.represented_positions
#print axioms Entelia.Distributed.repStep_length_le
#print axioms Entelia.Distributed.forget_after
#print axioms Entelia.Execution.shift_path
#print axioms Entelia.Execution.shift_path_at
#print axioms Entelia.Execution.writes_commute
#print axioms Entelia.Distributed.realizationWalk_shift
#print axioms Entelia.Distributed.realizeWith_after_writes
#print axioms Entelia.Distributed.swap_channel
#print axioms Entelia.Distributed.swap_executor
#print axioms Entelia.Distributed.commits_commute
#print axioms Entelia.Distributed.Run.shifted_record
#print axioms Entelia.Distributed.Run.commits_commute_on_run
#print axioms Entelia.Distributed.Run.nothing_restorable
#print axioms Entelia.Distributed.Run.restore_current_refused
#print axioms Entelia.Distributed.Run.only_new_point
#print axioms Entelia.Distributed.Run.commit_from_view_representation
#print axioms Entelia.Distributed.Run.arrivals_represented
#print axioms Entelia.Distributed.Run.commit_from_representation
#print axioms Entelia.Distributed.Run.restore_forgotten_refused
#print axioms Entelia.Distributed.Run.run_restorable
#print axioms Entelia.Distributed.Run.restored_twice
#print axioms Entelia.Distributed.restorable_horizon
#print axioms Entelia.Distributed.horizon_init
#print axioms Entelia.Distributed.horizon_step
#print axioms Entelia.Distributed.horizon_advance
#print axioms Entelia.Distributed.horizon_saved
#print axioms Entelia.Distributed.horizon_represents
#print axioms Entelia.Distributed.horizon_represents_of_reachable
#print axioms Entelia.Distributed.horizon_records
#print axioms Entelia.Distributed.horizon_commit
#print axioms Entelia.Distributed.horizon_represents_commit
#print axioms Entelia.Distributed.horizon_restore
#print axioms Entelia.Distributed.horizon_represents_restore
#print axioms Entelia.Distributed.horizon_base_advance
#print axioms Entelia.Distributed.horizon_represents_advance
#print axioms Entelia.Distributed.Run.commit_under_horizon
#print axioms Entelia.Distributed.Run.restore_to_horizon
#print axioms Entelia.Distributed.Run.bounded_history_run
#print axioms Entelia.Distributed.sequentialIssue_init
#print axioms Entelia.Distributed.sequentialIssue_fresh
#print axioms Entelia.Distributed.sequentialIssue_acquire
#print axioms Entelia.Distributed.sequentialIssue_step
#print axioms Entelia.Distributed.issued_watermark
#print axioms Entelia.Distributed.represents_of_horizon_store
#print axioms Entelia.Distributed.horizon_current
#print axioms Entelia.Distributed.horizon_store_sufficient
#print axioms Entelia.Distributed.Run.commit_after_forget
#print axioms Entelia.Distributed.Run.horizon4
#print axioms Entelia.Distributed.Run.horizon_under_held_rights
#print axioms Entelia.Distributed.Run.sequential4
#print axioms Entelia.Distributed.Run.issued_counter4
#print axioms Entelia.Distributed.Run.one_saved_summary
#print axioms Entelia.Distributed.Run.represented22
#print axioms Entelia.Distributed.eventStep_demStep
#print axioms Entelia.Distributed.eventStep_of_demStep
#print axioms Entelia.Distributed.runOn_reachable
#print axioms Entelia.Distributed.runRel_zero
#print axioms Entelia.Distributed.arrivals_split
#print axioms Entelia.Distributed.pairRel_kept_path
#print axioms Entelia.Distributed.pairRel_dropped_path
#print axioms Entelia.Distributed.rerealize_rerealize
#print axioms Entelia.Distributed.commit_frame
#print axioms Entelia.Distributed.frame_step
#print axioms Entelia.Distributed.frame_step_same_journal
#print axioms Entelia.Distributed.commit_shift
#print axioms Entelia.Distributed.runRel_dropped
#print axioms Entelia.Distributed.runRel_kept
#print axioms Entelia.Distributed.target_step
#print axioms Entelia.Distributed.runRel_upto
#print axioms Entelia.Distributed.goodRun_closed
#print axioms Entelia.Distributed.segment_refines
#print axioms Entelia.Distributed.coherent_segment_refines
#print axioms Entelia.Distributed.eventStep_of_step
#print axioms Entelia.Distributed.stepOnInformation_of_representation
#print axioms Entelia.Distributed.segment_refines_of_representations
#print axioms Entelia.Distributed.segment_restore
#print axioms Entelia.Distributed.SegmentRun.valid
#print axioms Entelia.Distributed.SegmentRun.refines
#print axioms Entelia.Distributed.SegmentRun.unknown_arrival
#print axioms Entelia.Distributed.SegmentRun.unabsorbed_disagrees
#print axioms Entelia.Distributed.SegmentRun.competing_acquires
#print axioms Entelia.Distributed.SegmentRun.restored
#print axioms Entelia.CEM.prescribedNames_rerealize
#print axioms Entelia.CEM.eventStep_cemStep
#print axioms Entelia.CEM.segment_refines_cem
#print axioms Entelia.Specialized.type_stability
#print axioms Entelia.Specialized.typed_creation
#print axioms Entelia.Specialized.other_executors_preserved
#print axioms Entelia.Specialized.Run.wellFormed
#print axioms Entelia.Specialized.Run.run_conforming
#print axioms Entelia.Specialized.Run.type_stable_after_restore
#print axioms Entelia.Specialized.Run.child_typed
#print axioms Entelia.Specialized.Run.child_created
#print axioms Entelia.Specialized.Run.others_kept
#print axioms Entelia.Specialized.Run.executor0_not_conforming
#print axioms Entelia.Specialized.Run.executor0_type_changed
#print axioms Entelia.Specialized.Run.empty_commit_conforms
-- The Concrete Execution Model: realizability of prescribed names to stability and preservation of types, composition lemmas and witness runs (`spec/cem.md`: the guarantees of the concrete model to the Lean formalization of the concrete model)
#print axioms Entelia.CEM.prescribed_names_fresh
#print axioms Entelia.CEM.prescribed_name_realizability
#print axioms Entelia.CEM.name_preservation
#print axioms Entelia.CEM.type_stability_of_kept_types
#print axioms Entelia.CEM.type_stability_in
#print axioms Entelia.CEM.typed_creation_in
#print axioms Entelia.CEM.others_preserved_in
#print axioms Entelia.CEM.cemInstance_dec_single
#print axioms Entelia.CEM.MessageMultiset.count_add
#print axioms Entelia.CEM.payload_accounting_journal
#print axioms Entelia.CEM.payload_accounting
#print axioms Entelia.CEM.message_provenance
#print axioms Entelia.CEM.read_occurrences_written
#print axioms Entelia.CEM.payload_provenance
#print axioms Entelia.CEM.rpath_id_of_canonical
#print axioms Entelia.CEM.registry_entries_owned
#print axioms Entelia.CEM.lookup_connects_requester
#print axioms Entelia.CEM.provision_connects_child
#print axioms Entelia.CEM.registryStep_keepsEntriesOwned
#print axioms Entelia.CEM.registry_program_entries_owned
#print axioms Entelia.CEM.cemInstance_dec_iff
#print axioms Entelia.CEM.provisioned_child_reaches_registry
#print axioms Entelia.CEM.owner_kept_step
#print axioms Entelia.CEM.owner_kept_along_segment
#print axioms Entelia.CEM.commit_at_most_once
#print axioms Entelia.CEM.newly_live_name_cases
#print axioms Entelia.CEM.allocated_name_never_reallocated
#print axioms Entelia.CEM.restore_allocates_nothing
#print axioms Entelia.CEM.prescribedNames_getElem
#print axioms Entelia.CEM.allocationOccurrence_of_commit
#print axioms Entelia.CEM.allocationOccurrence_name
#print axioms Entelia.CEM.allocationOccurrence_same_position
#print axioms Entelia.CEM.allocationOccurrence_unique
#print axioms Entelia.CEM.localExecution_data
#print axioms Entelia.CEM.registryStep_data
#print axioms Entelia.CEM.registryStep_spawn
#print axioms Entelia.CEM.providerStep_data
#print axioms Entelia.CEM.providerStep_spawn
#print axioms Entelia.CEM.Run.dec_iff
#print axioms Entelia.CEM.Run.kept
#print axioms Entelia.CEM.Run.children
#print axioms Entelia.CEM.Run.initTypedIn_M0
#print axioms Entelia.CEM.Run.payloadAt_M0
#print axioms Entelia.CEM.Run.valid_M0
#print axioms Entelia.CEM.Run.initialNames_M0
#print axioms Entelia.CEM.Run.executable_init
#print axioms Entelia.CEM.Run.interaction_request
#print axioms Entelia.CEM.Run.interaction_response
#print axioms Entelia.CEM.Run.reply_hidden
#print axioms Entelia.CEM.Run.created_P
#print axioms Entelia.CEM.Run.discovered
#print axioms Entelia.CEM.Run.discovered_u_P
#print axioms Entelia.CEM.Run.provisioned_a
#print axioms Entelia.CEM.Run.provisioned_b
#print axioms Entelia.CEM.Run.run
#print axioms Entelia.CEM.Run.runCS
#print axioms Entelia.CEM.Run.type_stability_after_restore
#print axioms Entelia.CEM.Run.a_typed
#print axioms Entelia.CEM.Run.b_typed
#print axioms Entelia.CEM.Run.b_violates
#print axioms Entelia.CEM.Run.runR
#print axioms Entelia.CEM.Run.registration_run
#print axioms Entelia.CEM.Run.registration_used
#print axioms Entelia.CEM.Run.registered
#print axioms Entelia.CEM.Run.provision_run
#print axioms Entelia.CEM.Run.requester_u
#print axioms Entelia.CEM.Run.access_run
#print axioms Entelia.CEM.Run.access_kept
#print axioms Entelia.CEM.Run.handed_back
#print axioms Entelia.CEM.Run.none_P
#print axioms Entelia.CEM.Run.P_ended
#print axioms Entelia.CEM.Run.stale_P_refused
#print axioms Entelia.CEM.Run.a_continues
#print axioms Entelia.CEM.Run.created_P2
#print axioms Entelia.CEM.Run.restored
#print axioms Entelia.CEM.Run.provenance_run
#print axioms Entelia.CEM.Run.restore_replays
#print axioms Entelia.CEM.registryStep_congr
#print axioms Entelia.CEM.providerStep_congr
#print axioms Entelia.CEM.Run.programs
#print axioms Entelia.CEM.Run.type_stability_despite_b
#print axioms Entelia.CEM.Run.runCS35
#print axioms Entelia.CEM.Run.runR35

-- Entelia-Core: the Standard Program Model, User and Root (the User program, the Root program)
#print axioms Entelia.Core.StandardProgram.translation_agree_iff
#print axioms Entelia.Core.StandardProgram.translation_legal
#print axioms Entelia.Core.StandardProgram.translation_keeps_type
#print axioms Entelia.Core.StandardProgram.translation_spawns_typed
#print axioms Entelia.Core.StandardProgram.programs_of_wellFormed
#print axioms Entelia.Core.StandardProgram.keptFor_of_wellFormed
#print axioms Entelia.Core.StandardProgram.commit_expansion
#print axioms Entelia.Core.StandardProgram.expansion_follows_graph
#print axioms Entelia.Core.StandardProgram.expansion_refines
#print axioms Entelia.Core.StandardProgram.expansion_preserves_invariant
#print axioms Entelia.Core.StandardProgram.history_expansion
#print axioms Entelia.Core.StandardProgram.history_expansion_cem
#print axioms Entelia.Core.StandardProgram.history_follows_graph
#print axioms Entelia.Core.StandardProgram.history_refines
#print axioms Entelia.Core.StandardProgram.history_preserves_invariant
#print axioms Entelia.Core.StandardProgram.reindex_translation
#print axioms Entelia.Core.Runs.SavedState.reachable13
#print axioms Entelia.Core.Runs.SavedState.saved_state_run
#print axioms Entelia.Core.Runs.SavedState.b_holds_right
#print axioms Entelia.Core.Runs.ProgramRun.programs
#print axioms Entelia.Core.Runs.ProgramRun.typed_run
#print axioms Entelia.Core.Runs.ProgramRun.r_history
#print axioms Entelia.Core.Runs.ProgramRun.r_graph
#print axioms Entelia.Core.Runs.ProgramRun.r_inv
#print axioms Entelia.Core.StandardProgram.translation_read_handled
#print axioms Entelia.Core.Runs.ProgramRun.r_reads
#print axioms Entelia.Core.Bootstrap.UserRootParams.user_wellFormed
#print axioms Entelia.Core.Bootstrap.UserRootParams.user_provenance
#print axioms Entelia.Core.Bootstrap.UserRootParams.user_keeps_e0
#print axioms Entelia.Core.Bootstrap.user_retention
#print axioms Entelia.Core.Bootstrap.UserRootParams.root_wellFormed
#print axioms Entelia.Core.Bootstrap.UserRootParams.root_admin_only_configuration
#print axioms Entelia.Core.Bootstrap.UserRootParams.root_transition_entries
#print axioms Entelia.Core.Bootstrap.UserRootParams.root_keeps_held
#print axioms Entelia.Core.Bootstrap.UserRootParams.root_handler_names_nodup
#print axioms Entelia.Core.Bootstrap.UserRootParams.root_transition_names_nodup
#print axioms Entelia.Core.Bootstrap.root_ownership_consistency
#print axioms Entelia.Core.Bootstrap.root_discovery
#print axioms Entelia.Core.Bootstrap.user_no_term
#print axioms Entelia.Core.Bootstrap.user_live_retains_e0
#print axioms Entelia.Core.Bootstrap.root_configuration_endpoint
#print axioms Entelia.Core.Bootstrap.e0_writes_by_user
#print axioms Entelia.Core.Bootstrap.request_provenance
#print axioms Entelia.Core.Bootstrap.root_names_unique
#print axioms Entelia.Core.Runs.BootstrapRun.programs
#print axioms Entelia.Core.Runs.BootstrapRun.typed_run
#print axioms Entelia.Core.Runs.BootstrapRun.created
#print axioms Entelia.Core.Runs.BootstrapRun.connected
#print axioms Entelia.Core.Runs.BootstrapRun.final_root
#print axioms Entelia.Core.Runs.BootstrapRun.user_retention_run
#print axioms Entelia.Core.Runs.BootstrapRun.configuration_endpoint_run
#print axioms Entelia.Core.Runs.BootstrapRun.names_run
#print axioms Entelia.Core.Runs.BootstrapRun.provenance_run
#print axioms Entelia.Core.Runs.BootstrapRun.discovery_run
#print axioms Entelia.Core.Runs.BootstrapRun.refuse_register_e0n
#print axioms Entelia.Core.Runs.BootstrapRun.refuse_nonadmin
#print axioms Entelia.Core.Runs.BootstrapRun.refusals_run

-- Entelia-Core: contracts (policy-conforming answers to resources, the provider contract, the registry contract, the initial environment contract to environment statements) and the theorem structure statements
#print axioms Entelia.Core.coreRun_reachable
#print axioms Entelia.Core.coreRun_reachable_distributed
#print axioms Entelia.Core.answers_grounded_of_no_answer
#print axioms Entelia.Core.answer_accepted
#print axioms Entelia.Core.release_step
#print axioms Entelia.Core.additions_accepted
#print axioms Entelia.Core.persistent_access_of_retention
#print axioms Entelia.Core.Provider.childFold_owner
#print axioms Entelia.Core.Provider.childHeld_owner
#print axioms Entelia.Core.Provider.spawned_child
#print axioms Entelia.Core.coreRun_at
#print axioms Entelia.Core.coreRun_valid
#print axioms Entelia.Core.provisioning_correctness
#print axioms Entelia.Core.child_counterparts
#print axioms Entelia.Core.discovery_correctness
#print axioms Entelia.Core.environment_delivery_correctness
#print axioms Entelia.Core.observed_ownership
#print axioms Entelia.Core.registration_consistency
#print axioms Entelia.Core.composition_unit
#print axioms Entelia.Core.originFrom_of_run
#print axioms Entelia.Core.payload_from_prefix
#print axioms Entelia.Core.journal_provenance
#print axioms Entelia.Core.write_owner
#print axioms Entelia.Core.retained_commitsAt
#print axioms Entelia.Core.ownerIs_unique
#print axioms Entelia.Core.transfer_by_owner
#print axioms Entelia.Core.system_composition
#print axioms Entelia.Core.linked_append
#print axioms Entelia.Core.filter_journalPosition_prefix
#print axioms Entelia.Core.linkedInvariantAt_step
#print axioms Entelia.Core.retained_linked
#print axioms Entelia.Core.linked_getElem
#print axioms Entelia.Core.Witness.GenericProvider.intake_facts
#print axioms Entelia.Core.Witness.GenericProvider.commit_shape
#print axioms Entelia.Core.Witness.GenericProvider.commit_not_terminate
#print axioms Entelia.Core.Witness.GenericProvider.jobsRead_invariant
#print axioms Entelia.Core.Witness.GenericProvider.mem_grantSteps
#print axioms Entelia.Core.Witness.childFold_after
#print axioms Entelia.Core.Witness.childFold_grantSteps
#print axioms Entelia.Core.Witness.accessGrants_indices
#print axioms Entelia.Core.Witness.grantSteps_keep_owned
#print axioms Entelia.Core.Witness.GenericProvider.childFold_handoverSteps
#print axioms Entelia.Core.Witness.GenericProvider.provisioningSteps_fresh
#print axioms Entelia.Core.Witness.GenericProvider.provisioningSteps_effect
#print axioms Entelia.Core.Witness.GenericProvider.externalProvisioningSteps_fresh
#print axioms Entelia.Core.Witness.GenericProvider.externalProvisioningSteps_effect
#print axioms Entelia.Core.Witness.GenericProvider.external_provisioning_effect
#print axioms Entelia.Core.Witness.GenericProvider.provisioning_effect
#print axioms Entelia.Core.Witness.GenericProvider.answers_grounded
#print axioms Entelia.Core.Witness.GenericProvider.satisfies_contract
#print axioms Entelia.Core.Witness.GenericProvider.satisfies_contract_throughout
#print axioms Entelia.Core.Witness.entryOf_unbind_of
#print axioms Entelia.Core.Witness.sequenceChain_bound
#print axioms Entelia.Core.Witness.GenericRegistry.intake_facts
#print axioms Entelia.Core.Witness.GenericRegistry.commit_shape
#print axioms Entelia.Core.Witness.GenericRegistry.commit_not_terminate
#print axioms Entelia.Core.Witness.GenericRegistry.firstQueuedJob_intake
#print axioms Entelia.Core.Witness.GenericRegistry.headJob_of_transition
#print axioms Entelia.Core.Witness.GenericRegistry.read_in_commit
#print axioms Entelia.Core.Witness.GenericRegistry.isQueueRead_sound
#print axioms Entelia.Core.Witness.GenericRegistry.adds_shape
#print axioms Entelia.Core.Witness.GenericRegistry.jobsRead_intake
#print axioms Entelia.Core.Witness.GenericRegistry.queueInvariant
#print axioms Entelia.Core.Witness.GenericRegistry.isQueueRead_unique
#print axioms Entelia.Core.Witness.GenericRegistry.adds_unique_name
#print axioms Entelia.Core.Witness.GenericRegistry.assignedRequest_spec
#print axioms Entelia.Core.Witness.GenericRegistry.create_effect
#print axioms Entelia.Core.Witness.GenericRegistry.head_above
#print axioms Entelia.Core.Witness.GenericRegistry.addition_assignment
#print axioms Entelia.Core.Witness.GenericRegistry.transition_keeps_owned
#print axioms Entelia.Core.Witness.GenericRegistry.consistent
#print axioms Entelia.Core.Witness.GenericRegistry.answers_grounded
#print axioms Entelia.Core.Witness.GenericRegistry.satisfies_contract
#print axioms Entelia.Core.Witness.GenericRegistry.satisfies_contract_throughout
#print axioms Entelia.Core.Witness.GenericRegistry.mem_providerPart_provisioningSteps
#print axioms Entelia.Core.Witness.GenericRegistry.providerPart_steps_keep_owned
#print axioms Entelia.Core.Registry.provider_of_registry
#print axioms Entelia.Core.Witness.GenericProvider.wellFormed
#print axioms Entelia.Core.Witness.GenericRegistry.wellFormed
#print axioms Entelia.Core.historyFrom_all
#print axioms Entelia.Core.satisfiedThroughout_of_commits
#print axioms Entelia.Core.stateFrom_journal_prefix
#print axioms Entelia.Core.creData_prefix
#print axioms Entelia.Core.Runs.Provisioning.programs
#print axioms Entelia.Core.Runs.Provisioning.keptFor_all
#print axioms Entelia.Core.Runs.Provisioning.initAgree
#print axioms Entelia.Core.Runs.Provisioning.created
#print axioms Entelia.Core.Runs.Provisioning.discovered
#print axioms Entelia.Core.Runs.Provisioning.provisioned
#print axioms Entelia.Core.Runs.Provisioning.answered
#print axioms Entelia.Core.Runs.Provisioning.child_view
#print axioms Entelia.Core.Runs.Provisioning.arrived4
#print axioms Entelia.Core.Runs.Provisioning.child_connected
#print axioms Entelia.Core.Runs.Provisioning.step21
#print axioms Entelia.Core.Runs.Provisioning.conforming_run
#print axioms Entelia.Core.Runs.Provisioning.typed_run
#print axioms Entelia.Core.Runs.Provisioning.coreRun
#print axioms Entelia.Core.Runs.Provisioning.journal_extends
#print axioms Entelia.Core.Runs.Provisioning.provider_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.Provisioning.interpretsState
#print axioms Entelia.Core.Runs.Provisioning.registry_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.Provisioning.canonicalNames_P
#print axioms Entelia.Core.Runs.Provisioning.provisioning_effect_P
#print axioms Entelia.Core.Runs.Provisioning.child_exact
#print axioms Entelia.Core.Runs.RuntimeRegistry.programs
#print axioms Entelia.Core.Runs.RuntimeRegistry.keptFor_all
#print axioms Entelia.Core.Runs.RuntimeRegistry.user_program_of_instance
#print axioms Entelia.Core.Runs.RuntimeRegistry.root_program_of_instance
#print axioms Entelia.Core.Runs.RuntimeRegistry.step15
#print axioms Entelia.Core.Runs.RuntimeRegistry.registry_created
#print axioms Entelia.Core.Runs.RuntimeRegistry.answered
#print axioms Entelia.Core.Runs.RuntimeRegistry.step20
#print axioms Entelia.Core.Runs.RuntimeRegistry.bound_before_restore
#print axioms Entelia.Core.Runs.RuntimeRegistry.step21
#print axioms Entelia.Core.Runs.RuntimeRegistry.restored
#print axioms Entelia.Core.Runs.RuntimeRegistry.step23
#print axioms Entelia.Core.Runs.RuntimeRegistry.found
#print axioms Entelia.Core.Runs.RuntimeRegistry.conforming_run
#print axioms Entelia.Core.Runs.RuntimeRegistry.typed_run
#print axioms Entelia.Core.Runs.RuntimeRegistry.coreRun
#print axioms Entelia.Core.Runs.RuntimeRegistry.creData_constant
#print axioms Entelia.Core.Runs.RuntimeRegistry.provider_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.RuntimeRegistry.registry_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.RuntimeRegistry.registry_Q_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.RuntimeRegistry.canonicalNames_P
#print axioms Entelia.Core.Runs.RuntimeRegistry.canonicalNames_Q
#print axioms Entelia.Core.Runs.RuntimeRegistry.provisioning_effect_P
#print axioms Entelia.Core.Runs.RuntimeRegistry.registry_child_exact
#print axioms Entelia.Core.Runs.RuntimeRegistry.designates_vQ
#print axioms Entelia.Core.Runs.RuntimeRegistry.Q_initial_owned
#print axioms Entelia.Core.Runs.RuntimeRegistry.registration_consistency_Q
#print axioms Entelia.Core.Runs.RuntimeRegistry.noOtherMove_Q2
#print axioms Entelia.Core.Runs.RuntimeRegistry.discovered_Q
#print axioms Entelia.Core.Runs.Composition.programs
#print axioms Entelia.Core.Runs.Composition.created
#print axioms Entelia.Core.Runs.Composition.arrivedL
#print axioms Entelia.Core.Runs.Composition.arrivedP
#print axioms Entelia.Core.Runs.Composition.provisioned
#print axioms Entelia.Core.Runs.Composition.arrivedA
#print axioms Entelia.Core.Runs.Composition.delivered
#print axioms Entelia.Core.Runs.Composition.used
#print axioms Entelia.Core.Runs.Composition.conforming_run
#print axioms Entelia.Core.Runs.Composition.typed_run
#print axioms Entelia.Core.Runs.Composition.coreRun
#print axioms Entelia.Core.Runs.Composition.runHypotheses
#print axioms Entelia.Core.Runs.Composition.provider_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.Composition.registry_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.Composition.canonicalNames_all
#print axioms Entelia.Core.Runs.Composition.histR10
#print axioms Entelia.Core.Runs.Composition.histP15
#print axioms Entelia.Core.Runs.Composition.histA20
#print axioms Entelia.Core.Runs.Composition.movesR3
#print axioms Entelia.Core.Runs.Composition.movesP1
#print axioms Entelia.Core.Runs.Composition.keptByHolder_of
#print axioms Entelia.Core.Runs.Composition.keptByHolder_gp
#print axioms Entelia.Core.Runs.Composition.keptByHolder_f5p
#print axioms Entelia.Core.Runs.Composition.keptByHolder_f5n
#print axioms Entelia.Core.Runs.Composition.keptByHolder_ddn
#print axioms Entelia.Core.Runs.Composition.keptByHolder_ddp
#print axioms Entelia.Core.Runs.Composition.lookup_conditions
#print axioms Entelia.Core.Runs.Composition.provisioning_conditions
#print axioms Entelia.Core.Runs.Composition.provider_conforms_each_commit
#print axioms Entelia.Core.Runs.Composition.delivery
#print axioms Entelia.Core.Runs.Composition.undisturbed
#print axioms Entelia.Core.Runs.Composition.noEnvironmentMessage_other_commits_A
#print axioms Entelia.Core.Runs.Composition.child_accepts_environment
#print axioms Entelia.Core.Runs.Composition.child_acceptance_throughout
#print axioms Entelia.Core.Runs.Composition.creB_executor
#print axioms Entelia.Core.Runs.Composition.registryRef_kept
#print axioms Entelia.Core.Runs.Composition.composed
#print axioms Entelia.Core.Runs.CombinedRoles.request_classes_disjoint
#print axioms Entelia.Core.Runs.CombinedRoles.root_wellFormed
#print axioms Entelia.Core.Runs.CombinedRoles.programs
#print axioms Entelia.Core.Runs.CombinedRoles.step9
#print axioms Entelia.Core.Runs.CombinedRoles.root_conforms_1
#print axioms Entelia.Core.Runs.CombinedRoles.root_conforms_2
#print axioms Entelia.Core.Runs.CombinedRoles.provisioned
#print axioms Entelia.Core.Runs.CombinedRoles.typed_run
#print axioms Entelia.Core.Runs.CombinedRoles.coreRun
#print axioms Entelia.Core.Runs.CombinedRoles.histR
#print axioms Entelia.Core.Runs.CombinedRoles.create_registered
#print axioms Entelia.Core.Runs.CombinedRoles.ordinary_unregistered
#print axioms Entelia.Core.Runs.CombinedRoles.registry_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.CombinedRoles.provider_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.CombinedRoles.roles_together
#print axioms Entelia.Core.Runs.CombinedRoles.canonicalNames_R
#print axioms Entelia.Core.Runs.CombinedRoles.provisioning_effect_R
#print axioms Entelia.Core.Runs.CombinedRoles.child_exact
#print axioms Entelia.Core.Runs.ExternalProvisioning.programs
#print axioms Entelia.Core.Runs.ExternalProvisioning.step7
#print axioms Entelia.Core.Runs.ExternalProvisioning.provider_conforms_1
#print axioms Entelia.Core.Runs.ExternalProvisioning.provisioned
#print axioms Entelia.Core.Runs.ExternalProvisioning.provisioning_effect_P
#print axioms Entelia.Core.Runs.ExternalProvisioning.external_child_exact
#print axioms Entelia.Core.Runs.ExternalProvisioning.step10
#print axioms Entelia.Core.Runs.ExternalProvisioning.endingChild_conforms_1
#print axioms Entelia.Core.Runs.ExternalProvisioning.returned
#print axioms Entelia.Core.Runs.ExternalProvisioning.child_owns_nothing
#print axioms Entelia.Core.Runs.ExternalProvisioning.step13
#print axioms Entelia.Core.Runs.ExternalProvisioning.endingChild_conforms_2
#print axioms Entelia.Core.Runs.ExternalProvisioning.ended
#print axioms Entelia.Core.Runs.ExternalProvisioning.step15
#print axioms Entelia.Core.Runs.ExternalProvisioning.provider_conforms_2
#print axioms Entelia.Core.Runs.ExternalProvisioning.provisioned2
#print axioms Entelia.Core.Runs.ExternalProvisioning.typed_run
#print axioms Entelia.Core.Runs.ExternalProvisioning.coreRun
#print axioms Entelia.Core.Runs.ExternalProvisioning.provider_satisfies_contract_throughout
#print axioms Entelia.Core.Runs.ExternalProvisioning.histP

-- Entelia-SEL: definitions (`spec/sel.md`: external authorization to the Agent contract)
#print axioms Entelia.SEL.not_authorized_of_invalid
#print axioms Entelia.SEL.keyedGrounded_of_no_reply
-- Entelia-SEL: definitions (discovery by descriptions and listing, the Workspace contract, configured provisioning)
#print axioms Entelia.SEL.Describing.empty_listing_of_no_entry
#print axioms Entelia.SEL.Workspace.F_narrow
#print axioms Entelia.SEL.Workspace.Scopes.within_of_le
-- Entelia-SEL: general theorems (`spec/sel.md`: the theorems of the library)
#print axioms Entelia.SEL.tool_record_correctness
#print axioms Entelia.SEL.Tool.recordMonotone_of_unreleased
#print axioms Entelia.SEL.Tool.released_next
#print axioms Entelia.SEL.Tool.blocked_forward
#print axioms Entelia.SEL.Tool.removed_next
#print axioms Entelia.SEL.Tool.not_introduced_blocked
#print axioms Entelia.SEL.Witness.close_not_mem_translation
#print axioms Entelia.SEL.Runs.ToolRelease.contract
#print axioms Entelia.SEL.Runs.ToolRelease.entry_removed
#print axioms Entelia.SEL.Runs.ToolRelease.rerun_refused
#print axioms Entelia.SEL.Runs.ToolRelease.released_never_reintroduced
#print axioms Entelia.SEL.scope_attenuation
#print axioms Entelia.SEL.call_correspondence
#print axioms Entelia.SEL.observable_write
#print axioms Entelia.SEL.call_reply_boundary
-- Entelia-SEL: definitions and statements
#print axioms Entelia.SEL.authorized_of_boundAuthorized
-- Entelia-SEL: proofs
#print axioms Entelia.SEL.admin_authority_provenance
#print axioms Entelia.SEL.ingress_record_correctness
#print axioms Entelia.SEL.UserExecutor.retired_step
#print axioms Entelia.SEL.UserExecutor.retired_never_dispatched
#print axioms Entelia.SEL.Runs.IngressRetirement.retirement_acknowledged
#print axioms Entelia.SEL.Tool.releaseBound_monotone
#print axioms Entelia.SEL.Tool.releaseBound_grounded
#print axioms Entelia.SEL.UserExecutor.retireBound_monotone
#print axioms Entelia.SEL.Runs.IngressRetirement.contract
#print axioms Entelia.SEL.Runs.IngressRetirement.entry_retired
#print axioms Entelia.SEL.Runs.IngressRetirement.readmission_refused
#print axioms Entelia.SEL.Runs.IngressRetirement.retired_after_dispatch
#print axioms Entelia.SEL.Runs.ResultRetirement.contract
#print axioms Entelia.SEL.Runs.ResultRetirement.results_grounded
#print axioms Entelia.SEL.Runs.ResultRetirement.result_retired
#print axioms Entelia.SEL.Runs.ResultRetirement.visible_grounded
#print axioms Entelia.SEL.Runs.ResultRetirement.late_result_refused
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.releaseBound
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.wellFormed
#print axioms Entelia.SEL.Tool.ClosesChannel.mem
#print axioms Entelia.Execution.footprint_agree
#print axioms Entelia.Execution.changes_agree
#print axioms Entelia.Execution.legalStep_local
#print axioms Entelia.Execution.actor_local
#print axioms Entelia.Execution.apply_local
#print axioms Entelia.Execution.apply_frame
#print axioms Entelia.Execution.executionPath_local
#print axioms Entelia.Execution.applyPath_frame
#print axioms Entelia.Execution.execution_parts
#print axioms Entelia.Execution.executions_commute
#print axioms Entelia.Execution.Commutation.read_write_order
#print axioms Entelia.SEL.close_realized_actual
#print axioms Entelia.SEL.allocated_once_step
#print axioms Entelia.SEL.allocated_once_run
#print axioms Entelia.SEL.closed_not_held_run
#print axioms Entelia.SEL.Witness.lowOf_setLow
#print axioms Entelia.SEL.Witness.lowUnique_setLow
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.handler_lowUnique
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.intake_lowUnique
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.transition_lowUnique
#print axioms Entelia.SEL.Witness.recordOf_closeRecord
#print axioms Entelia.SEL.Witness.lowOf_closeLow
#print axioms Entelia.SEL.Witness.AcknowledgingUserWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.AcknowledgingUserWitness.satisfies_contract_throughout
#print axioms Entelia.SEL.Witness.AcknowledgingUserWitness.wellFormed
#print axioms Entelia.SEL.Witness.AcknowledgingUserWitness.retired_grows
#print axioms Entelia.SEL.Witness.AcknowledgingUserWitness.acknowledgement_retires
#print axioms Entelia.SEL.Runs.ReleaseLifetime.programs
#print axioms Entelia.SEL.Runs.ReleaseLifetime.release_bound
#print axioms Entelia.SEL.Runs.ReleaseLifetime.result_released
#print axioms Entelia.SEL.Runs.ReleaseLifetime.duplicate_refused
#print axioms Entelia.SEL.Runs.ReleaseLifetime.channel_reclaimed
#print axioms Entelia.SEL.Runs.ReleaseLifetime.runHypotheses
#print axioms Entelia.SEL.Runs.ReleaseLifetime.closedNotHeld
#print axioms Entelia.SEL.Runs.ReleaseLifetime.tool_satisfies_contract
#print axioms Entelia.SEL.Runs.InteractionRelease.runHypotheses
#print axioms Entelia.SEL.Runs.InteractionRelease.canonicalNames
#print axioms Entelia.SEL.Runs.InteractionRelease.service_tool
#print axioms Entelia.SEL.Runs.InteractionRelease.service_contract
#print axioms Entelia.SEL.Runs.InteractionRelease.service_conforms
#print axioms Entelia.SEL.Runs.InteractionRelease.user_contract
#print axioms Entelia.SEL.Runs.InteractionRelease.user_responses
#print axioms Entelia.SEL.Runs.InteractionRelease.responders
#print axioms Entelia.SEL.Runs.InteractionRelease.observes
#print axioms Entelia.SEL.Runs.InteractionRelease.reclaimed_and_shown
#print axioms Entelia.SEL.Runs.InteractionRelease.resolves
#print axioms Entelia.SEL.Runs.InteractionRelease.resolved_once
#print axioms Entelia.SEL.Runs.InteractionRelease.authorized_by_delegation
#print axioms Entelia.SEL.Runs.InteractionRelease.shown_outcome_grounded
#print axioms Entelia.SEL.Runs.InteractionRelease.stranger_sees_nothing
#print axioms Entelia.SEL.Runs.ScopeRelease.runHypotheses
#print axioms Entelia.SEL.Runs.ScopeRelease.contract
#print axioms Entelia.SEL.Runs.ScopeRelease.linked
#print axioms Entelia.SEL.Runs.ScopeRelease.compatible
#print axioms Entelia.SEL.Runs.ScopeRelease.scope_reclaimed
#print axioms Entelia.SEL.Runs.ScopeRelease.set_once
#print axioms Entelia.SEL.Runs.ScopeRelease.attenuated
#print axioms Entelia.SEL.Runs.ScopeRelease.early_removal_refused
#print axioms Entelia.SEL.Runs.ScopeRelease.reuse_refused
#print axioms Entelia.SEL.Runs.AcknowledgedCancellation.contract
#print axioms Entelia.SEL.Runs.AcknowledgedCancellation.request_cancelled
#print axioms Entelia.SEL.Runs.AcknowledgedCancellation.readmission_refused
#print axioms Entelia.SEL.StandardRegistry.forward_nonbranching
#print axioms Entelia.SEL.StandardRegistry.forward_copies
#print axioms Entelia.SEL.StandardRegistry.forwarding_chain_bounded
#print axioms Entelia.SEL.StandardRegistry.forward_origin
#print axioms Entelia.SEL.StandardRegistry.forward_key_unique
#print axioms Entelia.SEL.StandardRegistry.resolve_answer_provenance
#print axioms Entelia.SEL.StandardRegistry.read_call_eq
#print axioms Entelia.SEL.StandardRegistry.forward_caller
#print axioms Entelia.SEL.StandardRegistry.forward_endpoint_eq
#print axioms Entelia.SEL.StandardRegistry.resolve_provenance
#print axioms Entelia.SEL.retained_record
#print axioms Entelia.SEL.StandardRegistry.forward_written_once
#print axioms Entelia.SEL.StandardRegistry.forward_read_once
#print axioms Entelia.SEL.member_record_grounding
#print axioms Entelia.SEL.attach_grounding
#print axioms Entelia.SEL.delegated_response_grounding
#print axioms Entelia.SEL.conditional_delivery
#print axioms Entelia.SEL.migration_transfer
#print axioms Entelia.SEL.capability_flow
#print axioms Entelia.SEL.write_owner
#print axioms Entelia.SEL.observed_fact_held
#print axioms Entelia.SEL.UserInteractionService.identity_origin
#print axioms Entelia.SEL.UserInteractionService.resolution_origin
#print axioms Entelia.SEL.allocates_same
#print axioms Entelia.SEL.identity_unique
#print axioms Entelia.SEL.interaction_correctness
#print axioms Entelia.SEL.delegated_response_authorized
#print axioms Entelia.SEL.resolution_authorized
#print axioms Entelia.SEL.observed_resolution
#print axioms Entelia.SEL.observed_resolutions_agree
#print axioms Entelia.SEL.observed_visible
#print axioms Entelia.SEL.Witness.ToolWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.ToolWitness.satisfies_contract_throughout
#print axioms Entelia.SEL.Witness.ToolWitness.wellFormed
#print axioms Entelia.SEL.Witness.ToolWitness.contract_of_summaries
#print axioms Entelia.SEL.Witness.UserInteractionWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.UserInteractionWitness.satisfies_contract_throughout
#print axioms Entelia.SEL.Witness.UserInteractionWitness.wellFormed
#print axioms Entelia.SEL.Witness.UserExecutorWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.UserExecutorWitness.responses_authorized
#print axioms Entelia.SEL.Witness.UserExecutorWitness.satisfies_contract_throughout
#print axioms Entelia.SEL.Witness.UserExecutorWitness.wellFormed
#print axioms Entelia.SEL.Witness.UserExecutorWitness.routes_from_registry
#print axioms Entelia.SEL.Witness.UserExecutorWitness.intake_results
#print axioms Entelia.SEL.Witness.UserExecutorWitness.sent_invariant
#print axioms Entelia.SEL.Witness.UserExecutorWitness.results_grounded
#print axioms Entelia.SEL.UserExecutor.visible_result_grounded
#print axioms Entelia.SEL.Witness.UserExecutorWitness.accepts_environment
#print axioms Entelia.SEL.Witness.SessionProviderWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.SessionProviderWitness.satisfies_contract_throughout
#print axioms Entelia.SEL.Witness.SessionProviderWitness.provisioning_obligation
#print axioms Entelia.SEL.Witness.SessionProviderWitness.wellFormed
#print axioms Entelia.SEL.Witness.SessionProviderWitness.finish_relinquishes
#print axioms Entelia.SEL.Witness.SessionProviderWitness.finish_delivery
#print axioms Entelia.SEL.Witness.SessionProviderWitness.sessionInvariant_all
#print axioms Entelia.SEL.Witness.SessionProviderWitness.session_initialization
#print axioms Entelia.SEL.Witness.SessionProviderWitness.finish_distinct
#print axioms Entelia.SEL.handover_at
#print axioms Entelia.SEL.dup_peer_at
#print axioms Entelia.SEL.session_handover
#print axioms Entelia.SEL.holdsDuring_of_kept
#print axioms Entelia.SEL.session_ready
#print axioms Entelia.SEL.principal_constant
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.satisfies_contract_throughout
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.wellFormed
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.registryProgram_agree_iff
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.registryProgram_keeps_type
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.registryProgram_spawns_typed
#print axioms Entelia.SEL.Witness.StandardRegistry.contract_nil
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.core_consistent
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.additionAssignment
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.core_answers_grounded
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.satisfies_core_contract
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.joint_contract
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.joint_contract_throughout
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.transition_table
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.listing_sound_complete
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.listing_contract
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.members_listed
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.describing_table
#print axioms Entelia.SEL.ConfiguredProvider.prov_typed
#print axioms Entelia.SEL.Witness.provisioningSteps_effect_at
#print axioms Entelia.SEL.Witness.externalProvisioningSteps_effect_at
#print axioms Entelia.SEL.Witness.ConfiguredProviderWitness.translation_base
#print axioms Entelia.SEL.Witness.ConfiguredProviderWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.ConfiguredProviderWitness.wellFormed
#print axioms Entelia.SEL.Witness.ConfiguredProviderWitness.provisioning_obligation
#print axioms Entelia.SEL.Witness.ConfiguredProviderWitness.satisfies_contract_throughout
#print axioms Entelia.SEL.Witness.ToolWitness.authorized_sound
#print axioms Entelia.SEL.Witness.ToolWitness.described_sound
#print axioms Entelia.SEL.Witness.ToolWitness.described_observable
#print axioms Entelia.SEL.Witness.WorkspaceWitness.invariant
#print axioms Entelia.SEL.Witness.WorkspaceWitness.transition_done
#print axioms Entelia.SEL.Witness.WorkspaceWitness.summary
#print axioms Entelia.SEL.Witness.WorkspaceWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.WorkspaceWitness.wellFormed
#print axioms Entelia.SEL.Witness.AgentWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.AgentWitness.satisfies_contract_throughout
#print axioms Entelia.SEL.Witness.AgentWitness.no_external_input
#print axioms Entelia.SEL.Witness.AgentWitness.wellFormed
#print axioms Entelia.SEL.Witness.AgentWitness.agentProgram_agree_iff
#print axioms Entelia.SEL.Witness.AgentWitness.agentProgram_keeps_type
#print axioms Entelia.SEL.Witness.AgentWitness.agentProgram_spawns_typed
#print axioms Entelia.SEL.Witness.AgentWitness.accepts_environment
#print axioms Entelia.SEL.Witness.AgentWitness.commit_calls
#print axioms Entelia.SEL.Witness.AgentWitness.keys_below
#print axioms Entelia.SEL.Witness.AgentWitness.calls_keyed
#print axioms Entelia.SEL.Witness.Agent.contract_nil
#print axioms Entelia.SEL.Runs.Bootstrap.programs
#print axioms Entelia.SEL.Runs.Bootstrap.configured_conforms
#print axioms Entelia.SEL.Runs.Bootstrap.configured_effect
#print axioms Entelia.SEL.Runs.Bootstrap.registered
#print axioms Entelia.SEL.Runs.Bootstrap.typed_runS
#print axioms Entelia.SEL.Runs.Bootstrap.configured_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Recovery.programs
#print axioms Entelia.SEL.Runs.Recovery.failed_no_result
#print axioms Entelia.SEL.Runs.Recovery.retry_receipt
#print axioms Entelia.SEL.Runs.Recovery.conflict_ignored
#print axioms Entelia.SEL.Runs.Recovery.restored_intent
#print axioms Entelia.SEL.Runs.Recovery.uncertain_declared
#print axioms Entelia.SEL.Runs.Recovery.typed_run
#print axioms Entelia.SEL.Runs.Recovery.runHypotheses
#print axioms Entelia.SEL.Runs.Recovery.tool_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.UserInteraction.programs
#print axioms Entelia.SEL.Runs.UserInteraction.allocated_pending
#print axioms Entelia.SEL.Runs.UserInteraction.wrong_responder_refused
#print axioms Entelia.SEL.Runs.UserInteraction.direct_resolved
#print axioms Entelia.SEL.Runs.UserInteraction.delegated_resolved
#print axioms Entelia.SEL.Runs.UserInteraction.duplicate_receipt
#print axioms Entelia.SEL.Runs.UserInteraction.observer_visible
#print axioms Entelia.SEL.Runs.UserInteraction.non_observer_not_visible
#print axioms Entelia.SEL.Runs.UserInteraction.restored_not_pending
#print axioms Entelia.SEL.Runs.UserInteraction.typed_run
#print axioms Entelia.SEL.Runs.UserInteraction.runHypotheses
#print axioms Entelia.SEL.Runs.UserInteraction.interaction_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Resolution.programs
#print axioms Entelia.SEL.Runs.Resolution.outstanding_forwards
#print axioms Entelia.SEL.Runs.Resolution.own_bindings
#print axioms Entelia.SEL.Runs.Resolution.bindings_connect_model
#print axioms Entelia.SEL.Runs.Resolution.denied_refused
#print axioms Entelia.SEL.Runs.Resolution.budget_zero_local
#print axioms Entelia.SEL.Runs.Resolution.later_forward_new_key
#print axioms Entelia.SEL.Runs.Resolution.other_not_found
#print axioms Entelia.SEL.Runs.Resolution.typed_run
#print axioms Entelia.SEL.Runs.Resolution.runHypotheses
#print axioms Entelia.SEL.Runs.Resolution.registry_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Resolution.parent_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Forwarding.programs
#print axioms Entelia.SEL.Runs.Forwarding.no_forward_of_contract
#print axioms Entelia.SEL.Runs.Forwarding.Cycle.typed_run
#print axioms Entelia.SEL.Runs.Forwarding.Cycle.runHypotheses
#print axioms Entelia.SEL.Runs.Forwarding.Cycle.registryA_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Forwarding.Cycle.registryB_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Forwarding.Cycle.registryC_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Forwarding.Cycle.cycle_stops
#print axioms Entelia.SEL.Runs.Forwarding.Cycle.fwd_bot_local
#print axioms Entelia.SEL.Runs.Forwarding.Cycle.fwd_bot_never_forwards
#print axioms Entelia.SEL.Runs.Forwarding.Delayed.typed_run
#print axioms Entelia.SEL.Runs.Forwarding.Delayed.runHypotheses
#print axioms Entelia.SEL.Runs.Forwarding.Delayed.registry_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Forwarding.Delayed.delayed_ignored
#print axioms Entelia.SEL.Runs.Forwarding.Delayed.later_forward_new_key
#print axioms Entelia.SEL.Runs.Migration.programs
#print axioms Entelia.SEL.Runs.Migration.typed_run
#print axioms Entelia.SEL.Runs.Migration.runHypotheses
#print axioms Entelia.SEL.Runs.Migration.source_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Migration.target_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Migration.member_recorded
#print axioms Entelia.SEL.Runs.Migration.answered_before_transfer
#print axioms Entelia.SEL.Runs.Migration.offer_written
#print axioms Entelia.SEL.Runs.Migration.consent_written
#print axioms Entelia.SEL.Runs.Migration.migrated
#print axioms Entelia.SEL.Runs.Migration.unread_kept
#print axioms Entelia.SEL.Runs.Migration.bad_not_acted
#print axioms Entelia.SEL.Runs.Migration.attached
#print axioms Entelia.SEL.Runs.Migration.unread_answered
#print axioms Entelia.SEL.Runs.Migration.binding_usable
#print axioms Entelia.SEL.Runs.Agentic.programs
#print axioms Entelia.SEL.Runs.Agentic.typed_run
#print axioms Entelia.SEL.Runs.Agentic.runHypotheses
#print axioms Entelia.SEL.Runs.Agentic.agent_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Agentic.agent_calls_keyed
#print axioms Entelia.SEL.Runs.Agentic.model_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Agentic.tool_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Agentic.agent_pure
#print axioms Entelia.SEL.Runs.Agentic.keys_issued
#print axioms Entelia.SEL.Runs.Agentic.queued_across_failure
#print axioms Entelia.SEL.Runs.Agentic.results_read
#print axioms Entelia.SEL.Runs.Agentic.second_inference_on_results
#print axioms Entelia.SEL.Runs.Agentic.final_phase
#print axioms Entelia.SEL.Runs.Agentic.impure_agent_not_pure
#print axioms Entelia.SEL.Runs.ExternalAuthorization.auth_sound
#print axioms Entelia.SEL.Runs.ExternalAuthorization.consent_flow
#print axioms Entelia.SEL.Runs.ExternalAuthorization.incomplete_flow_no_credential
#print axioms Entelia.SEL.Runs.ExternalAuthorization.wrong_resource_refused
#print axioms Entelia.SEL.Runs.ExternalAuthorization.unauthorized_user_no_credential
#print axioms Entelia.SEL.Runs.ExternalAuthorization.invalid_credential_no_identity
#print axioms Entelia.SEL.Runs.Confinement.runHypotheses
#print axioms Entelia.SEL.Runs.Confinement.confined_segment
#print axioms Entelia.SEL.Runs.Confinement.second_session_no_protected_end
#print axioms Entelia.SEL.Runs.Confinement.transfer_hypothesis_fails
#print axioms Entelia.SEL.Runs.Confinement.step_clauses_hold_elsewhere
#print axioms Entelia.SEL.Runs.Confinement.protected_end_leaves
#print axioms Entelia.SEL.Runs.Routing.programs
#print axioms Entelia.SEL.Runs.Routing.typed_run
#print axioms Entelia.SEL.Runs.Routing.runHypotheses
#print axioms Entelia.SEL.Runs.Routing.registry_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Routing.user_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Routing.user_results_grounded_throughout
#print axioms Entelia.SEL.Runs.Routing.deferred_dispatch
#print axioms Entelia.SEL.Runs.Routing.retry_while_accepted
#print axioms Entelia.SEL.Runs.Routing.retry_after_dispatch_receipt
#print axioms Entelia.SEL.Runs.Routing.receipt_visible
#print axioms Entelia.SEL.Runs.Routing.other_principal_refused
#print axioms Entelia.SEL.Runs.Routing.wrong_target_not_dispatched
#print axioms Entelia.SEL.Runs.Routing.register_without_admin_dropped
#print axioms Entelia.SEL.Runs.Routing.delivery_to_mover
#print axioms Entelia.SEL.Runs.AgenticResources.programs
#print axioms Entelia.SEL.Runs.AgenticResources.typed_run
#print axioms Entelia.SEL.Runs.AgenticResources.runHypotheses
#print axioms Entelia.SEL.Runs.AgenticResources.agent_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.AgenticResources.agent_calls_keyed
#print axioms Entelia.SEL.Runs.AgenticResources.agent_pure
#print axioms Entelia.SEL.Runs.AgenticResources.registry_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.AgenticResources.model_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.AgenticResources.resolved_once
#print axioms Entelia.SEL.Runs.AgenticResources.binding_connects_model
#print axioms Entelia.SEL.Runs.AgenticResources.binding_kept
#print axioms Entelia.SEL.Runs.AgenticResources.three_inferences
#print axioms Entelia.SEL.Runs.AgenticFiles.programs
#print axioms Entelia.SEL.Runs.AgenticFiles.typed_run
#print axioms Entelia.SEL.Runs.AgenticFiles.runHypotheses
#print axioms Entelia.SEL.Runs.AgenticFiles.agent_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.AgenticFiles.agent_calls_keyed
#print axioms Entelia.SEL.Runs.AgenticFiles.agent_pure
#print axioms Entelia.SEL.Runs.AgenticFiles.workspace_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.AgenticFiles.sandbox_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.AgenticFiles.mcp_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.AgenticFiles.sandbox_described
#print axioms Entelia.SEL.Runs.AgenticFiles.mcp_described
#print axioms Entelia.SEL.Runs.AgenticFiles.initial_scopes
#print axioms Entelia.SEL.Runs.AgenticFiles.skill_feeds_next_step
#print axioms Entelia.SEL.Runs.AgenticFiles.results_read
#print axioms Entelia.SEL.Runs.Environments.programs
#print axioms Entelia.SEL.Runs.Environments.typed_run
#print axioms Entelia.SEL.Runs.Environments.coreRun
#print axioms Entelia.SEL.Runs.Environments.runHypotheses
#print axioms Entelia.SEL.Runs.Environments.ready
#print axioms Entelia.SEL.Runs.Environments.sp_keeps_none
#print axioms Entelia.SEL.Runs.Environments.bob_dropped
#print axioms Entelia.SEL.Runs.Environments.fwd_bot
#print axioms Entelia.SEL.Runs.Environments.bob_never_provisioned
#print axioms Entelia.SEL.Runs.Environments.session_effect
#print axioms Entelia.SEL.Runs.Environments.user_provider_effect
#print axioms Entelia.SEL.Runs.Environments.sp_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Environments.up_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Environments.usr_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.Environments.handover
#print axioms Entelia.SEL.Runs.Environments.session_is_ready
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.programs
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.typed_run
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.coreRun
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.runHypotheses
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.grant_refused
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.registered
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.nested_resolution
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.registry_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.EnvironmentsAdmin.nested_satisfies_contract_throughout
#print axioms Entelia.SEL.UserExecutor.entry_authorized
#print axioms Entelia.SEL.UserExecutor.visible_status_authorized
#print axioms Entelia.SEL.UserExecutor.visible_result_authorized
#print axioms Entelia.SEL.Runs.RegistryCreate.programs
#print axioms Entelia.SEL.Runs.RegistryCreate.typed_run
#print axioms Entelia.SEL.Runs.RegistryCreate.runHypotheses
#print axioms Entelia.SEL.Runs.RegistryCreate.registry_joint_contract_throughout
#print axioms Entelia.SEL.Runs.RegistryCreate.created
#print axioms Entelia.SEL.Runs.RegistryCreate.duplicate_refused
#print axioms Entelia.SEL.Runs.CredentialFlow.programs
#print axioms Entelia.SEL.Runs.CredentialFlow.typed_run
#print axioms Entelia.SEL.Runs.CredentialFlow.runHypotheses
#print axioms Entelia.SEL.Runs.CredentialFlow.auth_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.CredentialFlow.mcp_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.CredentialFlow.auth_sound
#print axioms Entelia.SEL.Runs.CredentialFlow.mcp_described
#print axioms Entelia.SEL.Runs.CredentialFlow.pending_then_credential
#print axioms Entelia.SEL.Runs.CredentialFlow.credential_used
#print axioms Entelia.SEL.Runs.CredentialFlow.mcp_result_received
#print axioms Entelia.SEL.Runs.CredentialFlow.wrong_resource_not_accepted
#print axioms Entelia.SEL.Runs.CredentialFlow.wrong_resource_not_recorded
#print axioms Entelia.SEL.Runs.WorkspaceScopes.programs
#print axioms Entelia.SEL.Runs.WorkspaceScopes.typed_run
#print axioms Entelia.SEL.Runs.WorkspaceScopes.coreRun
#print axioms Entelia.SEL.Runs.WorkspaceScopes.runHypotheses
#print axioms Entelia.SEL.Runs.WorkspaceScopes.workspace_satisfies_contract_throughout
#print axioms Entelia.SEL.Runs.WorkspaceScopes.attenuation_hypotheses
#print axioms Entelia.SEL.Runs.WorkspaceScopes.scope_attenuation_on_run
#print axioms Entelia.SEL.Runs.WorkspaceScopes.initial_scopes
#print axioms Entelia.SEL.Runs.WorkspaceScopes.narrowed_end_arrives
#print axioms Entelia.SEL.Runs.WorkspaceScopes.narrowed_end_moved
#print axioms Entelia.SEL.Runs.WorkspaceScopes.read_within_scope
#print axioms Entelia.SEL.Runs.WorkspaceScopes.read_outside_scope_refused
#print axioms Entelia.SEL.Runs.WorkspaceScopes.attach_credential
#print axioms Entelia.SEL.Runs.WorkspaceScopes.narrow_not_below_refused
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.create_effect
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.additionAssignment
#print axioms Entelia.SEL.Witness.StandardRegistryWitness.core_answers_grounded
#print axioms Entelia.SEL.Runs.viewAfterCommit_id
#print axioms Entelia.SEL.Runs.executable_of_no_empty_record

-- Entelia-SEL: reclaiming witnesses and their runs; the executable transitions of the reference
#print axioms Entelia.SEL.closed_not_allocated
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.Implements.grounded
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.Implements.contract
#print axioms Entelia.SEL.Witness.ReleasingToolWitness.contract_of_effects
#print axioms Entelia.SEL.Witness.ReclaimingInteractionWitness.implements
#print axioms Entelia.SEL.Witness.ReclaimingInteractionWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.ReclaimingInteractionWitness.told
#print axioms Entelia.SEL.Witness.ReclaimingInteractionWitness.announced
#print axioms Entelia.SEL.Witness.ReclaimingInteractionWitness.wellFormed
#print axioms Entelia.SEL.Witness.ReclaimingWorkspaceWitness.implements
#print axioms Entelia.SEL.Witness.ReclaimingWorkspaceWitness.satisfies_contract
#print axioms Entelia.SEL.Witness.ReclaimingWorkspaceWitness.wellFormed
#print axioms Entelia.Reference.next_sound
#print axioms Entelia.Reference.next_canonical
#print axioms Entelia.Reference.refuses_sound
#print axioms Entelia.Reference.run_sound
#print axioms Entelia.Reference.run_canonical
#print axioms Entelia.Reference.history_conforms
#print axioms Entelia.SEL.Runs.InteractionLifetime.programs
#print axioms Entelia.SEL.Runs.InteractionLifetime.lifetime_run
#print axioms Entelia.SEL.Runs.InteractionLifetime.lifetime_conforms
#print axioms Entelia.SEL.Runs.InteractionLifetime.lifetime_asker
#print axioms Entelia.SEL.Runs.InteractionLifetime.lifetime_observer
#print axioms Entelia.SEL.Runs.InteractionLifetime.lifetime_contract
#print axioms Entelia.SEL.Runs.InteractionLifetime.lifetime_announced
#print axioms Entelia.SEL.Runs.InteractionLifetime.lifetime_removed
#print axioms Entelia.SEL.Runs.InteractionLifetime.lifetime_reclaimed
#print axioms Entelia.SEL.Runs.InteractionLifetime.abandoned_run
#print axioms Entelia.SEL.Runs.InteractionLifetime.abandoned_conforms
#print axioms Entelia.SEL.Runs.InteractionLifetime.abandoned_asker
#print axioms Entelia.SEL.Runs.InteractionLifetime.abandoned_renewed
#print axioms Entelia.SEL.Runs.InteractionLifetime.abandoned_contract
#print axioms Entelia.SEL.Runs.InteractionLifetime.abandoned_ended
#print axioms Entelia.SEL.Runs.WorkspaceLifetime.programs
#print axioms Entelia.SEL.Runs.WorkspaceLifetime.compatible
#print axioms Entelia.SEL.Runs.WorkspaceLifetime.lifetime_run
#print axioms Entelia.SEL.Runs.WorkspaceLifetime.lifetime_conforms
#print axioms Entelia.SEL.Runs.WorkspaceLifetime.lifetime_client
#print axioms Entelia.SEL.Runs.WorkspaceLifetime.lifetime_contract
#print axioms Entelia.SEL.Runs.WorkspaceLifetime.lifetime_reclaimed
