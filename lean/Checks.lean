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

/-- Valid initial `M5` configuration with a single root occurrence `0` holding payload `10`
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
    .privComp hLook0_s1 rfl
  let s2 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s1.property r2⟩

  -- Step 3: Write `5` by `0` into `0⁺` (`11 = 6 + 5`)
  have he0_s2 : (0 : Nat) ∈ s2.val.1.L := FinSet.mem_insert.mpr (Or.inl rfl)
  let e0Pos_s2 : Endpoint s2.val.1.L := ⟨⟨0, .pos⟩, he0_s2⟩
  have hOwn0Pos_s2 : s2.val.1.o e0Pos_s2 = 0 := rfl
  have hLook0_s2 : s2.val.2.lookup 0 = some (6 + 5) := rfl
  have r3 : RawStep5 incRel s2.val
      (s2.val.1.updatePayload e0Pos_s2 (s2.val.1.h e0Pos_s2 + 5), s2.val.2.insert 0 6) :=
    .write hOwn0Pos_s2 hLook0_s2
  let s3 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s2.property r3⟩

  -- Step 4: Read `5` by `1` from `0⁺` (`5 = 0 + 5`)
  let e0Pos_s3 : Endpoint s3.val.1.L := ⟨⟨0, .pos⟩, he0_s2⟩
  have hOwnDual_s3 : s3.val.1.o (Endpoint.dual e0Pos_s3) = 1 := rfl
  have hh0Pos_s3 : s3.val.1.h e0Pos_s3 = 0 + 5 := rfl
  have hLook1_s3 : s3.val.2.lookup 1 = some 4 := rfl
  have r4 : RawStep5 incRel s3.val
      (s3.val.1.updatePayload e0Pos_s3 0, s3.val.2.insert 1 (4 + 5)) :=
    .read hOwnDual_s3 hh0Pos_s3 hLook1_s3
  let s4 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s3.property r4⟩

  -- Step 5: Self-transfer (`p = q = 0⁺`) from `0` to `1`
  let e0Pos_s4 : Endpoint s4.val.1.L := ⟨⟨0, .pos⟩, he0_s2⟩
  have hOwn0Pos_s4 : s4.val.1.o e0Pos_s4 = 0 := rfl
  have hConn_s4 : Connected s4.val.1 0 e0Pos_s4 1 := ⟨rfl, rfl, by decide⟩
  have r5 : RawStep5 incRel s4.val (s4.val.1.reassign e0Pos_s4 1, s4.val.2) :=
    .transfer hOwn0Pos_s4 hConn_s4
  let s5 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s4.property r5⟩

  -- Step 6: Executor reduction of `0` (`O_0 = ∅`)
  have h0InDom_s5 : (0 : Nat) ∈ s5.val.2.dom := by
    rw [FinMap.mem_dom_iff_exists]; exact ⟨6, rfl⟩
  have h0Empty_s5 : s5.val.1.ownedRefs 0 = ∅ := by
    ext p
    simp only [SharedState.mem_ownedRefs_iff, FinSet.not_mem_empty, iff_false]
    rintro ⟨hp, hop⟩
    have hp0 : p.chan = 0 := by
      rcases FinSet.mem_insert.mp hp with h | h
      · exact h
      · exact False.elim (FinSet.not_mem_empty _ h)
    cases p with | mk ch sg =>
    subst hp0
    cases sg
    · change (1 : Nat) = 0 at hop; cases hop
    · change (1 : Nat) = 0 at hop; cases hop
  have r6 : RawStep5 incRel s5.val (s5.val.1, s5.val.2.erase 0) :=
    .execReduce h0InDom_s5 h0Empty_s5
  let s6 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s5.property r6⟩

  -- Step 7: Empty channel reduction of co-located channel `0` on `1`
  have he0_s6 : (0 : Nat) ∈ s6.val.1.L := he0_s2
  have hoEq_s6 : s6.val.1.o ⟨⟨0, .pos⟩, he0_s6⟩ = s6.val.1.o ⟨⟨0, .neg⟩, he0_s6⟩ := rfl
  have hhPos_s6 : s6.val.1.h ⟨⟨0, .pos⟩, he0_s6⟩ = 0 := rfl
  have hhNeg_s6 : s6.val.1.h ⟨⟨0, .neg⟩, he0_s6⟩ = 0 := rfl
  have r7 : RawStep5 incRel s6.val (s6.val.1.removeChannel 0, s6.val.2) :=
    .chanReduce he0_s6 hoEq_s6 hhPos_s6 hhNeg_s6
  let s7 : State5 Nat Nat Nat := ⟨_, step5_preserves_valid s6.property r7⟩

  -- Step 8: Executor reduction of `1` (`O_1 = ∅` since `L = ∅`)
  have h1InDom_s7 : (1 : Nat) ∈ s7.val.2.dom := by
    rw [FinMap.mem_dom_iff_exists]; exact ⟨9, rfl⟩
  have h1Empty_s7 : s7.val.1.ownedRefs 1 = ∅ := by
    ext p
    simp only [SharedState.mem_ownedRefs_iff, FinSet.not_mem_empty, iff_false]
    rintro ⟨hp, _⟩
    rcases FinSet.mem_erase.mp hp with ⟨hne, hp'⟩
    rcases FinSet.mem_insert.mp hp' with hEq | hEmp
    · exact hne hEq
    · exact FinSet.not_mem_empty _ hEmp
  have r8 : RawStep5 incRel s7.val (s7.val.1, s7.val.2.erase 1) :=
    .execReduce h1InDom_s7 h1Empty_s7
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
#print axioms Res.single_zero_ne_empty
#print axioms Res.disjoint_single_iff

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
#print axioms private_exec_independence
#print axioms private_alloc_independence

-- M4: Validity Preservation, M4 ≼ M3, Linear Ownership, Data-Space Decomposition & Directed Access
#print axioms step4_preserves_valid
#print axioms m4_refines_m3
#print axioms m4_linear_ownership
#print axioms m4_unique_live_owner
#print axioms m4_paired_channel_endpoints
#print axioms payload_decomp_equiv
#print axioms in_inter_out_eq_private
#print axioms write_uniform_in_outgoing_buffer
#print axioms read_requires_complementary_ownership

-- M5: Validity Preservation, M5 ≼ M4, Linear Ownership, Private Isolation, View Sufficiency,
--     Structural Locality & Disjoint-Configuration Component Isolation
#print axioms step5_preserves_valid
#print axioms m5_refines_m4
#print axioms m5_linear_ownership
#print axioms m5_paired_endpoints
#print axioms m5_private_isolation
#print axioms local_view_sufficiency
#print axioms structural_locality_new_channel
#print axioms structural_locality_transfer
#print axioms component_isolation

-- M5 Derived Operations & Additional Corollaries
#print axioms component_isolation_steps
#print axioms derived_connection
#print axioms empty_state5_unique
#print axioms empty_terminal

-- §6 Transitive One-Step Refinement Chain & Kernel Safety Inheritance Bridge
#print axioms m5_refines_m3
#print axioms m5_refines_m2
#print axioms m5_refines_m1
#print axioms m5_refines_m0
#print axioms m0_invariant_to_m5
#print axioms kernel_inherits_m5_inductive
#print axioms kernel_inherits_m5_invariant
#print axioms kernel_inherits_component_isolation

-- Concrete End-to-End Execution Witnesses
#print axioms concrete_full_lifecycle_to_empty
#print axioms concrete_run_projects_to_m0
#print axioms concrete_derived_connection_witness

end Entelia.Foundation.Checks

/-! ## Kernel definition checks (`spec/kernel.md`) -/

#print axioms Entelia.Kernel.legalStep_rawStep5
#print axioms Entelia.Kernel.legalPath_steps
#print axioms Entelia.Kernel.legalPath_valid
#print axioms Entelia.Kernel.commit_appends
#print axioms Entelia.Kernel.k_A2
#print axioms Entelia.Kernel.k_B1
#print axioms Entelia.Kernel.k_B2
#print axioms Entelia.Kernel.k_B3
#print axioms Entelia.Kernel.k_B4
#print axioms Entelia.Kernel.k_C3
#print axioms Entelia.Kernel.safety
#print axioms Entelia.Kernel.Model.k_A1
#print axioms Entelia.Kernel.Model.k_B1_model
#print axioms Entelia.Kernel.Model.k_B2_model
#print axioms Entelia.Kernel.Model.k_B3_model
#print axioms Entelia.Kernel.Model.k_B4_model
#print axioms Entelia.Kernel.Model.k_C3_model
#print axioms Entelia.Kernel.Model.safety_model
#print axioms Entelia.Kernel.Model.k_B5
#print axioms Entelia.Kernel.Model.restore_recovers

/-! ## Engine definition checks (`spec/engine.md`) -/

#print axioms Entelia.Engine.store_change
#print axioms Entelia.Engine.fault_store
#print axioms Entelia.Engine.store_invariant
#print axioms Entelia.Engine.enc_injective
#print axioms Entelia.Engine.decode_genesis
#print axioms Entelia.Engine.simpleWorker_contract
#print axioms Entelia.Engine.e_T1
#print axioms Entelia.Engine.e_T2
#print axioms Entelia.Engine.e_T8
#print axioms Entelia.Engine.e_T9
#print axioms Entelia.Engine.admitted_checked
#print axioms Entelia.Engine.machine_invariant
#print axioms Entelia.Engine.e_UserIso
#print axioms Entelia.Engine.e_T7
#print axioms Entelia.Engine.built_change
#print axioms Entelia.Engine.e_T10_attempt
#print axioms Entelia.Engine.decode_congr
#print axioms Entelia.Engine.decode_frame_built
#print axioms Entelia.Engine.e_T3_execute
#print axioms Entelia.Engine.e_T3_origin
#print axioms Entelia.Engine.e_T3
#print axioms Entelia.Engine.FJ.trace
#print axioms Entelia.Engine.fid_agree
#print axioms Entelia.Engine.imm_agree
#print axioms Entelia.Engine.agreeImm_of_run
#print axioms Entelia.Engine.decode_keep
#print axioms Entelia.Engine.headChain_keep
#print axioms Entelia.Engine.valid_noref
#print axioms Entelia.Engine.valid_fail
#print axioms Entelia.Engine.valid_assoc
#print axioms Entelia.Engine.valid_close
#print axioms Entelia.Engine.valid_read
#print axioms Entelia.Engine.valid_put
#print axioms Entelia.Engine.valid_stage
#print axioms Entelia.Engine.valid_stageU
#print axioms Entelia.Engine.valid_colObj
#print axioms Entelia.Engine.valid_colVer
#print axioms Entelia.Engine.valid_colAtt
#print axioms Entelia.Engine.valid_create
#print axioms Entelia.Engine.Witness.engine_reaches_store
#print axioms Entelia.Engine.Witness.init_decodes
#print axioms Entelia.Engine.Witness.trivial_contracts
#print axioms Entelia.Engine.Witness.trivial_outSound
#print axioms Entelia.Engine.VJ.trace
#print axioms Entelia.Engine.reach_trace
#print axioms Entelia.Engine.tp_step
#print axioms Entelia.Engine.e_T4
#print axioms Entelia.Engine.e_T6
#print axioms Entelia.Engine.e_T4_valid
#print axioms Entelia.Engine.e_T11
#print axioms Entelia.Engine.chain_agree
#print axioms Entelia.Engine.JJ.trace
#print axioms Entelia.Engine.e_T10
#print axioms Entelia.Engine.safeRuntime
#print axioms Entelia.Engine.e_Main
#print axioms Entelia.Engine.e_Trusted
#print axioms Entelia.Engine.e_UserOut
#print axioms Entelia.Engine.NV.trace
#print axioms Entelia.Engine.reach_supp
#print axioms Entelia.Engine.e_T5
#print axioms Entelia.Engine.e_T5_dispatch
#print axioms Entelia.Engine.Genesis.e_T1_model
#print axioms Entelia.Engine.trace_valid
#print axioms Entelia.Engine.hist_run
#print axioms Entelia.Engine.e_T12
#print axioms Entelia.Engine.e_T3_record
#print axioms Entelia.Engine.commit_read
#print axioms Entelia.Engine.Index.know_from
#print axioms Entelia.Engine.Index.runQ_rounds
#print axioms Entelia.Engine.Index.honest_has
#print axioms Entelia.Engine.Index.honest_tget
#print axioms Entelia.Engine.Index.tget_put_same
#print axioms Entelia.Engine.Index.tget_put_other
#print axioms Entelia.Engine.Index.tputs_rep
#print axioms Entelia.Engine.Index.cacheFrame
#print axioms Entelia.Engine.Index.cacheOK_extend
#print axioms Entelia.Engine.Index.cacheOK_prefix
#print axioms Entelia.Engine.Index.genesis_valid_gen
#print axioms Entelia.Engine.Index.genesis_cacheOK
#print axioms Entelia.Engine.Index.lk_at
#print axioms Entelia.Engine.Index.lk_snapshot
#print axioms Entelia.Engine.Index.lk_honest
#print axioms Entelia.Engine.Index.nget_txCommit
#print axioms Entelia.Engine.Index.tputs_plan
#print axioms Entelia.Engine.Index.tputs_known
#print axioms Entelia.Engine.Index.Codec.decode_encode
#print axioms Entelia.Engine.Semantics.tok_commit
#print axioms Entelia.Engine.Semantics.tok_restore
#print axioms Entelia.Engine.Semantics.tok_step
#print axioms Entelia.Engine.Semantics.trivial_contracts
#print axioms Entelia.Engine.Semantics.trivial_outSound
#print axioms Entelia.Engine.Semantics.VJ.trace
#print axioms Entelia.Engine.Semantics.att_mono
#print axioms Entelia.Engine.Semantics.built_change
#print axioms Entelia.Engine.Semantics.a_T1
#print axioms Entelia.Engine.Semantics.built_invariant
#print axioms Entelia.Engine.Semantics.att_trace
#print axioms Entelia.Engine.Semantics.a_T4_execute
#print axioms Entelia.Engine.Semantics.a_T4_execute_out
#print axioms Entelia.Engine.Semantics.txCommit_worker_inj
#print axioms Entelia.Engine.Semantics.TP.commit_worker
#print axioms Entelia.Engine.Semantics.a_T4_commit
#print axioms Entelia.Engine.Semantics.headOK_built
#print axioms Entelia.Engine.Semantics.read_is_cur
#print axioms Entelia.Engine.Semantics.RJ.step
#print axioms Entelia.Engine.Semantics.RJ.trace
#print axioms Entelia.Engine.Semantics.a_T2
#print axioms Entelia.Engine.Semantics.a_T2_valid
#print axioms Entelia.Engine.Semantics.admitted_checked
#print axioms Entelia.Engine.Semantics.commit_active
#print axioms Entelia.Engine.Semantics.commit_sets
#print axioms Entelia.Engine.Semantics.ast_final
#print axioms Entelia.Engine.Semantics.job_once
#print axioms Entelia.Engine.Semantics.ast_trace
#print axioms Entelia.Engine.Semantics.a_T3_attempt
#print axioms Entelia.Engine.Semantics.commit_step
#print axioms Entelia.Engine.Semantics.a_T3_job
#print axioms Entelia.Engine.Semantics.arrival_present
#print axioms Entelia.Engine.Semantics.stampAt_app
#print axioms Entelia.Engine.Semantics.changes_app
#print axioms Entelia.Engine.Semantics.commit_record
#print axioms Entelia.Engine.Semantics.stamp_kept
#print axioms Entelia.Engine.Semantics.stamp_kept_valid
#print axioms Entelia.Engine.Semantics.alloc_kept
#print axioms Entelia.Engine.Semantics.covers_kept
#print axioms Entelia.Engine.Semantics.arrival_commit
#print axioms Entelia.Engine.Semantics.present_ext
#print axioms Entelia.Engine.Semantics.reads_inc
#print axioms Entelia.Engine.Semantics.writes_inc
#print axioms Entelia.Engine.Semantics.reads_val
#print axioms Entelia.Engine.Semantics.plain_inputExt
#print axioms Entelia.Engine.Semantics.ord_plain
#print axioms Entelia.Engine.Semantics.ord_inputExt
#print axioms Entelia.Engine.Semantics.authorized_app
#print axioms Entelia.Engine.Semantics.ord_stable
#print axioms Entelia.Engine.Semantics.ord_effect
#print axioms Entelia.Engine.Semantics.ord_envSame
#print axioms Entelia.Engine.Semantics.arrival_commit_ord
#print axioms Entelia.Engine.Semantics.upd_comm
#print axioms Entelia.Engine.Semantics.StepNot.step
#print axioms Entelia.Engine.Semantics.StepNot.p_eq
#print axioms Entelia.Engine.Semantics.local_frame
#print axioms Entelia.Engine.Semantics.local_diamond
#print axioms Entelia.Engine.Semantics.a_T5_frame
#print axioms Entelia.Engine.Semantics.a_T5_commute
#print axioms Entelia.Engine.Semantics.small_handle
#print axioms Entelia.Engine.Semantics.small_act
#print axioms Entelia.Engine.Semantics.a_T6_step
#print axioms Entelia.Engine.Semantics.keep_respond
#print axioms Entelia.Engine.Semantics.a_T6_round
#print axioms Entelia.Engine.Semantics.a_T6_round_act
#print axioms Entelia.Engine.Semantics.DelOK.mono
#print axioms Entelia.Engine.Semantics.assoc_keep
#print axioms Entelia.Engine.Semantics.assoc_trace
#print axioms Entelia.Engine.Semantics.assoc_once
#print axioms Entelia.Engine.Semantics.tp_change
#print axioms Entelia.Engine.Semantics.assocAdm_keep
#print axioms Entelia.Engine.Semantics.assoc_adm_trace
#print axioms Entelia.Engine.Semantics.assoc_adm_mem
#print axioms Entelia.Engine.Semantics.noOmegaAtt_keep
#print axioms Entelia.Engine.Semantics.no_omega_att
#print axioms Entelia.Engine.Semantics.a_T7
#print axioms Entelia.Engine.Semantics.TP.commit_user
#print axioms Entelia.Engine.Semantics.a_Users_iso
#print axioms Entelia.Engine.Semantics.restore_auth
#print axioms Entelia.Engine.Semantics.close_auth
#print axioms Entelia.Engine.Semantics.a_Users_out
#print axioms Entelia.Engine.Semantics.simpleWorker_contract
#print axioms Entelia.Engine.Semantics.simpleWorker_conforming
#print axioms Entelia.Engine.Semantics.TI.step
#print axioms Entelia.Engine.Semantics.TI.trace
#print axioms Entelia.Engine.Semantics.trace_of_mem
#print axioms Entelia.Engine.Semantics.a_Trusted
#print axioms Entelia.Engine.Semantics.a_T2_trusted
#print axioms Entelia.Engine.Semantics.a_T2_valid_trusted
#print axioms Entelia.Engine.Semantics.USent.mono
#print axioms Entelia.Engine.Semantics.OpRead.mono
#print axioms Entelia.Engine.Semantics.Steps.trans
#print axioms Entelia.Engine.Semantics.Steps.trace
#print axioms Entelia.Engine.Semantics.eng_local
#print axioms Entelia.Engine.Semantics.eng_act
#print axioms Entelia.Engine.Semantics.eng_handle
#print axioms Entelia.Engine.Semantics.eng_send
#print axioms Entelia.Engine.Semantics.eng_recv
#print axioms Entelia.Engine.Semantics.store_head
#print axioms Entelia.Engine.Semantics.wk_local
#print axioms Entelia.Engine.Semantics.wk_star
#print axioms Entelia.Engine.Semantics.wk_send
#print axioms Entelia.Engine.Semantics.wk_recv
#print axioms Entelia.Engine.Semantics.round_trip
#print axioms Entelia.Engine.Semantics.handle_resp
#print axioms Entelia.Engine.Semantics.handle_resp'
#print axioms Entelia.Engine.Semantics.onVal_commit
#print axioms Entelia.Engine.Semantics.onVal_reject
#print axioms Entelia.Engine.Semantics.readTx_apply
#print axioms Entelia.Engine.Semantics.txCommit_kst
#print axioms Entelia.Engine.Semantics.val_round
#print axioms Entelia.Engine.Semantics.start_exec
#print axioms Entelia.Engine.Semantics.headOK_trace
#print axioms Entelia.Engine.Semantics.a_T8
#print axioms Entelia.Engine.Semantics.TP.restore_inv
#print axioms Entelia.Engine.Semantics.a_T9
#print axioms Entelia.Engine.Semantics.chkOf_sound
#print axioms Entelia.Engine.Semantics.chkOf_complete
#print axioms Entelia.Engine.Semantics.ctxOf_spec
#print axioms Entelia.Engine.Semantics.ctxOf_complete
#print axioms Entelia.Engine.Semantics.ctxOf_omega
#print axioms Entelia.Engine.Semantics.epsOK_nil
#print axioms Entelia.Engine.Semantics.winOK_nil
