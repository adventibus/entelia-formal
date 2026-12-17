/-
  Entelia Atomic Execution Model — A concrete run (stage concrete run, `spec/execution.md` the Lean
  formalization)

  `U = E = C = ℕ`, `ℓ` = increment. One executor `0` with data `10` and no channel.
  1. `0` spawns `1`, duplicates the connection, computes and writes: one execution.
  2. `1` reads, then transfers an endpoint of channel `1` back to `0`.
  3. `0` closes channel `1` and spawns `2` on a new channel with the reused name `1`.
  4. Restore to the first two records (generation `1`).
  5. `0` closes channel `1` and spawns `3` on a new channel named `1` again.
  6. `1` gives up its last endpoint and leaves.
  7. `3` finds nothing to do and commits the empty execution on its context (executability).
  8. `0` writes `2` toward `3`.
  The run is `EMReachable` and every state is `Valid_E` (validity of reachable states). The channel name `1`
  carries three different identities, and the discarded one is never resolved again.
-/

import Entelia.Execution.Proofs.Worker

namespace Entelia.Execution.Run

open Entelia.Foundation Entelia.Execution

/-- `ℓ`: increment. -/
def inc (d d' : Nat) : Prop := d' = d + 1

/-- No channels. -/
def g0 : SharedState Nat Nat Nat where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def M0 : RawState4 Nat Nat Nat := (g0, FinMap.single 0 10)

theorem valid_M0 : Valid4 M0 := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def w1 : List (GlobalStep Nat Nat Nat) :=
  [.spawn 0 1 4 0 .pos, .duplicate 0 1 ⟨0, .pos⟩ 1 .pos, .compute 0 11, .write ⟨0, .pos⟩ 6 5]
def k1 : EMState Nat Nat Nat := ⟨applyPath M0 w1, [⟨0, .initial 0, w1, none⟩], 0⟩

def w2 : List (GlobalStep Nat Nat Nat) := [.read ⟨0, .pos⟩ 0 5, .transfer ⟨1, .neg⟩ ⟨0, .neg⟩ 0]
def k2 : EMState Nat Nat Nat := ⟨applyPath k1.M w2, k1.J ++ [⟨0, .allocated 0 1 1, w2, none⟩], 0⟩

def w3 : List (GlobalStep Nat Nat Nat) := [.close 1, .spawn 0 2 1 1 .neg]
def k3 : EMState Nat Nat Nat := ⟨applyPath k2.M w3, k2.J ++ [⟨0, .initial 0, w3, none⟩], 0⟩

def k4 : EMState Nat Nat Nat := ⟨replay M0 (k3.J.take 2), k3.J.take 2, 1⟩

def w5 : List (GlobalStep Nat Nat Nat) := [.close 1, .spawn 0 3 0 1 .neg]
def k5 : EMState Nat Nat Nat := ⟨applyPath k4.M w5, k4.J ++ [⟨1, .initial 0, w5, none⟩], 1⟩

def w6 : List (GlobalStep Nat Nat Nat) := [.transfer ⟨0, .neg⟩ ⟨0, .neg⟩ 0, .terminate 1]
def k6 : EMState Nat Nat Nat := ⟨applyPath k5.M w6, k5.J ++ [⟨1, .allocated 0 1 1, w6, none⟩], 1⟩

theorem commit1 : Commit inc M0 (init M0) 0 w1 k1 := by
  refine ⟨.initial 0, ⟨by simp [w1], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨6, rfl, by decide, by decide⟩, rfl, ?_⟩
  refine ⟨⟨by decide, rfl, rfl, by decide⟩, rfl, ?_⟩
  refine ⟨⟨10, rfl, rfl⟩, rfl, ?_⟩
  exact ⟨⟨by decide, rfl⟩, rfl, trivial⟩

theorem commit2 : Commit inc M0 k1 1 w2 k2 := by
  refine ⟨.allocated 0 1 1, ⟨by simp [w2], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨by decide, rfl, 4, rfl⟩, rfl, ?_⟩
  exact ⟨⟨by decide, by decide, rfl, rfl⟩, rfl, trivial⟩

theorem commit3 : Commit inc M0 k2 0 w3 k3 := by
  refine ⟨.initial 0, ⟨by simp [w3], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨by decide, rfl, rfl, rfl⟩, rfl, ?_⟩
  exact ⟨⟨5, rfl, by decide, by decide⟩, rfl, trivial⟩

theorem restore4 : Restore M0 k3 2 k4 := ⟨by decide, rfl⟩

theorem commit5 : Commit inc M0 k4 0 w5 k5 := by
  refine ⟨.initial 0, ⟨by simp [w5], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨by decide, rfl, rfl, rfl⟩, rfl, ?_⟩
  exact ⟨⟨6, rfl, by decide, by decide⟩, rfl, trivial⟩

/-- After the transfer, `1` owns no endpoint. -/
theorem owns_none : (apply k5.M (.transfer ⟨0, .neg⟩ ⟨0, .neg⟩ 0)).1.ownedEndpoints 1 = ∅ := by
  apply FinSet.ext
  intro p
  simp only [SharedState.mem_ownedEndpoints_iff, FinSet.not_mem_empty, iff_false]
  rintro ⟨hp, ho⟩
  obtain ⟨c, s⟩ := p
  have hc : c = 0 ∨ c = 1 := by
    have hk4 : k4.M = applyPath (applyPath M0 w1) w2 := rfl
    have h := hp
    simp only [k5, hk4, w5, w1, w2, applyPath, mem_L_apply] at h
    simp only [M0, g0, FinSet.not_mem_empty] at h
    rcases h with h | ⟨_, h | h | h⟩
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h
    · exact h.elim
  rcases hc with rfl | rfl <;> cases s
  · change (0 : Nat) = 1 at ho; cases ho
  · change (0 : Nat) = 1 at ho; cases ho
  · change (3 : Nat) = 1 at ho; cases ho
  · change (0 : Nat) = 1 at ho; cases ho

theorem commit6 : Commit inc M0 k5 1 w6 k6 := by
  refine ⟨.allocated 0 1 1, ⟨by simp [w6], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨by decide, by decide, rfl, rfl⟩, rfl, ?_⟩
  exact ⟨⟨by decide, owns_none⟩, rfl, trivial⟩

/-- The run: commits, a restore, commits. -/
theorem run : (em inc M0).Steps (init M0) k6 :=
  .step (Or.inl ⟨0, w1, commit1⟩) <| .step (Or.inl ⟨1, w2, commit2⟩) <|
  .step (Or.inl ⟨0, w3, commit3⟩) <| .step (Or.inr (Or.inr ⟨2, restore4⟩)) <|
  .step (Or.inl ⟨0, w5, commit5⟩) <| .single (Or.inl ⟨1, w6, commit6⟩)

/-- Every state of the run is valid (validity of reachable states, non-vacuously). -/
theorem run_valid : ValidE inc M0 k6 := reachable_valid valid_M0 k6 run

/-- The name `1` denotes three different channels, with three identities: the first
    channel's (record 1, step 2), the discarded record 3's, and the record 3 of generation 1. -/
theorem name_reuse :
    (identities M0 k1.J).channel 1 = some (.allocated 0 1 2) ∧
    (identities M0 k3.J).channel 1 = some (.allocated 0 3 2) ∧
    (identities M0 k5.J).channel 1 = some (.allocated 1 3 2) := by
  refine ⟨rfl, rfl, rfl⟩

/-- After the restore, the discarded identity resolves to nothing; record 3 now has
    generation `1`, so `at(0, 3, 2)` cannot denote its allocation (identity safety). -/
theorem discarded_unresolved : ∀ e, (identities M0 k6.J).channel e ≠ some (.allocated 0 3 2) := by
  intro e h
  obtain ⟨j, hj, hg, _⟩ := identities_channel_allocated h
  have : j.generation = 1 := by
    simp [k6, k5, k4, k3, k2] at hj
    rw [← hj]
  omega

/-- Executor identities at the end: `0` from genesis, `1` has left, `3` from record 3 of
    generation 1, and `2` never lived in this history. -/
theorem final_identities :
    (identities M0 k6.J).executor 0 = some (.initial 0) ∧ (identities M0 k6.J).executor 1 = none ∧
    (identities M0 k6.J).executor 3 = some (.allocated 1 3 2) ∧ (identities M0 k6.J).executor 2 = none := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## Worker semantics: an empty execution, then a change by another executor -/

/-- The context of `3` at `k6`: data `0`, endpoint `1⁺`, nothing incoming. -/
def V3 : Context Nat Nat := ⟨0, k6.M.1.ownedEndpoints 3, incomingPayloads k6.M.1 3⟩

def k7 : EMState Nat Nat Nat := ⟨k6.M, k6.J ++ [⟨1, .allocated 1 3 2, [], some V3⟩], 1⟩

def w8 : List (GlobalStep Nat Nat Nat) := [.write ⟨1, .neg⟩ 4 2]
def k8 : EMState Nat Nat Nat := ⟨applyPath k7.M w8, k7.J ++ [⟨1, .initial 0, w8, none⟩], 1⟩

theorem emptyCommit7 : EmptyCommit M0 k6 3 V3 k7 := ⟨.allocated 1 3 2, by decide, rfl, rfl, rfl, rfl⟩

theorem commit8 : Commit inc M0 k7 0 w8 k8 := by
  refine ⟨.initial 0, ⟨by simp [w8], ?_, rfl⟩, rfl, rfl, rfl⟩
  exact ⟨⟨by decide, rfl⟩, rfl, trivial⟩

/-- The extended run, with an empty commit, is `EMReachable` and valid. -/
theorem run8 : EMReachable inc M0 k8 :=
  run.trans (.step (Or.inr (Or.inl ⟨3, V3, emptyCommit7⟩)) (.single (Or.inl ⟨0, w8, commit8⟩)))

theorem run8_valid : ValidE inc M0 k8 := reachable_valid valid_M0 k8 run8

/-- Before its empty commit, `3` is executable: it has no record. -/
theorem executable6 : Executable M0 k6 3 :=
  ⟨.allocated 1 3 2, by decide, rfl, fun V h => by
    have : lastDeclaredContext (.allocated 1 3 2) k6.J = (none : Option (Context Nat Nat)) := rfl
    rw [this] at h; cases h⟩

/-- After it, `3` is not executable: its context is the declared one (executability after a commit). -/
theorem not_executable7 : ¬ Executable M0 k7 3 := fun h =>
  ((executable_after_empty_commit (M0 := M0) k6 k7 3 V3 emptyCommit7).1 h) rfl

/-- After `0` writes to it, `3` is executable again: its incoming payload is `2`, not `0`. -/
theorem executable8 : Executable M0 k8 3 := by
  refine ⟨.allocated 1 3 2, by decide, rfl, fun V h hc => ?_⟩
  have hl : lastDeclaredContext (.allocated 1 3 2) k8.J = some V3 := rfl
  rw [hl] at h; cases h
  have h1 := congrArg (Option.map fun v : Context Nat Nat => v.incoming.lookup ⟨1, .pos⟩) hc
  have h2 : Option.map (fun v : Context Nat Nat => v.incoming.lookup ⟨1, .pos⟩)
      (context k8.M 3) = some (some 2) := by decide
  have h3 : Option.map (fun v : Context Nat Nat => v.incoming.lookup ⟨1, .pos⟩)
      (some V3) = some (some 0) := by decide
  rw [h2, h3] at h1; cases h1

end Entelia.Execution.Run
