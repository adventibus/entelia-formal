/-
  Entelia JEM — A concrete run (stage J-L5, `spec/journaled.md` J10)

  `U = E = C = ℕ`, `ℓ` = increment. One executor `0` with data `10` and no channel.
  1. `0` spawns `1`, duplicates the connection, computes and writes: one execution.
  2. `1` reads, then transfers an endpoint of channel `1` back to `0`.
  3. `0` closes channel `1` and spawns `2` on a new channel with the reused name `1`.
  4. Restore to the first two records (generation `1`).
  5. `0` closes channel `1` and spawns `3` on a new channel named `1` again.
  6. `1` gives up its last endpoint and leaves.
  The run is `Reach`-able and every state is `Valid_K` (J-S2). The channel name `1` carries
  three different references, and the discarded one is never resolved again.
-/

import Entelia.Journaled.Proofs.Prov

namespace Entelia.Journaled.Run

open Entelia.Foundation Entelia.Journaled

/-- `ℓ`: increment. -/
def inc (d d' : Nat) : Prop := d' = d + 1

/-- No channels. -/
def g0 : SharedState Nat Nat Nat where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def M0 : RawState4 Nat Nat Nat := (g0, FinMap.single 0 10)

theorem valid_M0 : Valid4 M0 := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def w1 : List (TStep Nat Nat Nat) :=
  [.spawn 0 1 4 0 .pos, .dup 0 1 ⟨0, .pos⟩ 1 .pos, .comp 0 11, .write ⟨0, .pos⟩ 6 5]
def k1 : JState Nat Nat Nat := ⟨applyPath M0 w1, [⟨0, .gen 0, w1⟩], 0⟩

def w2 : List (TStep Nat Nat Nat) := [.read ⟨0, .pos⟩ 0 5, .xfer ⟨1, .neg⟩ ⟨0, .neg⟩ 0]
def k2 : JState Nat Nat Nat := ⟨applyPath k1.M w2, k1.J ++ [⟨0, .alloc 0 1 1, w2⟩], 0⟩

def w3 : List (TStep Nat Nat Nat) := [.redc 1, .spawn 0 2 1 1 .neg]
def k3 : JState Nat Nat Nat := ⟨applyPath k2.M w3, k2.J ++ [⟨0, .gen 0, w3⟩], 0⟩

def k4 : JState Nat Nat Nat := ⟨replay M0 (k3.J.take 2), k3.J.take 2, 1⟩

def w5 : List (TStep Nat Nat Nat) := [.redc 1, .spawn 0 3 0 1 .neg]
def k5 : JState Nat Nat Nat := ⟨applyPath k4.M w5, k4.J ++ [⟨1, .gen 0, w5⟩], 1⟩

def w6 : List (TStep Nat Nat Nat) := [.xfer ⟨0, .neg⟩ ⟨0, .neg⟩ 0, .rede 1]
def k6 : JState Nat Nat Nat := ⟨applyPath k5.M w6, k5.J ++ [⟨1, .alloc 0 1 1, w6⟩], 1⟩

theorem commit1 : Commit inc M0 (init M0) 0 w1 k1 := by
  refine ⟨.gen 0, ⟨by simp [w1], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨6, rfl, by decide, by decide⟩, rfl, ?_⟩
  refine ⟨⟨by decide, ⟨rfl, rfl, by decide⟩, by decide⟩, rfl, ?_⟩
  refine ⟨⟨10, rfl, rfl⟩, rfl, ?_⟩
  exact ⟨⟨by decide, rfl⟩, rfl, trivial⟩

theorem commit2 : Commit inc M0 k1 1 w2 k2 := by
  refine ⟨.alloc 0 1 1, ⟨by simp [w2], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨by decide, rfl, 4, rfl⟩, rfl, ?_⟩
  exact ⟨⟨by decide, by decide, rfl, rfl, by decide⟩, rfl, trivial⟩

theorem commit3 : Commit inc M0 k2 0 w3 k3 := by
  refine ⟨.gen 0, ⟨by simp [w3], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨by decide, rfl, rfl, rfl⟩, rfl, ?_⟩
  exact ⟨⟨5, rfl, by decide, by decide⟩, rfl, trivial⟩

theorem restore4 : Restore M0 k3 2 k4 := ⟨by decide, rfl⟩

theorem commit5 : Commit inc M0 k4 0 w5 k5 := by
  refine ⟨.gen 0, ⟨by simp [w5], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨by decide, rfl, rfl, rfl⟩, rfl, ?_⟩
  exact ⟨⟨6, rfl, by decide, by decide⟩, rfl, trivial⟩

/-- After the transfer, `1` owns no endpoint. -/
theorem owns_none : (apply k5.M (.xfer ⟨0, .neg⟩ ⟨0, .neg⟩ 0)).1.ownedRefs 1 = ∅ := by
  apply FinSet.ext
  intro p
  simp only [SharedState.mem_ownedRefs_iff, FinSet.not_mem_empty, iff_false]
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
  refine ⟨.alloc 0 1 1, ⟨by simp [w6], ?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨⟨by decide, by decide, rfl, rfl, by decide⟩, rfl, ?_⟩
  exact ⟨⟨by decide, owns_none⟩, rfl, trivial⟩

/-- The run: commits, a restore, commits. -/
theorem run : (journaled inc M0).Steps (init M0) k6 :=
  .step (Or.inl ⟨0, w1, commit1⟩) <| .step (Or.inl ⟨1, w2, commit2⟩) <|
  .step (Or.inl ⟨0, w3, commit3⟩) <| .step (Or.inr ⟨2, restore4⟩) <|
  .step (Or.inl ⟨0, w5, commit5⟩) <| .single (Or.inl ⟨1, w6, commit6⟩)

/-- Every state of the run is valid (J-S2, non-vacuously). -/
theorem run_valid : ValidJ inc M0 k6 := j_S2 valid_M0 k6 run

/-- The name `1` denotes three different channels, with three references: the first
    channel's (record 1, step 2), the discarded record 3's, and the record 3 of generation 1. -/
theorem name_reuse :
    (ids M0 k1.J).chan 1 = some (.alloc 0 1 2) ∧
    (ids M0 k3.J).chan 1 = some (.alloc 0 3 2) ∧
    (ids M0 k5.J).chan 1 = some (.alloc 1 3 2) := by
  refine ⟨rfl, rfl, rfl⟩

/-- After the restore, the discarded reference resolves to nothing; record 3 now has
    generation `1`, so `at(0, 3, 2)` cannot denote its allocation (J-D3). -/
theorem discarded_unresolved : ∀ e, (ids M0 k6.J).chan e ≠ some (.alloc 0 3 2) := by
  intro e h
  obtain ⟨j, hj, hg, _⟩ := ids_chan_alloc h
  have : j.gen = 1 := by
    simp [k6, k5, k4, k3, k2] at hj
    rw [← hj]
  omega

/-- Executor identities at the end: `0` from genesis, `1` has left, `3` from record 3 of
    generation 1, and `2` never lived in this history. -/
theorem final_ids :
    (ids M0 k6.J).exec 0 = some (.gen 0) ∧ (ids M0 k6.J).exec 1 = none ∧
    (ids M0 k6.J).exec 3 = some (.alloc 1 3 2) ∧ (ids M0 k6.J).exec 2 = none := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end Entelia.Journaled.Run
