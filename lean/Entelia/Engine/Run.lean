/-
  Entelia Engine — A concrete run (stage E-L5, `spec/engine.md` E10)

  `U = E = W = X = ℕ`; payloads in `C = (ℕ, max, 0)`, which is not cancellative; `ℓ` is
  increment. Executors `0` (data `5`) and `1` (data `7`) are joined by channel `0`:
  `0⁺` is `0`'s, `0⁻` is `1`'s.
  1. Worker `0` acquires `0` (right `0`); worker `1` acquires `1` (right `1`). Both hold
     their rights at once.
  2. Right `1` commits a write of `3` on `0⁻`: an arrival at `0`'s endpoint `0⁺`.
  3. Right `0` commits a read of `0` from `0⁺` and a compute. Its view saw nothing; the
     read keeps the arrival exactly (residual `0 + 3`), although `0 + 3 = 3 + 3`.
  4. Right `1` is revoked; its stale proposal is rejected.
  5. Right `0` commits again (number `1`): a write and a spawn of child `2` on a channel
     named `5` locally and `1` actually; the updated view knows it as `1`. Its retried first
     proposal is rejected.
  6. Right `0` is released. The child acquires, transfers its endpoint to `0` and
     terminates; the terminating commit ends its right.
  7. A restore ends every right.
-/

import Entelia.Engine.Proofs.Transport

namespace Entelia.Engine.Run

open Entelia.Foundation Entelia.Kernel Entelia.Engine

/-- `(ℕ, max, 0)`. -/
def MaxNat : Type := Nat

instance : DecidableEq MaxNat := inferInstanceAs (DecidableEq Nat)

instance (n : Nat) : OfNat MaxNat n := ⟨(n : Nat)⟩

instance : CommMonoid MaxNat where
  zero := (0 : Nat)
  add a b := Nat.max a b
  add_zero a := Nat.max_zero a
  zero_add a := Nat.zero_max a
  add_comm a b := Nat.max_comm a b
  add_assoc a b c := Nat.max_assoc a b c

/-- `C` is not cancellative: `0 + 3 = 3 + 3` with `0 ≠ 3`. -/
theorem not_cancellative : (0 : MaxNat) + 3 = (3 : MaxNat) + 3 ∧ (0 : MaxNat) ≠ 3 := by
  refine ⟨rfl, by decide⟩

/-- `ℓ`: increment. -/
def ℓ (d d' : MaxNat) : Prop := @Eq Nat d' (Nat.succ d)

def g0 : SharedState Nat Nat MaxNat where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def M0 : RawState4 Nat Nat MaxNat :=
  (g0.addChannelOrient .pos 0 0 1, (FinMap.single 0 5).insert 1 7)

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

abbrev S := EState Nat Nat Nat Nat MaxNat

def cre0 : Cre Nat := .gen 0
def cre1 : Cre Nat := .gen 1

def k0 : KState Nat Nat MaxNat := init M0
def s0 : S := einit M0

/-! ### 1. Two acquires -/

def Λ0 : LView Nat MaxNat := observe k0 0
def Λ1 : LView Nat MaxNat := observe k0 1

def s1 : S :=
  { s0 with right := setAt s0.right cre0 (some ⟨0, 0, 0, Λ0, 0⟩),
            issued := fun y => s0.issued y ∨ y = 0 }
def s2 : S :=
  { s1 with right := setAt s1.right cre1 (some ⟨1, 1, 0, Λ1, 0⟩),
            issued := fun y => s1.issued y ∨ y = 1 }

theorem step1 : EStepL ℓ M0 s0 (.acquire cre0 0 0) s1 :=
  EStepL.acquire (a := 0) rfl rfl (fun h => h)

theorem step2 : EStepL ℓ M0 s1 (.acquire cre1 1 1) s2 :=
  EStepL.acquire (a := 1) rfl rfl (by rintro (h | h) <;> cases h)

/-- Both rights are held at once. -/
theorem both_held : s2.right cre0 = some ⟨0, 0, 0, Λ0, 0⟩ ∧ s2.right cre1 = some ⟨1, 1, 0, Λ1, 0⟩ :=
  ⟨rfl, rfl⟩

/-- `UpdR` with the identity renaming. -/
theorem updR_id (Λ : LView Nat MaxNat) : UpdR id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, rn_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, rn_id]; exact h⟩,
    fun r0 _ => by rw [rn_id]⟩

/-! ### 2. Right `1` writes `3` on `0⁻` -/

def lw1 : List (LStep Nat MaxNat) := [.write ⟨0, .neg⟩ 7 3]
def Λ1' : LView Nat MaxNat :=
  { Λ1 with priv := 7, inc := setAt Λ1.inc (⟨0, .neg⟩ : Ref Nat).dual (Λ1.inc ⟨0, .pos⟩ + 3) }
def t1 : List (TStep Nat Nat MaxNat) := [.write ⟨0, .neg⟩ 7 3]
def k1 : KState Nat Nat MaxNat := ⟨applyPath k0.M t1, [⟨0, cre1, t1⟩], 0⟩
def s3 : S := { s2 with k := k1, right := setAt s2.right cre1 (some ⟨1, 1, 1, Λ1', 0⟩) }

theorem lexec1 : LExec ℓ Λ1 lw1 (some Λ1') := ⟨by simp [lw1], ⟨rfl, rfl⟩, rfl⟩

theorem exec1 : Exec ℓ k0.M 1 t1 (applyPath k0.M t1) :=
  ⟨by simp [t1], ⟨⟨by decide, rfl⟩, rfl, trivial⟩, rfl⟩

theorem step3 : EStepL ℓ M0 s2 (.commit cre1 1 1 0 lw1) s3 :=
  EStepL.commit (a := 1) (ρ := id) (t := t1) (r := some Λ1') rfl rfl lexec1
    ⟨⟨rfl, rfl⟩, exec1⟩ ⟨cre1, exec1, rfl, rfl, rfl⟩ ⟨Λ1', updR_id _, rfl⟩

/-! ### 3. Right `0` reads from `0⁺` and computes -/

def lw0a : List (LStep Nat MaxNat) := [.read ⟨0, .pos⟩ 0 0, .comp 6]
def Λ0' : LView Nat MaxNat := { Λ0 with priv := 6, inc := setAt Λ0.inc ⟨0, .pos⟩ 0 }
def t0a : List (TStep Nat Nat MaxNat) := [.read ⟨0, .neg⟩ 3 0, .comp 0 6]
def k2 : KState Nat Nat MaxNat := ⟨applyPath k1.M t0a, k1.J ++ [⟨0, cre0, t0a⟩], 0⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right cre0 (some ⟨0, 0, 1, Λ0', 0⟩) }

/-- The arrival recorded for `0⁺` in the view of right `0` is `3`. -/
theorem arr_3 : Arr k1.J 0 cre0 (ids M0 k1.J).chan ⟨0, .pos⟩ = 3 := by decide

theorem lexec0a : LExec ℓ Λ0 lw0a (some Λ0') := by
  refine ⟨by simp [lw0a], ⟨rfl, by decide⟩, ?_⟩
  exact ⟨rfl, rfl⟩

theorem exec0a : Exec ℓ k1.M 0 t0a (applyPath k1.M t0a) := by
  refine ⟨by simp [t0a], ⟨⟨by decide, rfl, 5, rfl⟩, rfl, ?_⟩, rfl⟩
  exact ⟨⟨5, rfl, rfl⟩, rfl, trivial⟩

theorem step4 : EStepL ℓ M0 s3 (.commit cre0 0 0 0 lw0a) s4 :=
  EStepL.commit (a := 0) (ρ := id) (t := t0a) (r := some Λ0') rfl rfl lexec0a
    ⟨⟨by
        show TStep.read ⟨0, .neg⟩ 3 0 =
          TStep.read ⟨0, .neg⟩ (0 + Arr k1.J 0 cre0 (ids M0 k1.J).chan ⟨0, .pos⟩) 0
        rw [arr_3]; rfl, rfl, rfl⟩, exec0a⟩ ⟨cre0, exec0a, rfl, rfl, rfl⟩ ⟨Λ0', updR_id _, rfl⟩

/-- The arrival is kept exactly: the view of right `0` holds `0` on `0⁺`, the actual
    payload is `3`, the recorded arrival. -/
theorem arrival_kept :
    Λ0'.inc ⟨0, .pos⟩ = 0 ∧ payloadOf k2.M ⟨0, .neg⟩ = some 3 ∧
    Arr k2.J 0 cre0 (ids M0 k2.J).chan ⟨0, .pos⟩ = 3 := by
  refine ⟨rfl, by decide, by decide⟩

/-! ### 4. Right `1` is revoked; its stale proposal is rejected -/

def s5 : S := { s4 with right := setAt s4.right cre1 none }

theorem step5 : EStepL ℓ M0 s4 (.revoke cre1) s5 := EStepL.revoke

theorem stale_rejected (lw : List (LStep Nat MaxNat)) (s' : S) :
    ¬ EStepL ℓ M0 s5 (.commit cre1 1 1 1 lw) s' := by
  intro h; cases h with
  | commit hR =>
    have : s5.right cre1 = none := rfl
    rw [this] at hR; cases hR

/-! ### 5. Right `0` commits a write and a spawn; the new channel is renamed -/

/-- The local name `5` is allocated; the actual fresh name is `1`, and the child is `2`. -/
def lw0b : List (LStep Nat MaxNat) := [.write ⟨0, .pos⟩ 6 2, .spawn 4 5 .pos]
def Λ0w : LView Nat MaxNat :=
  { Λ0' with priv := 6, inc := setAt Λ0'.inc (⟨0, .pos⟩ : Ref Nat).dual (Λ0'.inc ⟨0, .neg⟩ + 2) }
def Λ0b : LView Nat MaxNat :=
  { Λ0w with owned := fun r => Λ0w.owned r ∨ r = ⟨5, .pos⟩, inc := setAt Λ0w.inc ⟨5, .pos⟩ 0 }
def t0b : List (TStep Nat Nat MaxNat) := [.write ⟨0, .pos⟩ 6 2, .spawn 0 2 4 1 .pos]
def ρb : Nat → Nat := setAt id 5 1
/-- A left inverse of `ρb` on the known channels. -/
def τb : Nat → Nat := setAt id 1 5
/-- The view after the commit: the endpoints renamed by `ρb`. -/
def Λ0b'' : LView Nat MaxNat :=
  ⟨Λ0b.priv, fun r => ∃ r0, Λ0b.owned r0 ∧ rn ρb r0 = r, fun r => Λ0b.inc (rn τb r)⟩
def k3 : KState Nat Nat MaxNat := ⟨applyPath k2.M t0b, k2.J ++ [⟨0, cre0, t0b⟩], 0⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right cre0 (some ⟨0, 0, 2, Λ0b'', 0⟩) }

/-- The only channel at the start is `0`. -/
theorem chan_k0 {c : Nat} (h : c ∈ k0.M.1.L) : c = 0 := by
  simp only [k0, init, M0, SharedState.addChannelOrient, SharedState.addChannel, g0] at h
  simpa using h

theorem lexec0b : LExec ℓ Λ0' lw0b (some Λ0b) := by
  refine ⟨by simp [lw0b], ⟨rfl, rfl⟩, ⟨⟨6, rfl⟩, ?_⟩, rfl⟩
  rintro ⟨s, h⟩
  have := chan_k0 (ownerOf_isSome.1 (by rw [show ownerOf k0.M ⟨5, s⟩ = some 0 from h]; rfl))
  cases this

theorem exec0b : Exec ℓ k2.M 0 t0b (applyPath k2.M t0b) := by
  refine ⟨by simp [t0b], ⟨⟨by decide, rfl⟩, rfl, ?_⟩, rfl⟩
  exact ⟨⟨6, rfl, by decide, by decide⟩, rfl, trivial⟩

theorem updR_b : UpdR ρb Λ0b Λ0b'' := by
  refine ⟨rfl, fun _ => Iff.rfl, fun r0 hr0 => ?_⟩
  show Λ0b.inc (rn τb (rn ρb r0)) = Λ0b.inc r0
  rcases hr0 with hr0 | rfl
  · have hc := chan_k0 (ownerOf_isSome.1 (by rw [show ownerOf k0.M r0 = some 0 from hr0]; rfl))
    obtain ⟨c, s⟩ := r0; simp only at hc; subst hc; rfl
  · rfl

theorem step6 : EStepL ℓ M0 s5 (.commit cre0 0 0 1 lw0b) s6 :=
  EStepL.commit (a := 0) (ρ := ρb) (t := t0b) (r := some Λ0b) rfl rfl lexec0b
    ⟨⟨rfl, 2, 1, rfl, rfl⟩, exec0b⟩ ⟨cre0, exec0b, rfl, rfl, rfl⟩ ⟨Λ0b'', updR_b, rfl⟩

/-- The renaming is not the identity: the local endpoint `5⁺` is the actual `1⁺`, which is
    `0`'s, and the updated view knows it under its actual name. -/
theorem renamed :
    rn ρb ⟨5, .pos⟩ = ⟨1, .pos⟩ ∧ ownerOf k3.M ⟨1, .pos⟩ = some 0 ∧ Λ0b''.owned ⟨1, .pos⟩ :=
  ⟨rfl, by decide, ⟨⟨5, .pos⟩, Or.inr rfl, rfl⟩⟩

theorem retried_rejected (s' : S) : ¬ EStepL ℓ M0 s6 (.commit cre0 0 0 0 lw0a) s' := by
  intro h; cases h with
  | commit hR =>
    have : s6.right cre0 = some ⟨0, 0, 2, Λ0b'', 0⟩ := rfl
    rw [this] at hR; cases hR

/-! ### 6. Right `0` is released; the child acquires, gives its endpoint away and ends -/

def s7 : S := { s6 with right := setAt s6.right cre0 none }

theorem step7 : EStepL ℓ M0 s6 (.release cre0 0 0) s7 := EStepL.release rfl

def cre2 : Cre Nat := .alloc 0 3 2
def Λ2 : LView Nat MaxNat := observe k3 2
def s8 : S :=
  { s7 with right := setAt s7.right cre2 (some ⟨2, 2, 0, Λ2, 3⟩),
            issued := fun y => s7.issued y ∨ y = 2 }

theorem step8 : EStepL ℓ M0 s7 (.acquire cre2 2 2) s8 :=
  EStepL.acquire (a := 2) rfl (by decide) (by rintro ((h | h) | h) <;> cases h)

/-- The channels after the spawn are `0` and `1`. -/
theorem chan_k3 {c : Nat} (h : c ∈ k3.M.1.L) : c = 0 ∨ c = 1 := by
  have hk : k3.M = applyPath (applyPath (applyPath k0.M t1) t0a) t0b := rfl
  rw [hk] at h
  simp only [t1, t0a, t0b, applyPath, mem_L_apply] at h
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl (chan_k0 h)

/-- `2`'s only endpoint is `1⁻`. -/
theorem own2 {r : Ref Nat} (h : ownerOf k3.M r = some 2) : r = ⟨1, .neg⟩ := by
  obtain ⟨c, s⟩ := r
  have hc := chan_k3 (ownerOf_isSome.1 (by rw [h]; rfl))
  rcases hc with rfl | rfl <;> cases s
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

def lw2 : List (LStep Nat MaxNat) := [.xfer ⟨1, .neg⟩ ⟨1, .neg⟩, .term]
def t2 : List (TStep Nat Nat MaxNat) := [.xfer ⟨1, .neg⟩ ⟨1, .neg⟩ 0, .rede 2]
def k4 : KState Nat Nat MaxNat := ⟨applyPath k3.M t2, k3.J ++ [⟨0, cre2, t2⟩], 0⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right cre2 none }

theorem lexec2 : LExec ℓ Λ2 lw2 none := by
  refine ⟨by simp [lw2], ⟨(by decide : ownerOf k3.M ⟨1, .neg⟩ = some 2),
    (by decide : ownerOf k3.M ⟨1, .neg⟩ = some 2), (by decide : ownerOf k3.M ⟨1, .pos⟩ ≠ some 2)⟩,
    fun r ⟨hr, hne⟩ => hne (own2 hr), rfl, rfl⟩

/-- After the transfer, `2` owns nothing. -/
theorem owns_none2 : (apply k3.M (.xfer ⟨1, .neg⟩ ⟨1, .neg⟩ 0)).1.ownedRefs 2 = ∅ := by
  apply FinSet.ext
  intro p
  simp only [SharedState.mem_ownedRefs_iff, FinSet.not_mem_empty, iff_false]
  rintro ⟨hp, ho⟩
  have ho' : ownerOf (apply k3.M (.xfer ⟨1, .neg⟩ ⟨1, .neg⟩ 0)) p = some 2 := by
    rw [ownerOf_eq_some]; exact ⟨hp, ho⟩
  have hL : (1 : Nat) ∈ k3.M.1.L := by decide
  have hk : apply k3.M (.xfer ⟨1, .neg⟩ ⟨1, .neg⟩ 0) =
      (k3.M.1.reassign ⟨⟨1, .neg⟩, hL⟩ 0, k3.M.2) := by
    simp only [apply, hL, ↓reduceDIte]
  rw [hk, ownerOf_reassign] at ho'
  split at ho'
  · cases ho'
  · next hne => exact hne (own2 ho')

theorem exec2 : Exec ℓ k3.M 2 t2 (applyPath k3.M t2) := by
  refine ⟨by simp [t2], ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide, ?_⟩, rfl⟩
  exact ⟨⟨by decide, owns_none2⟩, rfl, trivial⟩

/-- A terminating commit ends the right. -/
theorem step9 : EStepL ℓ M0 s8 (.commit cre2 2 2 0 lw2) s9 :=
  EStepL.commit (a := 2) (ρ := id) (t := t2) (r := none) rfl (by decide) lexec2
    ⟨⟨0, rfl, rfl, rfl⟩, exec2⟩ ⟨cre2, exec2, by decide, rfl, rfl⟩ rfl

theorem term_ends : s9.right cre2 = none := rfl

/-! ### 7. A restore ends every right -/

def k5 : KState Nat Nat MaxNat := ⟨replay M0 (k4.J.take 1), k4.J.take 1, 1⟩
def s10 : S := { k := k5, right := fun _ => none, issued := s9.issued }

theorem step10 : EStepL ℓ M0 s9 (.restore 1) s10 := EStepL.restore ⟨by decide, rfl⟩

/-- The run. -/
theorem run : ReachE ℓ M0 s10 :=
  .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .step ⟨_, step3⟩ <| .step ⟨_, step4⟩ <|
  .step ⟨_, step5⟩ <| .step ⟨_, step6⟩ <| .step ⟨_, step7⟩ <| .step ⟨_, step8⟩ <|
  .step ⟨_, step9⟩ <| .single ⟨_, step10⟩

/-- Every right ends at the restore. -/
theorem restore_ends : ∀ cre, s10.right cre = none := fun _ => rfl

/-- Right `0`'s renamed view is related to the reachable state after its second commit, with
    its observation position (E-4, non-vacuously). -/
theorem held_related : Rel M0 Λ0b'' 0 k3 cre0 := by
  have h6 : ReachE ℓ M0 s6 :=
    .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .step ⟨_, step3⟩ <| .step ⟨_, step4⟩ <|
    .step ⟨_, step5⟩ <| .single ⟨_, step6⟩
  exact (e_4 (ℓ := ℓ) (M0 := M0) valid_M0 s6 h6 cre0 ⟨0, 0, 2, Λ0b'', 0⟩ rfl).2

end Entelia.Engine.Run
