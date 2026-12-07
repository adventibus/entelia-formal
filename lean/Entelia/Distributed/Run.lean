/-
  Entelia DEM — A concrete run (stage D-L5, `spec/distributed.md` D10)

  `U = E = W = X = ℕ`; payloads in `C = (ℕ, max, 0)`, which is not cancellative; `ℓ` is
  increment. Executors `0` (data `5`), `1` (data `7`) and `3` (data `9`). Channel `0` joins
  `0` and `1`: `0⁺` is `0`'s, `0⁻` is `1`'s. Channel `1` joins `1` and `3`: `0` does not see it.
  1. Worker `1` acquires `1` (right `1`) and commits a write of `5` on `0⁻`.
  2. Worker `0` acquires `0` (right `0`) at position `1`: its view holds `5` on `0⁺`. Both
     rights are held at once.
  3. Right `1` commits again (number `1`), a write of `3` on `0⁻`. The payload stays
     `5 + 3 = 5`: it does not show the arrival.
  4. Right `0` commits a read of `5` from `0⁺` and a compute. Locally the residual is `0`;
     the realized read leaves `0 + 3`, the recorded arrival, kept exactly.
  5. Right `1` is revoked; its stale proposal is rejected.
  6. Right `0` commits again (number `1`): a write and a spawn of child `2` on a channel
     named `1` locally. `1` is a channel of the actual state, hidden from `0`; the realization
     takes the fresh `2`, and the updated view knows the new channel as `2`. Its retried
     first proposal is rejected.
  7. Right `0` is released. The child acquires; its view `{2⁻}` is not closed, so ending it
     is not a local execution under the right. It transfers its endpoint to `0`.
  8. Under the continued right no `term` is allowed. The child's right is released; a fresh
     right observes the closed (empty) view, where D-I holds, and its terminating commit
     ends the right.
  9. Right `0`, owning both ends of channel `2`, duplicates `2⁺` (the new peer end is its
     own) and transfers `0⁺` across `2⁺` to itself (`0⁺` stays): self-targets.
  10. Worker `3` acquires `3` and commits `()` with its view: `3` is no longer executable,
     and after the release no new execution of it is delegated.
  11. Worker `1` acquires; a restore ends both rights.
-/

import Entelia.Distributed.Proofs.Empty

namespace Entelia.Distributed.Run

open Entelia.Foundation Entelia.Execution Entelia.Distributed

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

/-- `C` is not cancellative: `5 + 0 = 5 + 3` with `0 ≠ 3`. -/
theorem not_cancellative : (5 : MaxNat) + 0 = (5 : MaxNat) + 3 ∧ (0 : MaxNat) ≠ 3 := by
  refine ⟨rfl, by decide⟩

/-- `ℓ`: increment. -/
def ℓ (d d' : MaxNat) : Prop := @Eq Nat d' (Nat.succ d)

def g0 : SharedState Nat Nat MaxNat where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def M0 : RawState4 Nat Nat MaxNat :=
  ((g0.addChannelOrient .pos 0 0 1).addChannelOrient .pos 1 1 3,
    ((FinMap.single 0 5).insert 1 7).insert 3 9)

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = 1 ∨ c = 0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl <;> cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

abbrev S := DState Nat Nat Nat Nat MaxNat

def cre0 : ExecutorIdentity Nat := .initial 0
def cre1 : ExecutorIdentity Nat := .initial 1
def cre3 : ExecutorIdentity Nat := .initial 3

def k0 : EMState Nat Nat MaxNat := init M0
def s0 : S := dinit M0

/-- `UpdR` with the identity renaming. -/
theorem updR_id (Λ : LView Nat MaxNat) : UpdR id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, rn_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, rn_id]; exact h⟩,
    fun r0 _ => by rw [rn_id]⟩

/-- An executor with no empty record is executable. -/
theorem exec_of {k : EMState Nat Nat MaxNat} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

/-! ### 1. Right `1` writes `5` on `0⁻` -/

def Λ1 : LView Nat MaxNat := observe k0 1
def s1 : S :=
  { s0 with right := setAt s0.right cre1 (some ⟨1, 1, 0, Λ1, 0⟩),
            issued := fun y => s0.issued y ∨ y = 1 }

theorem step1 : DStepL ℓ M0 s0 (.acquire cre1 1 1) s1 :=
  DStepL.acquire (a := 1) rfl rfl (exec_of (by decide) rfl rfl) (fun h => h)

def lw1a : List (LStep Nat MaxNat) := [.write ⟨0, .neg⟩ 7 5]
def Λ1a : LView Nat MaxNat :=
  { Λ1 with priv := 7, inc := setAt Λ1.inc (⟨0, .neg⟩ : Endpoint Nat).dual (Λ1.inc ⟨0, .pos⟩ + 5) }
def t1a : List (GlobalStep Nat Nat MaxNat) := [.write ⟨0, .neg⟩ 7 5]
def k1 : EMState Nat Nat MaxNat := ⟨applyPath k0.M t1a, [⟨0, cre1, t1a, none⟩], 0⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right cre1 (some ⟨1, 1, 1, Λ1a, 0⟩) }

theorem lexec1a : LExec ℓ Λ1 lw1a (some Λ1a) := ⟨by simp [lw1a], ⟨rfl, rfl⟩, rfl⟩

theorem exec1a : Execution ℓ k0.M 1 t1a (applyPath k0.M t1a) :=
  ⟨by simp [t1a], ⟨⟨by decide, rfl⟩, rfl, trivial⟩, rfl⟩

theorem step2 : DStepL ℓ M0 s1 (.commit cre1 1 1 0 lw1a) s2 :=
  DStepL.commit (a := 1) (ρ := id) (t := t1a) (r := some Λ1a) rfl rfl ⟨lexec1a, fun h => by simp [lw1a] at h⟩
    ⟨⟨rfl, rfl⟩, exec1a⟩ ⟨cre1, exec1a, rfl, rfl, rfl⟩ ⟨Λ1a, updR_id _, rfl⟩

/-! ### 2. Right `0` is acquired at position `1` -/

def Λ0 : LView Nat MaxNat := observe k1 0
def s3 : S :=
  { s2 with right := setAt s2.right cre0 (some ⟨0, 0, 0, Λ0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 0 }

theorem step3 : DStepL ℓ M0 s2 (.acquire cre0 0 0) s3 :=
  DStepL.acquire (a := 0) rfl (by decide) (exec_of (cre := cre0) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)

/-- Both rights are held at once; right `0` sees `5` on `0⁺`. -/
theorem both_held :
    s3.right cre0 = some ⟨0, 0, 0, Λ0, 1⟩ ∧ s3.right cre1 = some ⟨1, 1, 1, Λ1a, 0⟩ ∧
      Λ0.inc ⟨0, .pos⟩ = 5 :=
  ⟨rfl, rfl, by decide⟩

/-! ### 3. Right `1` writes `3` on `0⁻` -/

def lw1b : List (LStep Nat MaxNat) := [.write ⟨0, .neg⟩ 7 3]
def Λ1b : LView Nat MaxNat :=
  { Λ1a with priv := 7, inc := setAt Λ1a.inc (⟨0, .neg⟩ : Endpoint Nat).dual (Λ1a.inc ⟨0, .pos⟩ + 3) }
def t1b : List (GlobalStep Nat Nat MaxNat) := [.write ⟨0, .neg⟩ 7 3]
def k2 : EMState Nat Nat MaxNat := ⟨applyPath k1.M t1b, k1.J ++ [⟨0, cre1, t1b, none⟩], 0⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right cre1 (some ⟨1, 1, 2, Λ1b, 0⟩) }

theorem lexec1b : LExec ℓ Λ1a lw1b (some Λ1b) := ⟨by simp [lw1b], ⟨rfl, rfl⟩, rfl⟩

theorem exec1b : Execution ℓ k1.M 1 t1b (applyPath k1.M t1b) :=
  ⟨by simp [t1b], ⟨⟨by decide, rfl⟩, rfl, trivial⟩, rfl⟩

theorem step4 : DStepL ℓ M0 s3 (.commit cre1 1 1 1 lw1b) s4 :=
  DStepL.commit (a := 1) (ρ := id) (t := t1b) (r := some Λ1b) rfl rfl ⟨lexec1b, fun h => by simp [lw1b] at h⟩
    ⟨⟨rfl, rfl⟩, exec1b⟩ ⟨cre1, exec1b, by decide, rfl, rfl⟩ ⟨Λ1b, updR_id _, rfl⟩

/-- The payload does not show the arrival: it is the `5` that right `0` saw, `5 + 0` as well
    as `5 + 3`. The arrival `3` is recorded in the journal. -/
theorem arrival_hidden :
    payloadOf k2.M ⟨0, .neg⟩ = some 5 ∧ (5 : MaxNat) = 5 + 0 ∧ (5 : MaxNat) = 5 + 3 ∧
      Arr k2.J 1 cre0 (identities M0 k2.J).channel ⟨0, .pos⟩ = 3 :=
  ⟨by decide, rfl, rfl, by decide⟩

/-! ### 4. Right `0` reads `5` from `0⁺` and computes -/

def lw0a : List (LStep Nat MaxNat) := [.read ⟨0, .pos⟩ 0 5, .comp 6]
def Λ0' : LView Nat MaxNat := { Λ0 with priv := 6, inc := setAt Λ0.inc ⟨0, .pos⟩ 0 }
def t0a : List (GlobalStep Nat Nat MaxNat) := [.read ⟨0, .neg⟩ 3 5, .compute 0 6]
def k3 : EMState Nat Nat MaxNat := ⟨applyPath k2.M t0a, k2.J ++ [⟨0, cre0, t0a, none⟩], 0⟩
def s5 : S := { s4 with k := k3, right := setAt s4.right cre0 (some ⟨0, 0, 1, Λ0', 1⟩) }

theorem lexec0a : LExec ℓ Λ0 lw0a (some Λ0') := by
  refine ⟨by simp [lw0a], ⟨rfl, by decide⟩, ?_⟩
  exact ⟨rfl, rfl⟩

theorem exec0a : Execution ℓ k2.M 0 t0a (applyPath k2.M t0a) := by
  refine ⟨by simp [t0a], ⟨⟨by decide, rfl, 5, rfl⟩, rfl, ?_⟩, rfl⟩
  exact ⟨⟨5, rfl, rfl⟩, rfl, trivial⟩

theorem step5 : DStepL ℓ M0 s4 (.commit cre0 0 0 0 lw0a) s5 :=
  DStepL.commit (a := 0) (ρ := id) (t := t0a) (r := some Λ0') rfl (by decide) ⟨lexec0a, fun h => by simp [lw0a] at h⟩
    ⟨⟨by
        show GlobalStep.read ⟨0, .neg⟩ 3 5 =
          GlobalStep.read ⟨0, .neg⟩ (0 + Arr k2.J 1 cre0 (identities M0 k2.J).channel ⟨0, .pos⟩) 5
        rw [arrival_hidden.2.2.2]; rfl, rfl, rfl⟩, exec0a⟩
    ⟨cre0, exec0a, by decide, rfl, rfl⟩ ⟨Λ0', updR_id _, rfl⟩

/-- The arrival is kept exactly: the view of right `0` holds the local residual `0` on `0⁺`;
    the actual residual is `3`, the recorded arrival. -/
theorem arrival_kept :
    Λ0'.inc ⟨0, .pos⟩ = 0 ∧ payloadOf k3.M ⟨0, .neg⟩ = some 3 ∧
    Arr k3.J 1 cre0 (identities M0 k3.J).channel ⟨0, .pos⟩ = 3 := by
  refine ⟨rfl, by decide, by decide⟩

/-! ### 5. Right `1` is revoked; its stale proposal is rejected -/

def s6 : S := { s5 with right := setAt s5.right cre1 none }

theorem step6 : DStepL ℓ M0 s5 (.revoke cre1) s6 := DStepL.revoke

theorem stale_rejected (lw : List (LStep Nat MaxNat)) (s' : S) :
    ¬ DStepL ℓ M0 s6 (.commit cre1 1 1 2 lw) s' := by
  intro h; cases h with
  | commit hR =>
    have : s6.right cre1 = none := rfl
    rw [this] at hR; cases hR
  | commitEmpty hR =>
    have : s6.right cre1 = none := rfl
    rw [this] at hR; cases hR

/-! ### 6. Right `0` commits a write and a spawn; the new channel is renamed -/

/-- The local name `1` is allocated; it is taken in the actual state, so the actual name is
    the fresh `2`, and the child is `2`. -/
def lw0b : List (LStep Nat MaxNat) := [.write ⟨0, .pos⟩ 6 2, .spawn 4 1 .pos]
def Λ0w : LView Nat MaxNat :=
  { Λ0' with priv := 6, inc := setAt Λ0'.inc (⟨0, .pos⟩ : Endpoint Nat).dual (Λ0'.inc ⟨0, .neg⟩ + 2) }
def Λ0b : LView Nat MaxNat :=
  { Λ0w with owned := fun r => Λ0w.owned r ∨ r = ⟨1, .pos⟩, inc := setAt Λ0w.inc ⟨1, .pos⟩ 0 }
def t0b : List (GlobalStep Nat Nat MaxNat) := [.write ⟨0, .pos⟩ 6 2, .spawn 0 2 4 2 .pos]
def ρb : Nat → Nat := setAt id 1 2
/-- A left inverse of `ρb` on the known channels (not on the hidden channel `1`). -/
def τb : Nat → Nat := setAt id 2 1
/-- The view after the commit: the endpoints renamed by `ρb`. -/
def Λ0b'' : LView Nat MaxNat :=
  ⟨Λ0b.priv, fun r => ∃ r0, Λ0b.owned r0 ∧ rn ρb r0 = r, fun r => Λ0b.inc (rn τb r)⟩
def k4 : EMState Nat Nat MaxNat := ⟨applyPath k3.M t0b, k3.J ++ [⟨0, cre0, t0b, none⟩], 0⟩
def s7 : S := { s6 with k := k4, right := setAt s6.right cre0 (some ⟨0, 0, 2, Λ0b'', 1⟩) }

/-- The channels at the start are `0` and `1`. -/
theorem chan_k0 {c : Nat} (h : c ∈ k0.M.1.L) : c = 0 ∨ c = 1 := by
  have hc : c = 1 ∨ c = 0 := by
    simpa [k0, init, M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h
  exact hc.symm

/-- `0`'s only endpoint at `k1` is `0⁺`. -/
theorem own0 {r : Endpoint Nat} (h : ownerOf k1.M r = some 0) : r = ⟨0, .pos⟩ := by
  obtain ⟨c, s⟩ := r
  have hc : c ∈ k0.M.1.L := by
    have := ownerOf_isSome.1 (by rw [h]; rfl : (ownerOf k1.M ⟨c, s⟩).isSome)
    simpa [k1, t1a, applyPath, mem_L_apply] using this
  rcases chan_k0 hc with rfl | rfl <;> cases s
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Channel `1` exists, and right `0` does not know it. -/
theorem hidden1 : (1 : Nat) ∈ k3.M.1.L ∧ ¬ Λ0'.names 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨s, h⟩
  cases own0 h

theorem lexec0b : LExec ℓ Λ0' lw0b (some Λ0b) :=
  ⟨by simp [lw0b], ⟨rfl, rfl⟩, ⟨⟨6, rfl⟩, hidden1.2⟩, rfl⟩

theorem exec0b : Execution ℓ k3.M 0 t0b (applyPath k3.M t0b) := by
  refine ⟨by simp [t0b], ⟨⟨by decide, rfl⟩, rfl, ?_⟩, rfl⟩
  exact ⟨⟨6, rfl, by decide, by decide⟩, rfl, trivial⟩

theorem updR_b : UpdR ρb Λ0b Λ0b'' := by
  refine ⟨rfl, fun _ => Iff.rfl, fun r0 hr0 => ?_⟩
  show Λ0b.inc (rn τb (rn ρb r0)) = Λ0b.inc r0
  rcases hr0 with hr0 | rfl
  · rw [own0 hr0]; rfl
  · rfl

theorem step7 : DStepL ℓ M0 s6 (.commit cre0 0 0 1 lw0b) s7 :=
  DStepL.commit (a := 0) (ρ := ρb) (t := t0b) (r := some Λ0b) rfl (by decide) ⟨lexec0b, fun h => by simp [lw0b] at h⟩
    ⟨⟨rfl, 2, 2, rfl, rfl⟩, exec0b⟩ ⟨cre0, exec0b, by decide, rfl, rfl⟩ ⟨Λ0b'', updR_b, rfl⟩

/-- The renaming resolves a collision: the local name `1` is an actual channel hidden from
    right `0`; the local endpoint `1⁺` is the actual `2⁺`, which is `0`'s, and the updated
    view knows it under its actual name. -/
theorem renamed :
    (1 : Nat) ∈ k3.M.1.L ∧ ¬ Λ0'.names 1 ∧ rn ρb ⟨1, .pos⟩ = ⟨2, .pos⟩ ∧
      ownerOf k4.M ⟨2, .pos⟩ = some 0 ∧ Λ0b''.owned ⟨2, .pos⟩ :=
  ⟨hidden1.1, hidden1.2, rfl, by decide, ⟨⟨1, .pos⟩, Or.inr rfl, rfl⟩⟩

theorem retried_rejected (s' : S) : ¬ DStepL ℓ M0 s7 (.commit cre0 0 0 0 lw0a) s' := by
  intro h; cases h with
  | commit hR =>
    have : s7.right cre0 = some ⟨0, 0, 2, Λ0b'', 1⟩ := rfl
    rw [this] at hR; cases hR

/-! ### 7. Right `0` is released; the child acquires, gives its endpoint away and ends -/

def s8 : S := { s7 with right := setAt s7.right cre0 none }

theorem step8 : DStepL ℓ M0 s7 (.release cre0 0 0) s8 := DStepL.release rfl

def cre2 : ExecutorIdentity Nat := .allocated 0 4 2
def Λ2 : LView Nat MaxNat := observe k4 2
def s9 : S :=
  { s8 with right := setAt s8.right cre2 (some ⟨2, 2, 0, Λ2, 4⟩),
            issued := fun y => s8.issued y ∨ y = 2 }

theorem step9 : DStepL ℓ M0 s8 (.acquire cre2 2 2) s9 :=
  DStepL.acquire (a := 2) rfl (by decide) (exec_of (cre := cre2) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)

/-- The channels after the spawn are `0`, `1` and `2`. -/
theorem chan_k4 {c : Nat} (h : c ∈ k4.M.1.L) : c = 0 ∨ c = 1 ∨ c = 2 := by
  have hk : k4.M = applyPath (applyPath (applyPath (applyPath k0.M t1a) t1b) t0a) t0b := rfl
  rw [hk] at h
  simp only [t1a, t1b, t0a, t0b, applyPath, mem_L_apply] at h
  rcases h with h | h
  · exact Or.inr (Or.inr h)
  · rcases chan_k0 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- `2`'s only endpoint is `2⁻`. -/
theorem own2 {r : Endpoint Nat} (h : ownerOf k4.M r = some 2) : r = ⟨2, .neg⟩ := by
  obtain ⟨c, s⟩ := r
  have hc := chan_k4 (ownerOf_isSome.1 (by rw [h]; rfl))
  rcases hc with rfl | rfl | rfl <;> cases s
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

/-- Ending `2` from its observed view is not a local execution under the right: the view
    `{2⁻}` is not closed (`0` owns `2⁺` and could give `2` a new endpoint concurrently). -/
theorem term_refused (r : Option (LView Nat MaxNat)) :
    ¬ LExecN ℓ 0 Λ2 [.xfer ⟨2, .neg⟩ ⟨2, .neg⟩, .term] r := by
  rintro ⟨_, h⟩
  have h2 := (h (by simp)).2 ⟨2, .neg⟩ (by decide : ownerOf k4.M ⟨2, .neg⟩ = some 2)
  exact absurd h2 (by decide : ¬ ownerOf k4.M ⟨2, .pos⟩ = some 2)

def lw2 : List (LStep Nat MaxNat) := [.xfer ⟨2, .neg⟩ ⟨2, .neg⟩]
def Λ2x : LView Nat MaxNat :=
  { Λ2 with owned := fun r => Λ2.owned r ∧ (r ≠ ⟨2, .neg⟩ ∨ Λ2.owned (⟨2, .neg⟩ : Endpoint Nat).dual) }
def t2 : List (GlobalStep Nat Nat MaxNat) := [.transfer ⟨2, .neg⟩ ⟨2, .neg⟩ 0]
def k5 : EMState Nat Nat MaxNat := ⟨applyPath k4.M t2, k4.J ++ [⟨0, cre2, t2, none⟩], 0⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right cre2 (some ⟨2, 2, 1, Λ2x, 4⟩) }

theorem lexec2 : LExecN ℓ 0 Λ2 lw2 (some Λ2x) :=
  ⟨⟨by simp [lw2], ⟨(by decide : ownerOf k4.M ⟨2, .neg⟩ = some 2),
    (by decide : ownerOf k4.M ⟨2, .neg⟩ = some 2)⟩, rfl⟩, fun h => by simp [lw2] at h⟩

/-- After the transfer, `2` owns nothing. -/
theorem none2 (p : Endpoint Nat) : ownerOf k5.M p ≠ some 2 := by
  intro ho'
  have hL : (2 : Nat) ∈ k4.M.1.L := by decide
  have hk : k5.M = (k4.M.1.reassign ⟨⟨2, .neg⟩, hL⟩ 0, k4.M.2) := by
    show apply k4.M (.transfer ⟨2, .neg⟩ ⟨2, .neg⟩ 0) = _
    simp only [apply, hL, ↓reduceDIte]
  rw [hk, ownerOf_reassign] at ho'
  split at ho'
  · cases ho'
  · next hne => exact hne (own2 ho')

theorem owns_none2 : k5.M.1.ownedEndpoints 2 = ∅ := by
  apply FinSet.ext
  intro p
  simp only [SharedState.mem_ownedEndpoints_iff, FinSet.not_mem_empty, iff_false]
  rintro ⟨hp, ho⟩
  exact none2 p (by rw [ownerOf_eq_some]; exact ⟨hp, ho⟩)

theorem exec2 : Execution ℓ k4.M 2 t2 (applyPath k4.M t2) :=
  ⟨by simp [t2], ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, trivial⟩, rfl⟩

/-- The child transfers its endpoint to `0`; its right continues with number `1`. -/
theorem step10 : DStepL ℓ M0 s9 (.commit cre2 2 2 0 lw2) s10 :=
  DStepL.commit (a := 2) (ρ := id) (t := t2) (r := some Λ2x) rfl (by decide) lexec2
    ⟨⟨0, rfl, rfl⟩, exec2⟩ ⟨cre2, exec2, by decide, rfl, rfl⟩ ⟨Λ2x, updR_id _, rfl⟩

/-- Under the continued right (number `1`) no execution ends the executor. -/
theorem term_refused1 (lw : List (LStep Nat MaxNat)) (r : Option (LView Nat MaxNat))
    (h : LStep.term ∈ lw) : ¬ LExecN ℓ 1 Λ2x lw r :=
  fun ⟨_, h'⟩ => absurd (h' h).1 (by decide)

/-! ### 8. The child is acquired again, with a closed view, and ends -/

def s11 : S := { s10 with right := setAt s10.right cre2 none }

theorem step11 : DStepL ℓ M0 s10 (.release cre2 2 2) s11 := DStepL.release rfl

def Λ2e : LView Nat MaxNat := observe k5 2
def s12 : S :=
  { s11 with right := setAt s11.right cre2 (some ⟨2, 5, 0, Λ2e, 5⟩),
             issued := fun y => s11.issued y ∨ y = 5 }

theorem step12 : DStepL ℓ M0 s11 (.acquire cre2 2 5) s12 :=
  DStepL.acquire (a := 2) rfl (by decide) (exec_of (cre := cre2) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)

/-- The observed view is closed: it is empty. -/
theorem closed2e : Closed Λ2e := fun p hp => absurd hp (none2 p)

def lw2e : List (LStep Nat MaxNat) := [.term]
def t2e : List (GlobalStep Nat Nat MaxNat) := [.terminate 2]
def k6 : EMState Nat Nat MaxNat := ⟨applyPath k5.M t2e, k5.J ++ [⟨0, cre2, t2e, none⟩], 0⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right cre2 none }

theorem lexec2e : LExecN ℓ 0 Λ2e lw2e none :=
  ⟨⟨by simp [lw2e], fun r hr => none2 r hr, rfl, rfl⟩, fun _ => ⟨rfl, closed2e⟩⟩

theorem exec2e : Execution ℓ k5.M 2 t2e (applyPath k5.M t2e) :=
  ⟨by simp [t2e], ⟨⟨by decide, owns_none2⟩, rfl, trivial⟩, rfl⟩

/-- A terminating commit ends the right. -/
theorem step13 : DStepL ℓ M0 s12 (.commit cre2 2 5 0 lw2e) s13 :=
  DStepL.commit (a := 2) (ρ := id) (t := t2e) (r := none) rfl (by decide) lexec2e
    ⟨⟨rfl, rfl⟩, exec2e⟩ ⟨cre2, exec2e, by decide, rfl, rfl⟩ rfl

theorem term_ends : s13.right cre2 = none := rfl

/-! ### 9. Right `0` duplicates and transfers across its own connection -/

/-- `0` owns both ends of channel `2`. It duplicates `2⁺` into the new channel `3`, whose
    peer end is `0`'s own since `2⁻` is in the view; then it transfers `0⁺` across `2⁺`, to
    the owner of `2⁻`, itself: `0⁺` stays. -/
def Λ0c : LView Nat MaxNat := observe k6 0
def s14 : S :=
  { s13 with right := setAt s13.right cre0 (some ⟨0, 3, 0, Λ0c, 6⟩),
             issued := fun y => s13.issued y ∨ y = 3 }

theorem step14 : DStepL ℓ M0 s13 (.acquire cre0 0 3) s14 :=
  DStepL.acquire (a := 0) rfl (by decide) (exec_of (cre := cre0) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)

def lw0c : List (LStep Nat MaxNat) := [.dup ⟨2, .pos⟩ 3 .pos, .xfer ⟨0, .pos⟩ ⟨2, .pos⟩]
def Λ0d : LView Nat MaxNat :=
  { Λ0c with
    owned := fun r => (Λ0c.owned r ∨ r = ⟨3, .pos⟩) ∨
      (r = ⟨3, Sign.pos.flip⟩ ∧ Λ0c.owned (⟨2, .pos⟩ : Endpoint Nat).dual),
    inc := setAt (setAt Λ0c.inc ⟨3, .pos⟩ 0) ⟨3, Sign.pos.flip⟩ 0 }
def Λ0x : LView Nat MaxNat :=
  { Λ0d with owned := fun r =>
      Λ0d.owned r ∧ (r ≠ ⟨0, .pos⟩ ∨ Λ0d.owned (⟨2, .pos⟩ : Endpoint Nat).dual) }
def t0c : List (GlobalStep Nat Nat MaxNat) := [.duplicate 0 0 ⟨2, .pos⟩ 3 .pos, .transfer ⟨0, .pos⟩ ⟨2, .pos⟩ 0]
def ρc : Nat → Nat := setAt id 3 3
def k7 : EMState Nat Nat MaxNat := ⟨applyPath k6.M t0c, k6.J ++ [⟨0, cre0, t0c, none⟩], 0⟩
def s15 : S := { s14 with k := k7, right := setAt s14.right cre0 (some ⟨0, 3, 1, Λ0x, 6⟩) }

theorem ρc_id : ρc = id := funext fun x => by
  by_cases h : x = 3
  · subst h; rfl
  · simp [ρc, setAt, h]

theorem lexec0c : LExecN ℓ 0 Λ0c lw0c (some Λ0x) := by
  refine ⟨⟨by simp [lw0c], ⟨(by decide : ownerOf k6.M ⟨2, .pos⟩ = some 0), ?_⟩, ?_, rfl⟩,
    fun h => by simp [lw0c] at h⟩
  · rintro ⟨s, h⟩
    cases s
    · exact absurd h (by decide : ¬ ownerOf k6.M ⟨3, .pos⟩ = some 0)
    · exact absurd h (by decide : ¬ ownerOf k6.M ⟨3, .neg⟩ = some 0)
  · exact ⟨Or.inl (Or.inl (by decide : ownerOf k6.M ⟨0, .pos⟩ = some 0)),
      Or.inl (Or.inl (by decide : ownerOf k6.M ⟨2, .pos⟩ = some 0))⟩

theorem exec0c : Execution ℓ k6.M 0 t0c (applyPath k6.M t0c) := by
  refine ⟨by simp [t0c], ⟨⟨by decide, by decide, by decide, by decide⟩, rfl, ?_⟩, rfl⟩
  exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, trivial⟩

theorem step15 : DStepL ℓ M0 s14 (.commit cre0 0 3 0 lw0c) s15 :=
  DStepL.commit (a := 0) (ρ := ρc) (t := t0c) (r := some Λ0x) rfl (by decide) lexec0c
    ⟨⟨0, 3, rfl, 0, rfl, rfl⟩, exec0c⟩ ⟨cre0, exec0c, by decide, rfl, rfl⟩
    ⟨Λ0x, by rw [ρc_id]; exact updR_id _, rfl⟩

/-- Self-targets: the new peer end `3⁻` and the transferred `0⁺` are `0`'s, in the view and
    in the actual state. -/
theorem self_targets :
    Λ0x.owned ⟨3, .neg⟩ ∧ Λ0x.owned ⟨0, .pos⟩ ∧
      ownerOf k7.M ⟨3, .neg⟩ = some 0 ∧ ownerOf k7.M ⟨0, .pos⟩ = some 0 := by
  have h2 : Λ0c.owned ⟨2, .neg⟩ := (by decide : ownerOf k6.M ⟨2, .neg⟩ = some 0)
  have h0 : Λ0c.owned ⟨0, .pos⟩ := (by decide : ownerOf k6.M ⟨0, .pos⟩ = some 0)
  have hd : Λ0d.owned ⟨2, .neg⟩ := Or.inl (Or.inl h2)
  exact ⟨⟨Or.inr ⟨rfl, h2⟩, Or.inr hd⟩, ⟨Or.inl (Or.inl h0), Or.inr hd⟩, by decide, by decide⟩

/-! ### 10. Executor `3` declares it has nothing to do -/

def s16 : S :=
  { s15 with right := setAt s15.right cre3 (some ⟨3, 4, 0, observe k7 3, 7⟩),
             issued := fun y => s15.issued y ∨ y = 4 }

theorem step16 : DStepL ℓ M0 s15 (.acquire cre3 3 4) s16 :=
  DStepL.acquire (a := 3) rfl (by decide) (exec_of (cre := cre3) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)

theorem lookup3 : k7.M.2.lookup 3 = some 9 := by decide

/-- The right's view as an EM context. -/
def V3 : Context Nat MaxNat := ⟨9, k7.M.1.ownedEndpoints 3, incomingPayloads k7.M.1 3⟩
def k8 : EMState Nat Nat MaxNat := ⟨k7.M, k7.J ++ [⟨k7.η, cre3, [], some V3⟩], k7.η⟩
def s17 : S := { s16 with k := k8, right := setAt s16.right cre3 (some ⟨3, 4, 1, observe k7 3, 7⟩) }

theorem empty3 : EmptyCommit M0 k7 3 V3 k8 := ⟨cre3, by decide, by decide, rfl, rfl, rfl⟩

/-- The empty commit `(3, (), Λ)`, accepted under the right. -/
theorem step17 : DStepL ℓ M0 s16 (.commit cre3 3 4 0 []) s17 :=
  DStepL.commitEmpty rfl (by decide) (rep_observe lookup3) empty3

def s18 : S := { s17 with right := setAt s17.right cre3 none }

theorem step18 : DStepL ℓ M0 s17 (.release cre3 3 4) s18 := DStepL.release rfl

/-- `3` is no longer executable: its context is the one it declared done. -/
theorem not_executable3 : ¬ Executable M0 k8 3 := fun h =>
  (executable_after_empty_commit (M0 := M0) k7 k8 3 V3 empty3).1 h (by rw [context, lookup3]; rfl)

theorem reach18 : ReachD ℓ M0 s18 :=
  .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .step ⟨_, step3⟩ <| .step ⟨_, step4⟩ <|
  .step ⟨_, step5⟩ <| .step ⟨_, step6⟩ <| .step ⟨_, step7⟩ <| .step ⟨_, step8⟩ <|
  .step ⟨_, step9⟩ <| .step ⟨_, step10⟩ <| .step ⟨_, step11⟩ <| .step ⟨_, step12⟩ <|
  .step ⟨_, step13⟩ <| .step ⟨_, step14⟩ <| .step ⟨_, step15⟩ <| .step ⟨_, step16⟩ <|
  .step ⟨_, step17⟩ <| .single ⟨_, step18⟩

/-- No new execution of `3` is delegated: acquire requires `Executable`. -/
theorem acquire_refused (w x : Nat) (s' : S) : ¬ DStepL ℓ M0 s18 (.acquire cre3 w x) s' := by
  intro h
  cases h with
  | @acquire _ _ _ a _ ha hex _ =>
    have hV := (reachD_simInv (ℓ := ℓ) valid_M0 reach18).1
    have h3 : a = 3 := hV.2.2.2.2.2.1 a 3 cre3 ha (by decide)
    subst h3
    exact not_executable3 hex

/-! ### 11. Another right is acquired; a restore ends both -/

def s19 : S :=
  { s18 with right := setAt s18.right cre1 (some ⟨1, 6, 0, observe k8 1, 8⟩),
             issued := fun y => s18.issued y ∨ y = 6 }

theorem step19 : DStepL ℓ M0 s18 (.acquire cre1 1 6) s19 :=
  DStepL.acquire (a := 1) rfl (by decide) (exec_of (cre := cre1) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)

def k9 : EMState Nat Nat MaxNat := ⟨replay M0 (k8.J.take 1), k8.J.take 1, 1⟩
def s20 : S := { k := k9, right := fun _ => none, issued := s19.issued }

theorem step20 : DStepL ℓ M0 s19 (.restore 1) s20 := DStepL.restore ⟨by decide, rfl⟩

/-- The run. -/
theorem run : ReachD ℓ M0 s20 :=
  StateMachine.Steps.trans reach18 (.step ⟨_, step19⟩ <| .single ⟨_, step20⟩)

/-- The restore ends rights that were held: two rights are held just before it, and none
    after it. -/
theorem restore_ends :
    s19.right cre0 = some ⟨0, 3, 1, Λ0x, 6⟩ ∧
      s19.right cre1 = some ⟨1, 6, 0, observe k8 1, 8⟩ ∧ ∀ cre, s20.right cre = none :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- Right `0`'s renamed view is related to the reachable state after its second commit, with
    its observation position (D-4, non-vacuously). -/
theorem held_related : Rel M0 Λ0b'' 1 k4 cre0 := by
  have h7 : ReachD ℓ M0 s7 :=
    .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .step ⟨_, step3⟩ <| .step ⟨_, step4⟩ <|
    .step ⟨_, step5⟩ <| .step ⟨_, step6⟩ <| .single ⟨_, step7⟩
  exact (d_4 (ℓ := ℓ) (M0 := M0) valid_M0 s7 h7 cre0 ⟨0, 0, 2, Λ0b'', 1⟩ rfl).2

/-- D-I on the run: the closed view of the child's second right holds all of its
    endpoints. -/
theorem closed_exact (p : Endpoint Nat) (hp : ownerOf k5.M p = some 2) : Λ2e.owned p := by
  have h12 : ReachD ℓ M0 s12 :=
    .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .step ⟨_, step3⟩ <| .step ⟨_, step4⟩ <|
    .step ⟨_, step5⟩ <| .step ⟨_, step6⟩ <| .step ⟨_, step7⟩ <| .step ⟨_, step8⟩ <|
    .step ⟨_, step9⟩ <| .step ⟨_, step10⟩ <| .step ⟨_, step11⟩ <| .single ⟨_, step12⟩
  exact d_I (ℓ := ℓ) (M0 := M0) valid_M0 s12 h12 cre2 2 5 Λ2e 5 2 rfl closed2e
    (by decide) p hp

end Entelia.Distributed.Run
