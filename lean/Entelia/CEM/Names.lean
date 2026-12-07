/-
  CEM — Channel names from rights (`spec/cem.md` K3.1, K3.2)

  `E_Core = E₀ ⊔ (X × ℕ × ℕ)`: the initial names, and the allocation names `(x, n, i)`. A
  realized execution has prescribed names under the right `(x, n)` when its `i`-th step,
  if it allocates, allocates `(x, n, i)`; a local execution has canonical names when its
  `i`-th step, if it allocates, uses the local name `(x, n, i)`. Steps are numbered from
  1, as in the EM's identities.
-/

import Entelia.Specialized

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

/-- K3.1: `E_Core = E₀ ⊔ (X × ℕ × ℕ)`. -/
inductive CName (E0 X : Type) where
  | init (e : E0)
  | alloc (x : X) (n i : Nat)
  deriving DecidableEq

variable {U E0 X C : Type}

/-- The name a realized step allocates, if any. -/
def allocName : GlobalStep U (CName E0 X) C → Option (CName E0 X)
  | .spawn _ _ _ e _ => some e
  | .duplicate _ _ _ f _ => some f
  | _ => none

/-- The local name a local step allocates, if any. -/
def lallocName : LocalStep (CName E0 X) C → Option (CName E0 X)
  | .spawn _ e _ => some e
  | .duplicate _ f _ => some f
  | _ => none

/-- K3.1: the realized execution allocates `(x, n, i)` at its step `i`, counting from
    `i`. -/
def PNames (x : X) (n : Nat) : Nat → List (GlobalStep U (CName E0 X) C) → Prop
  | _, [] => True
  | i, t :: w => (∀ e, allocName t = some e → e = .alloc x n i) ∧ PNames x n (i + 1) w

/-- K3.2: `CanonicalNames(x, n, ŵ)`: the local execution uses the local name `(x, n, i)`
    at its step `i`, counting from `i`. -/
def Canonical (x : X) (n : Nat) : Nat → List (LocalStep (CName E0 X) C) → Prop
  | _, [] => True
  | i, s :: w => (∀ e, lallocName s = some e → e = .alloc x n i) ∧ Canonical x n (i + 1) w

/-- K5: the channel names of an initial state are initial names. -/
def InitNames (M0 : RawState4 U (CName E0 X) C) : Prop :=
  ∀ e, e ∈ M0.1.L → ∃ e0, e = .init e0

theorem pNames_alloc {x : X} {n : Nat} :
    ∀ {i : Nat} {w : List (GlobalStep U (CName E0 X) C)}, PNames x n i w →
      ∀ t ∈ w, ∀ e, allocName t = some e → ∃ j, e = .alloc x n j
  | _, [], _, _, ht, _, _ => absurd ht List.not_mem_nil
  | i, t0 :: w, ⟨h0, hw⟩, t, ht, e, he => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨i, h0 e he⟩
    · exact pNames_alloc hw t ht e he

variable [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

/-- A channel live after a path was live before it or allocated by it. -/
theorem mem_L_applyPath :
    ∀ (M : RawState4 U (CName E0 X) C) (w : List (GlobalStep U (CName E0 X) C)) (e : CName E0 X),
      e ∈ (applyPath M w).1.L → e ∈ M.1.L ∨ ∃ t ∈ w, allocName t = some e
  | _, [], _, h => Or.inl h
  | M, t :: w, e, h => by
    rcases mem_L_applyPath (apply M t) w e h with h1 | ⟨t', ht', he⟩
    · have hm := (mem_L_apply M t e).1 h1
      cases t with
      | spawn a b v f σ =>
        rcases hm with rfl | hm
        · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
        · exact Or.inl hm
      | duplicate a b q f σ =>
        rcases hm with rfl | hm
        · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
        · exact Or.inl hm
      | close f => exact Or.inl hm.2
      | compute => exact Or.inl hm
      | write => exact Or.inl hm
      | read => exact Or.inl hm
      | transfer => exact Or.inl hm
      | terminate => exact Or.inl hm
    · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', he⟩

/-- A channel live after a replay is an initial one or allocated by a record. -/
theorem mem_L_replay :
    ∀ (M : RawState4 U (CName E0 X) C) (J : List (Record U (CName E0 X) C)) (e : CName E0 X),
      e ∈ (replayFrom M J).1.L → e ∈ M.1.L ∨ ∃ j ∈ J, ∃ t ∈ j.steps, allocName t = some e
  | _, [], _, h => Or.inl h
  | M, j :: J, e, h => by
    rcases mem_L_replay (applyPath M j.steps) J e h with h1 | ⟨j', hj', t, ht, he⟩
    · rcases mem_L_applyPath M j.steps e h1 with h2 | ⟨t, ht, he⟩
      · exact Or.inl h2
      · exact Or.inr ⟨j, List.mem_cons_self, t, ht, he⟩
    · exact Or.inr ⟨j', List.mem_cons_of_mem _ hj', t, ht, he⟩

/-- One step keeps every later prescribed name fresh: it allocates at most the name of its
    own position. -/
theorem fresh_step {x : X} {n i : Nat} {M : RawState4 U (CName E0 X) C}
    {t : GlobalStep U (CName E0 X) C}
    (hF : ∀ j, i ≤ j → CName.alloc x n j ∉ M.1.L)
    (ht : ∀ e, allocName t = some e → e = .alloc x n i) :
    ∀ j, i + 1 ≤ j → CName.alloc x n j ∉ (apply M t).1.L := by
  intro j hj hm
  have hm' := (mem_L_apply M t _).1 hm
  have hne : CName.alloc (E0 := E0) x n j ≠ .alloc x n i := fun h => by
    cases h; omega
  cases t with
  | spawn a b v f σ =>
    rcases hm' with h | h
    · exact hne (h.trans (ht f rfl))
    · exact hF j (by omega) h
  | duplicate a b q f σ =>
    rcases hm' with h | h
    · exact hne (h.trans (ht f rfl))
    · exact hF j (by omega) h
  | close f => exact hF j (by omega) hm'.2
  | compute => exact hF j (by omega) hm'
  | write => exact hF j (by omega) hm'
  | read => exact hF j (by omega) hm'
  | transfer => exact hF j (by omega) hm'
  | terminate => exact hF j (by omega) hm'

end Entelia.CEM
