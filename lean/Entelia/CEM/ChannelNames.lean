/-
  Concrete Execution Model — Channel names from rights (`spec/cem.md`: allocation names from rights,
  canonical names)

  `E_CEM = E₀ ⊔ (X × ℕ × ℕ)`: the initial names, and the allocation names `(x, n, i)`. A
  realized execution has prescribed names under the right `(x, n)` when its `i`-th step,
  if it allocates, allocates `(x, n, i)`; a local execution has canonical names when its
  `i`-th step, if it allocates, uses the local name `(x, n, i)`. Steps are numbered from
  1, as in the Atomic Execution Model's identities.
-/

import Entelia.Specialized

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

/-- Allocation names from rights: `E_CEM = E₀ ⊔ (X × ℕ × ℕ)`. -/
inductive ChannelName (E0 X : Type) where
  | initial (e : E0)
  | allocated (x : X) (n i : Nat)
  deriving DecidableEq

variable {U E0 X C : Type}

/-- The name a realized step allocates, if any. -/
def allocatedName : GlobalStep U (ChannelName E0 X) C → Option (ChannelName E0 X)
  | .spawn _ _ _ e _ => some e
  | .duplicate _ _ _ f _ => some f
  | _ => none

/-- The local name a local step allocates, if any. -/
def localAllocatedName : LocalStep (ChannelName E0 X) C → Option (ChannelName E0 X)
  | .spawn _ e _ => some e
  | .duplicate _ f _ => some f
  | _ => none

/-- Allocation names from rights: the realized execution allocates `(x, n, i)` at its step `i`, counting from
    `i`. -/
def PrescribedNames (x : X) (n : Nat) : Nat → List (GlobalStep U (ChannelName E0 X) C) → Prop
  | _, [] => True
  | i, t :: w => (∀ e, allocatedName t = some e → e = .allocated x n i) ∧ PrescribedNames x n (i + 1) w

/-- Canonical names: `CanonicalNames(x, n, ŵ)`: the local execution uses the local name `(x, n, i)`
    at its step `i`, counting from `i`. -/
def CanonicalNames (x : X) (n : Nat) : Nat → List (LocalStep (ChannelName E0 X) C) → Prop
  | _, [] => True
  | i, s :: w => (∀ e, localAllocatedName s = some e → e = .allocated x n i) ∧ CanonicalNames x n (i + 1) w

/-- Initial configuration: the channel names of an initial state are initial names. -/
def InitialNames (M0 : RawState4 U (ChannelName E0 X) C) : Prop :=
  ∀ e, e ∈ M0.1.L → ∃ e0, e = .initial e0

theorem prescribedNames_allocated {x : X} {n : Nat} :
    ∀ {i : Nat} {w : List (GlobalStep U (ChannelName E0 X) C)}, PrescribedNames x n i w →
      ∀ t ∈ w, ∀ e, allocatedName t = some e → ∃ j, e = .allocated x n j
  | _, [], _, _, ht, _, _ => absurd ht List.not_mem_nil
  | i, t0 :: w, ⟨h0, hw⟩, t, ht, e, he => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨i, h0 e he⟩
    · exact prescribedNames_allocated hw t ht e he

variable [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

/-- A channel live after a path was live before it or allocated by it. -/
theorem mem_L_applyPath :
    ∀ (M : RawState4 U (ChannelName E0 X) C) (w : List (GlobalStep U (ChannelName E0 X) C)) (e : ChannelName E0 X),
      e ∈ (applyPath M w).1.L → e ∈ M.1.L ∨ ∃ t ∈ w, allocatedName t = some e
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
    ∀ (M : RawState4 U (ChannelName E0 X) C) (J : List (Record U (ChannelName E0 X) C)) (e : ChannelName E0 X),
      e ∈ (replayFrom M J).1.L → e ∈ M.1.L ∨ ∃ j ∈ J, ∃ t ∈ j.steps, allocatedName t = some e
  | _, [], _, h => Or.inl h
  | M, j :: J, e, h => by
    rcases mem_L_replay (applyPath M j.steps) J e h with h1 | ⟨j', hj', t, ht, he⟩
    · rcases mem_L_applyPath M j.steps e h1 with h2 | ⟨t, ht, he⟩
      · exact Or.inl h2
      · exact Or.inr ⟨j, List.mem_cons_self, t, ht, he⟩
    · exact Or.inr ⟨j', List.mem_cons_of_mem _ hj', t, ht, he⟩

/-- One step keeps every later prescribed name fresh: it allocates at most the name of its
    own position. -/
theorem prescribed_fresh_step {x : X} {n i : Nat} {M : RawState4 U (ChannelName E0 X) C}
    {t : GlobalStep U (ChannelName E0 X) C}
    (hF : ∀ j, i ≤ j → ChannelName.allocated x n j ∉ M.1.L)
    (ht : ∀ e, allocatedName t = some e → e = .allocated x n i) :
    ∀ j, i + 1 ≤ j → ChannelName.allocated x n j ∉ (apply M t).1.L := by
  intro j hj hm
  have hm' := (mem_L_apply M t _).1 hm
  have hne : ChannelName.allocated (E0 := E0) x n j ≠ .allocated x n i := fun h => by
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
