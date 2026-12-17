/-
  Concrete Execution Model — Proofs: name preservation (`spec/cem.md` canonical names)

  Under `CanonicalNames`, the realization keeps the program's allocation names: the `m`-th
  realized step allocates exactly the name the `m`-th local step allocates. Data are never
  renamed (`write p d v` is realized as `write (renameEndpoint ρ p) d v`), so a name the program writes
  into data in the allocating commit is the actual name of the channel.
-/

import Entelia.CEM.Proofs.Realizability

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

local notation "E" => ChannelName E0 X

/-- At each position, a canonical local step and its prescribed realization allocate the
    same name. -/
theorem rpath_preserves_names {a : U} {x : X} {n : Nat} :
    ∀ {i : Nat} {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
      {ρn : E → E}, RealizationWalk a ρ α lw t ρn → CanonicalNames x n i lw → PrescribedNames x n i t →
      ∀ (m : Nat) (s : LocalStep E C) (e : E), lw[m]? = some s → localAllocatedName s = some e →
        ∃ t0 : GlobalStep U E C, t[m]? = some t0 ∧ allocatedName t0 = some e
  | _, _, _, [], _, _, _, _, _, _, _, _, hs, _ => by simp at hs
  | _, _, _, _ :: _, [], _, h, _, _, _, _, _, _, _ => by
    cases ‹LocalStep E C› <;> simp [RealizationWalk] at h
  | i, ρ, α, s0 :: lw, t0 :: w, ρn, h, ⟨hc0, hc⟩, ⟨hp0, hp⟩, m, s, e, hs, he => by
    have rest : ∀ {ρ' : E → E} {α' : Endpoint E → C}, RealizationWalk a ρ' α' lw w ρn → ∀ m' : Nat,
        m = m' + 1 → ∃ t1 : GlobalStep U E C, (t0 :: w)[m]? = some t1 ∧ allocatedName t1 = some e := by
      intro ρ' α' hr m' hm
      subst hm
      simp only [List.getElem?_cons_succ] at hs ⊢
      exact rpath_preserves_names hr hc hp m' s e hs he
    cases m with
    | succ m' =>
      cases s0 with
      | spawn => obtain ⟨_, _, _, hr⟩ := h; exact rest hr m' rfl
      | duplicate => obtain ⟨_, _, _, hr⟩ := h; exact rest hr m' rfl
      | transfer => obtain ⟨_, _, hr⟩ := h; exact rest hr m' rfl
      | compute => exact rest h.2 m' rfl
      | write => exact rest h.2 m' rfl
      | read => exact rest h.2 m' rfl
      | close => exact rest h.2 m' rfl
      | terminate => exact rest h.2 m' rfl
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ⊢
      subst hs
      refine ⟨t0, rfl, ?_⟩
      cases s0 with
      | spawn v e0 σ =>
        obtain ⟨c, e', ht, _⟩ := h
        subst ht
        simp only [localAllocatedName, Option.some.injEq] at he
        subst he
        simp only [allocatedName, Option.some.injEq]
        exact (hp0 e' rfl).trans (hc0 e0 rfl).symm
      | duplicate q f σ =>
        obtain ⟨c, f', ht, _⟩ := h
        subst ht
        simp only [localAllocatedName, Option.some.injEq] at he
        subst he
        simp only [allocatedName, Option.some.injEq]
        exact (hp0 f' rfl).trans (hc0 f rfl).symm
      | compute => simp [localAllocatedName] at he
      | write => simp [localAllocatedName] at he
      | read => simp [localAllocatedName] at he
      | transfer => simp [localAllocatedName] at he
      | close => simp [localAllocatedName] at he
      | terminate => simp [localAllocatedName] at he

variable {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}

/-- Name preservation: a non-empty Concrete Execution Model commit whose local execution has canonical
    names appends a record whose `m`-th step allocates exactly the name the `m`-th local
    step allocates. -/
theorem name_preservation {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s') (hne : lw ≠ [])
    (hc : CanonicalNames x n 1 lw) :
    ∃ (cre' : ExecutorIdentity U) (t : List (GlobalStep U E C)), s'.k.J = s.k.J ++ [⟨s.k.η, cre', t, none⟩] ∧
      ∀ (m : Nat) (sl : LocalStep E C) (e : E), lw[m]? = some sl → localAllocatedName sl = some e →
        ∃ t0 : GlobalStep U E C, t[m]? = some t0 ∧ allocatedName t0 = some e := by
  cases h with
  | other _ h0 => exact absurd (h0 _ _ _ _ _ rfl) hne
  | commit _ _ _ hreal hcom _ hp =>
    obtain ⟨cre', _, _, hJ, _⟩ := hcom
    exact ⟨cre', _, hJ, rpath_preserves_names hreal.1 hc hp⟩

end Entelia.CEM
