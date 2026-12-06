/-
  Entelia-Core — Proofs: freshness of allocation names (G3, `spec/core.md` C3.1)

  The invariant: every name allocated in the journal is `(y, m, i)` for an issued right `y`,
  and a right with identity `y` that is still held has a number larger than `m`. It holds
  along Core runs, restores included (a restore keeps `Issued` and ends every right). So
  under a held right `(x, n)`, no name `(x, n, i)` is live.
-/

import Entelia.Core.Machine

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}

/-- The freshness invariant. -/
def NInv (s : DState W X U (CName E0 X) C) : Prop :=
  ∀ j ∈ s.k.J, ∀ t ∈ j.steps, ∀ e, allocName t = some e →
    ∃ y m i, e = .alloc y m i ∧ s.issued y ∧
      ∀ cre r, s.right cre = some r → r.rid = y → m < r.count

theorem nInv_init : NInv (W := W) (dinit M0) := by
  intro j hj; simp [dinit, init] at hj

theorem nInv_step {s s' : DState W X U (CName E0 X) C} {l : Label W X U (CName E0 X) C}
    (hRI : RightsInv s) (h : CStepL ℓ M0 s l s') (hI : NInv s) : NInv s' := by
  cases h with
  | other h hne =>
    cases h with
    | @acquire cre w x a _ _ _ hx =>
      intro j hj t ht e he
      obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj t ht e he
      refine ⟨y, m, i, rfl, Or.inl hy, fun c r hc hrid => ?_⟩
      dsimp only at hc
      by_cases hcc : c = cre
      · subst hcc
        simp only [setAt_self, Option.some.injEq] at hc
        subst hc
        dsimp only at hrid
        subst hrid
        exact absurd hy hx
      · rw [setAt_ne _ _ hcc] at hc; exact hr c r hc hrid
    | @release cre =>
      intro j hj t ht e he
      obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj t ht e he
      refine ⟨y, m, i, rfl, hy, fun c r hc hrid => ?_⟩
      dsimp only at hc
      by_cases hcc : c = cre
      · subst hcc; simp [setAt_self] at hc
      · rw [setAt_ne _ _ hcc] at hc; exact hr c r hc hrid
    | @revoke cre =>
      intro j hj t ht e he
      obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj t ht e he
      refine ⟨y, m, i, rfl, hy, fun c r hc hrid => ?_⟩
      dsimp only at hc
      by_cases hcc : c = cre
      · subst hcc; simp [setAt_self] at hc
      · rw [setAt_ne _ _ hcc] at hc; exact hr c r hc hrid
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR _ _ hce =>
      obtain ⟨cre', _, _, _, hJ, _⟩ := hce
      intro j hj t ht e he
      have hj' : j ∈ s.k.J ∨ j = ⟨s.k.η, cre', [], some V⟩ := by
        change j ∈ k'.J at hj
        rw [hJ] at hj
        simpa only [List.mem_append, List.mem_singleton] using hj
      rcases hj' with hj' | rfl
      · obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj' t ht e he
        refine ⟨y, m, i, rfl, hy, fun c r hc hrid => ?_⟩
        dsimp only at hc
        by_cases hcc : c = cre
        · subst hcc
          simp only [setAt_self, Option.some.injEq] at hc
          subst hc
          exact Nat.lt_succ_of_lt (hr c _ hR hrid)
        · rw [setAt_ne _ _ hcc] at hc; exact hr c r hc hrid
      · exact absurd ht List.not_mem_nil
    | @restore i k' hr =>
      obtain ⟨_, rfl⟩ := hr
      intro j hj t ht e he
      obtain ⟨y, m, i', rfl, hy, _⟩ := hI j (List.mem_of_mem_take hj) t ht e he
      exact ⟨y, m, i', rfl, hy, fun _ _ hc => by simp at hc⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR _ _ _ hc hN hP =>
    obtain ⟨cre', _, _, hJ, _⟩ := hc
    obtain ⟨hiss, huniq⟩ := hRI
    intro j hj t' ht' e he
    have hj' : j ∈ s.k.J ∨ j = ⟨s.k.η, cre', t, none⟩ := by
      change j ∈ k'.J at hj
      rw [hJ] at hj
      simpa only [List.mem_append, List.mem_singleton] using hj
    have hnew : ∀ c r0, setAt s.right cre r' c = some r0 → r0.rid = x → c = cre ∧ n < r0.count :=
      fun c r0 hc hrid => by
        by_cases hcc : c = cre
        · subst hcc
          simp only [setAt_self] at hc
          rcases nextRight_cases hN with h0 | ⟨Λ'', h1⟩
          · rw [h0] at hc; cases hc
          · rw [h1] at hc; cases hc; exact ⟨rfl, Nat.lt_succ_self n⟩
        · rw [setAt_ne _ _ hcc] at hc
          exact absurd (huniq c cre r0 _ hc hR hrid) hcc
    rcases hj' with hj' | rfl
    · obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj' t' ht' e he
      refine ⟨y, m, i, rfl, hy, fun c r0 hc hrid => ?_⟩
      dsimp only at hc
      by_cases hcc : c = cre
      · subst hcc
        rw [setAt_self] at hc
        rcases nextRight_cases hN with h0 | ⟨Λ'', h1⟩
        · rw [h0] at hc; cases hc
        · rw [h1] at hc; cases hc
          exact Nat.lt_succ_of_lt (hr c _ hR hrid)
      · rw [setAt_ne _ _ hcc] at hc; exact hr c r0 hc hrid
    · obtain ⟨i, rfl⟩ := pNames_alloc hP t' ht' e he
      refine ⟨x, n, i, rfl, hiss cre _ hR, fun c r0 hc hrid => (hnew c r0 hc hrid).2⟩

/-- The invariant holds along every Core run. -/
theorem cReach_nInv {s : DState W X U (CName E0 X) C} (h : CReach ℓ M0 s) : NInv s := by
  suffices hs : ∀ s1 s2 : DState W X U (CName E0 X) C, (core ℓ M0).Steps s1 s2 →
      ReachD ℓ M0 s1 → NInv s1 → NInv s2 from hs _ _ h (.refl _) nInv_init
  intro s1 s2 hs
  induction hs with
  | refl => exact fun _ => id
  | step hst _ ih =>
    obtain ⟨l, hst⟩ := hst
    exact fun h1 hI => ih (reachD_step h1 ⟨l, hst.toD⟩) (nInv_step (reachD_inv h1) hst hI)

/-- G3 (freshness): in every state of a Core run from an initial state with initial names,
    under a held right `(x, n)`, no allocation name `(x, n, i)` is live. -/
theorem c_fresh (hv : Valid4 M0) (hN : InitNames M0) {s : DState W X U (CName E0 X) C}
    (h : CReach ℓ M0 s) {cre : Cre U} {r : Right W X (CName E0 X) C}
    (hr : s.right cre = some r) (i : Nat) : CName.alloc r.rid r.count i ∉ s.k.M.1.L := by
  intro hm
  have hV : ValidE ℓ M0 s.k := e_S2 hv s.k (d_1_reach (W := W) (X := X) s h.toD)
  rw [← hV.2.2.1] at hm
  rcases mem_L_replay M0 s.k.J _ hm with h0 | ⟨j, hj, t, ht, he⟩
  · obtain ⟨e0, he0⟩ := hN _ h0; cases he0
  · obtain ⟨y, m, i', hy, _, hlt⟩ := cReach_nInv h j hj t ht _ he
    cases hy
    exact Nat.lt_irrefl _ (hlt cre r hr rfl)

end Entelia.Core
