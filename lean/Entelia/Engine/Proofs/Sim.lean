/-
  Entelia Engine — Proofs: simulation (E-4)

  Induction over the Engine run: Acquire observes a related view, a commit of another
  executor keeps every other right related (E-V1), the right's own commit keeps it related
  for the updated view (E-V2), and a restore ends every right.
-/

import Entelia.Engine.Proofs.Own

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- The simulation invariant of an Engine state. -/
def SimInv (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s : EState W X U E C) : Prop :=
  ValidK ℓ M0 s.k ∧
    ∀ cre r, s.right cre = some r → r.obs ≤ s.k.J.length ∧ Rel M0 r.view r.obs s.k cre

theorem simInv_step (hv : Valid4 M0) {s s' : EState W X U E C} {l : Label W X U E C}
    (h : EStepL ℓ M0 s l s') (hI : SimInv ℓ M0 s) : SimInv ℓ M0 s' := by
  obtain ⟨hV, hR⟩ := hI
  cases h with
  | @acquire cre w x a hnone ha _ =>
    refine ⟨hV, fun c r hr => ?_⟩
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self, Option.some.injEq] at hr; subst hr
      exact ⟨Nat.le_refl _, rel_observe hV ha⟩
    · simp only [setAt_ne _ _ hc] at hr; exact hR c r hr
  | @release cre =>
    refine ⟨hV, fun c r hr => ?_⟩
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hr
    · simp only [setAt_ne _ _ hc] at hr; exact hR c r hr
  | @revoke cre =>
    refine ⟨hV, fun c r hr => ?_⟩
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hr
    · simp only [setAt_ne _ _ hc] at hr; exact hR c r hr
  | @commit cre w x n obs Λ lw a ρ t rv k' r' hown ha hlx hreal hc hN =>
    have hV' : ValidK ℓ M0 k' := k_S1 hv s.k k' hV (Or.inl ⟨a, t, hc⟩)
    have hlen : s.k.J.length ≤ k'.J.length := by
      obtain ⟨_, _, _, hJ, _⟩ := hc; rw [hJ]; simp
    obtain ⟨hobs, hrel⟩ := hR cre _ hown
    refine ⟨hV', fun c r hr => ?_⟩
    by_cases hcc : c = cre
    · subst hcc
      simp only [setAt_self] at hr; subst hr
      cases rv with
      | none => cases hN
      | some Λ' =>
        obtain ⟨Λ'', hupd, hN⟩ := hN
        cases hN
        exact ⟨Nat.le_trans hobs hlen,
            e_V2 Λ Λ' Λ'' obs s.k k' c a lw t ρ hV hobs hrel ha hlx hreal hc hupd⟩
    · simp only [setAt_ne _ _ hcc] at hr
      obtain ⟨hobs', hrel'⟩ := hR c r hr
      refine ⟨Nat.le_trans hobs' hlen, e_V1 r.view r.obs s.k k' c a t hV hobs' hrel' ?_ hc⟩
      rw [ha]; exact fun he => hcc (Option.some.inj he).symm
  | @restore i k' hres =>
    exact ⟨k_S1 hv s.k k' hV (Or.inr ⟨i, hres⟩), fun _ _ hr => by simp at hr⟩

/-- Every reachable Engine state satisfies the simulation invariant. -/
theorem reachE_simInv (hv : Valid4 M0) {s : EState W X U E C} (h : ReachE ℓ M0 s) :
    SimInv ℓ M0 s := by
  unfold ReachE at h
  suffices hs : ∀ s1 s2 : EState W X U E C, (engine ℓ M0).Steps s1 s2 → SimInv ℓ M0 s1 →
      SimInv ℓ M0 s2 from
    hs _ _ h ⟨k_S2 hv (init M0) (.refl _), fun _ _ hr => by simp [einit] at hr⟩
  intro s1 s2 hs
  induction hs with
  | refl => exact id
  | step hst _ ih => obtain ⟨_, hst⟩ := hst; exact fun hI => ih (simInv_step hv hst hI)

/-- E-4 (simulation). -/
theorem e_4 : E_4 (W := W) (X := X) ℓ M0 := fun hv _ h => (reachE_simInv hv h).2

end Entelia.Engine
