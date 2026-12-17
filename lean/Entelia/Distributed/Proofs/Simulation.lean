/-
  Entelia Distributed Execution Model — Proofs: simulation (validity of held views)

  Induction over the Distributed Execution Model run: Acquire observes a related view, a commit of another
  executor keeps every other right related (view preservation by other commits), the right's own commit
  keeps it related for the updated view (view advancement by own commits), and a restore ends every right.
-/

import Entelia.Distributed.Proofs.OwnCommits

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- The simulation invariant of a Distributed Execution Model state. -/
def RelatedInvariant (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s : DEMState W X U E C) : Prop :=
  ValidE ℓ M0 s.k ∧
    ∀ cre r, s.right cre = some r → r.observedAt ≤ s.k.J.length ∧ ViewRelated M0 r.view r.observedAt s.k cre

theorem relatedInvariant_step (hv : Valid4 M0) {s s' : DEMState W X U E C} {l : Label W X U E C}
    (h : DEMStep ℓ M0 s l s') (hI : RelatedInvariant ℓ M0 s) : RelatedInvariant ℓ M0 s' := by
  obtain ⟨hV, hR⟩ := hI
  cases h with
  | @acquire cre w x a hnone ha _ _ =>
    refine ⟨hV, fun c r hr => ?_⟩
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self, Option.some.injEq] at hr; subst hr
      exact ⟨Nat.le_refl _, viewRelated_observe hV ha⟩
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
    have hV' : ValidE ℓ M0 k' := validity_preserved hv s.k k' hV (Or.inl ⟨a, t, hc⟩)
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
            own_commit_keeps_related Λ Λ' Λ'' obs s.k k' c a lw t ρ hV hobs hrel ha hlx.1 hreal hc hupd⟩
    · simp only [setAt_ne _ _ hcc] at hr
      obtain ⟨hobs', hrel'⟩ := hR c r hr
      refine ⟨Nat.le_trans hobs' hlen, other_commit_keeps_related r.view r.observedAt s.k k' c a t hV hobs' hrel' ?_ hc⟩
      rw [ha]; exact fun he => hcc (Option.some.inj he).symm
  | @commitEmpty cre w x n obs Λ a V k' hown ha hrep hce =>
    have hV' : ValidE ℓ M0 k' := validity_preserved hv s.k k' hV (Or.inr (Or.inl ⟨a, V, hce⟩))
    have hlen : s.k.J.length ≤ k'.J.length := by
      obtain ⟨_, _, _, _, hJ, _⟩ := hce; rw [hJ]; simp
    refine ⟨hV', fun c r hr => ?_⟩
    by_cases hcc : c = cre
    · subst hcc
      simp only [setAt_self, Option.some.injEq] at hr; subst hr
      obtain ⟨hobs, hrel⟩ := hR c _ hown
      exact ⟨Nat.le_trans hobs hlen, viewRelated_commitEmpty hobs hrel hce⟩
    · simp only [setAt_ne _ _ hcc] at hr
      obtain ⟨hobs, hrel⟩ := hR c r hr
      exact ⟨Nat.le_trans hobs hlen, viewRelated_commitEmpty hobs hrel hce⟩
  | @restore i k' hres =>
    exact ⟨validity_preserved hv s.k k' hV (Or.inr (Or.inr ⟨i, hres⟩)), fun _ _ hr => by simp at hr⟩
  | forget => exact ⟨hV, hR⟩

/-- Every reachable Distributed Execution Model state satisfies the simulation invariant. -/
theorem relatedInvariant_of_reachable (hv : Valid4 M0) {s : DEMState W X U E C} (h : DEMReachable ℓ M0 s) :
    RelatedInvariant ℓ M0 s := by
  unfold DEMReachable at h
  suffices hs : ∀ s1 s2 : DEMState W X U E C, (distributed ℓ M0).Steps s1 s2 → RelatedInvariant ℓ M0 s1 →
      RelatedInvariant ℓ M0 s2 from
    hs _ _ h ⟨reachable_valid hv (init M0) (.refl _), fun _ _ hr => by simp [distributedInit] at hr⟩
  intro s1 s2 hs
  induction hs with
  | refl => exact id
  | step hst _ ih => obtain ⟨_, hst⟩ := hst; exact fun hI => ih (relatedInvariant_step hv hst hI)

/-- Validity of held views (simulation). -/
theorem held_views_related : HeldViewsRelated (W := W) (X := X) ℓ M0 := fun hv _ h => (relatedInvariant_of_reachable hv h).2

end Entelia.Distributed
