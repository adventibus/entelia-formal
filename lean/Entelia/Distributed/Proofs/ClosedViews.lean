/-
  Entelia Distributed Execution Model — Proofs: closed observed views are exact (completeness of closed views)

  Another executor's step gives an endpoint to `a` only by a new channel with a fresh child,
  or across a connection whose peer `q̄` is `a`'s (Rules 5.4–5.6). If every endpoint of `a`
  has its peer with `a`, the second would make `q` itself `a`'s, which the actor owns. So
  the endpoints of an executor whose endpoints are closed change only by its own commits.
-/

import Entelia.Distributed.Proofs.TerminationCondition

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- One step of another actor gives no endpoint to `a` when `a`'s endpoints are closed. -/
theorem step_owner_closed {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    (hl : LegalStep ℓ M t) (ha : actor M t = some c) (hac : a ≠ c) (hdom : a ∈ M.2.dom)
    (hcl : ∀ q, ownerOf M q = some a → ownerOf M q.dual = some a) {p : Endpoint E}
    (h' : ownerOf (apply M t) p = some a) : ownerOf M p = some a := by
  by_cases h : ownerOf M p = some a
  · exact h
  obtain ⟨g, m⟩ := M
  rcases step_owner_gain hl ha hac h' h with ⟨v, σ, rfl⟩ | ⟨q, σ, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨_, _, hb, _⟩ := hl; exact absurd hdom hb
  · obtain ⟨hq, hoq, hoqd, _⟩ := hl
    have h1 : ownerOf (g, m) q.dual = some a := by
      rw [ownerOf_of_mem (x := q.dual) hq]; exact congrArg some hoqd
    have h2 := hcl _ h1
    rw [Endpoint.dual_dual, ownerOf_of_mem hq, hoq] at h2
    exact absurd (Option.some.inj h2).symm hac
  · obtain ⟨hp, hq, hoqp, hoqd⟩ := hl
    have h1 : ownerOf (g, m) q.dual = some a := by
      rw [ownerOf_of_mem (x := q.dual) hq]; exact congrArg some hoqd
    have h2 := hcl _ h1
    have hc : ownerOf (g, m) p = some c := ha
    rw [Endpoint.dual_dual, ownerOf_of_mem hq, hoqp, ← ownerOf_of_mem hp, hc] at h2
    exact absurd (Option.some.inj h2).symm hac

/-- A path of another actor gives no endpoint to `a` when `a`'s endpoints are closed. -/
theorem path_owner_closed {a c : U} (hac : a ≠ c) :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, ExecutionPath ℓ c M w → a ∈ M.2.dom →
      (∀ q, ownerOf M q = some a → ownerOf M q.dual = some a) →
      ∀ p, ownerOf (applyPath M w) p = some a → ownerOf M p = some a
  | _, [], _, _, _, _, h => h
  | M, t :: _, ⟨hl, ha, hw⟩, hdom, hcl, p, h => by
    have hdom' : a ∈ (apply M t).2.dom :=
      FinMap.mem_dom.2 (by rw [step_lookup_other hl ha hac hdom]; exact FinMap.mem_dom.1 hdom)
    have hcl' : ∀ q, ownerOf (apply M t) q = some a → ownerOf (apply M t) q.dual = some a :=
      fun q hq => step_owner_keep hl ha hac (hcl q (step_owner_closed hl ha hac hdom hcl hq))
    exact step_owner_closed hl ha hac hdom hcl (path_owner_closed hac hw hdom' hcl' p h)

/-- The completeness of closed views invariant of a Distributed Execution Model state. -/
def ClosedViewInvariant (M0 : RawState4 U E C) (s : DEMState W X U E C) : Prop :=
  ∀ cre w x (Λ : LocalView E C) obs a, s.right cre = some ⟨w, x, 0, Λ, obs⟩ → Λ.Closed →
    (identities M0 s.k.J).executor a = some cre → ∀ p, ownerOf s.k.M p = some a → Λ.owned p

theorem closedViewInvariant_step (hv : Valid4 M0) {s s' : DEMState W X U E C} {l : Label W X U E C}
    (h : DEMStep ℓ M0 s l s') (hI : RelatedInvariant ℓ M0 s) (hC : ClosedViewInvariant M0 s) : ClosedViewInvariant M0 s' := by
  obtain ⟨hV, hR⟩ := hI
  cases h with
  | @acquire cre w x a hnone ha _ _ =>
    intro c w' x' Λ obs b hr hcl hb p hp
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self, Option.some.injEq] at hr
      obtain ⟨-, -, -, rfl, -⟩ := Right.mk.inj hr
      have hab : b = a := hV.2.2.2.2.2.1 b a c hb ha
      subst hab; exact hp
    · simp only [setAt_ne _ _ hc] at hr; exact hC c w' x' Λ obs b hr hcl hb p hp
  | @release cre =>
    intro c w' x' Λ obs b hr hcl hb p hp
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hr
    · simp only [setAt_ne _ _ hc] at hr; exact hC c w' x' Λ obs b hr hcl hb p hp
  | @revoke cre =>
    intro c w' x' Λ obs b hr hcl hb p hp
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hr
    · simp only [setAt_ne _ _ hc] at hr; exact hC c w' x' Λ obs b hr hcl hb p hp
  | @commit cre w x n obs Λ lw a ρ t rv k' r' hown ha hlx hreal hcom hN =>
    intro c w' x' Λc obsc b hr hcl hb p hp
    by_cases hcc : c = cre
    · subst hcc
      simp only [setAt_self] at hr; subst hr
      cases rv with
      | none => cases hN
      | some Λ' =>
        obtain ⟨_, _, hN⟩ := hN
        cases hN
    · simp only [setAt_ne _ _ hcc] at hr
      have hV' : ValidE ℓ M0 k' := validity_preserved hv s.k k' hV (Or.inl ⟨a, t, hcom⟩)
      obtain ⟨_, a1, ha1, hpriv, hrel⟩ := hR c _ hr
      have ha1a : a1 ≠ a := fun he => hcc (Option.some.inj (ha1.symm.trans (he ▸ ha)))
      have hdom : a1 ∈ s.k.M.2.dom := FinMap.mem_dom.2 (by rw [hpriv]; rfl)
      have hE := context_monotonicity (ℓ := ℓ) (M0 := M0) s.k k' a t hcom a1 ha1a hdom
      have hdom' : a1 ∈ k'.M.2.dom := FinMap.mem_dom.2 (by rw [hE.1, hpriv]; rfl)
      have hT := commit_identities (ℓ := ℓ) (M0 := M0) s.k k' a t hcom
      have hb1 : b = a1 := hV'.2.2.2.2.2.1 b a1 c hb ((hT.1 a1 hdom hdom').trans ha1)
      subst hb1
      obtain ⟨crec, ⟨_, hw, hM⟩, hcrec, _, _⟩ := hcom
      have hcl0 : ∀ q, ownerOf s.k.M q = some b → ownerOf s.k.M q.dual = some b := fun q hq =>
        (hrel q.dual (hcl q (hC c w' x' Λc obsc b hr hcl ha1 q hq))).1
      rw [hM] at hp
      exact hC c w' x' Λc obsc b hr hcl ha1 p (path_owner_closed ha1a hw hdom hcl0 p hp)
  | @commitEmpty cre w x n obs Λ a V k' hown ha hrep hce =>
    intro c w' x' Λc obsc b hr hcl hb p hp
    have hids := identities_emptyCommit hce
    obtain ⟨_, _, _, hM, _, _⟩ := hce
    by_cases hcc : c = cre
    · subst hcc
      simp only [setAt_self, Option.some.injEq] at hr
      exact absurd (congrArg Right.count hr) (Nat.succ_ne_zero n)
    · simp only [setAt_ne _ _ hcc] at hr
      rw [hids] at hb; rw [hM] at hp
      exact hC c w' x' Λc obsc b hr hcl hb p hp
  | @restore i k' hres =>
    intro c w' x' Λ obs b hr; simp at hr
  | forget => exact hC

/-- Completeness of closed views (closed observed views are exact). -/
theorem closed_observed_view_exact : ClosedObservedViewExact (W := W) (X := X) ℓ M0 := by
  intro hv s hs
  suffices h : ∀ s1 s2 : DEMState W X U E C, (distributed ℓ M0).Steps s1 s2 →
      RelatedInvariant ℓ M0 s1 → ClosedViewInvariant M0 s1 → ClosedViewInvariant M0 s2 from
    h _ _ hs ⟨reachable_valid hv (init M0) (.refl _), fun _ _ hr => by simp [distributedInit] at hr⟩
      (fun _ _ _ _ _ _ hr => by simp [distributedInit] at hr)
  intro s1 s2 hst
  induction hst with
  | refl => exact fun _ h => h
  | step hst _ ih =>
    obtain ⟨_, hst⟩ := hst
    exact fun hI hC => ih (relatedInvariant_step hv hst hI) (closedViewInvariant_step hv hst hI hC)

end Entelia.Distributed
