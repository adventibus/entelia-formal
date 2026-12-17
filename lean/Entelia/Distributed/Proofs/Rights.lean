/-
  Entelia Distributed Execution Model — Proofs: soundness and execution rights (soundness of transitions,
  exclusive rights, at-most-once commit, end of rights at restore)
-/

import Entelia.Distributed.Statements

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem setAt_self {α β : Type} [DecidableEq α] (f : α → β) (x : α) (v : β) :
    setAt f x v x = v := by simp [setAt]

theorem setAt_ne {α β : Type} [DecidableEq α] (f : α → β) {x y : α} (v : β) (h : y ≠ x) :
    setAt f x v y = f y := by simp [setAt, h]

/-- Soundness of transitions (soundness). -/
theorem em_projection : EMProjection (W := W) (X := X) ℓ M0 := by
  intro s s' ⟨l, h⟩
  cases h with
  | acquire => exact Or.inl rfl
  | release => exact Or.inl rfl
  | revoke => exact Or.inl rfl
  | commit _ _ _ _ hc _ => exact Or.inr (Or.inl ⟨_, _, hc⟩)
  | commitEmpty _ _ _ hc => exact Or.inr (Or.inr (Or.inl ⟨_, _, hc⟩))
  | restore hr => exact Or.inr (Or.inr (Or.inr ⟨_, hr⟩))
  | forget => exact Or.inl rfl

/-- Soundness of transitions, corollary. -/
theorem projects_to_em_reachable : ProjectsToEMReachable (W := W) (X := X) ℓ M0 := by
  intro s h
  suffices hs : ∀ s1 s2 : DEMState W X U E C, (distributed ℓ M0).Steps s1 s2 →
      EMReachable ℓ M0 s1.k → EMReachable ℓ M0 s2.k from hs _ _ h (.refl _)
  intro s1 s2 hs
  induction hs with
  | refl => exact id
  | step hst _ ih =>
    intro hk
    refine ih ?_
    rcases em_projection _ _ hst with he | he
    · rw [he]; exact hk
    · exact hk.trans (.single he)

theorem nextRight_cases {w : W} {x : X} {n obs : Nat} {ρ : E → E}
    {r : Option (LocalView E C)} {r' : Option (Right W X E C)}
    (h : NextRight w x n obs ρ r r') :
    r' = none ∨ ∃ Λ'', r' = some ⟨w, x, n + 1, Λ'', obs⟩ := by
  cases r with
  | none => exact Or.inl h
  | some Λ' =>
    obtain ⟨Λ'', _, h⟩ := h
    exact Or.inr ⟨Λ'', h⟩

/-- Issued identities only grow. -/
theorem step_issued {s s' : DEMState W X U E C} {l : Label W X U E C}
    (h : DEMStep ℓ M0 s l s') (y : X) (hy : s.issued y) : s'.issued y := by
  cases h with
  | acquire => exact Or.inl hy
  | release => exact hy
  | revoke => exact hy
  | commit => exact hy
  | commitEmpty => exact hy
  | restore => exact hy
  | forget => exact hy

theorem steps_issued {s s' : DEMState W X U E C} (h : (distributed ℓ M0).Steps s s') (y : X)
    (hy : s.issued y) : s'.issued y := by
  induction h with
  | refl => exact hy
  | step hst _ ih => obtain ⟨_, hst⟩ := hst; exact ih (step_issued hst y hy)

/-- A right held after a step, with an identity already issued before it, was held before
    it by the same executor and holder, with a number no larger. -/
theorem step_held {s s' : DEMState W X U E C} {l : Label W X U E C}
    (h : DEMStep ℓ M0 s l s') {c : ExecutorIdentity U} {r' : Right W X E C}
    (hr' : s'.right c = some r') (hi : s.issued r'.id) :
    ∃ r, s.right c = some r ∧ r.id = r'.id ∧ r.holder = r'.holder ∧ r.count ≤ r'.count := by
  cases h with
  | @acquire cre w x a _ _ _ hx =>
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self, Option.some.injEq] at hr'; subst hr'; exact absurd hi hx
    · simp only [setAt_ne _ _ hc] at hr'; exact ⟨r', hr', rfl, rfl, Nat.le_refl _⟩
  | @release cre =>
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hr'
    · simp only [setAt_ne _ _ hc] at hr'; exact ⟨r', hr', rfl, rfl, Nat.le_refl _⟩
  | @revoke cre =>
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hr'
    · simp only [setAt_ne _ _ hc] at hr'; exact ⟨r', hr', rfl, rfl, Nat.le_refl _⟩
  | @commit cre w x n obs Λ _ _ _ _ _ _ _ hR _ _ _ _ hN =>
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self] at hr'
      rcases nextRight_cases hN with h0 | ⟨Λ'', h1⟩
      · rw [h0] at hr'; cases hr'
      · rw [h1] at hr'; cases hr'
        exact ⟨_, hR, rfl, rfl, Nat.le_succ _⟩
    · simp only [setAt_ne _ _ hc] at hr'; exact ⟨r', hr', rfl, rfl, Nat.le_refl _⟩
  | @commitEmpty cre w x n obs Λ _ _ _ hR _ _ _ =>
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self, Option.some.injEq] at hr'; subst hr'
      exact ⟨_, hR, rfl, rfl, Nat.le_succ _⟩
    · simp only [setAt_ne _ _ hc] at hr'; exact ⟨r', hr', rfl, rfl, Nat.le_refl _⟩
  | restore => simp at hr'
  | forget => exact ⟨r', hr', rfl, rfl, Nat.le_refl _⟩

/-- The per-state invariant of rights. -/
def RightsInvariant (s : DEMState W X U E C) : Prop :=
  (∀ cre r, s.right cre = some r → s.issued r.id) ∧
  (∀ cre cre' r r', s.right cre = some r → s.right cre' = some r' → r.id = r'.id → cre = cre')

theorem rightsInvariant_step {s s' : DEMState W X U E C} {l : Label W X U E C}
    (h : DEMStep ℓ M0 s l s') (hI : RightsInvariant s) : RightsInvariant s' := by
  obtain ⟨hiss, huniq⟩ := hI
  cases h with
  | @acquire cre w x a _ _ _ hx =>
    refine ⟨fun c r hr => ?_, fun c c' r r' hr hr' hrid => ?_⟩
    · by_cases hc : c = cre
      · subst hc; simp only [setAt_self, Option.some.injEq] at hr; subst hr; exact Or.inr rfl
      · simp only [setAt_ne _ _ hc] at hr; exact Or.inl (hiss c r hr)
    · by_cases hc : c = cre <;> by_cases hc' : c' = cre
      · rw [hc, hc']
      · subst hc; simp only [setAt_self, Option.some.injEq] at hr; subst hr
        simp only [setAt_ne _ _ hc'] at hr'
        have := hiss c' r' hr'; simp only at hrid; rw [← hrid] at this; exact absurd this hx
      · subst hc'; simp only [setAt_self, Option.some.injEq] at hr'; subst hr'
        simp only [setAt_ne _ _ hc] at hr
        have := hiss c r hr; simp only at hrid; rw [hrid] at this; exact absurd this hx
      · simp only [setAt_ne _ _ hc, setAt_ne _ _ hc'] at hr hr'
        exact huniq c c' r r' hr hr' hrid
  | @release cre =>
    refine ⟨fun c r hr => ?_, fun c c' r r' hr hr' hrid => ?_⟩
    · by_cases hc : c = cre
      · subst hc; simp [setAt_self] at hr
      · simp only [setAt_ne _ _ hc] at hr; exact hiss c r hr
    · by_cases hc : c = cre
      · subst hc; simp [setAt_self] at hr
      · by_cases hc' : c' = cre
        · subst hc'; simp [setAt_self] at hr'
        · simp only [setAt_ne _ _ hc, setAt_ne _ _ hc'] at hr hr'
          exact huniq c c' r r' hr hr' hrid
  | @revoke cre =>
    refine ⟨fun c r hr => ?_, fun c c' r r' hr hr' hrid => ?_⟩
    · by_cases hc : c = cre
      · subst hc; simp [setAt_self] at hr
      · simp only [setAt_ne _ _ hc] at hr; exact hiss c r hr
    · by_cases hc : c = cre
      · subst hc; simp [setAt_self] at hr
      · by_cases hc' : c' = cre
        · subst hc'; simp [setAt_self] at hr'
        · simp only [setAt_ne _ _ hc, setAt_ne _ _ hc'] at hr hr'
          exact huniq c c' r r' hr hr' hrid
  | @commit cre w x n obs Λ _ _ _ _ _ _ r1 hR _ _ _ _ hN =>
    have hold : ∀ c r, (setAt s.right cre r1 : ExecutorIdentity U → Option (Right W X E C)) c = some r →
        ∃ r0, s.right c = some r0 ∧ r0.id = r.id := by
      intro c r hr
      by_cases hc : c = cre
      · subst hc; simp only [setAt_self] at hr
        rcases nextRight_cases hN with h0 | ⟨Λ'', h1⟩
        · rw [h0] at hr; cases hr
        · rw [h1] at hr; cases hr; exact ⟨_, hR, rfl⟩
      · simp only [setAt_ne _ _ hc] at hr; exact ⟨r, hr, rfl⟩
    refine ⟨fun c r hr => ?_, fun c c' r r' hr hr' hrid => ?_⟩
    · obtain ⟨r0, h0, he⟩ := hold c r hr; rw [← he]; exact hiss c r0 h0
    · obtain ⟨r0, h0, he⟩ := hold c r hr
      obtain ⟨r0', h0', he'⟩ := hold c' r' hr'
      exact huniq c c' r0 r0' h0 h0' (by rw [he, he', hrid])
  | @commitEmpty cre w x n obs Λ _ _ _ hR _ _ _ =>
    have hold : ∀ c r, (setAt s.right cre (some ⟨w, x, n + 1, Λ, obs⟩) :
        ExecutorIdentity U → Option (Right W X E C)) c = some r → ∃ r0, s.right c = some r0 ∧ r0.id = r.id := by
      intro c r hr
      by_cases hc : c = cre
      · subst hc; simp only [setAt_self, Option.some.injEq] at hr; subst hr; exact ⟨_, hR, rfl⟩
      · simp only [setAt_ne _ _ hc] at hr; exact ⟨r, hr, rfl⟩
    refine ⟨fun c r hr => ?_, fun c c' r r' hr hr' hrid => ?_⟩
    · obtain ⟨r0, h0, he⟩ := hold c r hr; rw [← he]; exact hiss c r0 h0
    · obtain ⟨r0, h0, he⟩ := hold c r hr
      obtain ⟨r0', h0', he'⟩ := hold c' r' hr'
      exact huniq c c' r0 r0' h0 h0' (by rw [he, he', hrid])
  | restore => exact ⟨fun _ _ hr => by simp at hr, fun _ _ _ _ hr => by simp at hr⟩
  | forget => exact ⟨hiss, huniq⟩

theorem rightsInvariant_of_reachable {s : DEMState W X U E C} (h : DEMReachable ℓ M0 s) : RightsInvariant s := by
  unfold DEMReachable at h
  suffices hs : ∀ s1 s2 : DEMState W X U E C, (distributed ℓ M0).Steps s1 s2 → RightsInvariant s1 →
      RightsInvariant s2 from hs _ _ h ⟨fun _ _ hr => by simp [distributedInit] at hr,
        fun _ _ _ _ hr => by simp [distributedInit] at hr⟩
  intro s1 s2 hs
  induction hs with
  | refl => exact id
  | step hst _ ih => obtain ⟨_, hst⟩ := hst; exact fun hI => ih (rightsInvariant_step hst hI)

theorem distributedReachable_step {s s' : DEMState W X U E C} (h : DEMReachable ℓ M0 s)
    (hst : (distributed ℓ M0).Step s s') : DEMReachable ℓ M0 s' :=
  StateMachine.Steps.trans h (.single hst)

/-- An issued identity that is not held stays not held. -/
theorem not_held_persist {s1 s2 : DEMState W X U E C} (hs : (distributed ℓ M0).Steps s1 s2) (x : X)
    (hi : s1.issued x) (hn : ¬ ∃ cre r, s1.right cre = some r ∧ r.id = x) :
    ¬ ∃ cre r, s2.right cre = some r ∧ r.id = x := by
  induction hs with
  | refl => exact hn
  | step hst _ ih =>
    obtain ⟨_, hst⟩ := hst
    apply ih (step_issued hst x hi)
    rintro ⟨c, r', hr', rfl⟩
    obtain ⟨r, hr, he, _⟩ := step_held hst hr' hi
    exact hn ⟨c, r, hr, he⟩

/-- A held right keeps its executor and holder, and its number does not decrease. -/
theorem held_same {s1 s2 : DEMState W X U E C} (hs : (distributed ℓ M0).Steps s1 s2)
    {cre : ExecutorIdentity U} {r : Right W X E C} (hi : s1.issued r.id)
    (hU : ∀ c r', s1.right c = some r' → r'.id = r.id → c = cre ∧ r'.holder = r.holder ∧
      r.count ≤ r'.count) :
    ∀ c r', s2.right c = some r' → r'.id = r.id →
      c = cre ∧ r'.holder = r.holder ∧ r.count ≤ r'.count := by
  induction hs with
  | refl => exact hU
  | step hst _ ih =>
    obtain ⟨_, hst⟩ := hst
    apply ih (step_issued hst _ hi)
    intro c r' hr' hrid
    obtain ⟨r0, h0, he, hh, hle⟩ := step_held hst hr' (hrid ▸ hi)
    obtain ⟨hc, hh', hle'⟩ := hU c r0 h0 (he.trans hrid)
    exact ⟨hc, hh.symm.trans hh', Nat.le_trans hle' hle⟩

/-- Exclusive rights. -/
theorem exclusive_rights : ExclusiveRights (W := W) (X := X) ℓ M0 := by
  refine ⟨fun s hs => (rightsInvariant_of_reachable hs).1, fun s hs => (rightsInvariant_of_reachable hs).2, ?_, ?_⟩
  · intro s0 s1 s2 x h0 h01 h12 ⟨cre, r, hr, hx⟩ hn
    have hi : s0.issued x := hx ▸ (rightsInvariant_of_reachable h0).1 cre r hr
    exact not_held_persist h12 x (steps_issued h01 x hi) hn
  · intro s0 s1 cre cre' r r' h0 h01 hr hr' hrid
    have hI := rightsInvariant_of_reachable h0
    have h := held_same h01 (hI.1 cre r hr) (fun c r'' hc hrid' =>
      ⟨hI.2 c cre r'' r hc hr hrid', by rw [hI.2 c cre r'' r hc hr hrid'] at hc; rw [hr] at hc
                                        cases hc; rfl,
       by rw [hI.2 c cre r'' r hc hr hrid'] at hc; rw [hr] at hc; cases hc; exact Nat.le_refl _⟩)
      cre' r' hr' hrid.symm
    exact ⟨h.1.symm, h.2.1.symm⟩

/-- At-most-once commit (at most once). -/
theorem at_most_once : AtMostOnce (W := W) (X := X) ℓ M0 := by
  intro s0 s1 s2 s3 cre cre' w w' x n lw lw' h0 hc01 h12 hc23
  have hI := rightsInvariant_of_reachable h0
  -- the right `x` at `s0` has number `n`
  have hR0 : ∃ Λ obs, s0.right cre = some ⟨w, x, n, Λ, obs⟩ := by
    cases hc01 with
    | commit hR => exact ⟨_, _, hR⟩
    | commitEmpty hR => exact ⟨_, _, hR⟩
  obtain ⟨Λ0, obs0, hR0⟩ := hR0
  have hix : s0.issued x := hI.1 cre _ hR0
  -- at `s1`, the right `x`, if held, has number `n + 1`, at `cre`
  have h1 : ∀ c r', s1.right c = some r' → r'.id = x → c = cre ∧ r'.holder = w ∧
      n + 1 ≤ r'.count := by
    intro c r' hr' hrid
    cases hc01 with
    | @commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN =>
      by_cases hc : c = cre
      · subst hc; simp only [setAt_self] at hr'
        rcases nextRight_cases hN with h0' | ⟨Λ'', h1'⟩
        · rw [h0'] at hr'; cases hr'
        · rw [h1'] at hr'; cases hr'; exact ⟨rfl, rfl, Nat.le_refl _⟩
      · simp only [setAt_ne _ _ hc] at hr'
        exact absurd (hI.2 c cre r' _ hr' hR0 hrid) hc
    | commitEmpty hR =>
      by_cases hc : c = cre
      · subst hc; simp only [setAt_self, Option.some.injEq] at hr'
        rw [hR0] at hR; cases hR; subst hr'; exact ⟨rfl, rfl, Nat.le_refl _⟩
      · simp only [setAt_ne _ _ hc] at hr'
        exact absurd (hI.2 c cre r' _ hr' hR0 hrid) hc
  have hi1 : s1.issued x := step_issued hc01 x hix
  have h2 := held_same (r := ⟨w, x, n + 1, Λ0, obs0⟩) h12 hi1 (fun c r' hr' hrid => h1 c r' hr' hrid)
  cases hc23 with
  | commit hR =>
    have := (h2 _ _ hR rfl).2.2
    exact absurd this (Nat.not_succ_le_self n)
  | commitEmpty hR =>
    have := (h2 _ _ hR rfl).2.2
    exact absurd this (Nat.not_succ_le_self n)

/-- End of rights at restore. -/
theorem restore_ends_rights : RestoreEndsRights (W := W) (X := X) ℓ M0 := by
  refine ⟨fun s s' i h cre => by cases h; rfl, ?_⟩
  intro s0 s1 s2 i cre r h0 hres h12 hr cre' r' hr' hrid
  have hi : s0.issued r.id := (rightsInvariant_of_reachable h0).1 cre r hr
  have hi1 : s1.issued r.id := step_issued hres _ hi
  have hn : ¬ ∃ c r'', s1.right c = some r'' ∧ r''.id = r.id := by
    rintro ⟨c, r'', h1, _⟩; cases hres; simp at h1
  exact not_held_persist h12 r.id hi1 hn ⟨cre', r', hr', hrid⟩

end Entelia.Distributed
