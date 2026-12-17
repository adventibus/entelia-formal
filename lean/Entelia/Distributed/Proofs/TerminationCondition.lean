/-
  Entelia Distributed Execution Model — Proofs: necessity of the termination condition

  Along a realization, an endpoint the executor owned at `k` is still its own, or was in
  the view; an owned local endpoint that maps to such an endpoint maps to one in the view;
  a channel of the executor at `k` that is gone was in the view. Then a `duplicate` or `transfer`
  with a hidden endpoint is not legal. Since the Foundation allows self-targets, a `duplicate` or
  `transfer` whose peer is a hidden endpoint of the executor is legal, so only the `terminate` clause
  of the side conditions is forced.
-/

import Entelia.Distributed.Proofs.Simulation

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem mem_ownedRefs {M : RawState4 U E C} {p : Endpoint E} {a : U} (h : ownerOf M p = some a) :
    p ∈ M.1.ownedEndpoints a := by
  obtain ⟨hp, ho⟩ := ownerOf_eq_some.1 h
  show (if hp : p.channel ∈ M.1.L then decide (M.1.o ⟨p, hp⟩ = a) else false) = true
  simp [hp, ho]

/-- The exactness invariant, relative to the state `k` and view `Λ` at the start. -/
structure ExactnessInvariant (k : EMState U E C) (a : U) (Λ Λi : LocalView E C) (M : RawState4 U E C)
    (ρ : E → E) (N : E → Prop) : Prop where
  fix : ∀ e, ¬ N e → ρ e = e
  keep : ∀ p, ownerOf k.M p = some a → ownerOf M p = some a ∨ Λ.owned p
  loc : ∀ r, Λi.owned r → ownerOf k.M (renameEndpoint ρ r) = some a → Λ.owned (renameEndpoint ρ r)
  gone : ∀ p, ownerOf k.M p = some a → p.channel ∉ M.1.L → Λ.owned p

section

variable {k : EMState U E C} {a : U} {Λ : LocalView E C}

theorem ExactnessInvariant.alloc_duplicate {Λi : LocalView E C} {g : SharedState U E C} {m m' : FinMap U C} {ρ : E → E}
    {N : E → Prop} {f f' : E} {σ : Sign} {c : U} {P : Prop}
    (h : ExactnessInvariant k a Λ Λi (g, m) ρ N) (hf : ¬ Λi.KnowsChannel f) (hf' : f' ∉ g.L) :
    ExactnessInvariant k a Λ
      { Λi with owned := fun r => (Λi.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ P),
                incoming := setAt (setAt Λi.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 }
      ((g.addChannelOrient σ f' a c : SharedState U E C), m') (setAt ρ f f')
      (fun x => N x ∨ x = f) := by
  have hold : ∀ r, Λi.owned r → r.channel ≠ f := fun r hr he => hf ⟨r.sign, by
    have : r = ⟨f, r.sign⟩ := endpoint_eq he rfl
    rw [← this]; exact hr⟩
  have hnew : ∀ s, renameEndpoint (setAt ρ f f') ⟨f, s⟩ = ⟨f', s⟩ := fun s => by simp [renameEndpoint, setAt]
  refine ⟨fun e he => ?_, fun p hp => ?_, ?_, fun p hp hL => ?_⟩
  · have hef : e ≠ f := fun h' => he (Or.inr h')
    simp only [setAt, hef, ite_false]; exact h.fix e (fun h' => he (Or.inl h'))
  · rcases h.keep p hp with ho | ho
    · left
      have hL : p.channel ∈ g.L := ownerOf_isSome.1 (by rw [ho]; rfl)
      rw [ownerOf_addChannelOrient]; simp only [hL, ite_true]
      exact (ownerOf_data g m m' _).trans ho
    · exact Or.inr ho
  · rintro r ((hr | rfl) | ⟨rfl, _⟩) hk
    · have : renameEndpoint (setAt ρ f f') r = renameEndpoint ρ r := by simp [renameEndpoint, setAt, hold r hr]
      rw [this] at hk ⊢; exact h.loc r hr hk
    · rw [hnew] at hk ⊢; exact h.gone _ hk hf'
    · rw [hnew] at hk ⊢; exact h.gone _ hk hf'
  · exact h.gone p hp (fun h' => hL ((mem_addChannelOrient g σ f' a c _).2 (Or.inr h')))

/-- The same for an allocation whose other end is not in the view (spawn). -/
theorem ExactnessInvariant.alloc_spawn {Λi : LocalView E C} {g : SharedState U E C} {m m' : FinMap U C} {ρ : E → E}
    {N : E → Prop} {f f' : E} {σ : Sign} {c : U}
    (h : ExactnessInvariant k a Λ Λi (g, m) ρ N) (hf : ¬ Λi.KnowsChannel f) (hf' : f' ∉ g.L) :
    ExactnessInvariant k a Λ
      { Λi with owned := fun r => Λi.owned r ∨ r = ⟨f, σ⟩, incoming := setAt Λi.incoming ⟨f, σ⟩ 0 }
      ((g.addChannelOrient σ f' a c : SharedState U E C), m') (setAt ρ f f')
      (fun x => N x ∨ x = f) := by
  have h1 := ExactnessInvariant.alloc_duplicate (m' := m') (σ := σ) (c := c) (P := False) h hf hf'
  exact ⟨h1.fix, h1.keep, fun r hr hk => h1.loc r (Or.inl hr) hk,
    fun p hp hL => h1.gone p hp hL⟩

theorem terminationCondition_of_walk :
    ∀ (lw : List (LocalStep E C)) (t : List (GlobalStep U E C)) (Λi : LocalView E C) (M : RawState4 U E C)
      (ρ ρf : E → E) (α : Endpoint E → C) (N : E → Prop) [DecidablePred N] (r : Option (LocalView E C)),
      ExactnessInvariant k a Λ Λi M ρ N → LocalExecutionPath ℓ Λi lw r → RealizationWalk a ρ α lw t ρf → ExecutionPath ℓ a M t →
      TerminationCondition k a Λ lw
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hr, _ => by cases ‹LocalStep E C› <;> simp [RealizationWalk] at hr
  | s :: lw, t :: w, Λi, ⟨g, m⟩, ρ, ρf, α, N, _, r, h, hl, hr, ⟨hlt, hat, hw⟩ => by
    obtain ⟨hll, hrest⟩ := hl
    cases s with
    | compute d' =>
      obtain ⟨rfl, hr⟩ := hr
      simp only [applyLocalStep] at hrest
      exact terminationCondition_of_walk lw w { Λi with data := d' } (apply (g, m) (.compute a d')) ρ ρf α N r ⟨h.fix, h.keep, h.loc, h.gone⟩ hrest hr hw
    | write p d v =>
      obtain ⟨rfl, hr⟩ := hr
      simp only [applyLocalStep] at hrest
      obtain ⟨hpL, _⟩ := hlt
      refine terminationCondition_of_walk lw w _ _ ρ ρf α N r ?_ hrest hr hw
      simp only [apply, hpL, ↓reduceDIte]
      exact ⟨h.fix, h.keep, h.loc, h.gone⟩
    | read p u v =>
      obtain ⟨rfl, hr⟩ := hr
      simp only [applyLocalStep] at hrest
      obtain ⟨hpL, _, d, hd⟩ := hlt
      have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨(renameEndpoint ρ p).dual, hpL⟩ : LiveEndpoint g.L))) =
          some d := hd
      refine terminationCondition_of_walk lw w _ _ ρ ρf α N r ?_ hrest hr hw
      simp only [apply, hpL, ↓reduceDIte, hd']
      exact ⟨h.fix, h.keep, h.loc, h.gone⟩
    | spawn v e σ =>
      obtain ⟨c, e', rfl, hr⟩ := hr
      simp only [applyLocalStep] at hrest
      obtain ⟨_, hne⟩ := hll
      obtain ⟨_, _, _, he'⟩ := hlt
      exact terminationCondition_of_walk lw w _ _ _ ρf _ _ r (h.alloc_spawn hne he') hrest hr hw
    | duplicate q f σ =>
      obtain ⟨c, f', rfl, hr⟩ := hr
      simp only [applyLocalStep] at hrest
      obtain ⟨_, hne⟩ := hll
      obtain ⟨_, _, _, hf'⟩ := hlt
      exact terminationCondition_of_walk lw w _ _ _ ρf _ _ r (h.alloc_duplicate hne hf') hrest hr hw
    | transfer p q =>
      obtain ⟨c, rfl, hr⟩ := hr
      simp only [applyLocalStep] at hrest
      obtain ⟨hp, _⟩ := hll
      obtain ⟨hpL, _, _, _⟩ := hlt
      refine terminationCondition_of_walk lw w _ _ ρ ρf α N r ?_ hrest hr hw
      simp only [apply, hpL, ↓reduceDIte]
      refine ⟨h.fix, fun x hx => ?_, fun r0 ⟨hr0, _⟩ hk => h.loc r0 hr0 hk, fun x hx hL => h.gone x hx hL⟩
      rcases h.keep x hx with ho | ho
      · show ownerOf (g.reassign _ _, m) x = some a ∨ _
        rw [ownerOf_reassign]
        split
        · next hxp => right; simp only at hxp; subst hxp; exact h.loc p hp hx
        · exact Or.inl ho
      · exact Or.inr ho
    | close e =>
      obtain ⟨rfl, hr⟩ := hr
      simp only [applyLocalStep] at hrest
      obtain ⟨hpos, hneg, _, _⟩ := hll
      have hloc : ∀ x : Endpoint E, x.channel = ρ e → ownerOf k.M x = some a → Λ.owned x := by
        intro x hx hk
        obtain ⟨xc, xs⟩ := x
        simp only at hx; subst hx
        cases xs
        · exact h.loc _ hpos hk
        · exact h.loc _ hneg hk
      refine terminationCondition_of_walk lw w _ _ ρ ρf α N r ?_ hrest hr hw
      refine ⟨h.fix, fun x hx => ?_, fun r0 ⟨hr0, _⟩ hk => h.loc r0 hr0 hk, fun x hx hL => ?_⟩
      · rcases h.keep x hx with ho | ho
        · show ownerOf (g.removeChannel _, m) x = some a ∨ _
          rw [ownerOf_removeChannel]
          split
          · next hxe => exact Or.inr (hloc x hxe hx)
          · exact Or.inl ho
        · exact Or.inr ho
      · by_cases hxe : x.channel = ρ e
        · exact hloc x hxe hx
        · exact h.gone x hx (fun h' => hL ((mem_L_apply (g, m) (.close (ρ e)) x.channel).2 ⟨hxe, h'⟩))
    | terminate =>
      obtain ⟨rfl, _⟩ := hr
      simp only [applyLocalStep] at hrest
      obtain ⟨rfl, _⟩ := hrest
      refine ⟨fun p hp => ?_, trivial⟩
      rcases h.keep p hp with ho | ho
      · exact absurd (hlt.2 ▸ mem_ownedRefs ho) (FinSet.not_mem_empty _)
      · exact ho

end

/-- Necessity of the termination condition. -/
theorem termination_condition_necessary : TerminationConditionNecessary ℓ M0 := by
  intro Λ obs k cre a lw r t ρ _ _ _ hlx hreal
  exact terminationCondition_of_walk (k := k) (a := a) (Λ := Λ) lw t Λ k.M id ρ _ (fun _ => False) r
    ⟨fun _ _ => rfl, fun _ hp => Or.inl hp, fun r0 hr0 _ => by rw [renameEndpoint_id]; exact hr0,
      fun _ hp hL => absurd (ownerOf_isSome.1 (by rw [hp]; rfl)) hL⟩
    hlx.2 hreal.1 hreal.2.2.1

end Entelia.Distributed
