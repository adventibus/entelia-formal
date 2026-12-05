/-
  Entelia DEM — Proofs: D-T exactness

  Along a realization, an endpoint the executor owned at `k` is still its own, or was in
  the view; an owned local endpoint that maps to such an endpoint maps to one in the view;
  a channel of the executor at `k` that is gone was in the view. Then a `dup` or `xfer`
  over a connection whose peer is a hidden endpoint of the executor is not legal (a
  connection joins two different executors), and neither is `rede` with a hidden endpoint.
-/

import Entelia.Distributed.Proofs.Sim

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem ownerOf_of_mem {g : SharedState U E C} {m : FinMap U C} {x : Ref E} (hx : x.chan ∈ g.L) :
    ownerOf (g, m) x = some (g.o ⟨x, hx⟩) := by simp [ownerOf, hx]

theorem mem_ownedRefs {M : RawState4 U E C} {p : Ref E} {a : U} (h : ownerOf M p = some a) :
    p ∈ M.1.ownedRefs a := by
  obtain ⟨hp, ho⟩ := ownerOf_eq_some.1 h
  show (if hp : p.chan ∈ M.1.L then decide (M.1.o ⟨p, hp⟩ = a) else false) = true
  simp [hp, ho]

/-- The exactness invariant, relative to the state `k` and view `Λ` at the start. -/
structure XInv (k : EState U E C) (a : U) (Λ Λi : LView E C) (M : RawState4 U E C)
    (ρ : E → E) (N : E → Prop) : Prop where
  fix : ∀ e, ¬ N e → ρ e = e
  keep : ∀ p, ownerOf k.M p = some a → ownerOf M p = some a ∨ Λ.owned p
  loc : ∀ r, Λi.owned r → ownerOf k.M (rn ρ r) = some a → Λ.owned (rn ρ r)
  gone : ∀ p, ownerOf k.M p = some a → p.chan ∉ M.1.L → Λ.owned p

section

variable {k : EState U E C} {a : U} {Λ : LView E C}

theorem XInv.alloc {Λi : LView E C} {g : SharedState U E C} {m m' : FinMap U C} {ρ : E → E}
    {N : E → Prop} {f f' : E} {σ : Sign} {c : U}
    (h : XInv k a Λ Λi (g, m) ρ N) (hf : ¬ Λi.names f) (hf' : f' ∉ g.L) :
    XInv k a Λ
      { Λi with owned := fun r => Λi.owned r ∨ r = ⟨f, σ⟩, inc := setAt Λi.inc ⟨f, σ⟩ 0 }
      ((g.addChannelOrient σ f' a c : SharedState U E C), m') (setAt ρ f f')
      (fun x => N x ∨ x = f) := by
  have hold : ∀ r, Λi.owned r → r.chan ≠ f := fun r hr he => hf ⟨r.sign, by
    have : r = ⟨f, r.sign⟩ := ref_eq he rfl
    rw [← this]; exact hr⟩
  refine ⟨fun e he => ?_, fun p hp => ?_, ?_, fun p hp hL => ?_⟩
  · have hef : e ≠ f := fun h' => he (Or.inr h')
    simp only [setAt, hef, ite_false]; exact h.fix e (fun h' => he (Or.inl h'))
  · rcases h.keep p hp with ho | ho
    · left
      have hL : p.chan ∈ g.L := ownerOf_isSome.1 (by rw [ho]; rfl)
      rw [ownerOf_addChannelOrient]; simp only [hL, ite_true]
      exact (ownerOf_priv g m m' _).trans ho
    · exact Or.inr ho
  · rintro r (hr | rfl) hk
    · have : rn (setAt ρ f f') r = rn ρ r := by simp [rn, setAt, hold r hr]
      rw [this] at hk ⊢; exact h.loc r hr hk
    · have : rn (setAt ρ f f') ⟨f, σ⟩ = ⟨f', σ⟩ := by simp [rn, setAt]
      rw [this] at hk ⊢; exact h.gone _ hk hf'
  · exact h.gone p hp (fun h' => hL ((mem_addChannelOrient g σ f' a c _).2 (Or.inr h')))

/-- A local name `q` not allocated so far is its own actual name. -/
theorem XInv.rn_fix {Λi : LView E C} {M : RawState4 U E C} {ρ : E → E} {N : E → Prop}
    (h : XInv k a Λ Λi M ρ N) {q : Ref E} (hq : ¬ N q.chan) : rn ρ q = q :=
  ref_eq (h.fix _ hq) rfl

/-- The side condition of a `dup` or `xfer` over `q`, from the peer's actual owner. -/
theorem XInv.side {Λi : LView E C} {g : SharedState U E C} {m : FinMap U C} {ρ : E → E}
    {N : E → Prop} [DecidablePred N] (h : XInv k a Λ Λi (g, m) ρ N) {q : Ref E} {b : U}
    (hq : (rn ρ q).chan ∈ g.L) (hb : g.o (Endpoint.dual ⟨rn ρ q, hq⟩) = b) (hab : a ≠ b) :
    N q.chan ∨ Λ.owned q.dual ∨ ownerOf k.M q.dual ≠ some a := by
  by_cases hN : N q.chan
  · exact Or.inl hN
  · right
    by_cases ho : ownerOf k.M q.dual = some a
    · left
      rcases h.keep q.dual ho with hi | hi
      · exfalso
        have h1 : ownerOf (g, m) (rn ρ q).dual = some b := by
          rw [← hb]; exact ownerOf_of_mem (x := (rn ρ q).dual) hq
        rw [h.rn_fix hN, hi] at h1
        exact hab (Option.some.inj h1)
      · exact hi
    · exact Or.inr ho

theorem side_exact :
    ∀ (lw : List (LStep E C)) (t : List (TStep U E C)) (Λi : LView E C) (M : RawState4 U E C)
      (ρ ρf : E → E) (α : Ref E → C) (N : E → Prop) [DecidablePred N] (r : Option (LView E C)),
      XInv k a Λ Λi M ρ N → LExecPath ℓ Λi lw r → RPath a ρ α lw t ρf → ExecPath ℓ a M t →
      SidePath k a Λ N lw
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hr, _ => by cases ‹LStep E C› <;> simp [RPath] at hr
  | s :: lw, t :: w, Λi, ⟨g, m⟩, ρ, ρf, α, N, _, r, h, hl, hr, ⟨hlt, hat, hw⟩ => by
    obtain ⟨hll, hrest⟩ := hl
    cases s with
    | comp d' =>
      obtain ⟨rfl, hr⟩ := hr
      simp only [lapply] at hrest
      exact side_exact lw w { Λi with priv := d' } (apply (g, m) (.comp a d')) ρ ρf α N r ⟨h.fix, h.keep, h.loc, h.gone⟩ hrest hr hw
    | write p d v =>
      obtain ⟨rfl, hr⟩ := hr
      simp only [lapply] at hrest
      obtain ⟨hpL, _⟩ := hlt
      refine side_exact lw w _ _ ρ ρf α N r ?_ hrest hr hw
      simp only [apply, hpL, ↓reduceDIte]
      exact ⟨h.fix, h.keep, h.loc, h.gone⟩
    | read p u v =>
      obtain ⟨rfl, hr⟩ := hr
      simp only [lapply] at hrest
      obtain ⟨hpL, _, d, hd⟩ := hlt
      have hd' : m.lookup (g.o (Endpoint.dual (⟨(rn ρ p).dual, hpL⟩ : Endpoint g.L))) =
          some d := hd
      refine side_exact lw w _ _ ρ ρf α N r ?_ hrest hr hw
      simp only [apply, hpL, ↓reduceDIte, hd']
      exact ⟨h.fix, h.keep, h.loc, h.gone⟩
    | spawn v e σ =>
      obtain ⟨c, e', rfl, hr⟩ := hr
      simp only [lapply] at hrest
      obtain ⟨_, hne⟩ := hll
      obtain ⟨_, _, _, he'⟩ := hlt
      exact side_exact lw w _ _ _ ρf _ _ r (h.alloc hne he') hrest hr hw
    | dup q f σ =>
      obtain ⟨c, f', rfl, hr⟩ := hr
      simp only [lapply] at hrest
      obtain ⟨_, _, hne⟩ := hll
      obtain ⟨hq, ⟨_, hb, hab⟩, hf'⟩ := hlt
      exact ⟨h.side hq hb hab, side_exact lw w _ _ _ ρf _ _ r (h.alloc hne hf') hrest hr hw⟩
    | xfer p q =>
      obtain ⟨c, rfl, hr⟩ := hr
      simp only [lapply] at hrest
      obtain ⟨hp, _, _⟩ := hll
      obtain ⟨hpL, hq, ⟨_, hb, hab⟩⟩ := hlt
      have hoa : g.o ⟨rn ρ p, hpL⟩ = a := by
        have := hat; simp only [actor] at this
        rw [ownerOf_of_mem hpL] at this; exact Option.some.inj this
      rw [hoa] at hab
      refine ⟨h.side hq hb hab, side_exact lw w _ _ ρ ρf α N r ?_ hrest hr hw⟩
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
      simp only [lapply] at hrest
      obtain ⟨hpos, hneg, _, _⟩ := hll
      have hloc : ∀ x : Ref E, x.chan = ρ e → ownerOf k.M x = some a → Λ.owned x := by
        intro x hx hk
        obtain ⟨xc, xs⟩ := x
        simp only at hx; subst hx
        cases xs
        · exact h.loc _ hpos hk
        · exact h.loc _ hneg hk
      refine side_exact lw w _ _ ρ ρf α N r ?_ hrest hr hw
      refine ⟨h.fix, fun x hx => ?_, fun r0 ⟨hr0, _⟩ hk => h.loc r0 hr0 hk, fun x hx hL => ?_⟩
      · rcases h.keep x hx with ho | ho
        · show ownerOf (g.removeChannel _, m) x = some a ∨ _
          rw [ownerOf_removeChannel]
          split
          · next hxe => exact Or.inr (hloc x hxe hx)
          · exact Or.inl ho
        · exact Or.inr ho
      · by_cases hxe : x.chan = ρ e
        · exact hloc x hxe hx
        · exact h.gone x hx (fun h' => hL ((mem_L_apply (g, m) (.redc (ρ e)) x.chan).2 ⟨hxe, h'⟩))
    | term =>
      obtain ⟨rfl, _⟩ := hr
      simp only [lapply] at hrest
      obtain ⟨rfl, _⟩ := hrest
      refine ⟨fun p hp => ?_, trivial⟩
      rcases h.keep p hp with ho | ho
      · exact absurd (hlt.2 ▸ mem_ownedRefs ho) (FinSet.not_mem_empty _)
      · exact ho

end

/-- D-T exactness. -/
theorem d_T_exact : D_T_exact ℓ M0 := by
  intro Λ obs k cre a lw r t ρ _ _ _ hlx hreal
  exact side_exact (k := k) (a := a) (Λ := Λ) lw t Λ k.M id ρ _ (fun _ => False) r
    ⟨fun _ _ => rfl, fun _ hp => Or.inl hp, fun r0 hr0 _ => by rw [rn_id]; exact hr0,
      fun _ hp hL => absurd (ownerOf_isSome.1 (by rw [hp]; rfl)) hL⟩
    hlx.2 hreal.1 hreal.2.2.1

end Entelia.Distributed
