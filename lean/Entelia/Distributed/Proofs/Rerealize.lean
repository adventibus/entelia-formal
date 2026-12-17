/-
  Entelia Distributed Execution Model — Proofs: a local execution realized again from other arrivals
  (`spec/distributed.md`: locality of transitions and distributed executions)

  `rerealize α lw t` keeps the allocation choices of the record `t` and recomputes each read's
  remainder from the arrivals `α`. A realization is its own re-realization, and re-realizing
  from arrivals increased by `Δ` at the endpoints read gives the realization with its reads
  shifted by `Δ`.
-/

import Entelia.Distributed.DistributedExecution
import Entelia.Distributed.Proofs.ShiftedRealization
import Entelia.Distributed.Proofs.OwnCommits
import Entelia.Distributed.Proofs.RunPair

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Re-realization reads a record only up to its reads' remainders. -/
theorem rerealize_congr :
    ∀ (α : Endpoint E → C) (lw : List (LocalStep E C)) (w w' : List (GlobalStep U E C)),
      w.map eraseRemainder = w'.map eraseRemainder → rerealize α lw w = rerealize α lw w'
  | _, [], w, w', _ => by cases w <;> cases w' <;> rfl
  | _, _ :: _, [], [], _ => rfl
  | _, _ :: _, [], _ :: _, h => by simp at h
  | _, _ :: _, _ :: _, [], h => by simp at h
  | α, s :: lw, t :: w, t' :: w', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨ht, hw⟩ := h
    cases s <;> cases t <;> cases t' <;> simp_all [rerealize, eraseRemainder] <;>
      first | exact rerealize_congr _ _ _ _ hw | (constructor <;> first | rfl | exact rerealize_congr _ _ _ _ hw)

theorem eraseRemainder_eraseRemainder (t : GlobalStep U E C) : eraseRemainder (eraseRemainder t) = eraseRemainder t := by
  cases t <;> rfl

/-- The record realized from any arrivals is the same up to the remainders of its reads. -/
theorem rerealize_erase :
    ∀ (α β : Endpoint E → C) (lw : List (LocalStep E C)) (w : List (GlobalStep U E C)),
      (rerealize α lw w).map eraseRemainder = (rerealize β lw w).map eraseRemainder
  | _, _, [], w => by cases w <;> rfl
  | _, _, s :: _, [] => by cases s <;> rfl
  | α, β, s :: lw, t :: w => by
    cases s <;> cases t <;> simp only [rerealize, List.map_cons, eraseRemainder_eraseRemainder] <;>
      first
        | exact congrArg _ (rerealize_erase _ _ lw w)
        | (simp only [eraseRemainder, List.cons.injEq, true_and]; exact rerealize_erase _ _ lw w)

/-- Realizing again keeps only the allocation choices. -/
theorem rerealize_rerealize :
    ∀ (α β : Endpoint E → C) (lw : List (LocalStep E C)) (w : List (GlobalStep U E C)),
      rerealize α lw (rerealize β lw w) = rerealize α lw w
  | _, _, [], w => by cases w <;> rfl
  | _, _, s :: _, [] => by cases s <;> rfl
  | α, β, s :: lw, t :: w => by
    cases s <;> cases t <;> simp only [rerealize, eraseRemainder_eraseRemainder] <;>
      first
        | exact congrArg _ (rerealize_rerealize _ _ lw w)
        | (simp only [eraseRemainder, List.cons.injEq, true_and]; exact rerealize_rerealize _ _ lw w)

/-- A realization from `α` is its own re-realization from `α`. -/
theorem rerealize_of_walk {a : U} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {w : List (GlobalStep U E C)} {ρn : E → E},
      RealizationWalk a ρ α lw w ρn → rerealize α lw w = w
  | _, _, [], [], _, _ => rfl
  | _, _, [], _ :: _, _, h => h.elim
  | _, _, s :: lw, [], _, h => by cases s <;> exact h.elim
  | ρ, α, s :: lw, t :: w, ρn, h => by
    cases s with
    | compute d' => obtain ⟨rfl, hw⟩ := h; simp [rerealize, eraseRemainder, rerealize_of_walk hw]
    | write p d v => obtain ⟨rfl, hw⟩ := h; simp [rerealize, eraseRemainder, rerealize_of_walk hw]
    | read p u v => obtain ⟨rfl, hw⟩ := h; simp [rerealize, eraseRemainder, rerealize_of_walk hw]
    | spawn v e σ => obtain ⟨c, e', rfl, hw⟩ := h; simp [rerealize, eraseRemainder, rerealize_of_walk hw]
    | duplicate q f σ => obtain ⟨c, f', rfl, hw⟩ := h; simp [rerealize, eraseRemainder, rerealize_of_walk hw]
    | transfer p q => obtain ⟨c, rfl, hw⟩ := h; simp [rerealize, eraseRemainder, rerealize_of_walk hw]
    | close e => obtain ⟨rfl, hw⟩ := h; simp [rerealize, eraseRemainder, rerealize_of_walk hw]
    | terminate => obtain ⟨rfl, hw⟩ := h; simp [rerealize, eraseRemainder, rerealize_of_walk hw]

theorem erase_shiftReads (Δ : Endpoint E → C) (w : List (GlobalStep U E C)) :
    (shiftReads Δ w).map eraseRemainder = w.map eraseRemainder := by
  induction w with
  | nil => rfl
  | cons t w ih => cases t <;> simp_all [shiftReads, shiftStep, eraseRemainder]

/-- Re-realizing a realization from arrivals increased by `Δ` at the resources its reads take
    from shifts its reads by `Δ`, and is a realization from those arrivals. -/
theorem rerealize_shift {a : U} {ρ ρn : E → E} {α : Endpoint E → C} {Δ : Endpoint E → C}
    {lw : List (LocalStep E C)} {w : List (GlobalStep U E C)}
    (h : RealizationWalk a ρ α lw w ρn) (hk : ∀ t ∈ w, KeepsShift Δ t) :
    rerealize (shiftedArrivals α Δ ρ) lw w = shiftReads Δ w ∧
      RealizationWalk a ρ (shiftedArrivals α Δ ρ) lw (shiftReads Δ w) ρn := by
  have hw := realizationWalk_shift h hk
  refine ⟨?_, hw⟩
  rw [rerealize_congr _ _ w (shiftReads Δ w) (erase_shiftReads Δ w).symm]
  exact rerealize_of_walk hw

/-! ## Where a realization reads -/

/-- The endpoints a commit from the view `Λ₀` at a state with live channels `L₀` may read: the
    peers of the view's endpoints, and the endpoints of channels not live at the start. -/
def ViewReads (Λ0 : LocalView E C) (L0 : E → Prop) (q : Endpoint E) : Prop :=
  (∃ r, Λ0.owned r ∧ r.dual = q) ∨ ¬ L0 q.channel

/-- Along a realization: every endpoint of the current view is, renamed, an endpoint of the
    initial view or on a channel not live at the start; and every channel live at the start and
    no longer live was closed with both its endpoints in the initial view. -/
structure ReadInvariant (Λ0 : LocalView E C) (L0 : E → Prop) (Λ : LocalView E C) (M : RawState4 U E C)
    (ρ : E → E) : Prop where
  owned : ∀ r, Λ.owned r → Λ0.owned (renameEndpoint ρ r) ∨ ¬ L0 (ρ r.channel)
  gone : ∀ c, L0 c → c ∉ M.1.L → Λ0.owned ⟨c, .pos⟩ ∧ Λ0.owned ⟨c, .neg⟩

theorem readInvariant_rename_ne {Λ0 : LocalView E C} {L0 : E → Prop} {ρ : E → E}
    {e e' : E} {r : Endpoint E} (hne : r.channel ≠ e)
    (h : Λ0.owned (renameEndpoint ρ r) ∨ ¬ L0 (ρ r.channel)) :
    Λ0.owned (renameEndpoint (setAt ρ e e') r) ∨ ¬ L0 (setAt ρ e e' r.channel) := by
  simpa [renameEndpoint, setAt, hne] using h

theorem readInvariant_fresh {Λ0 : LocalView E C} {L0 : E → Prop} [DecidablePred L0] {M : RawState4 U E C} {e' : E} {σ : Sign}
    (hg : ∀ c, L0 c → c ∉ M.1.L → Λ0.owned ⟨c, .pos⟩ ∧ Λ0.owned ⟨c, .neg⟩) (he' : e' ∉ M.1.L) :
    Λ0.owned ⟨e', σ⟩ ∨ ¬ L0 e' := by
  by_cases hL : L0 e'
  · obtain ⟨h1, h2⟩ := hg e' hL he'
    cases σ
    · exact .inl h1
    · exact .inl h2
  · exact .inr hL

/-- Every read of a realization is at an endpoint of `ViewReads`, and every close is of a
    channel with both endpoints there. -/
theorem readsAt_view {ℓ : C → C → Prop} {a : U} {Λ0 : LocalView E C} {L0 : E → Prop} [DecidablePred L0] :
    ∀ (lw : List (LocalStep E C)) (t : List (GlobalStep U E C)) (Λ : LocalView E C) (M : RawState4 U E C)
      (ρ ρf : E → E) (α : Endpoint E → C) (res : Option (LocalView E C)),
      ReadInvariant Λ0 L0 Λ M ρ → LocalExecutionPath ℓ Λ lw res → RealizationWalk a ρ α lw t ρf →
      ExecutionPath ℓ a M t → ∀ s ∈ t, ReadsAt (ViewReads Λ0 L0) s ∧ TransfersAt (ViewReads Λ0 L0) s
  | [], [], _, _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | [], _ :: _, _, _, _, _, _, _, _, _, hr, _ => by simp [RealizationWalk] at hr
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | s :: lw, t :: w, Λ, M, ρ, ρf, α, res, h, hl, hr, ⟨hlt, _, hw⟩ => by
    obtain ⟨hll, hrest⟩ := hl
    obtain ⟨ρ1, α1, hs, hr⟩ := realizationWalk_cons.1 hr
    -- the step itself
    have hstep : ReadsAt (ViewReads Λ0 L0) t ∧ TransfersAt (ViewReads Λ0 L0) t := by
      cases s with
      | read p u v =>
        obtain ⟨rfl, -, -⟩ := hs
        refine ⟨?_, trivial⟩
        rcases h.owned p hll.1 with ho | hn
        · exact .inl ⟨_, ho, rfl⟩
        · exact .inr hn
      | close e =>
        obtain ⟨rfl, -, -⟩ := hs
        refine ⟨⟨?_, ?_⟩, trivial⟩
        · rcases h.owned ⟨e, .neg⟩ hll.2.1 with ho | hn
          · exact .inl ⟨_, ho, rfl⟩
          · exact .inr hn
        · rcases h.owned ⟨e, .pos⟩ hll.1 with ho | hn
          · exact .inl ⟨_, ho, rfl⟩
          · exact .inr hn
      | transfer p q =>
        obtain ⟨_, rfl, -, -⟩ := hs
        refine ⟨trivial, ?_⟩
        show ViewReads Λ0 L0 (renameEndpoint ρ p).dual
        rcases h.owned p hll.1 with ho | hn
        · exact .inl ⟨_, ho, rfl⟩
        · exact .inr hn
      | compute => obtain ⟨rfl, -, -⟩ := hs; exact ⟨trivial, trivial⟩
      | write => obtain ⟨rfl, -, -⟩ := hs; exact ⟨trivial, trivial⟩
      | spawn => obtain ⟨_, _, rfl, -, -⟩ := hs; exact ⟨trivial, trivial⟩
      | duplicate => obtain ⟨_, _, rfl, -, -⟩ := hs; exact ⟨trivial, trivial⟩
      | terminate => obtain ⟨rfl, -, -⟩ := hs; exact ⟨trivial, trivial⟩
    intro s' hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact hstep
    cases hap : applyLocalStep Λ s with
    | none =>
      rw [hap] at hrest
      obtain ⟨rfl, -⟩ := hrest
      cases w with
      | nil => cases hs'
      | cons => cases s <;> simp [applyLocalStep] at hap; simp [RealizationWalk] at hr
    | some Λ1 =>
      rw [hap] at hrest
      refine readsAt_view lw w Λ1 (apply M t) ρ1 ρf α1 res ?_ hrest hr hw s' hs'
      have hL := mem_L_apply M t
      cases s with
      | compute d' =>
        obtain ⟨rfl, hρ, hα⟩ := hs; subst hρ hα
        simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
        exact ⟨h.owned, fun c hc hn => h.gone c hc (fun hm => hn ((hL c).2 hm))⟩
      | write p d v =>
        obtain ⟨rfl, hρ, hα⟩ := hs; subst hρ hα
        simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
        exact ⟨h.owned, fun c hc hn => h.gone c hc (fun hm => hn ((hL c).2 hm))⟩
      | read p u v =>
        obtain ⟨rfl, hρ, hα⟩ := hs; subst hρ hα
        simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
        exact ⟨h.owned, fun c hc hn => h.gone c hc (fun hm => hn ((hL c).2 hm))⟩
      | transfer p q =>
        obtain ⟨c, rfl, hρ, hα⟩ := hs; subst hρ hα
        simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
        exact ⟨fun r hr => h.owned r hr.1, fun c hc hn => h.gone c hc (fun hm => hn ((hL c).2 hm))⟩
      | close e =>
        obtain ⟨rfl, hρ, hα⟩ := hs; subst hρ hα
        simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
        refine ⟨fun r hr => h.owned r hr.1, fun c hc hn => ?_⟩
        by_cases hce : c = ρ1 e
        · subst hce
          rcases h.owned ⟨e, .pos⟩ hll.1 with h1 | h1
          · rcases h.owned ⟨e, .neg⟩ hll.2.1 with h2 | h2
            · exact ⟨h1, h2⟩
            · exact absurd hc h2
          · exact absurd hc h1
        · exact h.gone c hc (fun hm => hn ((hL c).2 ⟨hce, hm⟩))
      | spawn v e σ =>
        obtain ⟨c, e', rfl, hρ, hα⟩ := hs; subst hρ hα
        simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
        obtain ⟨_, _, _, he'⟩ := hlt
        refine ⟨fun r hr => ?_, fun c' hc hn => h.gone c' hc (fun hm => hn ((hL c').2 (.inr hm)))⟩
        rcases hr with hr | rfl
        · have hne : r.channel ≠ e := fun hre => hll.2 ⟨r.sign, by rw [← hre]; exact hr⟩
          exact readInvariant_rename_ne hne (h.owned r hr)
        · simpa [renameEndpoint, setAt] using readInvariant_fresh (σ := σ) h.gone he'
      | duplicate q f σ =>
        obtain ⟨c, f', rfl, hρ, hα⟩ := hs; subst hρ hα
        simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
        obtain ⟨_, _, _, hf'⟩ := hlt
        refine ⟨fun r hr => ?_, fun c' hc hn => h.gone c' hc (fun hm => hn ((hL c').2 (.inr hm)))⟩
        rcases hr with (hr | rfl) | ⟨rfl, -⟩
        · have hne : r.channel ≠ f := fun hre => hll.2 ⟨r.sign, by rw [← hre]; exact hr⟩
          exact readInvariant_rename_ne hne (h.owned r hr)
        · simpa [renameEndpoint, setAt] using readInvariant_fresh (σ := σ) h.gone hf'
        · simpa [renameEndpoint, setAt] using readInvariant_fresh (σ := σ.flip) h.gone hf'
      | terminate => simp [applyLocalStep] at hap

end Entelia.Distributed
