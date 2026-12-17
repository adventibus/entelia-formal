/-
  Entelia Distributed Execution Model — Proofs: observation (sufficiency of the observation)

  A local step reads the view's payloads only on its endpoints, so views that agree on
  `(d, O, h|_O)` have the same legal steps, and their effects agree again.
-/

import Entelia.Distributed.Statements

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C] {ℓ : C → C → Prop}

theorem LocalView.Agree.knowsChannel_iff {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) (e : E) :
    Λ1.KnowsChannel e ↔ Λ2.KnowsChannel e :=
  ⟨fun ⟨s, hs⟩ => ⟨s, (h.owned _).1 hs⟩, fun ⟨s, hs⟩ => ⟨s, (h.owned _).2 hs⟩⟩

theorem legalLocalStep_agree {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) :
    ∀ s : LocalStep E C, LegalLocalStep ℓ Λ1 s → LegalLocalStep ℓ Λ2 s
  | .compute d', hl => by simp only [LegalLocalStep, ← h.data]; exact hl
  | .write p d v, ⟨hp, hd⟩ => ⟨(h.owned p).1 hp, h.data ▸ hd⟩
  | .read p u v, ⟨hp, hu⟩ => ⟨(h.owned p).1 hp, (h.incoming p hp) ▸ hu⟩
  | .spawn v e σ, ⟨hd, hn⟩ => ⟨h.data ▸ hd, fun h' => hn ((h.knowsChannel_iff e).2 h')⟩
  | .duplicate q f σ, ⟨hq, hn⟩ => ⟨(h.owned q).1 hq, fun h' => hn ((h.knowsChannel_iff f).2 h')⟩
  | .transfer p q, ⟨hp, hq⟩ => ⟨(h.owned p).1 hp, (h.owned q).1 hq⟩
  | .close e, ⟨hp, hn, hzp, hzn⟩ =>
      ⟨(h.owned _).1 hp, (h.owned _).1 hn, (h.incoming _ hp) ▸ hzp, (h.incoming _ hn) ▸ hzn⟩
  | .terminate, hl => fun r h' => hl r ((h.owned r).2 h')

/-- Adding an endpoint with payload `0` keeps agreement. -/
theorem LocalView.Agree.add {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) (x : Endpoint E) :
    LocalView.Agree { Λ1 with owned := fun r => Λ1.owned r ∨ r = x, incoming := setAt Λ1.incoming x 0 }
      { Λ2 with owned := fun r => Λ2.owned r ∨ r = x, incoming := setAt Λ2.incoming x 0 } := by
  refine ⟨h.data, fun r => or_congr (h.owned r) Iff.rfl, fun r hr => ?_⟩
  show setAt Λ1.incoming x 0 r = setAt Λ2.incoming x 0 r
  by_cases hx : r = x
  · simp [setAt, hx]
  · simp only [setAt, hx, ite_false]; exact h.incoming r (hr.resolve_right hx)

/-- Restricting the endpoints keeps agreement. -/
theorem LocalView.Agree.restrict {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) (P : Endpoint E → Prop) :
    LocalView.Agree { Λ1 with owned := fun r => Λ1.owned r ∧ P r }
      { Λ2 with owned := fun r => Λ2.owned r ∧ P r } :=
  ⟨h.data, fun r => and_congr (h.owned r) Iff.rfl, fun r hr => h.incoming r hr.1⟩

/-- The effect of a dup keeps agreement. -/
theorem LocalView.Agree.duplicate {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) (q : Endpoint E) (f : E) (σ : Sign) :
    LocalView.Agree
      { Λ1 with owned := fun r => (Λ1.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ Λ1.owned q.dual),
                incoming := setAt (setAt Λ1.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 }
      { Λ2 with owned := fun r => (Λ2.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ Λ2.owned q.dual),
                incoming := setAt (setAt Λ2.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 } := by
  refine ⟨h.data, fun r => or_congr (or_congr (h.owned r) Iff.rfl)
    (and_congr Iff.rfl (h.owned _)), fun r hr => ?_⟩
  show setAt (setAt Λ1.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 r = setAt (setAt Λ2.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 r
  by_cases hy : r = ⟨f, σ.flip⟩
  · simp [setAt, hy]
  · by_cases hx : r = ⟨f, σ⟩
    · simp [setAt, hx]
    · simp only [setAt, hx, hy, ite_false]
      exact h.incoming r ((hr.resolve_right (fun h' => hy h'.1)).resolve_right hx)

/-- The effects of a legal step on agreeing views: both end, or both continue in views
    that agree. -/
theorem applyLocalStep_agree {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) :
    ∀ s : LocalStep E C, (applyLocalStep Λ1 s = none ∧ applyLocalStep Λ2 s = none) ∨
      ∃ Λ1' Λ2', applyLocalStep Λ1 s = some Λ1' ∧ applyLocalStep Λ2 s = some Λ2' ∧ Λ1'.Agree Λ2'
  | .compute d' => Or.inr ⟨_, _, rfl, rfl, ⟨rfl, h.owned, h.incoming⟩⟩
  | .write p d v => by
    refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, h.owned, fun r hr => ?_⟩⟩
    show setAt Λ1.incoming p.dual (Λ1.incoming p.dual + v) r = setAt Λ2.incoming p.dual (Λ2.incoming p.dual + v) r
    by_cases hx : r = p.dual
    · subst hx; simp only [setAt, ite_true, h.incoming _ hr]
    · simp only [setAt, hx, ite_false]; exact h.incoming r hr
  | .read p u v => by
    refine Or.inr ⟨_, _, rfl, rfl, ⟨by simp only [h.data], h.owned, fun r hr => ?_⟩⟩
    show setAt Λ1.incoming p u r = setAt Λ2.incoming p u r
    by_cases hx : r = p
    · simp [setAt, hx]
    · simp only [setAt, hx, ite_false]; exact h.incoming r hr
  | .spawn _ e σ => Or.inr ⟨_, _, rfl, rfl, h.add ⟨e, σ⟩⟩
  | .duplicate q f σ => Or.inr ⟨_, _, rfl, rfl, h.duplicate q f σ⟩
  | .transfer p q => Or.inr ⟨_, _, rfl, rfl, ⟨h.data,
      fun r => and_congr (h.owned r) (or_congr Iff.rfl (h.owned _)), fun r hr => h.incoming r hr.1⟩⟩
  | .close e => Or.inr ⟨_, _, rfl, rfl, h.restrict (fun r => r.channel ≠ e)⟩
  | .terminate => Or.inl ⟨rfl, rfl⟩

theorem localExecutionPath_agree :
    ∀ (lw : List (LocalStep E C)) (Λ1 Λ2 : LocalView E C) r1, Λ1.Agree Λ2 → LocalExecutionPath ℓ Λ1 lw r1 →
      ∃ r2, LocalExecutionPath ℓ Λ2 lw r2 ∧ (r1 = none ↔ r2 = none) ∧
        ∀ Λ1' Λ2', r1 = some Λ1' → r2 = some Λ2' → Λ1'.Agree Λ2'
  | [], Λ1, Λ2, r1, h, hl => by
    refine ⟨some Λ2, rfl, ?_, fun Λ1' Λ2' h1 h2 => ?_⟩
    · simp only [LocalExecutionPath] at hl; subst hl; simp
    · simp only [LocalExecutionPath] at hl; subst hl
      cases h1; cases h2; exact h
  | s :: lw, Λ1, Λ2, r1, h, ⟨hll, hrest⟩ => by
    rcases applyLocalStep_agree h s with ⟨h1, h2⟩ | ⟨Λ1', Λ2', h1, h2, h'⟩
    · rw [h1] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      refine ⟨none, ⟨legalLocalStep_agree h s hll, ?_⟩, Iff.rfl, fun _ _ h1 => by cases h1⟩
      rw [h2]; exact ⟨rfl, rfl⟩
    · rw [h1] at hrest
      obtain ⟨r2, hr2, hn, ha⟩ := localExecutionPath_agree lw Λ1' Λ2' r1 h' hrest
      refine ⟨r2, ⟨legalLocalStep_agree h s hll, ?_⟩, hn, ha⟩
      rw [h2]; exact hr2

/-- Sufficiency of the observation (observation). -/
theorem observation_suffices : ObservationSuffices (E := E) (C := C) ℓ := by
  intro Λ1 Λ2 lw r1 h ⟨hne, hl⟩
  obtain ⟨r2, hr2, hn, ha⟩ := localExecutionPath_agree lw Λ1 Λ2 r1 h hl
  exact ⟨r2, ⟨hne, hr2⟩, hn, ha⟩

end Entelia.Distributed
