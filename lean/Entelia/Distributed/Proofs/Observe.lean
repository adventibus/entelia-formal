/-
  Entelia DEM — Proofs: observation (D-O)

  A local step reads the view's payloads only on its endpoints, so views that agree on
  `(d, O, h|_O)` have the same legal steps, and their effects agree again.
-/

import Entelia.Distributed.Statements

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C] {ℓ : C → C → Prop}

theorem LView.Agree.names {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) (e : E) :
    Λ1.names e ↔ Λ2.names e :=
  ⟨fun ⟨s, hs⟩ => ⟨s, (h.owned _).1 hs⟩, fun ⟨s, hs⟩ => ⟨s, (h.owned _).2 hs⟩⟩

theorem lLegal_agree {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) :
    ∀ s : LStep E C, LLegal ℓ Λ1 s → LLegal ℓ Λ2 s
  | .comp d', hl => by simp only [LLegal, ← h.priv]; exact hl
  | .write p d v, ⟨hp, hd⟩ => ⟨(h.owned p).1 hp, h.priv ▸ hd⟩
  | .read p u v, ⟨hp, hu⟩ => ⟨(h.owned p).1 hp, (h.inc p hp) ▸ hu⟩
  | .spawn v e σ, ⟨hd, hn⟩ => ⟨h.priv ▸ hd, fun h' => hn ((h.names e).2 h')⟩
  | .dup q f σ, ⟨hq, hn⟩ => ⟨(h.owned q).1 hq, fun h' => hn ((h.names f).2 h')⟩
  | .xfer p q, ⟨hp, hq⟩ => ⟨(h.owned p).1 hp, (h.owned q).1 hq⟩
  | .close e, ⟨hp, hn, hzp, hzn⟩ =>
      ⟨(h.owned _).1 hp, (h.owned _).1 hn, (h.inc _ hp) ▸ hzp, (h.inc _ hn) ▸ hzn⟩
  | .term, hl => fun r h' => hl r ((h.owned r).2 h')

/-- Adding an endpoint with payload `0` keeps agreement. -/
theorem LView.Agree.add {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) (x : Endpoint E) :
    LView.Agree { Λ1 with owned := fun r => Λ1.owned r ∨ r = x, inc := setAt Λ1.inc x 0 }
      { Λ2 with owned := fun r => Λ2.owned r ∨ r = x, inc := setAt Λ2.inc x 0 } := by
  refine ⟨h.priv, fun r => or_congr (h.owned r) Iff.rfl, fun r hr => ?_⟩
  show setAt Λ1.inc x 0 r = setAt Λ2.inc x 0 r
  by_cases hx : r = x
  · simp [setAt, hx]
  · simp only [setAt, hx, ite_false]; exact h.inc r (hr.resolve_right hx)

/-- Restricting the endpoints keeps agreement. -/
theorem LView.Agree.restrict {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) (P : Endpoint E → Prop) :
    LView.Agree { Λ1 with owned := fun r => Λ1.owned r ∧ P r }
      { Λ2 with owned := fun r => Λ2.owned r ∧ P r } :=
  ⟨h.priv, fun r => and_congr (h.owned r) Iff.rfl, fun r hr => h.inc r hr.1⟩

/-- The effect of a dup keeps agreement. -/
theorem LView.Agree.dup {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) (q : Endpoint E) (f : E) (σ : Sign) :
    LView.Agree
      { Λ1 with owned := fun r => (Λ1.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ Λ1.owned q.dual),
                inc := setAt (setAt Λ1.inc ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 }
      { Λ2 with owned := fun r => (Λ2.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ Λ2.owned q.dual),
                inc := setAt (setAt Λ2.inc ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 } := by
  refine ⟨h.priv, fun r => or_congr (or_congr (h.owned r) Iff.rfl)
    (and_congr Iff.rfl (h.owned _)), fun r hr => ?_⟩
  show setAt (setAt Λ1.inc ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 r = setAt (setAt Λ2.inc ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 r
  by_cases hy : r = ⟨f, σ.flip⟩
  · simp [setAt, hy]
  · by_cases hx : r = ⟨f, σ⟩
    · simp [setAt, hx]
    · simp only [setAt, hx, hy, ite_false]
      exact h.inc r ((hr.resolve_right (fun h' => hy h'.1)).resolve_right hx)

/-- The effects of a legal step on agreeing views: both end, or both continue in views
    that agree. -/
theorem lapply_agree {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) :
    ∀ s : LStep E C, (lapply Λ1 s = none ∧ lapply Λ2 s = none) ∨
      ∃ Λ1' Λ2', lapply Λ1 s = some Λ1' ∧ lapply Λ2 s = some Λ2' ∧ Λ1'.Agree Λ2'
  | .comp d' => Or.inr ⟨_, _, rfl, rfl, ⟨rfl, h.owned, h.inc⟩⟩
  | .write p d v => by
    refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, h.owned, fun r hr => ?_⟩⟩
    show setAt Λ1.inc p.dual (Λ1.inc p.dual + v) r = setAt Λ2.inc p.dual (Λ2.inc p.dual + v) r
    by_cases hx : r = p.dual
    · subst hx; simp only [setAt, ite_true, h.inc _ hr]
    · simp only [setAt, hx, ite_false]; exact h.inc r hr
  | .read p u v => by
    refine Or.inr ⟨_, _, rfl, rfl, ⟨by simp only [h.priv], h.owned, fun r hr => ?_⟩⟩
    show setAt Λ1.inc p u r = setAt Λ2.inc p u r
    by_cases hx : r = p
    · simp [setAt, hx]
    · simp only [setAt, hx, ite_false]; exact h.inc r hr
  | .spawn _ e σ => Or.inr ⟨_, _, rfl, rfl, h.add ⟨e, σ⟩⟩
  | .dup q f σ => Or.inr ⟨_, _, rfl, rfl, h.dup q f σ⟩
  | .xfer p q => Or.inr ⟨_, _, rfl, rfl, ⟨h.priv,
      fun r => and_congr (h.owned r) (or_congr Iff.rfl (h.owned _)), fun r hr => h.inc r hr.1⟩⟩
  | .close e => Or.inr ⟨_, _, rfl, rfl, h.restrict (fun r => r.channel ≠ e)⟩
  | .term => Or.inl ⟨rfl, rfl⟩

theorem lExecPath_agree :
    ∀ (lw : List (LStep E C)) (Λ1 Λ2 : LView E C) r1, Λ1.Agree Λ2 → LExecPath ℓ Λ1 lw r1 →
      ∃ r2, LExecPath ℓ Λ2 lw r2 ∧ (r1 = none ↔ r2 = none) ∧
        ∀ Λ1' Λ2', r1 = some Λ1' → r2 = some Λ2' → Λ1'.Agree Λ2'
  | [], Λ1, Λ2, r1, h, hl => by
    refine ⟨some Λ2, rfl, ?_, fun Λ1' Λ2' h1 h2 => ?_⟩
    · simp only [LExecPath] at hl; subst hl; simp
    · simp only [LExecPath] at hl; subst hl
      cases h1; cases h2; exact h
  | s :: lw, Λ1, Λ2, r1, h, ⟨hll, hrest⟩ => by
    rcases lapply_agree h s with ⟨h1, h2⟩ | ⟨Λ1', Λ2', h1, h2, h'⟩
    · rw [h1] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      refine ⟨none, ⟨lLegal_agree h s hll, ?_⟩, Iff.rfl, fun _ _ h1 => by cases h1⟩
      rw [h2]; exact ⟨rfl, rfl⟩
    · rw [h1] at hrest
      obtain ⟨r2, hr2, hn, ha⟩ := lExecPath_agree lw Λ1' Λ2' r1 h' hrest
      refine ⟨r2, ⟨lLegal_agree h s hll, ?_⟩, hn, ha⟩
      rw [h2]; exact hr2

/-- D-O (observation). -/
theorem d_O : D_O (E := E) (C := C) ℓ := by
  intro Λ1 Λ2 lw r1 h ⟨hne, hl⟩
  obtain ⟨r2, hr2, hn, ha⟩ := lExecPath_agree lw Λ1 Λ2 r1 h hl
  exact ⟨r2, ⟨hne, hr2⟩, hn, ha⟩

end Entelia.Distributed
