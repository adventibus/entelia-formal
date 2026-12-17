/-
  Entelia-Core — Proofs: local paths of Standard Program commits

  Facts about local executions used by the programs of the User program to the Root program: a path splits
  at an append; reads and Computes keep the endpoints a view owns; an intake consists of reads and
  Computes; and a non-empty commit of `B_τ[P]` that does not end the executor is its intake,
  its transition's fragment and the final Compute, along one path.
-/

import Entelia.Core.StandardProgram.Proofs.Translation

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]

/-- A path that does not end the executor splits at an append. -/
theorem localExecutionPath_append {ℓ : C → C → Prop} :
    ∀ {Λ : LocalView E C} {w1 w2 : List (LocalStep E C)} {Λ' : LocalView E C},
      LocalExecutionPath ℓ Λ (w1 ++ w2) (some Λ') →
      ∃ Λ1, LocalExecutionPath ℓ Λ w1 (some Λ1) ∧ LocalExecutionPath ℓ Λ1 w2 (some Λ')
  | Λ, [], _, _, h => ⟨Λ, rfl, h⟩
  | Λ, s :: w1, w2, Λ', ⟨hl, h⟩ => by
    cases hs : applyLocalStep Λ s with
    | none => rw [hs] at h; cases h.2
    | some Λ1 =>
      rw [hs] at h
      obtain ⟨Λ2, h1, h2⟩ := localExecutionPath_append (w1 := w1) h
      exact ⟨Λ2, ⟨hl, by rw [hs]; exact h1⟩, h2⟩

/-- A read or a Compute. -/
def ReadOrCompute : LocalStep E C → Prop
  | .read _ _ _ => True
  | .compute _ => True
  | _ => False

/-- Reads and Computes keep the endpoints a view owns. -/
theorem localExecutionPath_readOrCompute_owned {ℓ : C → C → Prop} :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)} {Λ' : LocalView E C},
      LocalExecutionPath ℓ Λ w (some Λ') → (∀ s ∈ w, ReadOrCompute s) → Λ'.owned = Λ.owned
  | Λ, [], Λ', h, _ => by
    have h' : some Λ' = some Λ := h
    cases h'; rfl
  | Λ, s :: w, Λ', ⟨_, h⟩, hrc => by
    have hs := hrc s List.mem_cons_self
    have hw : ∀ s ∈ w, ReadOrCompute s := fun s' hm => hrc s' (List.mem_cons_of_mem _ hm)
    cases s with
    | read p u v => simp only [applyLocalStep] at h; have := localExecutionPath_readOrCompute_owned h hw; exact this
    | compute d => simp only [applyLocalStep] at h; have := localExecutionPath_readOrCompute_owned h hw; exact this
    | _ => exact hs.elim

/-- A read, a Compute or a write. -/
def ReadComputeOrWrite : LocalStep E C → Prop
  | .read _ _ _ => True
  | .compute _ => True
  | .write _ _ _ => True
  | _ => False

/-- Reads, Computes and writes keep the endpoints a view owns. -/
theorem localExecutionPath_readComputeOrWrite_owned {ℓ : C → C → Prop} :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)} {Λ' : LocalView E C},
      LocalExecutionPath ℓ Λ w (some Λ') → (∀ s ∈ w, ReadComputeOrWrite s) → Λ'.owned = Λ.owned
  | Λ, [], Λ', h, _ => by
    have h' : some Λ' = some Λ := h
    cases h'; rfl
  | Λ, s :: w, Λ', ⟨_, h⟩, hrc => by
    have hs := hrc s List.mem_cons_self
    have hw : ∀ s ∈ w, ReadComputeOrWrite s := fun s' hm => hrc s' (List.mem_cons_of_mem _ hm)
    cases s with
    | read p u v => simp only [applyLocalStep] at h; have := localExecutionPath_readComputeOrWrite_owned h hw; exact this
    | compute d => simp only [applyLocalStep] at h; have := localExecutionPath_readComputeOrWrite_owned h hw; exact this
    | write p d v => simp only [applyLocalStep] at h; have := localExecutionPath_readComputeOrWrite_owned h hw; exact this
    | _ => exact hs.elim

/-- The last step of a path, a Compute. -/
theorem localExecutionPath_compute {ℓ : C → C → Prop} {Λ Λ' : LocalView E C} {c : C}
    (h : LocalExecutionPath ℓ Λ [.compute c] (some Λ')) : Λ' = { Λ with data := c } := by
  obtain ⟨_, h⟩ := h
  have h' : some Λ' = some { Λ with data := c } := h
  cases h'; rfl

variable {I : Instance E C} {τ : I.T} {P : StandardProgram I τ}

/-- An intake consists of reads and Computes. -/
theorem StandardProgram.intake_readOrCompute :
    ∀ {Λ : LocalView E C} {x : P.X} {w : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
      {evs : List (InputEvent E C P.Input)}, P.Intake Λ x w Λk xk evs → ∀ s ∈ w, ReadOrCompute s
  | _, _, _, _, _, _, .nil _ _, _, hs => absurd hs List.not_mem_nil
  | _, _, _, _, _, _, .channel _ _ hi, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · trivial
    · rcases List.mem_cons.1 hs with rfl | hs
      · trivial
      · exact StandardProgram.intake_readOrCompute hi s hs
  | _, _, _, _, _, _, .external _ _ hi, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · trivial
    · exact StandardProgram.intake_readOrCompute hi s hs

/-- The view an intake reaches owns what the view it started from owns. -/
theorem StandardProgram.intake_owned :
    ∀ {Λ : LocalView E C} {x : P.X} {w : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
      {evs : List (InputEvent E C P.Input)}, P.Intake Λ x w Λk xk evs → Λk.owned = Λ.owned
  | _, _, _, _, _, _, .nil _ _ => rfl
  | _, _, _, _, _, _, .channel _ _ hi => by have := StandardProgram.intake_owned hi; exact this
  | _, _, _, _, _, _, .external _ _ hi => by have := StandardProgram.intake_owned hi; exact this

/-- A commit of `B_τ[P]` that does not end the executor: its intake, its transition's
    fragment (or none), and the final Compute writing the typed state, along one path, with
    the view after the intake owning what the commit's view owns. -/
theorem StandardProgram.translation_live_split {Λ Λ' : LocalView E C} {w : List (LocalStep E C)} (hB : P.Translation Λ w)
    (hl : LocalExecution I.ℓ Λ w (some Λ')) :
    ∃ x0 wi Λk xk evs o x' Λi Λo, P.dec Λ.data = some x0 ∧ P.Intake Λ x0 wi Λk xk evs ∧
      ((o = [] ∧ x' = xk ∧ evs ≠ []) ∨ P.T Λk xk o x') ∧ w = wi ++ o ++ [.compute (P.enc x')] ∧
      LocalExecutionPath I.ℓ Λ wi (some Λi) ∧ Λi.owned = Λ.owned ∧ LocalExecutionPath I.ℓ Λi o (some Λo) ∧
      Λ' = { Λo with data := P.enc x' } := by
  obtain ⟨x0, h0, ⟨rfl, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, rfl, _⟩⟩ := hB
  · exact absurd rfl hl.1
  · have hnt := localExecutionPath_live_no_term hl.2
    rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', rfl⟩
    · obtain ⟨Λ1, h1, h2⟩ := localExecutionPath_append (w1 := wi ++ o) hl.2
      obtain ⟨Λi, h3, h4⟩ := localExecutionPath_append h1
      exact ⟨x0, wi, Λk, xk, evs, o, x', Λi, Λ1, h0, hi, ht, rfl, h3,
        localExecutionPath_readOrCompute_owned h3 (StandardProgram.intake_readOrCompute hi), h4, localExecutionPath_compute h2⟩
    · exact absurd (by simp) hnt

end Entelia.Core
