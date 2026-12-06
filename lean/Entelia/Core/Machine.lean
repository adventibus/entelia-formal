/-
  Entelia-Core — Core runs (`spec/core.md` C3.1)

  A Core run is a DEM run whose every commit is realized with the allocation names of its
  right. Nothing else changes: every other transition is a DEM transition, and every Core
  step is a DEM step (`CStepL.toD`), so every DEM theorem holds for Core runs.
-/

import Entelia.Core.Names

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

/-- C3.1: the Core transitions: a DEM transition that is not a non-empty commit, or a
    DEM commit whose realization allocates `(x, n, i)` at step `i`. -/
inductive CStepL (ℓ : C → C → Prop) (M0 : RawState4 U (CName E0 X) C) :
    DState W X U (CName E0 X) C → Label W X U (CName E0 X) C → DState W X U (CName E0 X) C →
      Prop where
  | other {s s' : DState W X U (CName E0 X) C} {l : Label W X U (CName E0 X) C} :
      DStepL ℓ M0 s l s' → (∀ cre w x n lw, l = .commit cre w x n lw → lw = []) →
      CStepL ℓ M0 s l s'
  | commit {s : DState W X U (CName E0 X) C} {cre : Cre U} {w : W} {x : X} {n obs : Nat}
      {Λ : LView (CName E0 X) C} {lw : List (LStep (CName E0 X) C)} {a : U}
      {ρ : CName E0 X → CName E0 X} {t : List (TStep U (CName E0 X) C)}
      {r : Option (LView (CName E0 X) C)} {k' : EState U (CName E0 X) C}
      {r' : Option (Right W X (CName E0 X) C)} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      (ids M0 s.k.J).exec a = some cre →
      LExecN ℓ n Λ lw r →
      Realize ℓ M0 s.k a cre obs lw t ρ →
      Commit ℓ M0 s.k a t k' →
      NextRight w x n obs ρ r r' →
      PNames x n 1 t →
      CStepL ℓ M0 s (.commit cre w x n lw) { s with k := k', right := setAt s.right cre r' }

/-- Every Core transition is a DEM transition. -/
theorem CStepL.toD {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}
    {s s' : DState W X U (CName E0 X) C} {l : Label W X U (CName E0 X) C}
    (h : CStepL ℓ M0 s l s') : DStepL ℓ M0 s l s' := by
  cases h with
  | other h _ => exact h
  | commit hR ha hlx hreal hc hn _ => exact DStepL.commit hR ha hlx hreal hc hn

/-- Core runs, as a state machine. -/
def core (ℓ : C → C → Prop) (M0 : RawState4 U (CName E0 X) C) :
    StateMachine (DState W X U (CName E0 X) C) where
  δ s s' := ∃ l, CStepL ℓ M0 s l s'

/-- `s` is reached by a Core run. -/
def CReach (ℓ : C → C → Prop) (M0 : RawState4 U (CName E0 X) C)
    (s : DState W X U (CName E0 X) C) : Prop :=
  (core ℓ M0).Steps (dinit M0) s

theorem core_steps_toD {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}
    {s1 s2 : DState W X U (CName E0 X) C} (h : (core ℓ M0).Steps s1 s2) :
    (distributed ℓ M0).Steps s1 s2 := by
  induction h with
  | refl => exact .refl _
  | step hst _ ih => obtain ⟨l, hst⟩ := hst; exact .step ⟨l, hst.toD⟩ ih

/-- Core runs are DEM runs. -/
theorem CReach.toD {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}
    {s : DState W X U (CName E0 X) C} (h : CReach ℓ M0 s) : ReachD ℓ M0 s :=
  core_steps_toD h

end Entelia.Core
