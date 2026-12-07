/-
  CEM — CEM runs (`spec/cem.md` K3.1)

  A CEM run is a DEM run whose every commit is realized with the allocation names of its
  right. Nothing else changes: every other transition is a DEM transition, and every CEM
  step is a DEM step (`CStepL.toD`), so every DEM theorem holds for CEM runs.
-/

import Entelia.CEM.Names

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

/-- K3.1: the CEM transitions: a DEM transition that is not a non-empty commit, or a
    DEM commit whose realization allocates `(x, n, i)` at step `i`. -/
inductive CStepL (ℓ : C → C → Prop) (M0 : RawState4 U (CName E0 X) C) :
    DEMState W X U (CName E0 X) C → Label W X U (CName E0 X) C → DEMState W X U (CName E0 X) C →
      Prop where
  | other {s s' : DEMState W X U (CName E0 X) C} {l : Label W X U (CName E0 X) C} :
      DEMStep ℓ M0 s l s' → (∀ cre w x n lw, l = .commit cre w x n lw → lw = []) →
      CStepL ℓ M0 s l s'
  | commit {s : DEMState W X U (CName E0 X) C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LocalView (CName E0 X) C} {lw : List (LocalStep (CName E0 X) C)} {a : U}
      {ρ : CName E0 X → CName E0 X} {t : List (GlobalStep U (CName E0 X) C)}
      {r : Option (LocalView (CName E0 X) C)} {k' : EMState U (CName E0 X) C}
      {r' : Option (Right W X (CName E0 X) C)} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      (identities M0 s.k.J).executor a = some cre →
      LocalExecutionAtCount ℓ n Λ lw r →
      Realize ℓ M0 s.k a cre obs lw t ρ →
      Commit ℓ M0 s.k a t k' →
      NextRight w x n obs ρ r r' →
      PNames x n 1 t →
      CStepL ℓ M0 s (.commit cre w x n lw) { s with k := k', right := setAt s.right cre r' }

/-- Every CEM transition is a DEM transition. -/
theorem CStepL.toD {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}
    {s s' : DEMState W X U (CName E0 X) C} {l : Label W X U (CName E0 X) C}
    (h : CStepL ℓ M0 s l s') : DEMStep ℓ M0 s l s' := by
  cases h with
  | other h _ => exact h
  | commit hR ha hlx hreal hc hn _ => exact DEMStep.commit hR ha hlx hreal hc hn

/-- CEM runs, as a state machine. -/
def cem (ℓ : C → C → Prop) (M0 : RawState4 U (CName E0 X) C) :
    StateMachine (DEMState W X U (CName E0 X) C) where
  δ s s' := ∃ l, CStepL ℓ M0 s l s'

/-- `s` is reached by a CEM run. -/
def CReach (ℓ : C → C → Prop) (M0 : RawState4 U (CName E0 X) C)
    (s : DEMState W X U (CName E0 X) C) : Prop :=
  (cem ℓ M0).Steps (distributedInit M0) s

theorem cem_steps_toD {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}
    {s1 s2 : DEMState W X U (CName E0 X) C} (h : (cem ℓ M0).Steps s1 s2) :
    (distributed ℓ M0).Steps s1 s2 := by
  induction h with
  | refl => exact .refl _
  | step hst _ ih => obtain ⟨l, hst⟩ := hst; exact .step ⟨l, hst.toD⟩ ih

/-- CEM runs are DEM runs. -/
theorem CReach.toD {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}
    {s : DEMState W X U (CName E0 X) C} (h : CReach ℓ M0 s) : DEMReachable ℓ M0 s :=
  cem_steps_toD h

end Entelia.CEM
