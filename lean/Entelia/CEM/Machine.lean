/-
  Concrete Execution Model — the Concrete Execution Model runs (`spec/cem.md`: allocation names from rights)

  A Concrete Execution Model run is a Distributed Execution Model run whose every commit is realized with
  the allocation names of its right. Nothing else changes: every other transition is a Distributed Execution
  Model transition, and every the Concrete Execution Model step is a Distributed Execution Model step
  (`CEMStep.toDEMStep`), so every Distributed Execution Model theorem holds for the Concrete Execution Model
  runs.
-/

import Entelia.CEM.ChannelNames

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

/-- Allocation names from rights: The Concrete Execution Model transitions: a Distributed Execution Model
    transition that is not a non-empty commit, or a Distributed Execution Model commit whose realization
    allocates `(x, n, i)` at step `i`. -/
inductive CEMStep (ℓ : C → C → Prop) (M0 : RawState4 U (ChannelName E0 X) C) :
    DEMState W X U (ChannelName E0 X) C → Label W X U (ChannelName E0 X) C → DEMState W X U (ChannelName E0 X) C →
      Prop where
  | other {s s' : DEMState W X U (ChannelName E0 X) C} {l : Label W X U (ChannelName E0 X) C} :
      DEMStep ℓ M0 s l s' → (∀ cre w x n lw, l = .commit cre w x n lw → lw = []) →
      CEMStep ℓ M0 s l s'
  | commit {s : DEMState W X U (ChannelName E0 X) C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LocalView (ChannelName E0 X) C} {lw : List (LocalStep (ChannelName E0 X) C)} {a : U}
      {ρ : ChannelName E0 X → ChannelName E0 X} {t : List (GlobalStep U (ChannelName E0 X) C)}
      {r : Option (LocalView (ChannelName E0 X) C)} {k' : EMState U (ChannelName E0 X) C}
      {r' : Option (Right W X (ChannelName E0 X) C)} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      (identities M0 s.k.J).executor a = some cre →
      LocalExecutionAtCount ℓ n Λ lw r →
      Realize ℓ M0 s.k a cre obs lw t ρ →
      Commit ℓ M0 s.k a t k' →
      NextRight w x n obs ρ r r' →
      PrescribedNames x n 1 t →
      CEMStep ℓ M0 s (.commit cre w x n lw) { s with k := k', right := setAt s.right cre r' }

/-- Every Concrete Execution Model transition is a Distributed Execution Model transition. -/
theorem CEMStep.toDEMStep {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}
    {s s' : DEMState W X U (ChannelName E0 X) C} {l : Label W X U (ChannelName E0 X) C}
    (h : CEMStep ℓ M0 s l s') : DEMStep ℓ M0 s l s' := by
  cases h with
  | other h _ => exact h
  | commit hR ha hlx hreal hc hn _ => exact DEMStep.commit hR ha hlx hreal hc hn

/-- The Concrete Execution Model runs, as a state machine. -/
def cem (ℓ : C → C → Prop) (M0 : RawState4 U (ChannelName E0 X) C) :
    StateMachine (DEMState W X U (ChannelName E0 X) C) where
  δ s s' := ∃ l, CEMStep ℓ M0 s l s'

/-- `s` is reached by a Concrete Execution Model run. -/
def CEMReachable (ℓ : C → C → Prop) (M0 : RawState4 U (ChannelName E0 X) C)
    (s : DEMState W X U (ChannelName E0 X) C) : Prop :=
  (cem ℓ M0).Steps (distributedInit M0) s

theorem cem_steps_toDistributed {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}
    {s1 s2 : DEMState W X U (ChannelName E0 X) C} (h : (cem ℓ M0).Steps s1 s2) :
    (distributed ℓ M0).Steps s1 s2 := by
  induction h with
  | refl => exact .refl _
  | step hst _ ih => obtain ⟨l, hst⟩ := hst; exact .step ⟨l, hst.toDEMStep⟩ ih

/-- The Concrete Execution Model runs are the Distributed Execution Model runs. -/
theorem CEMReachable.toDistributed {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}
    {s : DEMState W X U (ChannelName E0 X) C} (h : CEMReachable ℓ M0 s) : DEMReachable ℓ M0 s :=
  cem_steps_toDistributed h

end Entelia.CEM
