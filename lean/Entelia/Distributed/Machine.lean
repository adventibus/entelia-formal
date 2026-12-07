/-
  Entelia DEM — DEM state and transitions (`spec/distributed.md` D1, D6, D7)

  The DEM state is the Store's content; every transition is one atomic change of it.
  `W` is the set of Workers and `X` the set of right identities.
-/

import Entelia.Distributed.Realize

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

/-- D1: a right `(w, x, n, Λ, j)`; `j` is the journal length when `Λ` was observed. -/
structure Right (W X E C : Type) where
  holder : W
  rid : X
  count : Nat
  view : LView E C
  obs : Nat

/-- D1: `e = (k, Right, Issued)`. -/
structure DState (W X U E C : Type) where
  k : EMState U E C
  right : ExecutorIdentity U → Option (Right W X E C)
  issued : X → Prop

/-- D6: transition labels. -/
inductive Label (W X U E C : Type) where
  | acquire (cre : ExecutorIdentity U) (w : W) (x : X)
  | release (cre : ExecutorIdentity U) (w : W) (x : X)
  | revoke (cre : ExecutorIdentity U)
  | commit (cre : ExecutorIdentity U) (w : W) (x : X) (n : Nat) (lw : List (LStep E C))
  | restore (i : Nat)

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- D6: the right after a commit: it ends with the executor (`term`); otherwise its number
    advances, its view is updated, and its observation position stays. -/
def NextRight (w : W) (x : X) (n obs : Nat) (ρ : E → E) :
    Option (LView E C) → Option (Right W X E C) → Prop
  | none, r' => r' = none
  | some Λ', r' => ∃ Λ'', UpdR ρ Λ' Λ'' ∧ r' = some ⟨w, x, n + 1, Λ'', obs⟩

/-- D6, D12: the DEM transitions. Acquire delegates a new execution only to an executable
    executor (`Executable_DEM`: executable, and no right held). The empty commit `(a, (), Λ)`
    is accepted under the right, with no condition on the actual context; its record
    carries the right's view `Λ` as an EM context. Commits are never checked against
    `Executable`. -/
inductive DStepL (ℓ : C → C → Prop) (M0 : RawState4 U E C) :
    DState W X U E C → Label W X U E C → DState W X U E C → Prop where
  | acquire {s : DState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {a : U} :
      s.right cre = none →
      (identities M0 s.k.J).executor a = some cre →
      Executable M0 s.k a →
      ¬ s.issued x →
      DStepL ℓ M0 s (.acquire cre w x)
        { s with right := setAt s.right cre (some ⟨w, x, 0, observe s.k a, s.k.J.length⟩),
                 issued := fun y => s.issued y ∨ y = x }
  | release {s : DState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LView E C} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      DStepL ℓ M0 s (.release cre w x) { s with right := setAt s.right cre none }
  | revoke {s : DState W X U E C} {cre : ExecutorIdentity U} :
      DStepL ℓ M0 s (.revoke cre) { s with right := setAt s.right cre none }
  | commit {s : DState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LView E C} {lw : List (LStep E C)} {a : U} {ρ : E → E}
      {t : List (GlobalStep U E C)} {r : Option (LView E C)} {k' : EMState U E C}
      {r' : Option (Right W X E C)} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      (identities M0 s.k.J).executor a = some cre →
      LExecN ℓ n Λ lw r →
      Realize ℓ M0 s.k a cre obs lw t ρ →
      Commit ℓ M0 s.k a t k' →
      NextRight w x n obs ρ r r' →
      DStepL ℓ M0 s (.commit cre w x n lw) { s with k := k', right := setAt s.right cre r' }
  | commitEmpty {s : DState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LView E C} {a : U} {V : Context E C} {k' : EMState U E C} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      (identities M0 s.k.J).executor a = some cre →
      Λ.Rep V →
      EmptyCommit M0 s.k a V k' →
      DStepL ℓ M0 s (.commit cre w x n [])
        { s with k := k', right := setAt s.right cre (some ⟨w, x, n + 1, Λ, obs⟩) }
  | restore {s : DState W X U E C} {i : Nat} {k' : EMState U E C} :
      Restore M0 s.k i k' →
      DStepL ℓ M0 s (.restore i) { k := k', right := fun _ => none, issued := s.issued }

/-- D6: `→_E`. -/
def DStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s s' : DState W X U E C) : Prop :=
  ∃ l, DStepL ℓ M0 s l s'

/-- The DEM as a state machine. -/
def distributed (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (DState W X U E C) where
  δ := DStep ℓ M0

/-- D6: `e₀ = (k₀, ⊥, ∅)`. -/
def dinit (M0 : RawState4 U E C) : DState W X U E C :=
  ⟨init M0, fun _ => none, fun _ => False⟩

/-- D6: `Reach_E(e)`. -/
def ReachD (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s : DState W X U E C) : Prop :=
  (distributed ℓ M0).Steps (dinit M0) s

end Entelia.Distributed
