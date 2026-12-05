/-
  Entelia Engine — Engine state and transitions (`spec/engine.md` E1, E6, E7)

  The Engine state is the Store's content; every transition is one atomic change of it.
  `W` is the set of Workers and `X` the set of right identities.
-/

import Entelia.Engine.Realize

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

/-- E1: a right `(w, x, n, Λ)`. -/
structure Right (W X E C : Type) where
  holder : W
  rid : X
  count : Nat
  view : LView E C

/-- E1: `e = (k, Right, Issued)`. -/
structure EState (W X U E C : Type) where
  k : KState U E C
  right : Cre U → Option (Right W X E C)
  issued : X → Prop

/-- E6: transition labels. -/
inductive Label (W X U E C : Type) where
  | acquire (cre : Cre U) (w : W) (x : X)
  | release (cre : Cre U) (w : W) (x : X)
  | revoke (cre : Cre U)
  | commit (cre : Cre U) (w : W) (x : X) (n : Nat) (lw : List (LStep E C)) (rel : Bool)
  | restore (i : Nat)

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- E6: the right after a commit. -/
def nextRight (M0 : RawState4 U E C) (rel : Bool) (w : W) (x : X) (n : Nat) (θ : E ≃ E)
    (k' : KState U E C) : Option (LView E C) → Option (Right W X E C)
  | none => none
  | some Λ' => if rel then none else some ⟨w, x, n + 1, Upd M0 θ k' Λ'⟩

/-- E6: the Engine transitions. -/
inductive EStepL (ℓ : C → C → Prop) (M0 : RawState4 U E C) :
    EState W X U E C → Label W X U E C → EState W X U E C → Prop where
  | acquire {s : EState W X U E C} {cre : Cre U} {w : W} {x : X} {a : U} :
      s.right cre = none →
      (ids M0 s.k.J).exec a = some cre →
      ¬ s.issued x →
      EStepL ℓ M0 s (.acquire cre w x)
        { s with right := setAt s.right cre (some ⟨w, x, 0, observe M0 s.k a⟩),
                 issued := fun y => s.issued y ∨ y = x }
  | release {s : EState W X U E C} {cre : Cre U} {w : W} {x : X} {n : Nat} {Λ : LView E C} :
      s.right cre = some ⟨w, x, n, Λ⟩ →
      EStepL ℓ M0 s (.release cre w x) { s with right := setAt s.right cre none }
  | revoke {s : EState W X U E C} {cre : Cre U} :
      EStepL ℓ M0 s (.revoke cre) { s with right := setAt s.right cre none }
  | commit {s : EState W X U E C} {cre : Cre U} {w : W} {x : X} {n : Nat} {Λ : LView E C}
      {lw : List (LStep E C)} {rel : Bool} {a : U} {θ : E ≃ E} {t : List (TStep U E C)}
      {r : Option (LView E C)} {k' : KState U E C} :
      s.right cre = some ⟨w, x, n, Λ⟩ →
      (ids M0 s.k.J).exec a = some cre →
      LExec ℓ Λ lw r →
      Realize ℓ s.k a Λ lw θ t →
      Commit ℓ M0 s.k a t k' →
      EStepL ℓ M0 s (.commit cre w x n lw rel)
        { s with k := k', right := setAt s.right cre (nextRight M0 rel w x n θ k' r) }
  | restore {s : EState W X U E C} {i : Nat} {k' : KState U E C} :
      Restore M0 s.k i k' →
      EStepL ℓ M0 s (.restore i) { k := k', right := fun _ => none, issued := s.issued }

/-- E6: `→_E`. -/
def EStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s s' : EState W X U E C) : Prop :=
  ∃ l, EStepL ℓ M0 s l s'

/-- The Engine as a state machine. -/
def engine (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (EState W X U E C) where
  δ := EStep ℓ M0

/-- E6: `e₀ = (k₀, ⊥, ∅)`. -/
def einit (M0 : RawState4 U E C) : EState W X U E C :=
  ⟨init M0, fun _ => none, fun _ => False⟩

/-- E6: `Reach_E(e)`. -/
def ReachE (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s : EState W X U E C) : Prop :=
  (engine ℓ M0).Steps (einit M0) s

end Entelia.Engine
