/-
  Entelia Engine — Engine state and transitions (`spec/engine.md` E1, E6, E7)

  The Engine state is the Store's content; every transition is one atomic change of it.
  `W` is the set of Workers and `X` the set of right identities.
-/

import Entelia.Engine.Realize

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

/-- E1: a right `(w, x, n, Λ, j)`; `j` is the journal length when `Λ` was observed. -/
structure Right (W X E C : Type) where
  holder : W
  rid : X
  count : Nat
  view : LView E C
  obs : Nat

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

/-- E6: the right after a commit: it ends on release or `term`; otherwise its number
    advances, its view is updated, and its observation position stays. -/
def NextRight (M0 : RawState4 U E C) (rel : Bool) (w : W) (x : X) (n obs : Nat) (ρ : E → E)
    (k' : KState U E C) : Option (LView E C) → Option (Right W X E C) → Prop
  | none, r' => r' = none
  | some Λ', r' => (rel = true ∧ r' = none) ∨
      (rel = false ∧ ∃ Λ'', UpdR M0 ρ k' Λ' Λ'' ∧ r' = some ⟨w, x, n + 1, Λ'', obs⟩)

/-- E6: the Engine transitions. -/
inductive EStepL (ℓ : C → C → Prop) (M0 : RawState4 U E C) :
    EState W X U E C → Label W X U E C → EState W X U E C → Prop where
  | acquire {s : EState W X U E C} {cre : Cre U} {w : W} {x : X} {a : U} :
      s.right cre = none →
      (ids M0 s.k.J).exec a = some cre →
      ¬ s.issued x →
      EStepL ℓ M0 s (.acquire cre w x)
        { s with right := setAt s.right cre (some ⟨w, x, 0, observe M0 s.k a, s.k.J.length⟩),
                 issued := fun y => s.issued y ∨ y = x }
  | release {s : EState W X U E C} {cre : Cre U} {w : W} {x : X} {n obs : Nat}
      {Λ : LView E C} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      EStepL ℓ M0 s (.release cre w x) { s with right := setAt s.right cre none }
  | revoke {s : EState W X U E C} {cre : Cre U} :
      EStepL ℓ M0 s (.revoke cre) { s with right := setAt s.right cre none }
  | commit {s : EState W X U E C} {cre : Cre U} {w : W} {x : X} {n obs : Nat}
      {Λ : LView E C} {lw : List (LStep E C)} {rel : Bool} {a : U} {ρ : E → E}
      {t : List (TStep U E C)} {r : Option (LView E C)} {k' : KState U E C}
      {r' : Option (Right W X E C)} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      (ids M0 s.k.J).exec a = some cre →
      LExec ℓ Λ lw r →
      Realize ℓ s.k a cre obs Λ lw t ρ →
      Commit ℓ M0 s.k a t k' →
      NextRight M0 rel w x n obs ρ k' r r' →
      EStepL ℓ M0 s (.commit cre w x n lw rel) { s with k := k', right := setAt s.right cre r' }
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
