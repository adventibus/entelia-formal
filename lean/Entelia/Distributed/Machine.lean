/-
  Entelia Distributed Execution Model — Distributed Execution Model state and transitions
  (`spec/distributed.md`: distributed state, machine transitions, durability)

  The Distributed Execution Model state is represented by the Store (durability, restorable points and the
  Store's representation); every transition is one atomic change of that representation.
  `W` is the set of Workers and `X` the set of right identities.
-/

import Entelia.Distributed.Realization

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

/-- Distributed state: a right `(w, x, n, Λ, j)`; `j` is the journal length when `Λ` was observed. -/
structure Right (W X E C : Type) where
  holder : W
  id : X
  count : Nat
  view : LocalView E C
  observedAt : Nat

/-- Distributed state: `e = (k, Right, Issued, F)`. `forgotten` is `F`, the journal positions that are no
    longer restorable (restorable points and the Store's representation). -/
structure DEMState (W X U E C : Type) where
  k : EMState U E C
  right : ExecutorIdentity U → Option (Right W X E C)
  issued : X → Prop
  forgotten : Nat → Prop

/-- Machine transitions: transition labels. -/
inductive Label (W X U E C : Type) where
  | acquire (cre : ExecutorIdentity U) (w : W) (x : X)
  | release (cre : ExecutorIdentity U) (w : W) (x : X)
  | revoke (cre : ExecutorIdentity U)
  | commit (cre : ExecutorIdentity U) (w : W) (x : X) (n : Nat) (lw : List (LocalStep E C))
  | restore (i : Nat)
  | forget (i : Nat)

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Machine transitions: the right after a commit: it ends with the executor (`terminate`); otherwise its
    number advances, its view is updated, and its observation position stays. -/
def NextRight (w : W) (x : X) (n obs : Nat) (ρ : E → E) :
    Option (LocalView E C) → Option (Right W X E C) → Prop
  | none, r' => r' = none
  | some Λ', r' => ∃ Λ'', ViewAfterCommit ρ Λ' Λ'' ∧ r' = some ⟨w, x, n + 1, Λ'', obs⟩

/-- Machine transitions, preservation of executability: The Distributed Execution Model transitions. Acquire
    delegates a new execution only to an executable executor (`Executable_DEM`: executable, and no right
    held). The empty commit `(a, (), Λ)` is accepted under the right, with no condition on the actual
    context; its record carries the right's view `Λ` as an Atomic Execution Model context. Commits are never
    checked against `Executable`. -/
inductive DEMStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) :
    DEMState W X U E C → Label W X U E C → DEMState W X U E C → Prop where
  | acquire {s : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {a : U} :
      s.right cre = none →
      (identities M0 s.k.J).executor a = some cre →
      Executable M0 s.k a →
      ¬ s.issued x →
      DEMStep ℓ M0 s (.acquire cre w x)
        { s with right := setAt s.right cre (some ⟨w, x, 0, observe s.k a, s.k.J.length⟩),
                 issued := fun y => s.issued y ∨ y = x }
  | release {s : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LocalView E C} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      DEMStep ℓ M0 s (.release cre w x) { s with right := setAt s.right cre none }
  | revoke {s : DEMState W X U E C} {cre : ExecutorIdentity U} :
      DEMStep ℓ M0 s (.revoke cre) { s with right := setAt s.right cre none }
  | commit {s : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LocalView E C} {lw : List (LocalStep E C)} {a : U} {ρ : E → E}
      {t : List (GlobalStep U E C)} {r : Option (LocalView E C)} {k' : EMState U E C}
      {r' : Option (Right W X E C)} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      (identities M0 s.k.J).executor a = some cre →
      LocalExecutionAtCount ℓ n Λ lw r →
      Realize ℓ M0 s.k a cre obs lw t ρ →
      Commit ℓ M0 s.k a t k' →
      NextRight w x n obs ρ r r' →
      DEMStep ℓ M0 s (.commit cre w x n lw) { s with k := k', right := setAt s.right cre r' }
  | commitEmpty {s : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LocalView E C} {a : U} {V : Context E C} {k' : EMState U E C} :
      s.right cre = some ⟨w, x, n, Λ, obs⟩ →
      (identities M0 s.k.J).executor a = some cre →
      Λ.AsContext V →
      EmptyCommit M0 s.k a V k' →
      DEMStep ℓ M0 s (.commit cre w x n [])
        { s with k := k', right := setAt s.right cre (some ⟨w, x, n + 1, Λ, obs⟩) }
  | restore {s : DEMState W X U E C} {i : Nat} {k' : EMState U E C} :
      Restore M0 s.k i k' →
      ¬ s.forgotten i →
      DEMStep ℓ M0 s (.restore i)
        { k := k', right := fun _ => none, issued := s.issued, forgotten := fun f => s.forgotten f ∧ f < i }
  | forget {s : DEMState W X U E C} {i : Nat} :
      i ≤ s.k.J.length →
      DEMStep ℓ M0 s (.forget i) { s with forgotten := fun f => s.forgotten f ∨ f = i }

/-- Machine transitions: `→_D`. -/
def AnyDEMStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s s' : DEMState W X U E C) : Prop :=
  ∃ l, DEMStep ℓ M0 s l s'

/-- The Distributed Execution Model as a state machine. -/
def distributed (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (DEMState W X U E C) where
  δ := AnyDEMStep ℓ M0

/-- Machine transitions: `e₀ = (k₀, ⊥, ∅, ∅)`. -/
def distributedInit (M0 : RawState4 U E C) : DEMState W X U E C :=
  ⟨init M0, fun _ => none, fun _ => False, fun _ => False⟩

/-- Machine transitions: `Reach_D(e)`. -/
def DEMReachable (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s : DEMState W X U E C) : Prop :=
  (distributed ℓ M0).Steps (distributedInit M0) s

end Entelia.Distributed
