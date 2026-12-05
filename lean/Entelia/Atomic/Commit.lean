/-
  Entelia AEM — Commit, restore, reachability, invariant (`spec/atomic.md` A3, A6, A7)
-/

import Entelia.Atomic.History

namespace Entelia.Atomic

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- A3 (commit): one execution of `a`, applied atomically and recorded. -/
def Commit (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : AState U E C) (a : U)
    (w : List (TStep U E C)) (k' : AState U E C) : Prop :=
  ∃ cre, Exec ℓ k.M a w k'.M ∧ (ids M0 k.J).exec a = some cre ∧
    k'.J = k.J ++ [⟨k.η, cre, w⟩] ∧ k'.η = k.η

/-- A6 (restore): the committed prefix of length `i`, with the next generation. -/
def Restore (M0 : RawState4 U E C) (k : AState U E C) (i : Nat) (k' : AState U E C) : Prop :=
  i ≤ k.J.length ∧ k' = ⟨replay M0 (k.J.take i), k.J.take i, k.η + 1⟩

/-- A6: `→_K^all`, commit or restore. -/
def AStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k k' : AState U E C) : Prop :=
  (∃ a w, Commit ℓ M0 k a w k') ∨ (∃ i, Restore M0 k i k')

/-- The AEM as a state machine. -/
def atomic (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (AState U E C) where
  δ := AStep ℓ M0

/-- Commits only, as a state machine. -/
def atomicCommits (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (AState U E C) where
  δ k k' := ∃ a w, Commit ℓ M0 k a w k'

/-- A3: `k₀ = (M₀, [], 0)`. -/
def init (M0 : RawState4 U E C) : AState U E C := ⟨M0, [], 0⟩

/-- A6: `Reach(k)`. -/
def Reach (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : AState U E C) : Prop :=
  (atomic ℓ M0).Steps (init M0) k

/-- A7: `Valid_K`. -/
def ValidA (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : AState U E C) : Prop :=
  Valid4 k.M ∧
  LegalHistory ℓ M0 k.J ∧ replay M0 k.J = k.M ∧
  (∀ j ∈ k.J, j.gen ≤ k.η) ∧
  (∀ a, ((ids M0 k.J).exec a).isSome = true ↔ a ∈ k.M.2.dom) ∧
  (∀ a b c, (ids M0 k.J).exec a = some c → (ids M0 k.J).exec b = some c → a = b) ∧
  (∀ e, ((ids M0 k.J).chan e).isSome = true ↔ e ∈ k.M.1.L) ∧
  (∀ e f r, (ids M0 k.J).chan e = some r → (ids M0 k.J).chan f = some r → e = f)

end Entelia.Atomic
