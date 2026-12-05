/-
  Entelia JEM — Commit, restore, reachability, invariant (`spec/journaled.md` J3, J6, J7)
-/

import Entelia.Journaled.History

namespace Entelia.Journaled

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- J3 (commit): one execution of `a`, applied atomically and recorded. -/
def Commit (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : JState U E C) (a : U)
    (w : List (TStep U E C)) (k' : JState U E C) : Prop :=
  ∃ cre, Exec ℓ k.M a w k'.M ∧ (ids M0 k.J).exec a = some cre ∧
    k'.J = k.J ++ [⟨k.η, cre, w⟩] ∧ k'.η = k.η

/-- J6 (restore): the committed prefix of length `i`, with the next generation. -/
def Restore (M0 : RawState4 U E C) (k : JState U E C) (i : Nat) (k' : JState U E C) : Prop :=
  i ≤ k.J.length ∧ k' = ⟨replay M0 (k.J.take i), k.J.take i, k.η + 1⟩

/-- J6: `→_K^all`, commit or restore. -/
def JStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k k' : JState U E C) : Prop :=
  (∃ a w, Commit ℓ M0 k a w k') ∨ (∃ i, Restore M0 k i k')

/-- The JEM as a state machine. -/
def journaled (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (JState U E C) where
  δ := JStep ℓ M0

/-- Commits only, as a state machine. -/
def journaledCommits (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (JState U E C) where
  δ k k' := ∃ a w, Commit ℓ M0 k a w k'

/-- J3: `k₀ = (M₀, [], 0)`. -/
def init (M0 : RawState4 U E C) : JState U E C := ⟨M0, [], 0⟩

/-- J6: `Reach(k)`. -/
def Reach (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : JState U E C) : Prop :=
  (journaled ℓ M0).Steps (init M0) k

/-- J7: `Valid_K`. -/
def ValidJ (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : JState U E C) : Prop :=
  Valid4 k.M ∧
  LegalHistory ℓ M0 k.J ∧ replay M0 k.J = k.M ∧
  (∀ j ∈ k.J, j.gen ≤ k.η) ∧
  (∀ a, ((ids M0 k.J).exec a).isSome = true ↔ a ∈ k.M.2.dom) ∧
  (∀ a b c, (ids M0 k.J).exec a = some c → (ids M0 k.J).exec b = some c → a = b) ∧
  (∀ e, ((ids M0 k.J).chan e).isSome = true ↔ e ∈ k.M.1.L) ∧
  (∀ e f r, (ids M0 k.J).chan e = some r → (ids M0 k.J).chan f = some r → e = f)

end Entelia.Journaled
