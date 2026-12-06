/-
  Entelia EM — Commit, restore, reachability, invariant (`spec/execution.md` E3, E6, E7)
-/

import Entelia.Execution.History

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- E3 (commit): one execution of `a`, applied atomically and recorded. -/
def Commit (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EState U E C) (a : U)
    (w : List (TStep U E C)) (k' : EState U E C) : Prop :=
  ∃ cre, Exec ℓ k.M a w k'.M ∧ (ids M0 k.J).exec a = some cre ∧
    k'.J = k.J ++ [⟨k.η, cre, w, none⟩] ∧ k'.η = k.η

/-- E12.3 (the empty execution): a live `a` declares that it has nothing to do on the
    context `V`, which its Worker processed. Only the journal changes. -/
def CommitEmpty (M0 : RawState4 U E C) (k : EState U E C) (a : U) (V : LocalView E C)
    (k' : EState U E C) : Prop :=
  ∃ cre, a ∈ k.M.2.dom ∧ (ids M0 k.J).exec a = some cre ∧
    k'.M = k.M ∧ k'.J = k.J ++ [⟨k.η, cre, [], some V⟩] ∧ k'.η = k.η

/-- E6 (restore): the committed prefix of length `i`, with the next generation. -/
def Restore (M0 : RawState4 U E C) (k : EState U E C) (i : Nat) (k' : EState U E C) : Prop :=
  i ≤ k.J.length ∧ k' = ⟨replay M0 (k.J.take i), k.J.take i, k.η + 1⟩

/-- E6, E12: `→_K^all`, commit (`n ≥ 1`), the empty commit (`n = 0`) or restore. -/
def EStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k k' : EState U E C) : Prop :=
  (∃ a w, Commit ℓ M0 k a w k') ∨ (∃ a V, CommitEmpty M0 k a V k') ∨ (∃ i, Restore M0 k i k')

/-- E-SP: the EM before E12, commit or restore without empty commits. -/
def ENStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k k' : EState U E C) : Prop :=
  (∃ a w, Commit ℓ M0 k a w k') ∨ (∃ i, Restore M0 k i k')

/-- The EM as a state machine. -/
def em (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (EState U E C) where
  δ := EStep ℓ M0

/-- E-SP: the EM before E12, as a state machine. -/
def emNE (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (EState U E C) where
  δ := ENStep ℓ M0

/-- Commits only, as a state machine. -/
def emCommits (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (EState U E C) where
  δ k k' := ∃ a w, Commit ℓ M0 k a w k'

/-- E3: `k₀ = (M₀, [], 0)`. -/
def init (M0 : RawState4 U E C) : EState U E C := ⟨M0, [], 0⟩

/-- E6: `Reach(k)`. -/
def Reach (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EState U E C) : Prop :=
  (em ℓ M0).Steps (init M0) k

/-- E7: `Valid_K`. -/
def ValidE (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EState U E C) : Prop :=
  Valid4 k.M ∧
  LegalHistory ℓ M0 k.J ∧ replay M0 k.J = k.M ∧
  (∀ j ∈ k.J, j.gen ≤ k.η) ∧
  (∀ a, ((ids M0 k.J).exec a).isSome = true ↔ a ∈ k.M.2.dom) ∧
  (∀ a b c, (ids M0 k.J).exec a = some c → (ids M0 k.J).exec b = some c → a = b) ∧
  (∀ e, ((ids M0 k.J).chan e).isSome = true ↔ e ∈ k.M.1.L) ∧
  (∀ e f r, (ids M0 k.J).chan e = some r → (ids M0 k.J).chan f = some r → e = f)

end Entelia.Execution
