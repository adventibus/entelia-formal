/-
  Entelia Atomic Execution Model — Commit, restore, reachability, invariant (`spec/execution.md`: state and
  commit, restore, the invariant)
-/

import Entelia.Execution.History

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- State and commit (commit): one execution of `a`, applied atomically and recorded. -/
def Commit (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EMState U E C) (a : U)
    (w : List (GlobalStep U E C)) (k' : EMState U E C) : Prop :=
  ∃ cre, Execution ℓ k.M a w k'.M ∧ (identities M0 k.J).executor a = some cre ∧
    k'.J = k.J ++ [⟨k.η, cre, w, none⟩] ∧ k'.η = k.η

/-- Executability (the empty execution): a live `a` declares that it has nothing to do on the
    context `V`, which its Worker processed. Only the journal changes. -/
def EmptyCommit (M0 : RawState4 U E C) (k : EMState U E C) (a : U) (V : Context E C)
    (k' : EMState U E C) : Prop :=
  ∃ cre, a ∈ k.M.2.dom ∧ (identities M0 k.J).executor a = some cre ∧
    k'.M = k.M ∧ k'.J = k.J ++ [⟨k.η, cre, [], some V⟩] ∧ k'.η = k.η

/-- Restore: the committed prefix of length `i`, with the next generation. -/
def Restore (M0 : RawState4 U E C) (k : EMState U E C) (i : Nat) (k' : EMState U E C) : Prop :=
  i ≤ k.J.length ∧ k' = ⟨replay M0 (k.J.take i), k.J.take i, k.η + 1⟩

/-- Restore, Worker semantics: `→_E^all`, commit (`n ≥ 1`), the empty commit (`n = 0`) or restore. -/
def EMStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k k' : EMState U E C) : Prop :=
  (∃ a w, Commit ℓ M0 k a w k') ∨ (∃ a V, EmptyCommit M0 k a V k') ∨ (∃ i, Restore M0 k i k')

/-- Semantic preservation: The Atomic Execution Model before Worker semantics, commit or restore without
empty commits. -/
def EMStepNonEmpty (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k k' : EMState U E C) : Prop :=
  (∃ a w, Commit ℓ M0 k a w k') ∨ (∃ i, Restore M0 k i k')

/-- The Atomic Execution Model as a state machine. -/
def em (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (EMState U E C) where
  δ := EMStep ℓ M0

/-- Semantic preservation: The Atomic Execution Model before Worker semantics, as a state machine. -/
def emNonEmpty (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (EMState U E C) where
  δ := EMStepNonEmpty ℓ M0

/-- Commits only, as a state machine. -/
def emCommits (ℓ : C → C → Prop) (M0 : RawState4 U E C) : StateMachine (EMState U E C) where
  δ k k' := ∃ a w, Commit ℓ M0 k a w k'

/-- State and commit: `k₀ = (M₀, [], 0)`. -/
def init (M0 : RawState4 U E C) : EMState U E C := ⟨M0, [], 0⟩

/-- Restore: `EMReachable k`. -/
def EMReachable (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EMState U E C) : Prop :=
  (em ℓ M0).Steps (init M0) k

/-- The invariant: `Valid_E`. -/
def ValidE (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EMState U E C) : Prop :=
  Valid4 k.M ∧
  LegalHistory ℓ M0 k.J ∧ replay M0 k.J = k.M ∧
  (∀ j ∈ k.J, j.generation ≤ k.η) ∧
  (∀ a, ((identities M0 k.J).executor a).isSome = true ↔ a ∈ k.M.2.dom) ∧
  (∀ a b c, (identities M0 k.J).executor a = some c → (identities M0 k.J).executor b = some c → a = b) ∧
  (∀ e, ((identities M0 k.J).channel e).isSome = true ↔ e ∈ k.M.1.L) ∧
  (∀ e f r, (identities M0 k.J).channel e = some r → (identities M0 k.J).channel f = some r → e = f)

end Entelia.Execution
