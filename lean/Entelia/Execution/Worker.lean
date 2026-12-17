/-
  Entelia Atomic Execution Model — Worker semantics (`spec/execution.md`: Worker semantics)

  One new concept, `Executable`. The Worker is not a definition; the lifecycle is the
  existing commit (the Worker's lifecycle). The empty execution is the record with no steps, carrying the
  context its Worker processed (`EmptyCommit`, `Commit.lean`). `Executable` is read from the
  state and the journal alone. It is a set of executors for which an execution may be
  started (the selection contract, executability); no transition is guarded by it.

  The theorems of results on Worker semantics are stated here and proved in `Proofs/Worker.lean`: semantic
  preservation (existing executions keep their meaning), executability after a commit, no silent removal and
  at most one commit per basis. Opportunity fairness, progress of executors and quiescence are contracts on
  Workers, which are not modelled, so they have no Lean statement.
-/

import Entelia.Execution.Commit

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Worker semantics (context): `V_a(k) = (d_a, O_a, (h(p̄))_{p ∈ O_a})` of Definition 5.2, at `M`;
    `none` if `a` is not live. -/
def context (M : RawState4 U E C) (a : U) : Option (Context E C) :=
  (M.2.lookup a).map fun d => ⟨d, M.1.ownedEndpoints a, incomingPayloads M.1 a⟩

/-- Executability (`V̄`): the context carried by the last record of identity `cre`; `none` if there
    is no such record or the last one is non-empty. -/
def lastDeclaredContext (cre : ExecutorIdentity U) (J : List (Record U E C)) : Option (Context E C) :=
  J.foldl (fun acc j => if j.actorIdentity = cre then j.declaredContext else acc) none

/-- Executability (`Executable_EM`): `a` is live, and its current context is not the one its last
    record, if empty, declared done. -/
def Executable (M0 : RawState4 U E C) (k : EMState U E C) (a : U) : Prop :=
  ∃ cre, a ∈ k.M.2.dom ∧ (identities M0 k.J).executor a = some cre ∧
    ∀ V, lastDeclaredContext cre k.J = some V → context k.M a ≠ some V

/-- Robustness against the Worker (basis): `Basis(k) = (η, |J|)`. -/
def Basis (k : EMState U E C) : Nat × Nat := (k.η, k.J.length)

/-- The lexicographic order on bases. -/
def BasisLt (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Robustness against the Worker (the basis condition): a proposal `(a, w, b)` computed on basis `b` is
    applied only at a state of basis `b`. As a relation on states this is the existing commit. -/
def CommitAt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EMState U E C) (b : Nat × Nat)
    (a : U) (w : List (GlobalStep U E C)) (k' : EMState U E C) : Prop :=
  b = Basis k ∧ Commit ℓ M0 k a w k'

/-- Robustness against the Worker: the empty proposal `(a, (), V̄, b)` under the basis condition. -/
def EmptyCommitAt (M0 : RawState4 U E C) (k : EMState U E C) (b : Nat × Nat) (a : U)
    (V : Context E C) (k' : EMState U E C) : Prop :=
  b = Basis k ∧ EmptyCommit M0 k a V k'

/-- A proposal of basis `b` is applied by the transition `k → k'`. -/
def AppliedAt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EMState U E C) (b : Nat × Nat)
    (k' : EMState U E C) : Prop :=
  (∃ a w, CommitAt ℓ M0 k b a w k') ∨ (∃ a V, EmptyCommitAt M0 k b a V k')

variable (ℓ : C → C → Prop) (M0 : RawState4 U E C)

/-! ## Semantic preservation -/

/-- Semantic preservation, 1: the runs without empty commits are exactly the existing runs. Every step of
    the Atomic Execution Model before Worker semantics is a step, and every step that is not an empty commit
    is one. -/
def ExistingStepsPreserved : Prop :=
  ∀ k k' : EMState U E C,
    (EMStepNonEmpty ℓ M0 k k' → EMStep ℓ M0 k k') ∧
    (EMStep ℓ M0 k k' → (∃ a V, EmptyCommit M0 k a V k') ∨ EMStepNonEmpty ℓ M0 k k')

/-- Semantic preservation, 2: an empty commit changes only the journal; replay, identities and `Valid_E`
    are unchanged. -/
def EmptyCommitJournalOnly : Prop :=
  ∀ (k k' : EMState U E C) a V, EmptyCommit M0 k a V k' →
    k'.M = k.M ∧ k'.η = k.η ∧ replay M0 k'.J = replay M0 k.J ∧ identities M0 k'.J = identities M0 k.J ∧
    (ValidE ℓ M0 k → ValidE ℓ M0 k')

/-- Semantic preservation, 3 (resource states are preserved): every reachable state has the resource state
    and generation of a state reachable without empty commits, whose records are its
    non-empty records (generations and steps; identities are renumbered, semantic preservation 4). -/
def ResourceStatesPreserved : Prop :=
  Valid4 M0 → ∀ k : EMState U E C, EMReachable ℓ M0 k →
    ∃ k0 : EMState U E C, (emNonEmpty ℓ M0).Steps (init M0) k0 ∧ k0.M = k.M ∧ k0.η = k.η ∧
      k0.J.map (fun j => (j.generation, j.steps)) =
        (k.J.filter (fun j => !j.steps.isEmpty)).map (fun j => (j.generation, j.steps))

/-! ## Executability after a commit, no silent removal (Executable and transitions) -/

/-- Executability after a commit (commit), 1: after a non-empty commit of `a`, `a` is executable if it is
live. -/
def ExecutableAfterCommit : Prop :=
  Valid4 M0 → ∀ (k k' : EMState U E C) a w, ValidE ℓ M0 k → Commit ℓ M0 k a w k' →
    a ∈ k'.M.2.dom → Executable M0 k' a

/-- Executability after a commit (commit), 2: after the empty commit `(a, (), V̄)`, `a` is not executable
    exactly when its context is `V̄`. -/
def ExecutableAfterEmptyCommit : Prop :=
  ∀ (k k' : EMState U E C) a V, EmptyCommit M0 k a V k' →
    (Executable M0 k' a ↔ context k.M a ≠ some V)

/-- Executability after a commit (commit), 3: for `b ≠ a` live before and after a commit or an empty commit
    of `a`, the identity of `b` and its declared context are unchanged; so `b`'s membership changes
    only with its context. -/
def OtherDeclarationKept : Prop :=
  Valid4 M0 → ∀ (k k' : EMState U E C) a b, ValidE ℓ M0 k →
    ((∃ w, Commit ℓ M0 k a w k') ∨ (∃ V, EmptyCommit M0 k a V k')) →
    b ≠ a → b ∈ k.M.2.dom → b ∈ k'.M.2.dom →
    (identities M0 k'.J).executor b = (identities M0 k.J).executor b ∧
    ∀ cre, (identities M0 k.J).executor b = some cre → lastDeclaredContext cre k'.J = lastDeclaredContext cre k.J

/-- No silent removal: an executor leaves `Executable` only by its own empty commit,
    by leaving the machine, by a restore, or by another executor's commit that returns its
    context to the one it last declared done. Stated positively (constructively): if none of
    these happens, it stays executable. Failures are not transitions. -/
def NoSilentRemoval : Prop :=
  Valid4 M0 → ∀ (k k' : EMState U E C) a, ValidE ℓ M0 k → EMStep ℓ M0 k k' →
    Executable M0 k a →
    (¬ ∃ V, EmptyCommit M0 k a V k') → a ∈ k'.M.2.dom → (¬ ∃ i, Restore M0 k i k') →
    (∀ c w, c ≠ a → Commit ℓ M0 k c w k' →
      ¬ ∃ cre V, (identities M0 k'.J).executor a = some cre ∧ lastDeclaredContext cre k'.J = some V ∧
        context k'.M a = some V) →
    Executable M0 k' a

/-! ## At most one commit per basis (at most once) -/

/-- At most one commit per basis, 1: every transition strictly increases the basis. -/
def BasisIncreases : Prop :=
  ∀ k k' : EMState U E C, EMStep ℓ M0 k k' → BasisLt (Basis k) (Basis k')

/-- At most one commit per basis, 2: along any run, including restores, two transitions start from different
    bases; so a proposal computed on one basis is applied at most once. -/
def TransitionBasesDistinct : Prop :=
  ∀ k0 k1 k2 k3 k4 : EMState U E C,
    (em ℓ M0).Steps k0 k1 → EMStep ℓ M0 k1 k2 → (em ℓ M0).Steps k2 k3 → EMStep ℓ M0 k3 k4 →
    Basis k1 ≠ Basis k3

/-- At most one commit per basis, 3 (at most once, for proposals): along any run, including restores,
    proposals computed on one basis are applied at most once in total. -/
def AppliedAtMostOnce : Prop :=
  ∀ (b : Nat × Nat) (k0 k1 k2 k3 k4 : EMState U E C),
    (em ℓ M0).Steps k0 k1 → AppliedAt ℓ M0 k1 b k2 → (em ℓ M0).Steps k2 k3 →
    AppliedAt ℓ M0 k3 b k4 → False

end Entelia.Execution
