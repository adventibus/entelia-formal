/-
  Entelia EM — Worker semantics (`spec/execution.md` E12)

  One new concept, `Executable`. The Worker is not a definition (E12.1); the lifecycle is the
  existing commit (E12.2). The empty execution is the record with no steps, carrying the
  context its Worker processed (`CommitEmpty`, `Commit.lean`). `Executable` is read from the
  state and the journal alone. It is a set of executors for which an execution may be
  started (the selection contract, E12.3); no transition is guarded by it.

  The theorems of E12.5 are stated here and proved in `Proofs/Worker.lean`: E-SP (existing
  executions keep their meaning), E-X1, E-X2 and E-B. Opportunity fairness, E-F and
  quiescence are contracts on Workers, which are not modelled, so they have no Lean
  statement.
-/

import Entelia.Execution.Commit

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- E12 (context): `V_a(k) = (d_a, O_a, (h(p̄))_{p ∈ O_a})` of Definition 5.2, at `M`;
    `none` if `a` is not live. -/
def ctx (M : RawState4 U E C) (a : U) : Option (Context E C) :=
  (M.2.lookup a).map fun d => ⟨d, M.1.ownedEndpoints a, incomingPayloads M.1 a⟩

/-- E12.3 (`V̄`): the context carried by the last record of identity `cre`; `none` if there
    is no such record or the last one is non-empty. -/
def lastDecl (cre : Cre U) (J : List (Record U E C)) : Option (Context E C) :=
  J.foldl (fun acc j => if j.cre = cre then j.decl else acc) none

/-- E12.3 (`Executable_EM`): `a` is live, and its current context is not the one its last
    record, if empty, declared done. -/
def Executable (M0 : RawState4 U E C) (k : EState U E C) (a : U) : Prop :=
  ∃ cre, a ∈ k.M.2.dom ∧ (ids M0 k.J).exec a = some cre ∧
    ∀ V, lastDecl cre k.J = some V → ctx k.M a ≠ some V

/-- E12.4 (basis): `Basis(k) = (η, |J|)`. -/
def Basis (k : EState U E C) : Nat × Nat := (k.η, k.J.length)

/-- The lexicographic order on bases. -/
def BasisLt (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- E12.4 (the basis condition): a proposal `(a, w, b)` computed on basis `b` is applied
    only at a state of basis `b`. As a relation on states this is the existing commit. -/
def CommitAt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EState U E C) (b : Nat × Nat)
    (a : U) (w : List (TStep U E C)) (k' : EState U E C) : Prop :=
  b = Basis k ∧ Commit ℓ M0 k a w k'

/-- E12.4: the empty proposal `(a, (), V̄, b)` under the basis condition. -/
def CommitEmptyAt (M0 : RawState4 U E C) (k : EState U E C) (b : Nat × Nat) (a : U)
    (V : Context E C) (k' : EState U E C) : Prop :=
  b = Basis k ∧ CommitEmpty M0 k a V k'

/-- A proposal of basis `b` is applied by the transition `k → k'`. -/
def AppliedAt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EState U E C) (b : Nat × Nat)
    (k' : EState U E C) : Prop :=
  (∃ a w, CommitAt ℓ M0 k b a w k') ∨ (∃ a V, CommitEmptyAt M0 k b a V k')

variable (ℓ : C → C → Prop) (M0 : RawState4 U E C)

/-! ## E-SP (semantic preservation) -/

/-- E-SP, 1: the runs without empty commits are exactly the existing runs. Every step of
    the EM before E12 is a step, and every step that is not an empty commit is one. -/
def E_SP1 : Prop :=
  ∀ k k' : EState U E C,
    (ENStep ℓ M0 k k' → EStep ℓ M0 k k') ∧
    (EStep ℓ M0 k k' → (∃ a V, CommitEmpty M0 k a V k') ∨ ENStep ℓ M0 k k')

/-- E-SP, 2: an empty commit changes only the journal; replay, identities and `Valid_E`
    are unchanged. -/
def E_SP2 : Prop :=
  ∀ (k k' : EState U E C) a V, CommitEmpty M0 k a V k' →
    k'.M = k.M ∧ k'.η = k.η ∧ replay M0 k'.J = replay M0 k.J ∧ ids M0 k'.J = ids M0 k.J ∧
    (ValidE ℓ M0 k → ValidE ℓ M0 k')

/-- E-SP, 3 (resource states are preserved): every reachable state has the resource state
    and generation of a state reachable without empty commits, whose records are its
    non-empty records (generations and steps; identities are renumbered, E-SP 4). -/
def E_SP3 : Prop :=
  Valid4 M0 → ∀ k : EState U E C, Reach ℓ M0 k →
    ∃ k0 : EState U E C, (emNE ℓ M0).Steps (init M0) k0 ∧ k0.M = k.M ∧ k0.η = k.η ∧
      k0.J.map (fun j => (j.gen, j.steps)) =
        (k.J.filter (fun j => !j.steps.isEmpty)).map (fun j => (j.gen, j.steps))

/-! ## E-X1, E-X2 (Executable and transitions) -/

/-- E-X1 (commit), 1: after a non-empty commit of `a`, `a` is executable if it is live. -/
def E_X1_commit : Prop :=
  Valid4 M0 → ∀ (k k' : EState U E C) a w, ValidE ℓ M0 k → Commit ℓ M0 k a w k' →
    a ∈ k'.M.2.dom → Executable M0 k' a

/-- E-X1 (commit), 2: after the empty commit `(a, (), V̄)`, `a` is not executable exactly
    when its context is `V̄`. -/
def E_X1_empty : Prop :=
  ∀ (k k' : EState U E C) a V, CommitEmpty M0 k a V k' →
    (Executable M0 k' a ↔ ctx k.M a ≠ some V)

/-- E-X1 (commit), 3: for `b ≠ a` live before and after a commit or an empty commit of `a`,
    the identity of `b` and its declared context are unchanged; so `b`'s membership changes
    only with its context. -/
def E_X1_other : Prop :=
  Valid4 M0 → ∀ (k k' : EState U E C) a b, ValidE ℓ M0 k →
    ((∃ w, Commit ℓ M0 k a w k') ∨ (∃ V, CommitEmpty M0 k a V k')) →
    b ≠ a → b ∈ k.M.2.dom → b ∈ k'.M.2.dom →
    (ids M0 k'.J).exec b = (ids M0 k.J).exec b ∧
    ∀ cre, (ids M0 k.J).exec b = some cre → lastDecl cre k'.J = lastDecl cre k.J

/-- E-X2 (no silent removal): an executor leaves `Executable` only by its own empty commit,
    by leaving the machine, by a restore, or by another executor's commit that returns its
    context to the one it last declared done. Stated positively (constructively): if none of
    these happens, it stays executable. Failures are not transitions. -/
def E_X2 : Prop :=
  Valid4 M0 → ∀ (k k' : EState U E C) a, ValidE ℓ M0 k → EStep ℓ M0 k k' →
    Executable M0 k a →
    (¬ ∃ V, CommitEmpty M0 k a V k') → a ∈ k'.M.2.dom → (¬ ∃ i, Restore M0 k i k') →
    (∀ c w, c ≠ a → Commit ℓ M0 k c w k' →
      ¬ ∃ cre V, (ids M0 k'.J).exec a = some cre ∧ lastDecl cre k'.J = some V ∧
        ctx k'.M a = some V) →
    Executable M0 k' a

/-! ## E-B (at most once) -/

/-- E-B, 1: every transition strictly increases the basis. -/
def E_B_step : Prop :=
  ∀ k k' : EState U E C, EStep ℓ M0 k k' → BasisLt (Basis k) (Basis k')

/-- E-B, 2: along any run, including restores, two transitions start from different bases;
    so a proposal computed on one basis is applied at most once. -/
def E_B : Prop :=
  ∀ k0 k1 k2 k3 k4 : EState U E C,
    (em ℓ M0).Steps k0 k1 → EStep ℓ M0 k1 k2 → (em ℓ M0).Steps k2 k3 → EStep ℓ M0 k3 k4 →
    Basis k1 ≠ Basis k3

/-- E-B, 3 (at most once, for proposals): along any run, including restores, proposals
    computed on one basis are applied at most once in total. -/
def E_B_proposal : Prop :=
  ∀ (b : Nat × Nat) (k0 k1 k2 k3 k4 : EState U E C),
    (em ℓ M0).Steps k0 k1 → AppliedAt ℓ M0 k1 b k2 → (em ℓ M0).Steps k2 k3 →
    AppliedAt ℓ M0 k3 b k4 → False

end Entelia.Execution
