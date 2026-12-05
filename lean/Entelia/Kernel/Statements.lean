/-
  Entelia Kernel — Statements of the theorems (`spec/kernel.md` K8)

  Each theorem of K8 is stated here as a proposition, for every `M5` instance and every
  initial state. The proofs are the next stage (K-L3, K-L4); nothing here is assumed.
-/

import Entelia.Kernel.Commit

namespace Entelia.Kernel

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable (ℓ : C → C → Prop) (M0 : RawState4 U E C)

/-! ## A. Model and Foundation -/

/-- K-A1: every valid initial state gives a valid Kernel state. -/
def K_A1 : Prop := Valid4 M0 → ValidK ℓ M0 (init M0)

/-- K-A2: a commit is a finite `M5` path. -/
def K_A2 : Prop :=
  ∀ (k k' : KState U E C) a w, Commit ℓ M0 k a w k' → (rawMachine5 ℓ).Steps k.M k'.M

/-- K-A3 (reverse refinement): every `M5` path is reached by commits. A derived, optional
    property, not a correctness obligation of the Kernel (`spec/kernel.md` K8). -/
def K_A3 : Prop :=
  ∀ (k : KState U E C) (M' : RawState4 U E C), ValidK ℓ M0 k →
    (rawMachine5 ℓ).Steps k.M M' →
    ∃ k', (kernelCommits ℓ M0).Steps k k' ∧ k'.M = M' ∧ k'.η = k.η

/-! ## T. Executions -/

/-- K-T1: surviving executors and channels keep their identity; the identities after a
    commit are those of replaying its steps as record `|J| + 1`. A channel name live before
    and after may have been closed and allocated again within the execution, so a channel
    survives only if no step of `w` allocates its name. An executor name cannot be reused:
    only the actor is removed, and it takes no step afterwards. -/
def K_T1 : Prop :=
  ∀ (k k' : KState U E C) a w, Commit ℓ M0 k a w k' →
    (∀ b, b ∈ k.M.2.dom → b ∈ k'.M.2.dom → (ids M0 k'.J).exec b = (ids M0 k.J).exec b) ∧
    (∀ e, e ∈ k.M.1.L → e ∈ k'.M.1.L →
      (∀ a' c v σ, TStep.spawn a' c v e σ ∉ w) → (∀ a' c q σ, TStep.dup a' c q e σ ∉ w) →
      (ids M0 k'.J).chan e = (ids M0 k.J).chan e) ∧
    ids M0 k'.J = idPath k.η (k.J.length + 1) 1 (ids M0 k.J) w

/-- K-T2 (isolation): no other executor's private data change. -/
def K_T2 : Prop :=
  ∀ (M M' : RawState4 U E C) a w, Exec ℓ M a w M' →
    ∀ c, c ≠ a → c ∈ M.2.dom → M'.2.lookup c = M.2.lookup c

/-- K-T3 (creation): new executors are exactly those spawned by the execution. -/
def K_T3 : Prop :=
  ∀ (M M' : RawState4 U E C) a w, Exec ℓ M a w M' →
    ∀ c, c ∈ M'.2.dom → c ∉ M.2.dom → ∃ v e σ, TStep.spawn a c v e σ ∈ w

/-- K-T3 (provenance): every live executor is a genesis executor or was spawned by the
    step its identity names. -/
def K_T3_prov : Prop :=
  ∀ k : KState U E C, Reach ℓ M0 k → ∀ c, c ∈ k.M.2.dom →
    (∃ a0, (ids M0 k.J).exec c = some (.gen a0) ∧ a0 = c ∧ c ∈ M0.2.dom) ∨
    (∃ g i n j, (ids M0 k.J).exec c = some (.alloc g i n) ∧ k.J[i - 1]? = some j ∧
      j.gen = g ∧ ∃ a v e σ, j.steps[n - 1]? = some (TStep.spawn a c v e σ))

/-- K-T4 (removal): only the actor can be removed; a channel is removed only if the actor
    owned both its ends. -/
def K_T4 : Prop :=
  ∀ (M M' : RawState4 U E C) a w, Exec ℓ M a w M' →
    (∀ c, c ∈ M.2.dom → c ∉ M'.2.dom → c = a) ∧
    (∀ e, e ∈ M.1.L → e ∉ M'.1.L →
      ownerOf M ⟨e, .pos⟩ = some a ∧ ownerOf M ⟨e, .neg⟩ = some a)

/-- K-C (capability): another executor gains an endpoint only from a channel the execution
    created with it, or by a transfer to it. -/
def K_C : Prop :=
  ∀ (M M' : RawState4 U E C) a w, Exec ℓ M a w M' →
    ∀ c p, c ≠ a → ownerOf M' p = some c → ownerOf M p ≠ some c →
      (∃ v σ, TStep.spawn a c v p.chan σ ∈ w) ∨
      (∃ q σ, TStep.dup a c q p.chan σ ∈ w) ∨
      (∃ q, TStep.xfer p q c ∈ w)

/-- K-E1 (view monotonicity): for every other executor `c`, a commit keeps its data, its
    endpoints and their channel identities, only adds to its incoming payloads, and leaves
    channels it owns at both ends unchanged. -/
def K_E1 : Prop :=
  ∀ (k k' : KState U E C) a w, Commit ℓ M0 k a w k' →
    ∀ c, c ≠ a → c ∈ k.M.2.dom →
      k'.M.2.lookup c = k.M.2.lookup c ∧
      ∀ p, ownerOf k.M p = some c →
        ownerOf k'.M p = some c ∧
        (ids M0 k'.J).chan p.chan = (ids M0 k.J).chan p.chan ∧
        (∃ u x, payloadOf k.M p.dual = some u ∧ payloadOf k'.M p.dual = some (u + x)) ∧
        (ownerOf k.M p.dual = some c → payloadOf k'.M p.dual = payloadOf k.M p.dual)

/-! ## S. Invariant -/

/-- K-S1: `Valid_K` is preserved by commit and by restore. `M0` is valid, as everywhere
    (`spec/kernel.md` K8): a restore to the empty prefix returns to `M0`. -/
def K_S1 : Prop :=
  Valid4 M0 → ∀ k k' : KState U E C, ValidK ℓ M0 k → KStep ℓ M0 k k' → ValidK ℓ M0 k'

/-- K-S2 (safety). -/
def K_S2 : Prop := Valid4 M0 → ∀ k : KState U E C, Reach ℓ M0 k → ValidK ℓ M0 k

/-! ## D. History and recovery -/

/-- K-D1 (replay). -/
def K_D1 : Prop :=
  Valid4 M0 → ∀ k : KState U E C, Reach ℓ M0 k → LegalHistory ℓ M0 k.J ∧ replay M0 k.J = k.M

/-- K-D2 (prefix recovery). -/
def K_D2 : Prop :=
  Valid4 M0 → ∀ (k k' : KState U E C) i, ValidK ℓ M0 k → Restore M0 k i k' →
    ValidK ℓ M0 k' ∧ LegalHistory ℓ M0 (k.J.take i) ∧ k'.M = replay M0 (k.J.take i)

/-- K-D3 (reference safety): a resolved reference denotes what its allocating step created,
    in the record of that index and generation of the current journal; and along any run
    from a reachable state, including restores, an index and a generation determine the
    record, so no reference is reused for another allocation. -/
def K_D3 : Prop :=
  Valid4 M0 → ∀ k : KState U E C, Reach ℓ M0 k →
    (∀ c g i n, (ids M0 k.J).exec c = some (.alloc g i n) →
      ∃ j, k.J[i - 1]? = some j ∧ j.gen = g ∧
        ∃ a v e σ, j.steps[n - 1]? = some (TStep.spawn a c v e σ)) ∧
    (∀ f g i n, (ids M0 k.J).chan f = some (.alloc g i n) →
      ∃ j, k.J[i - 1]? = some j ∧ j.gen = g ∧
        ((∃ a c v σ, j.steps[n - 1]? = some (TStep.spawn a c v f σ)) ∨
         (∃ a c q σ, j.steps[n - 1]? = some (TStep.dup a c q f σ)))) ∧
    (∀ k' : KState U E C, (kernel ℓ M0).Steps k k' → ∀ (i : Nat) (j j' : Record U E C),
      k.J[i]? = some j → k'.J[i]? = some j' → j.gen = j'.gen → j = j')

/-! ## P. Restriction -/

/-- K-P: every state reached by a restriction of the commits is `Reach`-able. -/
def K_P : Prop :=
  ∀ R : KState U E C → KState U E C → Prop,
    (∀ k k', R k k' → ∃ a w, Commit ℓ M0 k a w k') →
    ∀ k, (StateMachine.mk R).Steps (init M0) k → Reach ℓ M0 k

end Entelia.Kernel
