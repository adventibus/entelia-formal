/-
  Entelia Atomic Execution Model — Statements of the theorems (`spec/execution.md`: the theorems on atomic
  execution)

  Each theorem of the theorems on atomic execution is stated here as a proposition, for every `M5` instance
  and every initial state. The proofs are the next stage (step lemmas, theorem proofs); nothing here is
  assumed.
-/

import Entelia.Execution.Commit

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable (ℓ : C → C → Prop) (M0 : RawState4 U E C)

/-! ## A. Model and Foundation -/

/-- Initial validity: every valid initial state gives a valid Atomic Execution Model state. -/
def InitialValidity : Prop := Valid4 M0 → ValidE ℓ M0 (init M0)

/-- Refinement of commits: a commit is a finite `M5` path. -/
def CommitRefinesM5 : Prop :=
  ∀ (k k' : EMState U E C) a w, Commit ℓ M0 k a w k' → (rawMachine5 ℓ).Steps k.M k'.M

/-- Reverse refinement: every `M5` path is reached by commits. A derived, optional
    property, not a correctness obligation of the Atomic Execution Model (`spec/execution.md`: the theorems
    on atomic execution). -/
def ReverseRefinement : Prop :=
  ∀ (k : EMState U E C) (M' : RawState4 U E C), ValidE ℓ M0 k →
    (rawMachine5 ℓ).Steps k.M M' →
    ∃ k', (emCommits ℓ M0).Steps k k' ∧ k'.M = M' ∧ k'.η = k.η

/-! ## T. Executions -/

/-- Identity across a commit: surviving executors and channels keep their identity; the identities after a
    commit are those of replaying its steps as record `|J| + 1`. A channel name live before
    and after may have been closed and allocated again within the execution, so a channel
    survives only if no step of `w` allocates its name. An executor name cannot be reused:
    only the actor is removed, and it takes no step afterwards. -/
def CommitIdentities : Prop :=
  ∀ (k k' : EMState U E C) a w, Commit ℓ M0 k a w k' →
    (∀ b, b ∈ k.M.2.dom → b ∈ k'.M.2.dom → (identities M0 k'.J).executor b = (identities M0 k.J).executor b) ∧
    (∀ e, e ∈ k.M.1.L → e ∈ k'.M.1.L →
      (∀ a' c v σ, GlobalStep.spawn a' c v e σ ∉ w) → (∀ a' c q σ, GlobalStep.duplicate a' c q e σ ∉ w) →
      (identities M0 k'.J).channel e = (identities M0 k.J).channel e) ∧
    identities M0 k'.J = identitiesPath k.η (k.J.length + 1) 1 (identities M0 k.J) w

/-- Isolation of executions (isolation): no other executor's private data change. -/
def ExecutionIsolation : Prop :=
  ∀ (M M' : RawState4 U E C) a w, Execution ℓ M a w M' →
    ∀ c, c ≠ a → c ∈ M.2.dom → M'.2.lookup c = M.2.lookup c

/-- Creation by spawn (creation): new executors are exactly those spawned by the execution. -/
def CreationBySpawn : Prop :=
  ∀ (M M' : RawState4 U E C) a w, Execution ℓ M a w M' →
    ∀ c, c ∈ M'.2.dom → c ∉ M.2.dom → ∃ v e σ, GlobalStep.spawn a c v e σ ∈ w

/-- Creation by spawn (provenance): every live executor is a genesis executor or was spawned by the
    step its identity names. -/
def ExecutorProvenance : Prop :=
  ∀ k : EMState U E C, EMReachable ℓ M0 k → ∀ c, c ∈ k.M.2.dom →
    (∃ a0, (identities M0 k.J).executor c = some (.initial a0) ∧ a0 = c ∧ c ∈ M0.2.dom) ∨
    (∃ g i n j, (identities M0 k.J).executor c = some (.allocated g i n) ∧ k.J[i - 1]? = some j ∧
      j.generation = g ∧ ∃ a v e σ, j.steps[n - 1]? = some (GlobalStep.spawn a c v e σ))

/-- Removal by the actor (removal): only the actor can be removed; a channel is removed only if the actor
    owned both its ends. -/
def RemovalByActor : Prop :=
  ∀ (M M' : RawState4 U E C) a w, Execution ℓ M a w M' →
    (∀ c, c ∈ M.2.dom → c ∉ M'.2.dom → c = a) ∧
    (∀ e, e ∈ M.1.L → e ∉ M'.1.L →
      ownerOf M ⟨e, .pos⟩ = some a ∧ ownerOf M ⟨e, .neg⟩ = some a)

/-- Capability gain (capability): another executor gains an endpoint only from a channel the execution
    created with it, or by a transfer to it. -/
def CapabilityGain : Prop :=
  ∀ (M M' : RawState4 U E C) a w, Execution ℓ M a w M' →
    ∀ c p, c ≠ a → ownerOf M' p = some c → ownerOf M p ≠ some c →
      (∃ v σ, GlobalStep.spawn a c v p.channel σ ∈ w) ∨
      (∃ q σ, GlobalStep.duplicate a c q p.channel σ ∈ w) ∨
      (∃ q, GlobalStep.transfer p q c ∈ w)

/-- Context monotonicity: for every other executor `c`, a commit keeps its data, its
    endpoints and their channel identities, only adds to its incoming payloads, and leaves
    channels it owns at both ends unchanged. -/
def ContextMonotonicity : Prop :=
  ∀ (k k' : EMState U E C) a w, Commit ℓ M0 k a w k' →
    ∀ c, c ≠ a → c ∈ k.M.2.dom →
      k'.M.2.lookup c = k.M.2.lookup c ∧
      ∀ p, ownerOf k.M p = some c →
        ownerOf k'.M p = some c ∧
        (identities M0 k'.J).channel p.channel = (identities M0 k.J).channel p.channel ∧
        (∃ u x, payloadOf k.M p.dual = some u ∧ payloadOf k'.M p.dual = some (u + x)) ∧
        (ownerOf k.M p.dual = some c → payloadOf k'.M p.dual = payloadOf k.M p.dual)

/-! ## S. Invariant -/

/-- Preservation of validity: `Valid_E` is preserved by commit and by restore. `M0` is valid, as everywhere
    (`spec/execution.md`: the theorems on atomic execution): a restore to the empty prefix returns to `M0`. -/
def ValidityPreserved : Prop :=
  Valid4 M0 → ∀ k k' : EMState U E C, ValidE ℓ M0 k → EMStep ℓ M0 k k' → ValidE ℓ M0 k'

/-- Validity of reachable states (safety). -/
def ReachableValid : Prop := Valid4 M0 → ∀ k : EMState U E C, EMReachable ℓ M0 k → ValidE ℓ M0 k

/-! ## D. History and restore -/

/-- Replay correctness (replay). -/
def ReplayCorrect : Prop :=
  Valid4 M0 → ∀ k : EMState U E C, EMReachable ℓ M0 k → LegalHistory ℓ M0 k.J ∧ replay M0 k.J = k.M

/-- Restore correctness (prefix restore). -/
def RestoreCorrect : Prop :=
  Valid4 M0 → ∀ (k k' : EMState U E C) i, ValidE ℓ M0 k → Restore M0 k i k' →
    ValidE ℓ M0 k' ∧ LegalHistory ℓ M0 (k.J.take i) ∧ k'.M = replay M0 (k.J.take i)

/-- Identity safety: a resolved identity denotes what its allocating step created,
    in the record of that index and generation of the current journal; and along any run
    from a reachable state, including restores, an index and a generation determine the
    record, so no identity is reused for another allocation. -/
def IdentitySafety : Prop :=
  Valid4 M0 → ∀ k : EMState U E C, EMReachable ℓ M0 k →
    (∀ c g i n, (identities M0 k.J).executor c = some (.allocated g i n) →
      ∃ j, k.J[i - 1]? = some j ∧ j.generation = g ∧
        ∃ a v e σ, j.steps[n - 1]? = some (GlobalStep.spawn a c v e σ)) ∧
    (∀ f g i n, (identities M0 k.J).channel f = some (.allocated g i n) →
      ∃ j, k.J[i - 1]? = some j ∧ j.generation = g ∧
        ((∃ a c v σ, j.steps[n - 1]? = some (GlobalStep.spawn a c v f σ)) ∨
         (∃ a c q σ, j.steps[n - 1]? = some (GlobalStep.duplicate a c q f σ)))) ∧
    (∀ k' : EMState U E C, (em ℓ M0).Steps k k' → ∀ (i : Nat) (j j' : Record U E C),
      k.J[i]? = some j → k'.J[i]? = some j' → j.generation = j'.generation → j = j')

/-! ## P. Restriction -/

/-- Inheritance by restriction: every state reached by a restriction of the commits is `EMReachable`. -/
def RestrictionReachable : Prop :=
  ∀ R : EMState U E C → EMState U E C → Prop,
    (∀ k k', R k k' → ∃ a w, Commit ℓ M0 k a w k') →
    ∀ k, (StateMachine.mk R).Steps (init M0) k → EMReachable ℓ M0 k

end Entelia.Execution
