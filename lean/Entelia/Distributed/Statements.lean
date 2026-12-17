/-
  Entelia Distributed Execution Model — Statements of the results (`spec/distributed.md`: the view relation,
  realization, the guarantees of distributed execution)

  Stated as propositions; the proofs are stages rights and other commits to realization proofs.
-/

import Entelia.Distributed.Machine

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable (ℓ : C → C → Prop) (M0 : RawState4 U E C)

/-- Sufficiency of the observation (observation): local execution depends only on what the Worker observes.
    Views that agree on `(d, O, h|_O)` have the same local executions, ending both with `terminate` or both
    in views that agree. -/
def ObservationSuffices : Prop :=
  ∀ (Λ1 Λ2 : LocalView E C) lw r1, Λ1.Agree Λ2 → LocalExecution ℓ Λ1 lw r1 →
    ∃ r2, LocalExecution ℓ Λ2 lw r2 ∧ (r1 = none ↔ r2 = none) ∧
      ∀ Λ1' Λ2', r1 = some Λ1' → r2 = some Λ2' → Λ1'.Agree Λ2'

/-- View preservation by other commits: a commit of another executor preserves `ViewRelated`, with the same
    view: what it wrote to a known endpoint is exactly the new recorded arrival. -/
def OtherCommitKeepsRelated : Prop :=
  ∀ (Λ : LocalView E C) obs (k k' : EMState U E C) cre c t,
    ValidE ℓ M0 k → obs ≤ k.J.length → ViewRelated M0 Λ obs k cre → (identities M0 k.J).executor c ≠ some cre →
    Commit ℓ M0 k c t k' → ViewRelated M0 Λ obs k' cre

/-- View advancement by own commits: the activation's own realized commit preserves `ViewRelated` for the
    updated view, with the same observation position and the recorded arrivals kept. -/
def OwnCommitKeepsRelated : Prop :=
  ∀ (Λ Λ' Λ'' : LocalView E C) obs (k k' : EMState U E C) cre a lw t ρ,
    ValidE ℓ M0 k → obs ≤ k.J.length → ViewRelated M0 Λ obs k cre → (identities M0 k.J).executor a = some cre →
    LocalExecution ℓ Λ lw (some Λ') → Realize ℓ M0 k a cre obs lw t ρ → Commit ℓ M0 k a t k' →
    ViewAfterCommit ρ Λ' Λ'' → ViewRelated M0 Λ'' obs k' cre

/-- Realizability of local executions (transport): for every `ℓ`, with infinitely many executor and channel
    names (fresh names for spawn and allocation), at a valid Atomic Execution Model state with a related
    view, a locally legal execution meeting the `terminate` condition is realized by a commit of `a`, and if
    the activation continues its updated view exists. -/
def LocalExecutionRealizable [Infinite U] [Infinite E] : Prop :=
  ∀ (Λ : LocalView E C) obs (k : EMState U E C) cre a (lw : List (LocalStep E C)) r,
    ValidE ℓ M0 k → obs ≤ k.J.length → ViewRelated M0 Λ obs k cre → (identities M0 k.J).executor a = some cre →
    LocalExecution ℓ Λ lw r → TerminationCondition k a Λ lw →
    ∃ t ρ k', Realize ℓ M0 k a cre obs lw t ρ ∧ Commit ℓ M0 k a t k' ∧
      ∀ Λ', r = some Λ' → ∃ Λ'', ViewAfterCommit ρ Λ' Λ''

/-- Necessity of the termination condition: a realizable local execution meets the `terminate` condition, so
    realizability of local executions assumes exactly what a realization needs. -/
def TerminationConditionNecessary : Prop :=
  ∀ (Λ : LocalView E C) obs (k : EMState U E C) cre a (lw : List (LocalStep E C)) r t ρ,
    ValidE ℓ M0 k → ViewRelated M0 Λ obs k cre → (identities M0 k.J).executor a = some cre →
    LocalExecution ℓ Λ lw r → Realize ℓ M0 k a cre obs lw t ρ → TerminationCondition k a Λ lw

/-- Completeness of closed views (closed observed views are exact): in a reachable state, a right with
    number `0` whose observed view is closed holds every endpoint its executor has. -/
def ClosedObservedViewExact : Prop :=
  Valid4 M0 → ∀ s : DEMState W X U E C, DEMReachable ℓ M0 s →
    ∀ cre w x (Λ : LocalView E C) obs a, s.right cre = some ⟨w, x, 0, Λ, obs⟩ → Λ.Closed →
      (identities M0 s.k.J).executor a = some cre → ∀ p, ownerOf s.k.M p = some a → Λ.owned p

/-- Realizability under a held right (applicable commit): in a reachable state, with a valid initial state
    and infinitely many names, every local execution under a held right is committed: an
    execution locally legal on the right's view, and ending the executor only from a
    closed observed view, has an applicable Distributed Execution Model commit. -/
def CommitApplicable [Infinite U] [Infinite E] : Prop :=
  Valid4 M0 → ∀ s : DEMState W X U E C, DEMReachable ℓ M0 s →
    ∀ cre w x n (Λ : LocalView E C) obs a (lw : List (LocalStep E C)) r,
      s.right cre = some ⟨w, x, n, Λ, obs⟩ → (identities M0 s.k.J).executor a = some cre →
      LocalExecutionAtCount ℓ n Λ lw r → ∃ s', DEMStep ℓ M0 s (.commit cre w x n lw) s'

/-- Preservation of executability (the empty commit is accepted): in a reachable state, every held right
    commits `()` with its view, whatever the actual context is. -/
def EmptyCommitApplicable : Prop :=
  Valid4 M0 → ∀ s : DEMState W X U E C, DEMReachable ℓ M0 s →
    ∀ cre w x n (Λ : LocalView E C) obs a,
      s.right cre = some ⟨w, x, n, Λ, obs⟩ → (identities M0 s.k.J).executor a = some cre →
      ∃ s', DEMStep ℓ M0 s (.commit cre w x n []) s'

/-- No lost wakeup (the declared view is a context of the executor): in a reachable state, the view of
    a held right, as an Atomic Execution Model context, has the executor's data, endpoints it owns, and their
    actual payloads up to the recorded arrivals. So an empty commit's record is compared
    with the actual context in the same names, and any difference makes the executor
    executable again (executability). -/
def HeldViewIsContext : Prop :=
  Valid4 M0 → ∀ s : DEMState W X U E C, DEMReachable ℓ M0 s →
    ∀ cre r a (V : Context E C), s.right cre = some r → (identities M0 s.k.J).executor a = some cre →
      r.view.AsContext V →
      s.k.M.2.lookup a = some V.data ∧
      ∀ p, p ∈ V.owned → ownerOf s.k.M p = some a ∧ ∃ u, V.incoming.lookup p = some u ∧
        payloadOf s.k.M p.dual = some (u + arrivals s.k.J r.observedAt cre (identities M0 s.k.J).channel p)

/-- Soundness of transitions (soundness): every transition leaves `k`, or is an Atomic Execution Model
    transition of it: a commit, an empty commit or a restore. -/
def EMProjection : Prop :=
  ∀ s s' : DEMState W X U E C, AnyDEMStep ℓ M0 s s' → s'.k = s.k ∨ EMStep ℓ M0 s.k s'.k

/-- Soundness of transitions, corollary: The Atomic Execution Model state of a reachable Distributed
Execution Model state is a reachable Atomic Execution Model state. -/
def ProjectsToEMReachable : Prop :=
  ∀ s : DEMState W X U E C, DEMReachable ℓ M0 s → EMReachable ℓ M0 s.k

/-- Exclusive rights. In every reachable state a held right was issued and belongs to
    one executor. Along any run, a right that is no longer held is never held again, and a
    right held at two states belongs to the same executor and holder. -/
def ExclusiveRights : Prop :=
  (∀ s : DEMState W X U E C, DEMReachable ℓ M0 s → ∀ cre r, s.right cre = some r → s.issued r.id) ∧
  (∀ s : DEMState W X U E C, DEMReachable ℓ M0 s → ∀ cre cre' r r',
    s.right cre = some r → s.right cre' = some r' → r.id = r'.id → cre = cre') ∧
  (∀ (s0 s1 s2 : DEMState W X U E C) (x : X), DEMReachable ℓ M0 s0 →
    (distributed ℓ M0).Steps s0 s1 → (distributed ℓ M0).Steps s1 s2 →
    (∃ cre r, s0.right cre = some r ∧ r.id = x) →
    (¬ ∃ cre r, s1.right cre = some r ∧ r.id = x) →
    ¬ ∃ cre r, s2.right cre = some r ∧ r.id = x) ∧
  (∀ (s0 s1 : DEMState W X U E C) cre cre' r r', DEMReachable ℓ M0 s0 → (distributed ℓ M0).Steps s0 s1 →
    s0.right cre = some r → s1.right cre' = some r' → r.id = r'.id →
    cre = cre' ∧ r.holder = r'.holder)

/-- At-most-once commit (at most once): along any run, a commit under right `x` with number `n` is applied
    at most once. -/
def AtMostOnce : Prop :=
  ∀ (s0 s1 s2 s3 : DEMState W X U E C) cre cre' w w' x n lw lw',
    DEMReachable ℓ M0 s0 → DEMStep ℓ M0 s0 (.commit cre w x n lw) s1 →
    (distributed ℓ M0).Steps s1 s2 → ¬ DEMStep ℓ M0 s2 (.commit cre' w' x n lw') s3

/-- Validity of held views (simulation): every held right's view is related to the Atomic Execution Model
    state, with its observation position in the journal. -/
def HeldViewsRelated : Prop :=
  Valid4 M0 → ∀ s : DEMState W X U E C, DEMReachable ℓ M0 s →
    ∀ cre r, s.right cre = some r → r.observedAt ≤ s.k.J.length ∧ ViewRelated M0 r.view r.observedAt s.k cre

/-- End of rights at restore, a corollary of the restore rule and exclusive rights: restore ends every
    right, and no right held before it is held after it. -/
def RestoreEndsRights : Prop :=
  (∀ (s s' : DEMState W X U E C) i, DEMStep ℓ M0 s (.restore i) s' → ∀ cre, s'.right cre = none) ∧
  (∀ (s0 s1 s2 : DEMState W X U E C) i cre r, DEMReachable ℓ M0 s0 →
    DEMStep ℓ M0 s0 (.restore i) s1 → (distributed ℓ M0).Steps s1 s2 → s0.right cre = some r →
    ∀ cre' r', s2.right cre' = some r' → r'.id ≠ r.id)

end Entelia.Distributed
