/-
  Entelia Typed Program Model — Statements of the guarantees of the common model (`spec/specialized.md`: the
  guarantees of typed programs)

  Each names the set `A` of identities whose commits it assumes conform. Nothing is assumed
  of other executors. Structural safety needs no conformance (Foundations, the Atomic Execution Model, the
  Distributed Execution Model).
-/

import Entelia.Specialized.Instance

namespace Entelia.Specialized

open Entelia.Foundation Entelia.Execution Entelia.Distributed

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable (I : Instance E C) (M0 : RawState4 U E C)

/-- Type stability: in every state reached by a run that conforms for `A`, including
    after restores, an executor of `A` decodes with the type of its creation: it was created
    with data `d0` (in `M0` or by the spawn that allocated its identity), `d0` is a typed
    initial state of a type `τ`, and its current data have type `τ`. -/
def TypeStability : Prop :=
  Valid4 M0 → ∀ A : ExecutorIdentity U → Prop, I.WellFormed → InitiallyTyped I M0 A →
    ∀ s : DEMState W X U E C, ConformingReachable I M0 A s →
      ∀ b c d, (identities M0 s.k.J).executor b = some c → A c → s.k.M.2.lookup b = some d →
        ∃ d0 τ s0, creationData M0 s.k.J c = some d0 ∧ I.dec d0 = some ⟨τ, s0⟩ ∧ I.Init τ s0 ∧
          typeOf I d = some τ

/-- Typed creation: a child created by a conforming commit starts, in the actual the Atomic Execution Model
    state, with the data its creator's local execution gave it, a typed initial state. -/
def TypedCreation : Prop :=
  I.WellFormed → ∀ (s s' : DEMState W X U E C) cre w x n lw,
    DEMStep I.ℓ M0 s (.commit cre w x n lw) s' → ConformingCommit I s cre lw →
    ∀ b, b ∈ s'.k.M.2.dom → b ∉ s.k.M.2.dom →
      ∃ v e σ, LocalStep.spawn v e σ ∈ lw ∧ s'.k.M.2.lookup b = some v ∧ TypedInitialData I v

/-- Preservation of other executors (preservation): a commit of one executor, conforming or not, empty or
    not, leaves every other live executor live, with the same identity and the same data. So type stability
    and typed creation for an executor are not affected by the commits of others. -/
def OtherExecutorsPreserved : Prop :=
  ∀ (s s' : DEMState W X U E C) cre w x n lw, DEMStep I.ℓ M0 s (.commit cre w x n lw) s' →
    ∀ b c d, (identities M0 s.k.J).executor b = some c → c ≠ cre → s.k.M.2.lookup b = some d →
      (identities M0 s'.k.J).executor b = some c ∧ s'.k.M.2.lookup b = some d

end Entelia.Specialized
