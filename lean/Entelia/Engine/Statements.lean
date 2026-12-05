/-
  Entelia Engine — Statements of the results (`spec/engine.md` E4, E5, E8)

  Stated as propositions; the proofs are stages E-L2 to E-L4, after the Kernel proofs.
-/

import Entelia.Engine.Machine

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable (ℓ : C → C → Prop) (M0 : RawState4 U E C)

/-- E-V1: commits of other executors preserve `Rel`. -/
def E_V1 : Prop :=
  ∀ (Λ : LView E C) (k k' : KState U E C) cre c t,
    ValidK ℓ M0 k → Rel M0 Λ k cre → (ids M0 k.J).exec c ≠ some cre →
    Commit ℓ M0 k c t k' → Rel M0 Λ k' cre

/-- E-V2: the activation's own realized commits preserve `Rel`, for the updated view. -/
def E_V2 : Prop :=
  ∀ (Λ Λ' : LView E C) (k k' : KState U E C) cre a lw θ t,
    ValidK ℓ M0 k → Rel M0 Λ k cre → (ids M0 k.J).exec a = some cre →
    LExec ℓ Λ lw (some Λ') → Realize ℓ k a Λ lw θ t → Commit ℓ M0 k a t k' →
    Rel M0 (Upd M0 θ k' Λ') k' cre

/-- E-T (transport): for every `ℓ` and infinite `U` and `E`, a locally legal execution is
    realizable at the actual state, given the two side conditions. -/
def E_T [Infinite U] [Infinite E] : Prop :=
  ∀ (Λ : LView E C) (k : KState U E C) cre a (lw : List (LStep E C)) r,
    ValidK ℓ M0 k → Rel M0 Λ k cre → (ids M0 k.J).exec a = some cre →
    LExec ℓ Λ lw r → SideOK k a Λ lw →
    ∃ θ t, Realize ℓ k a Λ lw θ t

/-- E-1 (soundness): every transition leaves `k`, commits to it or restores it. -/
def E_1 : Prop :=
  ∀ s s' : EState W X U E C, EStep ℓ M0 s s' →
    s'.k = s.k ∨ (∃ a t, Commit ℓ M0 s.k a t s'.k) ∨ (∃ i, Restore M0 s.k i s'.k)

/-- E-2 (exclusive rights): a held right was issued, belongs to one executor, and after a
    transition either continues or is freshly issued. -/
def E_2 : Prop :=
  (∀ s : EState W X U E C, ReachE ℓ M0 s → ∀ cre r, s.right cre = some r → s.issued r.rid) ∧
  (∀ s : EState W X U E C, ReachE ℓ M0 s → ∀ cre cre' r r',
    s.right cre = some r → s.right cre' = some r' → r.rid = r'.rid → cre = cre') ∧
  (∀ s s' : EState W X U E C, EStep ℓ M0 s s' → ∀ cre r',
    s'.right cre = some r' →
    (∃ r, s.right cre = some r ∧ r.rid = r'.rid ∧ r.holder = r'.holder) ∨ ¬ s.issued r'.rid)

/-- E-3 (at most once): a commit applies only at the right's current number, and the right
    continues, if at all, with the next number. -/
def E_3 : Prop :=
  ∀ (s s' : EState W X U E C) cre w x n lw rel,
    EStepL ℓ M0 s (.commit cre w x n lw rel) s' →
    (∃ Λ, s.right cre = some ⟨w, x, n, Λ⟩) ∧
    ∀ r', s'.right cre = some r' → r'.rid = x ∧ r'.count = n + 1

/-- E-4 (simulation): every held right's view is related to the Kernel state. -/
def E_4 : Prop :=
  Valid4 M0 → ∀ s : EState W X U E C, ReachE ℓ M0 s →
    ∀ cre r, s.right cre = some r → Rel M0 r.view s.k cre

/-- E-5 (restore): a restore ends every right. -/
def E_5 : Prop :=
  ∀ (s s' : EState W X U E C) i, EStepL ℓ M0 s (.restore i) s' → ∀ cre, s'.right cre = none

end Entelia.Engine
