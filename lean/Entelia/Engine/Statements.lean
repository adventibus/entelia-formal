/-
  Entelia Engine — Statements of the results (`spec/engine.md` E4, E5, E8)

  Stated as propositions; the proofs are stages E-L2 to E-L4.
-/

import Entelia.Engine.Machine

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable (ℓ : C → C → Prop) (M0 : RawState4 U E C)

/-- E-V1: a commit of another executor preserves `Rel`, with the same view: what it wrote
    to a known endpoint is exactly the new recorded arrival. -/
def E_V1 : Prop :=
  ∀ (Λ : LView E C) obs (k k' : KState U E C) cre c t,
    ValidK ℓ M0 k → obs ≤ k.J.length → Rel M0 Λ obs k cre → (ids M0 k.J).exec c ≠ some cre →
    Commit ℓ M0 k c t k' → Rel M0 Λ obs k' cre

/-- E-V2: the activation's own realized commit preserves `Rel` for the updated view, with
    the same observation position and the recorded arrivals kept. -/
def E_V2 : Prop :=
  ∀ (Λ Λ' Λ'' : LView E C) obs (k k' : KState U E C) cre a lw t ρ,
    ValidK ℓ M0 k → obs ≤ k.J.length → Rel M0 Λ obs k cre → (ids M0 k.J).exec a = some cre →
    LExec ℓ Λ lw (some Λ') → Realize ℓ k a cre obs Λ lw t ρ → Commit ℓ M0 k a t k' →
    UpdR M0 ρ k' Λ' Λ'' → Rel M0 Λ'' obs k' cre

/-- E-T (transport): for every `ℓ` and infinite `U` and `E`, a locally legal execution
    meeting the side conditions is realizable at the actual state. -/
def E_T [Infinite U] [Infinite E] : Prop :=
  ∀ (Λ : LView E C) obs (k : KState U E C) cre a (lw : List (LStep E C)) r,
    ValidK ℓ M0 k → obs ≤ k.J.length → Rel M0 Λ obs k cre → (ids M0 k.J).exec a = some cre →
    LExec ℓ Λ lw r → SideOK k a Λ lw →
    ∃ t ρ, Realize ℓ k a cre obs Λ lw t ρ

/-- E-T exactness: a realizable local execution meets the side conditions, so a realization
    fails only because of a hidden endpoint. -/
def E_T_exact : Prop :=
  ∀ (Λ : LView E C) obs (k : KState U E C) cre a (lw : List (LStep E C)) r t ρ,
    ValidK ℓ M0 k → Rel M0 Λ obs k cre → (ids M0 k.J).exec a = some cre →
    LExec ℓ Λ lw r → Realize ℓ k a cre obs Λ lw t ρ → SideOK k a Λ lw

/-- E-1 (soundness): every transition leaves `k`, commits to it or restores it. -/
def E_1 : Prop :=
  ∀ s s' : EState W X U E C, EStep ℓ M0 s s' →
    s'.k = s.k ∨ (∃ a t, Commit ℓ M0 s.k a t s'.k) ∨ (∃ i, Restore M0 s.k i s'.k)

/-- E-2 (exclusive rights). In every reachable state a held right was issued and belongs to
    one executor. Along any run, a right that is no longer held is never held again, and a
    right held at two states belongs to the same executor and holder. -/
def E_2 : Prop :=
  (∀ s : EState W X U E C, ReachE ℓ M0 s → ∀ cre r, s.right cre = some r → s.issued r.rid) ∧
  (∀ s : EState W X U E C, ReachE ℓ M0 s → ∀ cre cre' r r',
    s.right cre = some r → s.right cre' = some r' → r.rid = r'.rid → cre = cre') ∧
  (∀ (s0 s1 s2 : EState W X U E C) (x : X), ReachE ℓ M0 s0 →
    (engine ℓ M0).Steps s0 s1 → (engine ℓ M0).Steps s1 s2 →
    (∃ cre r, s0.right cre = some r ∧ r.rid = x) →
    (¬ ∃ cre r, s1.right cre = some r ∧ r.rid = x) →
    ¬ ∃ cre r, s2.right cre = some r ∧ r.rid = x) ∧
  (∀ (s0 s1 : EState W X U E C) cre cre' r r', ReachE ℓ M0 s0 → (engine ℓ M0).Steps s0 s1 →
    s0.right cre = some r → s1.right cre' = some r' → r.rid = r'.rid →
    cre = cre' ∧ r.holder = r'.holder)

/-- E-3 (at most once): along any run, a commit under right `x` with number `n` is applied
    at most once. -/
def E_3 : Prop :=
  ∀ (s0 s1 s2 s3 : EState W X U E C) cre cre' w w' x n lw lw' rel rel',
    ReachE ℓ M0 s0 → EStepL ℓ M0 s0 (.commit cre w x n lw rel) s1 →
    (engine ℓ M0).Steps s1 s2 → ¬ EStepL ℓ M0 s2 (.commit cre' w' x n lw' rel') s3

/-- E-4 (simulation): every held right's view is related to the Kernel state, with its
    observation position in the journal. -/
def E_4 : Prop :=
  Valid4 M0 → ∀ s : EState W X U E C, ReachE ℓ M0 s →
    ∀ cre r, s.right cre = some r → r.obs ≤ s.k.J.length ∧ Rel M0 r.view r.obs s.k cre

/-- E-5 (restore), a corollary of the restore rule and E-2: a restore ends every right, and
    no right held before it is held after it. -/
def E_5 : Prop :=
  (∀ (s s' : EState W X U E C) i, EStepL ℓ M0 s (.restore i) s' → ∀ cre, s'.right cre = none) ∧
  (∀ (s0 s1 s2 : EState W X U E C) i cre r, ReachE ℓ M0 s0 →
    EStepL ℓ M0 s0 (.restore i) s1 → (engine ℓ M0).Steps s1 s2 → s0.right cre = some r →
    ∀ cre' r', s2.right cre' = some r' → r'.rid ≠ r.rid)

end Entelia.Engine
