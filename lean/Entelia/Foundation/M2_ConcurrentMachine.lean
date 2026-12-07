/-
  Entelia Machine Foundation — §2 Concurrent Executor Machine (M2)
  Source: `spec/foundations.md` §2 (Definitions 2.1, 2.2, 2.7; Rules 2.3–2.6;
          Theorem 2.8; Lemma 2.9).

  Sections:
  1. Specification: State2 (`G × FinMap U X`), ConcurrentRelations, Step2 (Rules 2.3–2.6)
  2. Refinement: Theorem 2.8 (Single-executor dispatcher realization `M2 ≼_{id} M1`)
  3. Characteristic Structural Guarantees:
     - Execution Frame & Lifecycle Safety (Lemma 2.9)
     - Coordinate Equivariance under bijections `ρ : U ≃ U'` (§2.1)
-/

import Entelia.Foundation.Preliminaries
import Entelia.Foundation.M1_ExecutorMachine

namespace Entelia.Foundation

/-! ## 1. Specification -/

/-- Definition 2.1 (Configuration): `D₂ = G × FinMap(U, X)`.
    Labels in `U` are structural occurrence coordinates; no allocation history is in the state. -/
abbrev State2 (G : Type u) (U : Type v) (X : Type w) := G × FinMap U X

/-- Definition 2.2 (Common relations): shared relations `(χ, β₀, β, ε)` governing execution,
    administrative allocation, executor-initiated allocation, and elimination. -/
structure ConcurrentRelations (G : Type u) (X : Type w) where
  χ  : (G × X) → (G × X) → Prop
  β₀ : G → G → X → Prop
  β  : G → X → G → X → Prop
  ε  : G → X → G → Prop

/-- Rules 2.3–2.6 and Definition 2.7 (Semantics of `M2`).
    Written directly in the disjoint-component presentation `Γ + a[x]`, where all new
    occurrence labels are distinct from the live labels in the full source state. -/
inductive Step2 {G : Type u} {U : Type v} {X : Type w} [DecidableEq U]
    (R : ConcurrentRelations G X) : State2 G U X → State2 G U X → Prop where
  /-- Rule 2.3 (Execution): `((g, x), (g', x')) ∈ χ ⟹ g; Γ + a[x] →₂ g'; Γ + a[x']`. -/
  | execute {g g' : G} {Γ : FinMap U X} {a : U} {x x' : X} :
      a ∉ Γ.dom →
      R.χ (g, x) (g', x') →
      Step2 R (g, Γ.union (FinMap.single a x)) (g', Γ.union (FinMap.single a x'))
  /-- Rule 2.4 (Allocation): `(g, g', y) ∈ β₀ ⟹ g; Γ →₂ g'; Γ + b[y]` (`b` fresh). -/
  | allocate {g g' : G} {Γ : FinMap U X} {b : U} {y : X} :
      b ∉ Γ.dom →
      R.β₀ g g' y →
      Step2 R (g, Γ) (g', Γ.union (FinMap.single b y))
  /-- Rule 2.5 (Executor-initiated allocation):
      `(g, x, g', y) ∈ β ⟹ g; Γ + a[x] →₂ g'; Γ + a[x] + b[y]` (`b` fresh in full source). -/
  | executorAllocate {g g' : G} {Γ : FinMap U X} {a b : U} {x y : X} :
      a ∉ Γ.dom →
      b ∉ (Γ.union (FinMap.single a x)).dom →
      R.β g x g' y →
      Step2 R (g, Γ.union (FinMap.single a x))
              (g', (Γ.union (FinMap.single a x)).union (FinMap.single b y))
  /-- Rule 2.6 (Elimination): `(g, x, g') ∈ ε ⟹ g; Γ + a[x] →₂ g'; Γ`. -/
  | eliminate {g g' : G} {Γ : FinMap U X} {a : U} {x : X} :
      a ∉ Γ.dom →
      R.ε g x g' →
      Step2 R (g, Γ.union (FinMap.single a x)) (g', Γ)

/-- M2 packaged as a `StateMachine`. -/
def machine2 (U : Type v) [DecidableEq U] (R : ConcurrentRelations G X) :
    StateMachine (State2 G U X) where
  δ := Step2 R

namespace Step2

/-- Convenience constructor for Rule 2.3 directly on a full configuration map `m`. -/
theorem of_execute [DecidableEq U] {R : ConcurrentRelations G X}
    {g g' : G} {m : FinMap U X} {a : U} {x x' : X}
    (ha : m.lookup a = some x) (hχ : R.χ (g, x) (g', x')) :
    Step2 R (g, m) (g', m.insert a x') := by
  have hnot : a ∉ (m.erase a).dom := FinMap.not_mem_erase_self m a
  have hsrc : (m.erase a).union (FinMap.single a x) = m :=
    FinMap.erase_union_single_cancel ha
  have hdst : (m.erase a).union (FinMap.single a x') = m.insert a x' := by
    rw [FinMap.union_single_eq_insert x' hnot]
    ext c
    by_cases hc : c = a <;> simp [hc]
  have hstep := Step2.execute (g := g) (g' := g') hnot hχ
  rwa [hsrc, hdst] at hstep

/-- Convenience constructor for Rule 2.4 directly on a full configuration map `m`. -/
theorem of_allocate [DecidableEq U] {R : ConcurrentRelations G X}
    {g g' : G} {m : FinMap U X} {b : U} {y : X}
    (hb : b ∉ m.dom) (hβ₀ : R.β₀ g g' y) :
    Step2 R (g, m) (g', m.insert b y) := by
  have hstep := Step2.allocate (g := g) (g' := g') hb hβ₀
  rwa [FinMap.union_single_eq_insert y hb] at hstep

/-- Convenience constructor for Rule 2.5 directly on a full configuration map `m`. -/
theorem of_executorAllocate [DecidableEq U] {R : ConcurrentRelations G X}
    {g g' : G} {m : FinMap U X} {a b : U} {x y : X}
    (ha : m.lookup a = some x) (hb : b ∉ m.dom) (hβ : R.β g x g' y) :
    Step2 R (g, m) (g', m.insert b y) := by
  have hnot : a ∉ (m.erase a).dom := FinMap.not_mem_erase_self m a
  have hsrc : (m.erase a).union (FinMap.single a x) = m :=
    FinMap.erase_union_single_cancel ha
  have hb' : b ∉ ((m.erase a).union (FinMap.single a x)).dom := by
    rwa [hsrc]
  have hstep := Step2.executorAllocate (g := g) (g' := g') hnot hb' hβ
  rwa [hsrc, FinMap.union_single_eq_insert y hb] at hstep

/-- Convenience constructor for Rule 2.6 directly on a full configuration map `m`. -/
theorem of_eliminate [DecidableEq U] {R : ConcurrentRelations G X}
    {g g' : G} {m : FinMap U X} {a : U} {x : X}
    (ha : m.lookup a = some x) (hε : R.ε g x g') :
    Step2 R (g, m) (g', m.erase a) := by
  have hnot : a ∉ (m.erase a).dom := FinMap.not_mem_erase_self m a
  have hsrc : (m.erase a).union (FinMap.single a x) = m :=
    FinMap.erase_union_single_cancel ha
  have hstep := Step2.eliminate (g := g) (g' := g') (x := x) hnot hε
  rwa [hsrc] at hstep

end Step2

/-! ## 2. Refinement -/

/-- Dispatcher relation `χ₁` on `G × FinMap(U, X)` (Theorem 2.8). -/
def dispatcherRelation (U : Type v) [DecidableEq U] (R : ConcurrentRelations G X) :
    ExecutionRelation G (FinMap U X) :=
  Step2 R

/-- Theorem 2.8 (Single-executor realization): M2 is realized step-for-step by the M1 dispatcher. -/
theorem m2_realizes_m1 (U : Type v) [DecidableEq U] (R : ConcurrentRelations G X) :
    Step2 (U := U) R = Step1 (dispatcherRelation U R) :=
  (m1_realizes_m0 (dispatcherRelation U R)).symm

/-- One-step embedding refinement `M2 ≼_{id} M1` (Theorem 2.8). -/
theorem m2_refines_m1 (U : Type v) [DecidableEq U] (R : ConcurrentRelations G X) :
    Refines (machine2 U R) (machine1 (dispatcherRelation U R)) id where
  injective _ _ h := h
  sim h := .execute h

/-! ## 3. Characteristic Structural Guarantees -/

/-- Structural footprint classification of any `M2` transition (Lemma 2.9). -/
inductive Step2Footprint [DecidableEq U] (R : ConcurrentRelations G X)
    (g : G) (m : FinMap U X) (g' : G) (m' : FinMap U X) : Prop where
  | execute (a : U) (x x' : X) :
      m.lookup a = some x →
      R.χ (g, x) (g', x') →
      m' = m.insert a x' →
      (∀ c, c ≠ a → m'.lookup c = m.lookup c) →
      Step2Footprint R g m g' m'
  | allocate (b : U) (y : X) :
      b ∉ m.dom →
      R.β₀ g g' y →
      m' = m.insert b y →
      (∀ c, c ∈ m.dom → m'.lookup c = m.lookup c) →
      Step2Footprint R g m g' m'
  | executorAllocate (a b : U) (x y : X) :
      m.lookup a = some x →
      b ∉ m.dom →
      b ≠ a →
      R.β g x g' y →
      m' = m.insert b y →
      (∀ c, c ∈ m.dom → m'.lookup c = m.lookup c) →
      Step2Footprint R g m g' m'
  | eliminate (a : U) (x : X) :
      m.lookup a = some x →
      R.ε g x g' →
      m' = m.erase a →
      (∀ c, c ≠ a → m'.lookup c = m.lookup c) →
      Step2Footprint R g m g' m'

/-- Lemma 2.9 (Frame of execution & lifecycle safety):
    Every ordinary execution changes only `g` and the selected executor value; allocation adds
    one fresh component; elimination removes one component; all other existing executor values
    are unchanged. -/
theorem step2_frame_and_lifecycle [DecidableEq U] {R : ConcurrentRelations G X}
    {g g' : G} {m m' : FinMap U X} (h : Step2 R (g, m) (g', m')) :
    Step2Footprint R g m g' m' := by
  cases h with
  | execute ha hχ =>
    rename_i Γ a x x'
    have hlook : (Γ.union (FinMap.single a x)).lookup a = some x := by
      rw [FinMap.union_single_eq_insert x ha]; simp
    have hupd : Γ.union (FinMap.single a x') = (Γ.union (FinMap.single a x)).insert a x' := by
      rw [FinMap.union_single_eq_insert x ha, FinMap.union_single_eq_insert x' ha]
      ext c; by_cases hc : c = a <;> simp [hc]
    refine .execute a x x' hlook hχ hupd ?_
    intro c hca
    rw [hupd]; simp [hca]
  | allocate hb hβ₀ =>
    rename_i b y
    have hupd : m.union (FinMap.single b y) = m.insert b y :=
      FinMap.union_single_eq_insert y hb
    refine .allocate b y hb hβ₀ hupd ?_
    intro c hc
    have hcb : c ≠ b := fun heq => hb (heq ▸ hc)
    rw [hupd]; simp [hcb]
  | executorAllocate ha hb hβ =>
    rename_i Γ a b x y
    have hlook : (Γ.union (FinMap.single a x)).lookup a = some x := by
      rw [FinMap.union_single_eq_insert x ha]; simp
    have hba : b ≠ a := by
      intro heq; subst heq
      apply hb; simp
    have hupd :
        (Γ.union (FinMap.single a x)).union (FinMap.single b y) =
          (Γ.union (FinMap.single a x)).insert b y :=
      FinMap.union_single_eq_insert y hb
    refine .executorAllocate a b x y hlook hb hba hβ hupd ?_
    intro c hc
    have hcb : c ≠ b := fun heq => hb (heq ▸ hc)
    rw [hupd]; simp [hcb]
  | eliminate ha hε =>
    rename_i a x
    have hlook : (m'.union (FinMap.single a x)).lookup a = some x := by
      rw [FinMap.union_single_eq_insert x ha]; simp
    have herase : m' = (m'.union (FinMap.single a x)).erase a := by
      rw [FinMap.union_single_eq_insert x ha]
      ext c
      by_cases hc : c = a
      · subst hc
        have hnone := FinMap.lookup_eq_none_of_not_mem_dom ha
        simp [hnone]
      · simp [hc]
    refine .eliminate a x hlook hε herase ?_
    intro c hca
    rw [FinMap.union_single_eq_insert x ha]; simp [hca]

/-- Coordinate Equivariance (§2.1): renaming structural occurrence labels consistently by any
    bijection `ρ : U ≃ U'` preserves `M2` transitions. -/
theorem step2_equivariant [DecidableEq U] [DecidableEq U']
    (ρ : U ≃ U') {R : ConcurrentRelations G X} {g g' : G} {m m' : FinMap U X}
    (h : Step2 R (g, m) (g', m')) :
    Step2 R (g, m.renameKeys ρ) (g', m'.renameKeys ρ) := by
  cases h with
  | execute ha hχ =>
    rw [FinMap.renameKeys_union, FinMap.renameKeys_single,
        FinMap.renameKeys_union, FinMap.renameKeys_single]
    refine Step2.execute ?_ hχ
    rwa [FinMap.mem_dom_renameKeys_iff]
  | allocate hb hβ₀ =>
    rw [FinMap.renameKeys_union, FinMap.renameKeys_single]
    refine Step2.allocate ?_ hβ₀
    rwa [FinMap.mem_dom_renameKeys_iff]
  | executorAllocate ha hb hβ =>
    rename_i Γ a b x y
    rw [FinMap.renameKeys_union, FinMap.renameKeys_single,
        FinMap.renameKeys_union, FinMap.renameKeys_union,
        FinMap.renameKeys_single, FinMap.renameKeys_single]
    refine Step2.executorAllocate ?_ ?_ hβ
    · rwa [FinMap.mem_dom_renameKeys_iff]
    · rw [← FinMap.renameKeys_single ρ a x, ← FinMap.renameKeys_union ρ Γ (FinMap.single a x)]
      rwa [FinMap.mem_dom_renameKeys_iff]
  | eliminate ha hε =>
    rw [FinMap.renameKeys_union, FinMap.renameKeys_single]
    refine Step2.eliminate ?_ hε
    rwa [FinMap.mem_dom_renameKeys_iff]

end Entelia.Foundation
