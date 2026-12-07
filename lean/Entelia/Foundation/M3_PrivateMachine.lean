/-
  Entelia Machine Foundation — §3 Private Executor Machine (M3)
  Source: `spec/foundations.md` §3 (Definition 3.1; Rule 3.2; Theorem 3.3; Corollary 3.4).

  Sections:
  1. Specification: State3 (`G × FinMap U B`), PrivateRelations, Step3 (Rule 3.2 + inherited 2.4–2.6)
  2. Refinement: Theorem 3.3 (Concurrent realization `M3 ≼_{id} M2`)
  3. Characteristic Structural Guarantees:
     - Private Data Isolation & Execution Independence (Corollary 3.4)
-/

import Entelia.Foundation.M2_ConcurrentMachine

namespace Entelia.Foundation

/-! ## 1. Specification -/

/-- Definition 3.1 (Private data specialization): `D₃ = G × FinMap(U, B)`, where `B` is the
    complete local data space (containing both executable data and private payload). -/
abbrev State3 (G : Type u) (U : Type v) (B : Type w) := G × FinMap U B

/-- Shared execution and lifecycle relations on `(G, B)` for `M3`. -/
abbrev PrivateRelations (G : Type u) (B : Type w) := ConcurrentRelations G B

/-- Transition semantics of `M3`: Rule 3.2 (Execution on complete local data `B`) together with
    Rules 2.4–2.6 inherited at `X := B`. -/
inductive Step3 {G : Type u} {U : Type v} {B : Type w} [DecidableEq U]
    (R : PrivateRelations G B) : State3 G U B → State3 G U B → Prop where
  /-- Rule 3.2 (Execution): `((g, d), (g', d')) ∈ χ₃ ⟹ g; Γ + a[d] →₃ g'; Γ + a[d']`. -/
  | execute {g g' : G} {Γ : FinMap U B} {a : U} {d d' : B} :
      a ∉ Γ.dom →
      R.χ (g, d) (g', d') →
      Step3 R (g, Γ.union (FinMap.single a d)) (g', Γ.union (FinMap.single a d'))
  /-- Inherited Rule 2.4 (Allocation). -/
  | allocate {g g' : G} {Γ : FinMap U B} {b : U} {y : B} :
      b ∉ Γ.dom →
      R.β₀ g g' y →
      Step3 R (g, Γ) (g', Γ.union (FinMap.single b y))
  /-- Inherited Rule 2.5 (Executor-initiated allocation). -/
  | executorAllocate {g g' : G} {Γ : FinMap U B} {a b : U} {d y : B} :
      a ∉ Γ.dom →
      b ∉ (Γ.union (FinMap.single a d)).dom →
      R.β g d g' y →
      Step3 R (g, Γ.union (FinMap.single a d))
              (g', (Γ.union (FinMap.single a d)).union (FinMap.single b y))
  /-- Inherited Rule 2.6 (Elimination). -/
  | eliminate {g g' : G} {Γ : FinMap U B} {a : U} {d : B} :
      a ∉ Γ.dom →
      R.ε g d g' →
      Step3 R (g, Γ.union (FinMap.single a d)) (g', Γ)

/-- M3 packaged as a `StateMachine`. -/
def machine3 (U : Type v) [DecidableEq U] (R : PrivateRelations G B) :
    StateMachine (State3 G U B) where
  δ := Step3 R

/-! ## 2. Refinement -/

/-- Theorem 3.3 (Concurrent realization): instantiating `M2` with `X := B` yields `→₃ = →₂`. -/
theorem m3_realizes_m2 (U : Type v) [DecidableEq U] (R : PrivateRelations G B) :
    Step3 (U := U) R = Step2 (U := U) R := by
  funext s t
  apply propext
  constructor
  · intro h
    cases h with
    | execute ha hχ => exact .execute ha hχ
    | allocate hb hβ₀ => exact .allocate hb hβ₀
    | executorAllocate ha hb hβ => exact .executorAllocate ha hb hβ
    | eliminate ha hε => exact .eliminate ha hε
  · intro h
    cases h with
    | execute ha hχ => exact .execute ha hχ
    | allocate hb hβ₀ => exact .allocate hb hβ₀
    | executorAllocate ha hb hβ => exact .executorAllocate ha hb hβ
    | eliminate ha hε => exact .eliminate ha hε

/-- One-step embedding refinement `M3 ≼_{id} M2` (Theorem 3.3). -/
theorem m3_refines_m2 (U : Type v) [DecidableEq U] (R : PrivateRelations G B) :
    Refines (machine3 U R) (machine2 U R) id where
  injective _ _ h := h
  sim h := by
    change Step2 R _ _
    rwa [← m3_realizes_m2 U R]

namespace Step3

theorem of_execute [DecidableEq U] {R : PrivateRelations G B}
    {g g' : G} {m : FinMap U B} {a : U} {d d' : B}
    (ha : m.lookup a = some d) (hχ : R.χ (g, d) (g', d')) :
    Step3 R (g, m) (g', m.insert a d') := by
  rw [m3_realizes_m2 U]; exact Step2.of_execute ha hχ

theorem of_allocate [DecidableEq U] {R : PrivateRelations G B}
    {g g' : G} {m : FinMap U B} {b : U} {y : B}
    (hb : b ∉ m.dom) (hβ₀ : R.β₀ g g' y) :
    Step3 R (g, m) (g', m.insert b y) := by
  rw [m3_realizes_m2 U]; exact Step2.of_allocate hb hβ₀

theorem of_executorAllocate [DecidableEq U] {R : PrivateRelations G B}
    {g g' : G} {m : FinMap U B} {a b : U} {d y : B}
    (ha : m.lookup a = some d) (hb : b ∉ m.dom) (hβ : R.β g d g' y) :
    Step3 R (g, m) (g', m.insert b y) := by
  rw [m3_realizes_m2 U]; exact Step2.of_executorAllocate ha hb hβ

theorem of_eliminate [DecidableEq U] {R : PrivateRelations G B}
    {g g' : G} {m : FinMap U B} {a : U} {d : B}
    (ha : m.lookup a = some d) (hε : R.ε g d g') :
    Step3 R (g, m) (g', m.erase a) := by
  rw [m3_realizes_m2 U]; exact Step2.of_eliminate ha hε

end Step3

/-! ## 3. Characteristic Structural Guarantees -/

/-- Local execution action at coordinate `a` from `(g, m)` to `(g', m.insert a d')`. -/
def ExecutionAt3 [DecidableEq U] (R : PrivateRelations G B)
    (a : U) (g : G) (m : FinMap U B) (g' : G) (d' : B) : Prop :=
  ∃ d, m.lookup a = some d ∧ R.χ (g, d) (g', d') ∧ Step3 R (g, m) (g', m.insert a d')

/-- Executor-initiated allocation action at `a` spawning fresh `b` with value `y`. -/
def ExecutorAllocationAt3 [DecidableEq U] (R : PrivateRelations G B)
    (a b : U) (g : G) (m : FinMap U B) (g' : G) (y : B) : Prop :=
  ∃ d, m.lookup a = some d ∧ b ∉ m.dom ∧ R.β g d g' y ∧ Step3 R (g, m) (g', m.insert b y)

/-- Corollary 3.4 (Private Data Isolation — Frame):
    Every `M3` transition leaves at most one existing private component modified or removed;
    in particular, execution or allocation at `a` never modifies `d_b` for any existing `b ≠ a`. -/
theorem private_data_isolation [DecidableEq U] {R : PrivateRelations G B}
    {g g' : G} {m m' : FinMap U B} (h : Step3 R (g, m) (g', m')) :
    Step2Footprint R g m g' m' := by
  rw [m3_realizes_m2 U] at h
  exact step2_frame_and_lifecycle h

/-- Corollary 3.4 (Execution Independence):
    Ordinary execution at `a` depends only on `g` and `d_a`, never on `d_b` for `b ≠ a`.
    Any two private configurations `m₁, m₂` agreeing at `a` enable the exact same local updates. -/
theorem private_execution_independence [DecidableEq U] {R : PrivateRelations G B}
    {a : U} {g g' : G} {d' : B} {m₁ m₂ : FinMap U B}
    (hAgree : m₁.lookup a = m₂.lookup a) :
    ExecutionAt3 R a g m₁ g' d' ↔ ExecutionAt3 R a g m₂ g' d' := by
  constructor
  · rintro ⟨d, hm₁, hχ, _⟩
    have hm₂ : m₂.lookup a = some d := hAgree.symm.trans hm₁
    exact ⟨d, hm₂, hχ, Step3.of_execute hm₂ hχ⟩
  · rintro ⟨d, hm₂, hχ, _⟩
    have hm₁ : m₁.lookup a = some d := hAgree.trans hm₂
    exact ⟨d, hm₁, hχ, Step3.of_execute hm₁ hχ⟩

/-- Corollary 3.4 (Executor-Initiated Allocation Independence):
    Executor-initiated allocation at `a` depends only on `g` and `d_a` (up to global freshness of `b`),
    never on the private payloads `d_b'` of other existing components `b' ≠ a`. -/
theorem private_allocation_independence [DecidableEq U] {R : PrivateRelations G B}
    {a b : U} {g g' : G} {y : B} {m₁ m₂ : FinMap U B}
    (hAgree : m₁.lookup a = m₂.lookup a)
    (hb₁ : b ∉ m₁.dom) (hb₂ : b ∉ m₂.dom) :
    ExecutorAllocationAt3 R a b g m₁ g' y ↔ ExecutorAllocationAt3 R a b g m₂ g' y := by
  constructor
  · rintro ⟨d, hm₁, _, hβ, _⟩
    have hm₂ : m₂.lookup a = some d := hAgree.symm.trans hm₁
    exact ⟨d, hm₂, hb₂, hβ, Step3.of_executorAllocate hm₂ hb₂ hβ⟩
  · rintro ⟨d, hm₂, _, hβ, _⟩
    have hm₁ : m₁.lookup a = some d := hAgree.trans hm₂
    exact ⟨d, hm₁, hb₁, hβ, Step3.of_executorAllocate hm₁ hb₁ hβ⟩

end Entelia.Foundation
