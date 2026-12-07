/-
  Entelia Machine Foundation — §1 Executor Machine (M1)
  Source: `spec/foundations.md` §1 (Definitions 1.1, 1.2; Rule 1.3; Theorem 1.4).

  Sections:
  1. Specification: State1 (G × X), ExecutionRelation (χ), Step1, machine1
  2. Refinement: Theorem 1.4 (`M1 ≼_{id} M0`)
  3. Characteristic Structural Guarantees: Control/data execution decomposition
-/

import Entelia.Foundation.M0_StateMachine

namespace Entelia.Foundation

/-! ## 1. Specification -/

/-- Definition 1.1 (State): `D₁ = G × X`, where `G` is data space and `X` is executable data. -/
abbrev State1 (G : Type u) (X : Type v) := G × X

/-- Definition 1.2 (Common execution relation): `χ ⊆ (G × X)²`. -/
abbrev ExecutionRelation (G : Type u) (X : Type v) := State1 G X → State1 G X → Prop

/-- Rule 1.3 (Execution): `((g, x), (g', x')) ∈ χ ⟹ g; x →₁ g'; x'`. -/
inductive Step1 {G : Type u} {X : Type v} (χ : ExecutionRelation G X) :
    State1 G X → State1 G X → Prop where
  | execute {g g' : G} {x x' : X} : χ (g, x) (g', x') → Step1 χ (g, x) (g', x')

/-- M1 packaged as a `StateMachine`. -/
def machine1 (χ : ExecutionRelation G X) : StateMachine (State1 G X) where
  δ := Step1 χ

/-! ## 2. Refinement -/

/-- Theorem 1.4 (State-machine realization): taking `D = D₁` and `δ = χ` yields `→₁ = δ`. -/
theorem m1_realizes_m0 (χ : ExecutionRelation G X) : Step1 χ = χ := by
  funext s t
  rcases s with ⟨g, x⟩
  rcases t with ⟨g', x'⟩
  apply propext
  constructor
  · rintro ⟨h⟩; exact h
  · intro h; exact ⟨h⟩

/-- One-step embedding refinement `M1 ≼_{id} M0` (Theorem 1.4). -/
theorem m1_refines_m0 (χ : ExecutionRelation G X) :
    Refines (machine1 χ) (⟨χ⟩ : StateMachine (State1 G X)) id where
  injective _ _ h := h
  sim := by
    intro ⟨g, x⟩ ⟨g', x'⟩ ⟨h⟩
    exact h

/-! ## 3. Characteristic Structural Guarantees -/

/-- Execution decomposition: every `M1` transition decomposes into `(g, x) ↦ (g', x')`
    governed solely by the common relation `χ`. -/
theorem step1_iff {χ : ExecutionRelation G X} {s t : State1 G X} :
    Step1 χ s t ↔ χ (s.1, s.2) (t.1, t.2) := by
  rcases s with ⟨g, x⟩
  rcases t with ⟨g', x'⟩
  constructor
  · rintro ⟨h⟩; exact h
  · intro h; exact ⟨h⟩

end Entelia.Foundation
