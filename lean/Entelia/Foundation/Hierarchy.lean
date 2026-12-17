/-
  Entelia Machine Foundation — §6 Transitive Refinement Chain & Atomic Execution Model Safety Bridge
  Source: `spec/foundations.md` §6 ("Refinement summary":
          `M5 ≼ M4 ≼ M3 ≼ M2 ≼ M1 ≼ M0`).

  Sections:
  1. Compatible Instantiations of `M3`, `M2`, `M1`, `M0` Induced by `(U, E, C, ℓ)`
  2. Complete Transitive One-Step Refinement Chain `M5 ≼ M4 ≼ M3 ≼ M2 ≼ M1 ≼ M0`
  3. Transitive Invariant Transfer & Future Atomic Execution Model Bridge (`K ≼* M5`)
-/

import Entelia.Foundation.CapabilityMachine

namespace Entelia.Foundation

/-! ## 1. Compatible Machine Instantiations (§6 Table) -/

/-- Compatible `M3` instance for `(U, E, C, ℓ)` with `G₃ = SharedState U E C` and `B = C`. -/
def machine3Of4 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : StateMachine (State3 (SharedState U E C) U C) :=
  machine3 U (relations3Of4 (U := U) ℓ)

/-- Compatible `M2` instance for `(U, E, C, ℓ)` with `X = C`. -/
def machine2Of4 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : StateMachine (State2 (SharedState U E C) U C) :=
  machine2 U (relations3Of4 (U := U) ℓ)

/-- Compatible `M1` dispatcher instance with `X₁ = FinMap U C` and `G₁ = SharedState U E C`. -/
def machine1Of4 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : StateMachine (State1 (SharedState U E C) (FinMap U C)) :=
  machine1 (dispatcherRelation U (relations3Of4 (U := U) ℓ))

/-- Compatible `M0` base state-machine instance with `D₀ = SharedState U E C × FinMap U C`. -/
def machine0Of4 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : StateMachine (SharedState U E C × FinMap U C) :=
  ⟨dispatcherRelation U (relations3Of4 (U := U) ℓ)⟩

/-! ## 2. Transitive One-Step Refinement Chain (`M5 ≼ M4 ≼ M3 ≼ M2 ≼ M1 ≼ M0`) -/

/-- Embedding `M5 ↪ M3` (`i₄ ∘ id = Subtype.val`). -/
def embed5to3 : State5 U E C → State3 (SharedState U E C) U C :=
  embed4to3 ∘ id

/-- Transitive one-step refinement `M5 ≼ M3`. -/
theorem m5_refines_m3 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) :
    Refines (machine5 U E ℓ) (machine3Of4 U E ℓ) embed5to3 :=
  (m5_refines_m4 U E ℓ).trans (m4_refines_m3 U E ℓ)

/-- Transitive one-step refinement `M5 ≼ M2`. -/
theorem m5_refines_m2 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) :
    Refines (machine5 U E ℓ) (machine2Of4 U E ℓ) (id ∘ embed5to3) :=
  (m5_refines_m3 U E ℓ).trans (m3_refines_m2 U (relations3Of4 (U := U) ℓ))

/-- Transitive one-step refinement `M5 ≼ M1`. -/
theorem m5_refines_m1 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) :
    Refines (machine5 U E ℓ) (machine1Of4 U E ℓ) (id ∘ (id ∘ embed5to3)) :=
  (m5_refines_m2 U E ℓ).trans (m2_refines_m1 U (relations3Of4 (U := U) ℓ))

/-- Complete end-to-end one-step refinement `M5 ≼ M0` (`spec/foundations.md` §6). -/
theorem m5_refines_m0 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) :
    Refines (machine5 U E ℓ) (machine0Of4 U E ℓ) (id ∘ (id ∘ (id ∘ embed5to3))) :=
  (m5_refines_m1 U E ℓ).trans (m1_refines_m0 (dispatcherRelation U (relations3Of4 (U := U) ℓ)))

/-- §6 Transitive Invariant Transfer:
    Any reachability invariant of the compatible `M0` instance pulls back directly to `M5`
    whenever initial `M5` states embed into admissible initial `M0` states. -/
theorem m0_invariant_to_m5 (U : Type u) (E : Type v)
    [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop)
    {Init5 : State5 U E C → Prop}
    {Init0 : (SharedState U E C × FinMap U C) → Prop}
    {Inv0  : (SharedState U E C × FinMap U C) → Prop}
    (hInit : ∀ s, Init5 s → Init0 s.val)
    (hInv0 : (machine0Of4 U E ℓ).Invariant Init0 Inv0) :
    (machine5 U E ℓ).Invariant Init5 (fun s => Inv0 s.val) :=
  (m5_refines_m0 U E ℓ).pullback_invariant hInit hInv0

/-! ## 3. Atomic Execution Model Safety Inheritance Bridge (`K ≼* M5`) -/

/-- Any machine `K` (such as the Entelia Atomic Execution Model) whose transitions refine `M5` via
    `s →_K t ⟹ π(s) →_M5* π(t)` automatically inherits every inductive invariant of `M5`. -/
theorem simulation_inherits_m5_inductive [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {DK : Type z} {K : StateMachine DK} {ℓ : C → C → Prop}
    {π : DK → State5 U E C}
    (hSim : SimulatesStar K (machine5 U E ℓ) π)
    {Inv : State5 U E C → Prop}
    (hInd : (machine5 U E ℓ).InductiveInvariant Inv) :
    K.InductiveInvariant (fun k => Inv (π k)) :=
  hSim.pullback_inductive hInd

/-- Any machine `K` refining `M5` via `SimulatesStar K M5 π` automatically inherits
    every reachability invariant of `M5`. -/
theorem simulation_inherits_m5_invariant [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {DK : Type z} {K : StateMachine DK} {ℓ : C → C → Prop}
    {π : DK → State5 U E C}
    (hSim : SimulatesStar K (machine5 U E ℓ) π)
    {InitK : DK → Prop} {Init5 : State5 U E C → Prop} {Inv : State5 U E C → Prop}
    (hInit : ∀ k, InitK k → Init5 (π k))
    (hInv : (machine5 U E ℓ).Invariant Init5 Inv) :
    K.Invariant InitK (fun k => Inv (π k)) :=
  hSim.pullback_invariant hInit hInv

/-- Any machine `K` refining `M5` via `SimulatesStar K M5 π` preserves orthogonal
    component isolation across arbitrary finite `K`-executions `k₀ →_K* kₙ`. -/
theorem simulation_inherits_component_isolation [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {DK : Type z} {K : StateMachine DK} {ℓ : C → C → Prop}
    {π : DK → State5 U E C}
    (hSim : SimulatesStar K (machine5 U E ℓ) π)
    {k₀ kₙ : DK} {A B : State5 U E C}
    (hOrth : Orthogonal A B)
    (hDecomp : π k₀ = State5.sum A B)
    (hStepsK : K.Steps k₀ kₙ) :
    ∃ (A' B' : State5 U E C),
      Orthogonal A' B' ∧ π kₙ = State5.sum A' B' ∧
      (machine5 U E ℓ).Steps A A' ∧ (machine5 U E ℓ).Steps B B' := by
  have mapSteps : ∀ {x y : DK}, K.Steps x y → (machine5 U E ℓ).Steps (π x) (π y) := by
    intro x y hxy
    induction hxy with
    | refl _ => exact .refl _
    | step h₁ _ ih => exact (hSim h₁).trans ih
  have hSteps5 : (machine5 U E ℓ).Steps (π k₀) (π kₙ) := mapSteps hStepsK
  rw [hDecomp] at hSteps5
  exact component_isolation_steps hOrth hSteps5

end Entelia.Foundation
