/-
  Entelia Machine Foundation — §0 State Machine (M0)
  Source: `spec/foundations.md` §0 (Definitions 0.1, 0.3; Rule 0.2).

  Sections:
  1. Specification: StateMachine, Step, Steps, Reachable, Invariant
  2. Refinement: One-step embedding refinement (`Refines`, B ≼_i A) and multi-step simulation
  3. Characteristic Structural Guarantees: Refinement composition & invariant pullback
-/

namespace Entelia.Foundation

/-! ## 1. Specification -/

/-- Definition 0.1 (Machine): `M = (D, δ)` with `δ ⊆ D²`. -/
structure StateMachine (D : Type u) where
  δ : D → D → Prop

namespace StateMachine

/-- Rule 0.2 (Transition): `(d, d') ∈ δ ⟹ d → d'`. -/
def Step (M : StateMachine D) (s t : D) : Prop :=
  M.δ s t

/-- Reflexive-transitive closure `→*` of machine transitions. -/
inductive Steps (M : StateMachine D) : D → D → Prop where
  | refl (s : D) : M.Steps s s
  | step {s u t : D} : M.Step s u → M.Steps u t → M.Steps s t

theorem Steps.single {M : StateMachine D} {s t : D} (h : M.Step s t) : M.Steps s t :=
  .step h (.refl t)

theorem Steps.trans {M : StateMachine D} {s u t : D}
    (h₁ : M.Steps s u) (h₂ : M.Steps u t) : M.Steps s t := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Reachable states from an admissible initial-state predicate `Init`. -/
inductive Reachable (M : StateMachine D) (Init : D → Prop) : D → Prop where
  | init {s : D} : Init s → M.Reachable Init s
  | step {s t : D} : M.Reachable Init s → M.Step s t → M.Reachable Init t

theorem Reachable.steps {M : StateMachine D} {Init : D → Prop} {s t : D}
    (hs : M.Reachable Init s) (hst : M.Steps s t) : M.Reachable Init t := by
  induction hst with
  | refl _ => exact hs
  | step h₁ _ ih => exact ih (.step hs h₁)

/-- Reachability invariant relative to `Init`. -/
def Invariant (M : StateMachine D) (Init : D → Prop) (Inv : D → Prop) : Prop :=
  ∀ s, M.Reachable Init s → Inv s

/-- Transition-inductive predicate (`Valid(s) ∧ s → t ⟹ Valid(t)`). -/
def InductiveInvariant (M : StateMachine D) (Inv : D → Prop) : Prop :=
  ∀ {s t : D}, Inv s → M.Step s t → Inv t

theorem InductiveInvariant.steps {M : StateMachine D} {Inv : D → Prop}
    (hInd : M.InductiveInvariant Inv) {s t : D} (hs : Inv s) (hst : M.Steps s t) : Inv t := by
  induction hst with
  | refl _ => exact hs
  | step h₁ _ ih => exact ih (hInd hs h₁)

theorem Invariant.of_inductive {M : StateMachine D} {Init Inv : D → Prop}
    (hInit : ∀ s, Init s → Inv s) (hInd : M.InductiveInvariant Inv) :
    M.Invariant Init Inv := by
  intro s hReach
  induction hReach with
  | init h₀ => exact hInit _ h₀
  | step _ hStep ih => exact hInd ih hStep

end StateMachine

/-! ## 2. Refinement -/

/-- Definition 0.3 (Specialization): an embedding `i : D_B ↪ D_A` is a one-step refinement
    `B ≼_i A` when `s →_B t ⟹ i(s) →_A i(t)`. -/
structure Refines {DB : Type u} {DA : Type v}
    (B : StateMachine DB) (A : StateMachine DA) (i : DB → DA) : Prop where
  injective : Function.Injective i
  sim       : ∀ {s t : DB}, B.Step s t → A.Step (i s) (i t)

/-- Multi-step simulation `s →_B t ⟹ π(s) →_A* π(t)`, exported for layers above `M5`
    (such as `Kernel ≼* M5`). -/
def SimulatesStar {DB : Type u} {DA : Type v}
    (B : StateMachine DB) (A : StateMachine DA) (π : DB → DA) : Prop :=
  ∀ {s t : DB}, B.Step s t → A.Steps (π s) (π t)

/-! ## 3. Characteristic Structural Guarantees -/

namespace Refines

/-- Identity embedding refines any machine to itself. -/
theorem refl (M : StateMachine D) : Refines M M id where
  injective _ _ h := h
  sim h := h

/-- Definition 0.3: One-step refinements compose (`C ≼_j B ∧ B ≼_i A ⟹ C ≼_{i ∘ j} A`). -/
theorem trans {DC : Type u} {DB : Type v} {DA : Type w}
    {C : StateMachine DC} {B : StateMachine DB} {A : StateMachine DA}
    {j : DC → DB} {i : DB → DA}
    (hCB : Refines C B j) (hBA : Refines B A i) :
    Refines C A (i ∘ j) where
  injective := hBA.injective.comp hCB.injective
  sim h := hBA.sim (hCB.sim h)

/-- One-step refinement lifts to finite executions `→*`. -/
theorem steps {B : StateMachine DB} {A : StateMachine DA} {i : DB → DA}
    (h : Refines B A i) {s t : DB} (hst : B.Steps s t) : A.Steps (i s) (i t) := by
  induction hst with
  | refl _ => exact .refl _
  | step h₁ _ ih => exact .step (h.sim h₁) ih

/-- Every one-step refinement induces a multi-step simulation. -/
theorem toSimulatesStar {B : StateMachine DB} {A : StateMachine DA} {i : DB → DA}
    (h : Refines B A i) : SimulatesStar B A i :=
  fun hs => .single (h.sim hs)

/-- Reachability pushes forward along `B ≼_i A` when initial states map into `InitA`. -/
theorem map_reachable {B : StateMachine DB} {A : StateMachine DA} {i : DB → DA}
    (h : Refines B A i) {InitB : DB → Prop} {InitA : DA → Prop}
    (hInit : ∀ s, InitB s → InitA (i s)) {s : DB} (hs : B.Reachable InitB s) :
    A.Reachable InitA (i s) := by
  induction hs with
  | init h₀ => exact .init (hInit _ h₀)
  | step _ hStep ih => exact .step ih (h.sim hStep)

/-- Definition 0.3: An invariant of `A` pulls back to an invariant of `B` when `B`'s initial
    states map to admissible initial states of `A`. -/
theorem pullback_invariant {B : StateMachine DB} {A : StateMachine DA} {i : DB → DA}
    (h : Refines B A i) {InitB : DB → Prop} {InitA : DA → Prop} {Inv : DA → Prop}
    (hInit : ∀ s, InitB s → InitA (i s)) (hInv : A.Invariant InitA Inv) :
    B.Invariant InitB (fun s => Inv (i s)) :=
  fun s hs => hInv (i s) (h.map_reachable hInit hs)

/-- Transition-inductive invariants pull back unconditionally along one-step refinements. -/
theorem pullback_inductive {B : StateMachine DB} {A : StateMachine DA} {i : DB → DA}
    (h : Refines B A i) {Inv : DA → Prop} (hInd : A.InductiveInvariant Inv) :
    B.InductiveInvariant (fun s => Inv (i s)) :=
  fun hs hStep => hInd hs (h.sim hStep)

end Refines

namespace SimulatesStar

private theorem steps_simulatesStar {DB : Type v} {DA : Type w}
    {B : StateMachine DB} {A : StateMachine DA} {π : DB → DA}
    (hBA : SimulatesStar B A π) {b₁ b₂ : DB} (hb : B.Steps b₁ b₂) :
    A.Steps (π b₁) (π b₂) := by
  induction hb with
  | refl _ => exact .refl _
  | step h₁ _ ih => exact (hBA h₁).trans ih

theorem trans {DC : Type u} {DB : Type v} {DA : Type w}
    {C : StateMachine DC} {B : StateMachine DB} {A : StateMachine DA}
    {ρ : DC → DB} {π : DB → DA}
    (hCB : SimulatesStar C B ρ) (hBA : SimulatesStar B A π) :
    SimulatesStar C A (π ∘ ρ) :=
  fun hStep => steps_simulatesStar hBA (hCB hStep)

/-- Transition-inductive invariants pull back along multi-step simulations (`Kernel ≼* M5`). -/
theorem pullback_inductive {B : StateMachine DB} {A : StateMachine DA} {π : DB → DA}
    (hSim : SimulatesStar B A π) {Inv : DA → Prop} (hInd : A.InductiveInvariant Inv) :
    B.InductiveInvariant (fun s => Inv (π s)) :=
  fun hs hStep => hInd.steps hs (hSim hStep)

/-- Reachability invariants pull back along multi-step simulations. -/
theorem pullback_invariant {B : StateMachine DB} {A : StateMachine DA} {π : DB → DA}
    (hSim : SimulatesStar B A π) {InitB : DB → Prop} {InitA : DA → Prop} {Inv : DA → Prop}
    (hInit : ∀ s, InitB s → InitA (π s)) (hInv : A.Invariant InitA Inv) :
    B.Invariant InitB (fun s => Inv (π s)) := by
  have hReach : ∀ s, B.Reachable InitB s → A.Reachable InitA (π s) := by
    intro s hs
    induction hs with
    | init h₀ => exact .init (hInit _ h₀)
    | step _ hStep ih => exact ih.steps (hSim hStep)
  exact fun s hs => hInv (π s) (hReach s hs)

end SimulatesStar

end Entelia.Foundation
