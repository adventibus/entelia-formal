/-
  Entelia Machine Foundation — §3 Private Executor Machine (M3)
  Source: `spec/foundations.md` §3 (Definition 3.1; Rule 3.2; Theorem 3.3; Corollary 3.4).

  Sections:
  1. Specification: State3 (`G × FinMap U B`), PrivateRels, Step3 (Rule 3.2 + inherited 2.4–2.6)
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
abbrev PrivateRels (G : Type u) (B : Type w) := ConcurrentRels G B

/-- Transition semantics of `M3`: Rule 3.2 (Execution on complete local data `B`) together with
    Rules 2.4–2.6 inherited at `X := B`. -/
inductive Step3 {G : Type u} {U : Type v} {B : Type w} [DecidableEq U]
    (R : PrivateRels G B) : State3 G U B → State3 G U B → Prop where
  /-- Rule 3.2 (Execution): `((g, d), (g', d')) ∈ χ₃ ⟹ g; Γ + a[d] →₃ g'; Γ + a[d']`. -/
  | exec {g g' : G} {Γ : FinMap U B} {a : U} {d d' : B} :
      a ∉ Γ.dom →
      R.χ (g, d) (g', d') →
      Step3 R (g, Γ.union (FinMap.single a d)) (g', Γ.union (FinMap.single a d'))
  /-- Inherited Rule 2.4 (Allocation). -/
  | alloc {g g' : G} {Γ : FinMap U B} {b : U} {y : B} :
      b ∉ Γ.dom →
      R.β₀ g g' y →
      Step3 R (g, Γ) (g', Γ.union (FinMap.single b y))
  /-- Inherited Rule 2.5 (Executor-initiated allocation). -/
  | execAlloc {g g' : G} {Γ : FinMap U B} {a b : U} {d y : B} :
      a ∉ Γ.dom →
      b ∉ (Γ.union (FinMap.single a d)).dom →
      R.β g d g' y →
      Step3 R (g, Γ.union (FinMap.single a d))
              (g', (Γ.union (FinMap.single a d)).union (FinMap.single b y))
  /-- Inherited Rule 2.6 (Elimination). -/
  | elim {g g' : G} {Γ : FinMap U B} {a : U} {d : B} :
      a ∉ Γ.dom →
      R.ε g d g' →
      Step3 R (g, Γ.union (FinMap.single a d)) (g', Γ)

/-- M3 packaged as a `StateMachine`. -/
def machine3 (U : Type v) [DecidableEq U] (R : PrivateRels G B) :
    StateMachine (State3 G U B) where
  δ := Step3 R

/-! ## 2. Refinement -/

/-- Theorem 3.3 (Concurrent realization): instantiating `M2` with `X := B` yields `→₃ = →₂`. -/
theorem m3_realizes_m2 (U : Type v) [DecidableEq U] (R : PrivateRels G B) :
    Step3 (U := U) R = Step2 (U := U) R := by
  funext s t
  apply propext
  constructor
  · intro h
    cases h with
    | exec ha hχ => exact .exec ha hχ
    | alloc hb hβ₀ => exact .alloc hb hβ₀
    | execAlloc ha hb hβ => exact .execAlloc ha hb hβ
    | elim ha hε => exact .elim ha hε
  · intro h
    cases h with
    | exec ha hχ => exact .exec ha hχ
    | alloc hb hβ₀ => exact .alloc hb hβ₀
    | execAlloc ha hb hβ => exact .execAlloc ha hb hβ
    | elim ha hε => exact .elim ha hε

/-- One-step embedding refinement `M3 ≼_{id} M2` (Theorem 3.3). -/
theorem m3_refines_m2 (U : Type v) [DecidableEq U] (R : PrivateRels G B) :
    Refines (machine3 U R) (machine2 U R) id where
  injective _ _ h := h
  sim h := by
    change Step2 R _ _
    rwa [← m3_realizes_m2 U R]

namespace Step3

theorem ofExec [DecidableEq U] {R : PrivateRels G B}
    {g g' : G} {m : FinMap U B} {a : U} {d d' : B}
    (ha : m.lookup a = some d) (hχ : R.χ (g, d) (g', d')) :
    Step3 R (g, m) (g', m.insert a d') := by
  rw [m3_realizes_m2 U]; exact Step2.ofExec ha hχ

theorem ofAlloc [DecidableEq U] {R : PrivateRels G B}
    {g g' : G} {m : FinMap U B} {b : U} {y : B}
    (hb : b ∉ m.dom) (hβ₀ : R.β₀ g g' y) :
    Step3 R (g, m) (g', m.insert b y) := by
  rw [m3_realizes_m2 U]; exact Step2.ofAlloc hb hβ₀

theorem ofExecAlloc [DecidableEq U] {R : PrivateRels G B}
    {g g' : G} {m : FinMap U B} {a b : U} {d y : B}
    (ha : m.lookup a = some d) (hb : b ∉ m.dom) (hβ : R.β g d g' y) :
    Step3 R (g, m) (g', m.insert b y) := by
  rw [m3_realizes_m2 U]; exact Step2.ofExecAlloc ha hb hβ

theorem ofElim [DecidableEq U] {R : PrivateRels G B}
    {g g' : G} {m : FinMap U B} {a : U} {d : B}
    (ha : m.lookup a = some d) (hε : R.ε g d g') :
    Step3 R (g, m) (g', m.erase a) := by
  rw [m3_realizes_m2 U]; exact Step2.ofElim ha hε

end Step3

/-! ## 3. Characteristic Structural Guarantees -/

/-- Local execution action at coordinate `a` from `(g, m)` to `(g', m.insert a d')`. -/
def ExecAt3 [DecidableEq U] (R : PrivateRels G B)
    (a : U) (g : G) (m : FinMap U B) (g' : G) (d' : B) : Prop :=
  ∃ d, m.lookup a = some d ∧ R.χ (g, d) (g', d') ∧ Step3 R (g, m) (g', m.insert a d')

/-- Executor-initiated allocation action at `a` spawning fresh `b` with value `y`. -/
def ExecAllocAt3 [DecidableEq U] (R : PrivateRels G B)
    (a b : U) (g : G) (m : FinMap U B) (g' : G) (y : B) : Prop :=
  ∃ d, m.lookup a = some d ∧ b ∉ m.dom ∧ R.β g d g' y ∧ Step3 R (g, m) (g', m.insert b y)

/-- Corollary 3.4 (Private Data Isolation — Frame):
    Every `M3` transition leaves at most one existing private component modified or removed;
    in particular, execution or allocation at `a` never modifies `d_b` for any existing `b ≠ a`. -/
theorem private_data_isolation [DecidableEq U] {R : PrivateRels G B}
    {g g' : G} {m m' : FinMap U B} (h : Step3 R (g, m) (g', m')) :
    Step2Footprint R g m g' m' := by
  rw [m3_realizes_m2 U] at h
  exact step2_frame_and_lifecycle h

/-- Corollary 3.4 (Execution Independence):
    Ordinary execution at `a` depends only on `g` and `d_a`, never on `d_b` for `b ≠ a`.
    Any two private configurations `m₁, m₂` agreeing at `a` enable the exact same local updates. -/
theorem private_exec_independence [DecidableEq U] {R : PrivateRels G B}
    {a : U} {g g' : G} {d' : B} {m₁ m₂ : FinMap U B}
    (hAgree : m₁.lookup a = m₂.lookup a) :
    ExecAt3 R a g m₁ g' d' ↔ ExecAt3 R a g m₂ g' d' := by
  constructor
  · rintro ⟨d, hm₁, hχ, _⟩
    have hm₂ : m₂.lookup a = some d := hAgree.symm.trans hm₁
    exact ⟨d, hm₂, hχ, Step3.ofExec hm₂ hχ⟩
  · rintro ⟨d, hm₂, hχ, _⟩
    have hm₁ : m₁.lookup a = some d := hAgree.trans hm₂
    exact ⟨d, hm₁, hχ, Step3.ofExec hm₁ hχ⟩

/-- Corollary 3.4 (Executor-Initiated Allocation Independence):
    Executor-initiated allocation at `a` depends only on `g` and `d_a` (up to global freshness of `b`),
    never on the private payloads `d_b'` of other existing components `b' ≠ a`. -/
theorem private_alloc_independence [DecidableEq U] {R : PrivateRels G B}
    {a b : U} {g g' : G} {y : B} {m₁ m₂ : FinMap U B}
    (hAgree : m₁.lookup a = m₂.lookup a)
    (hb₁ : b ∉ m₁.dom) (hb₂ : b ∉ m₂.dom) :
    ExecAllocAt3 R a b g m₁ g' y ↔ ExecAllocAt3 R a b g m₂ g' y := by
  constructor
  · rintro ⟨d, hm₁, _, hβ, _⟩
    have hm₂ : m₂.lookup a = some d := hAgree.symm.trans hm₁
    exact ⟨d, hm₂, hb₂, hβ, Step3.ofExecAlloc hm₂ hb₂ hβ⟩
  · rintro ⟨d, hm₂, _, hβ, _⟩
    have hm₁ : m₁.lookup a = some d := hAgree.trans hm₂
    exact ⟨d, hm₁, hb₁, hβ, Step3.ofExecAlloc hm₁ hb₁ hβ⟩

end Entelia.Foundation
