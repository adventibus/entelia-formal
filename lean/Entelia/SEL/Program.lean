/-
  Entelia-SEL — The Standard Program Model (`spec/sel.md` SEL2)

  A program `P = (S, D, Init, T, H)` for a type `τ` of an SEM instance: states `X` with a
  control part `ctl : X → Ctl`, events from channels (`read`) or from outside (Compute), an
  admission policy, handlers, normal transitions, and a rest policy. Its translation
  `P.B` is an SEM program relation (SEL2.3):

  * rest: the empty execution, when `Rest` allows it;
  * step: intake fragments `[read p u m, comp (enc x₁)]` (channel event) or
    `[comp (enc x₁)]` (external event), each admitted and handled on the view reached so
    far; then at most one normal transition's fragment `ô`; then a final Compute writing
    `enc x'`, unless `ô` ends with `term`. At least one handler step or a transition.

  No new primitive: every step is a local step of the DEM.
-/

import Entelia.Core

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]

/-- SEL2.2: an event, from a channel or from outside. -/
inductive Ev (E C In : Type) where
  | chan (p : Ref E) (m : C)
  | ext (i : In)

/-- SEL2.2: a Standard Program for type `τ` of instance `I`. -/
structure SProg (I : Instance E C) (τ : I.T) where
  X : Type
  Ctl : Type
  ctl : X → Ctl
  In : Type
  get : C → Option X
  enc : X → C
  Init : X → Prop
  Admit : LView E C → X → Ev E C In → Prop
  H : LView E C → X → Ev E C In → X → Prop
  T : LView E C → X → List (LStep E C) → X → Prop
  Rest : LView E C → X → Prop
  Rt : Ctl → Ctl → Prop
  Rh : Ctl → Ctl → Prop

variable {I : Instance E C} {τ : I.T}

namespace SProg

variable (P : SProg I τ)

/-- SEL2.3: the intake fragments, from view `Λ` and state `x`, reaching view `Λk` and state
    `xk`, taking in the events `evs`. Each handler sees the view after the earlier reads. -/
inductive Intake : LView E C → P.X → List (LStep E C) → LView E C → P.X → List (Ev E C P.In) →
    Prop
  | nil (Λ : LView E C) (x : P.X) : Intake Λ x [] Λ x []
  | chan {Λ : LView E C} {x x1 : P.X} {p : Ref E} {u m : C} {w : List (LStep E C)}
      {Λk : LView E C} {xk : P.X} {evs : List (Ev E C P.In)} :
      P.Admit Λ x (.chan p m) → P.H Λ x (.chan p m) x1 →
      Intake { Λ with priv := P.enc x1, inc := setAt Λ.inc p u } x1 w Λk xk evs →
      Intake Λ x (.read p u m :: .comp (P.enc x1) :: w) Λk xk (.chan p m :: evs)
  | ext {Λ : LView E C} {x x1 : P.X} {i : P.In} {w : List (LStep E C)}
      {Λk : LView E C} {xk : P.X} {evs : List (Ev E C P.In)} :
      P.Admit Λ x (.ext i) → P.H Λ x (.ext i) x1 →
      Intake { Λ with priv := P.enc x1 } x1 w Λk xk evs →
      Intake Λ x (.comp (P.enc x1) :: w) Λk xk (.ext i :: evs)

/-- SEL2.3: the final fragment: the typed state, unless the transition ends the executor. -/
def Fin (o : List (LStep E C)) (x' : P.X) (f : List (LStep E C)) : Prop :=
  (f = [.comp (P.enc x')] ∧ LStep.term ∉ o) ∨ (f = [] ∧ ∃ o', o = o' ++ [.term])

/-- SEL2.3: the translation `B_τ[P]`. -/
def B (Λ : LView E C) (w : List (LStep E C)) : Prop :=
  ∃ x0, P.get Λ.priv = some x0 ∧
    ((w = [] ∧ P.Rest Λ x0) ∨
     ∃ wi Λk xk evs o x' f, P.Intake Λ x0 wi Λk xk evs ∧
       ((o = [] ∧ x' = xk ∧ evs ≠ []) ∨ P.T Λk xk o x') ∧ P.Fin o x' f ∧
       w = wi ++ o ++ f ∧ ∃ r, LExec I.ℓ Λ w r)

/-- SEL2.3: the conditions under which `B_τ[P]` is an SEM program (clauses 1–4). -/
structure Valid : Prop where
  get_enc : ∀ x, P.get (P.enc x) = some x
  typed : ∀ x, typeOf I (P.enc x) = some τ
  admit_agree : ∀ Λ1 Λ2 : LView E C, Λ1.Agree Λ2 → ∀ x e, P.Admit Λ1 x e → P.Admit Λ2 x e
  h_agree : ∀ Λ1 Λ2 : LView E C, Λ1.Agree Λ2 → ∀ x e x', P.H Λ1 x e x' → P.H Λ2 x e x'
  t_agree : ∀ Λ1 Λ2 : LView E C, Λ1.Agree Λ2 → ∀ x o x', P.T Λ1 x o x' → P.T Λ2 x o x'
  rest_agree : ∀ Λ1 Λ2 : LView E C, Λ1.Agree Λ2 → ∀ x, P.Rest Λ1 x → P.Rest Λ2 x
  children : ∀ Λ x o x' v e σ, P.T Λ x o x' → LStep.spawn v e σ ∈ o → TypedInit I v
  noRead : ∀ Λ x o x' p u v, P.T Λ x o x' → LStep.read p u v ∉ o

/-- SEL2.2: every handler and transition follows the intended graph on the control part. -/
structure Graph : Prop where
  h_graph : ∀ Λ x e x', P.H Λ x e x' → P.ctl x' = P.ctl x ∨ P.Rh (P.ctl x) (P.ctl x')
  t_graph : ∀ Λ x o x', P.T Λ x o x' → P.ctl x' = P.ctl x ∨ P.Rt (P.ctl x) (P.ctl x')

/-- SEL2.4: the expansion of a commit: a path of handler and transition edges. -/
inductive Chain : P.X → P.X → Prop
  | refl (x : P.X) : Chain x x
  | hedge {x x1 x' : P.X} (Λ : LView E C) (e : Ev E C P.In) :
      P.H Λ x e x1 → Chain x1 x' → Chain x x'
  | tedge {x x1 x' : P.X} (Λ : LView E C) (o : List (LStep E C)) :
      P.T Λ x o x1 → Chain x1 x' → Chain x x'

/-- The same program over another instance of the same data: a Standard Program refers to
    its instance only through `ℓ` (in `B`) and `dec` (in `Valid`). Used to give an instance
    whose programs are Standard Programs. -/
def reindex (I' : Instance E C) (τ' : I'.T) : SProg I' τ' :=
  ⟨P.X, P.Ctl, P.ctl, P.In, P.get, P.enc, P.Init, P.Admit, P.H, P.T, P.Rest, P.Rt, P.Rh⟩

end SProg

/-- The views agree after the same read. -/
theorem agree_read {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) (d : C) (p : Ref E) (u : C) :
    ({ Λ1 with priv := d, inc := setAt Λ1.inc p u } : LView E C).Agree
      { Λ2 with priv := d, inc := setAt Λ2.inc p u } := by
  refine ⟨rfl, h.owned, fun r hr => ?_⟩
  show setAt Λ1.inc p u r = setAt Λ2.inc p u r
  by_cases hx : r = p
  · simp [setAt, hx]
  · simp only [setAt, hx, ite_false]; exact h.inc r hr

theorem agree_comp {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) (d : C) :
    ({ Λ1 with priv := d } : LView E C).Agree { Λ2 with priv := d } :=
  ⟨rfl, h.owned, h.inc⟩

theorem agree_symm {Λ1 Λ2 : LView E C} (h : Λ1.Agree Λ2) : Λ2.Agree Λ1 :=
  ⟨h.priv.symm, fun r => (h.owned r).symm, fun r hr => (h.inc r ((h.owned r).2 hr)).symm⟩

end Entelia.SEL
