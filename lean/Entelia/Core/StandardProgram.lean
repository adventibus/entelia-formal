/-
  Entelia-Core — The Standard Program Model (`spec/core.md`: the Standard Program Model)

  A program `P = (S, D, Init, T, H)` for a type `τ` of a Typed Program Model instance: states `X` with a
  control part `control : X → Control`, events from channels (`read`) or from outside (Compute), an
  admission policy, handlers, normal transitions, and a rest policy. Its translation
  `P.B` is a Typed Program Model program relation (the translation of a Standard Program):

  * rest: the empty execution, when `Rest` allows it;
  * step: intake fragments `[read p u m, compute (enc x₁)]` (channel event) or
    `[compute (enc x₁)]` (external event), each admitted and handled on the view reached so
    far; then at most one normal transition's fragment `ô`; then a final Compute writing
    `enc x'`, unless `ô` ends with `terminate`. At least one handler step or a transition.

  No new primitive: every step is a local step of the Distributed Execution Model.
-/

import Entelia.CEM

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]

/-- The definition of a Standard Program: an event, from a channel or from outside. -/
inductive InputEvent (E C In : Type) where
  | channel (p : Endpoint E) (m : C)
  | external (i : In)

/-- The definition of a Standard Program: a Standard Program for type `τ` of instance `I`. -/
structure StandardProgram (I : Instance E C) (τ : I.T) where
  X : Type
  Control : Type
  control : X → Control
  Input : Type
  dec : C → Option X
  enc : X → C
  Init : X → Prop
  Admit : LocalView E C → X → InputEvent E C Input → Prop
  H : LocalView E C → X → InputEvent E C Input → X → Prop
  T : LocalView E C → X → List (LocalStep E C) → X → Prop
  Rest : LocalView E C → X → Prop
  Rt : Control → Control → Prop
  Rh : Control → Control → Prop

variable {I : Instance E C} {τ : I.T}

namespace StandardProgram

variable (P : StandardProgram I τ)

/-- The translation of a Standard Program: the intake fragments, from view `Λ` and state `x`, reaching view
    `Λk` and state `xk`, taking in the events `evs`. Each handler sees the view after the earlier reads. -/
inductive Intake : LocalView E C → P.X → List (LocalStep E C) → LocalView E C → P.X → List (InputEvent E C P.Input) →
    Prop
  | nil (Λ : LocalView E C) (x : P.X) : Intake Λ x [] Λ x []
  | channel {Λ : LocalView E C} {x x1 : P.X} {p : Endpoint E} {u m : C} {w : List (LocalStep E C)}
      {Λk : LocalView E C} {xk : P.X} {evs : List (InputEvent E C P.Input)} :
      P.Admit Λ x (.channel p m) → P.H Λ x (.channel p m) x1 →
      Intake { Λ with data := P.enc x1, incoming := setAt Λ.incoming p u } x1 w Λk xk evs →
      Intake Λ x (.read p u m :: .compute (P.enc x1) :: w) Λk xk (.channel p m :: evs)
  | external {Λ : LocalView E C} {x x1 : P.X} {i : P.Input} {w : List (LocalStep E C)}
      {Λk : LocalView E C} {xk : P.X} {evs : List (InputEvent E C P.Input)} :
      P.Admit Λ x (.external i) → P.H Λ x (.external i) x1 →
      Intake { Λ with data := P.enc x1 } x1 w Λk xk evs →
      Intake Λ x (.compute (P.enc x1) :: w) Λk xk (.external i :: evs)

/-- The translation of a Standard Program: the final fragment: the typed state, unless the transition ends
the executor. -/
def FinalFragment (o : List (LocalStep E C)) (x' : P.X) (f : List (LocalStep E C)) : Prop :=
  (f = [.compute (P.enc x')] ∧ LocalStep.terminate ∉ o) ∨ (f = [] ∧ ∃ o', o = o' ++ [.terminate])

/-- The translation of a Standard Program: the translation `B_τ[P]`. -/
def Translation (Λ : LocalView E C) (w : List (LocalStep E C)) : Prop :=
  ∃ x0, P.dec Λ.data = some x0 ∧
    ((w = [] ∧ P.Rest Λ x0) ∨
     ∃ wi Λk xk evs o x' f, P.Intake Λ x0 wi Λk xk evs ∧
       ((o = [] ∧ x' = xk ∧ evs ≠ []) ∨ P.T Λk xk o x') ∧ P.FinalFragment o x' f ∧
       w = wi ++ o ++ f ∧ ∃ r, LocalExecution I.ℓ Λ w r)

/-- The translation of a Standard Program: the conditions under which `B_τ[P]` is a Typed Program Model
program (clauses 1–4). -/
structure WellFormed : Prop where
  dec_enc : ∀ x, P.dec (P.enc x) = some x
  typed : ∀ x, typeOf I (P.enc x) = some τ
  admit_agree : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ x e, P.Admit Λ1 x e → P.Admit Λ2 x e
  h_agree : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ x e x', P.H Λ1 x e x' → P.H Λ2 x e x'
  t_agree : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ x o x', P.T Λ1 x o x' → P.T Λ2 x o x'
  rest_agree : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ x, P.Rest Λ1 x → P.Rest Λ2 x
  spawns_typed : ∀ Λ x o x' v e σ, P.T Λ x o x' → LocalStep.spawn v e σ ∈ o → TypedInitialData I v
  no_read : ∀ Λ x o x' p u v, P.T Λ x o x' → LocalStep.read p u v ∉ o

/-- The definition of a Standard Program: every handler and transition follows the intended graph on the
control part. -/
structure FollowsGraph : Prop where
  h_graph : ∀ Λ x e x', P.H Λ x e x' → P.control x' = P.control x ∨ P.Rh (P.control x) (P.control x')
  t_graph : ∀ Λ x o x', P.T Λ x o x' → P.control x' = P.control x ∨ P.Rt (P.control x) (P.control x')

/-- The program guarantees: the expansion of a commit: a path of handler and transition edges. -/
inductive Expansion : P.X → P.X → Prop
  | refl (x : P.X) : Expansion x x
  | handler {x x1 x' : P.X} (Λ : LocalView E C) (e : InputEvent E C P.Input) :
      P.H Λ x e x1 → Expansion x1 x' → Expansion x x'
  | transition {x x1 x' : P.X} (Λ : LocalView E C) (o : List (LocalStep E C)) :
      P.T Λ x o x1 → Expansion x1 x' → Expansion x x'

/-- The same program over another instance of the same data: a Standard Program refers to
    its instance only through `ℓ` (in `Translation`) and `dec` (in `WellFormed`). Used to give an instance
    whose programs are Standard Programs. -/
def reindex (I' : Instance E C) (τ' : I'.T) : StandardProgram I' τ' :=
  ⟨P.X, P.Control, P.control, P.Input, P.dec, P.enc, P.Init, P.Admit, P.H, P.T, P.Rest, P.Rt, P.Rh⟩

end StandardProgram

/-- The views agree after the same read. -/
theorem agree_read {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) (d : C) (p : Endpoint E) (u : C) :
    ({ Λ1 with data := d, incoming := setAt Λ1.incoming p u } : LocalView E C).Agree
      { Λ2 with data := d, incoming := setAt Λ2.incoming p u } := by
  refine ⟨rfl, h.owned, fun r hr => ?_⟩
  show setAt Λ1.incoming p u r = setAt Λ2.incoming p u r
  by_cases hx : r = p
  · simp [setAt, hx]
  · simp only [setAt, hx, ite_false]; exact h.incoming r hr

theorem agree_compute {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) (d : C) :
    ({ Λ1 with data := d } : LocalView E C).Agree { Λ2 with data := d } :=
  ⟨rfl, h.owned, h.incoming⟩

end Entelia.Core
