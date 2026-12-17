/-
  Entelia Atomic Execution Model — Global steps (`spec/execution.md`: the interface to the Foundations)
  Source: `spec/execution.md` the interface to the Foundations, replay and history legality.

  A global step fixes every choice of one `RawStep5` instance (names, decompositions,
  computation results), so a recorded path can be re-applied exactly (replay) without
  re-running any specification. `apply` is a total function on raw states; `LegalStep`
  is the proposition that the step is a real `M5` step. The two are linked by
  `legalStep_rawStep5`, which checks that these definitions match the Foundation.
-/

import Entelia.Foundation.CapabilityMachine

namespace Entelia.Execution

open Entelia.Foundation

/-- The update of a step: one global `M5` step, every choice fixed. -/
inductive GlobalStep (U E C : Type) where
  /-- Rule 4.8 with result `d'`. -/
  | compute (a : U) (d' : C)
  /-- Rule 4.9 on endpoint `p` with remainder `d` and written value `v`. -/
  | write (p : Endpoint E) (d v : C)
  /-- Rule 4.10 on resource `p` with remainder `u` and consumed value `v`. -/
  | read (p : Endpoint E) (u v : C)
  /-- Rule 5.4: parent `a`, child `b` with data `v`, channel `e`, orientation `σ`. -/
  | spawn (a b : U) (v : C) (e : E) (σ : Sign)
  /-- Rule 5.5: duplicate the connection `q` between `a` and `b` into `f`. -/
  | duplicate (a b : U) (q : Endpoint E) (f : E) (σ : Sign)
  /-- Rule 5.6: move endpoint `p` across connection `q` to `b`. -/
  | transfer (p q : Endpoint E) (b : U)
  /-- Rule 4.14. -/
  | close (e : E)
  /-- Rule 4.15. -/
  | terminate (a : U)

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- The update of a step: the deterministic update a step performs. On an illegal step the value is
    unspecified and never used: every theorem concerns legal paths. -/
def apply (M : RawState4 U E C) : GlobalStep U E C → RawState4 U E C
  | .compute a d' => (M.1, M.2.insert a d')
  | .write p d v =>
      if hp : p.channel ∈ M.1.L then
        (M.1.updatePayload ⟨p, hp⟩ (M.1.h ⟨p, hp⟩ + v), M.2.insert (M.1.o ⟨p, hp⟩) d)
      else M
  | .read p u v =>
      if hp : p.channel ∈ M.1.L then
        match M.2.lookup (M.1.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint M.1.L))) with
        | some d =>
            (M.1.updatePayload ⟨p, hp⟩ u,
             M.2.insert (M.1.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint M.1.L))) (d + v))
        | none => M
      else M
  | .spawn a b v e σ => (M.1.addChannelOrient σ e a b, M.2.insert b v)
  | .duplicate a b _ f σ => (M.1.addChannelOrient σ f a b, M.2)
  | .transfer p _ b =>
      if hp : p.channel ∈ M.1.L then (M.1.reassign ⟨p, hp⟩ b, M.2) else M
  | .close e => (M.1.removeChannel e, M.2)
  | .terminate a => (M.1, M.2.erase a)

/-- The update of a step: `LegalStep(M, t)` — the premises of the corresponding `RawStep5` rule. -/
def LegalStep (ℓ : C → C → Prop) (M : RawState4 U E C) : GlobalStep U E C → Prop
  | .compute a d' => ∃ d, M.2.lookup a = some d ∧ ℓ d d'
  | .write p d v => ∃ hp : p.channel ∈ M.1.L, M.2.lookup (M.1.o ⟨p, hp⟩) = some (d + v)
  | .read p u v => ∃ hp : p.channel ∈ M.1.L, M.1.h ⟨p, hp⟩ = u + v ∧
      ∃ d, M.2.lookup (M.1.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint M.1.L))) = some d
  | .spawn a b v e _ => ∃ d, M.2.lookup a = some (d + v) ∧ b ∉ M.2.dom ∧ e ∉ M.1.L
  | .duplicate a b q f _ => ∃ hq : q.channel ∈ M.1.L,
      M.1.o ⟨q, hq⟩ = a ∧ M.1.o (LiveEndpoint.dual (⟨q, hq⟩ : LiveEndpoint M.1.L)) = b ∧ f ∉ M.1.L
  | .transfer p q b => ∃ (hp : p.channel ∈ M.1.L) (hq : q.channel ∈ M.1.L),
      M.1.o ⟨q, hq⟩ = M.1.o ⟨p, hp⟩ ∧ M.1.o (LiveEndpoint.dual (⟨q, hq⟩ : LiveEndpoint M.1.L)) = b
  | .close e => ∃ he : e ∈ M.1.L,
      M.1.o ⟨⟨e, .pos⟩, he⟩ = M.1.o ⟨⟨e, .neg⟩, he⟩ ∧
      M.1.h ⟨⟨e, .pos⟩, he⟩ = 0 ∧ M.1.h ⟨⟨e, .neg⟩, he⟩ = 0
  | .terminate a => a ∈ M.2.dom ∧ M.1.ownedEndpoints a = ∅

/-- `ApplyPath(M, w)`. -/
def applyPath (M : RawState4 U E C) : List (GlobalStep U E C) → RawState4 U E C
  | [] => M
  | t :: w => applyPath (apply M t) w

/-- `LegalPath(M, w)`: each step legal in the state reached so far. -/
def LegalPath (ℓ : C → C → Prop) : RawState4 U E C → List (GlobalStep U E C) → Prop
  | _, [] => True
  | M, t :: w => LegalStep ℓ M t ∧ LegalPath ℓ (apply M t) w

/-- `M5` on raw states, as a state machine (used for `→₅*`). -/
def rawMachine5 (ℓ : C → C → Prop) : StateMachine (RawState4 U E C) where
  δ := RawStep5 ℓ

/-- The update of a step: `LegalStep(M, t) ⟹ M →₅ Apply(M, t)`. -/
theorem legalStep_rawStep5 {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C}
    (h : LegalStep ℓ M t) : RawStep5 ℓ M (apply M t) := by
  obtain ⟨g, m⟩ := M
  cases t with
  | compute a d' =>
    obtain ⟨d, hd, hl⟩ := h
    exact RawStep5.compute hd hl
  | write p d v =>
    obtain ⟨hp, hd⟩ := h
    simp only [apply, hp, ↓reduceDIte]
    exact RawStep5.write (p := ⟨p, hp⟩) rfl hd
  | read p u v =>
    obtain ⟨hp, hh, d, hd⟩ := h
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp, ↓reduceDIte, hd']
    exact RawStep5.read (p := ⟨p, hp⟩) rfl hh hd'
  | spawn a b v e σ =>
    obtain ⟨d, hd, hb, he⟩ := h
    exact RawStep5.spawn σ hd hb he
  | duplicate a b q f σ =>
    obtain ⟨hq, hoq, hoqd, hf⟩ := h
    exact RawStep5.duplicate (q := ⟨q, hq⟩) σ hoq hoqd hf
  | transfer p q b =>
    obtain ⟨hp, hq, hoq, hoqd⟩ := h
    simp only [apply, hp, ↓reduceDIte]
    exact RawStep5.transfer (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) rfl hoq hoqd
  | close e =>
    obtain ⟨he, ho, h₁, h₂⟩ := h
    exact RawStep5.close he ho h₁ h₂
  | terminate a =>
    exact RawStep5.terminate h.1 h.2

/-- Refinement of commits core: a legal global path is a finite `M5` path, `M →₅* ApplyPath(M, w)`. -/
theorem legalPath_steps {ℓ : C → C → Prop} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)},
      LegalPath ℓ M w → (rawMachine5 ℓ).Steps M (applyPath M w)
  | _, [], _ => .refl _
  | _, _ :: _, ⟨h, hw⟩ => .step (legalStep_rawStep5 h) (legalPath_steps hw)

/-- A legal global path preserves `M4/M5` validity (`im(o) ⊆ dom(Γ)`). -/
theorem legalPath_valid {ℓ : C → C → Prop} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)},
      Valid4 M → LegalPath ℓ M w → Valid4 (applyPath M w)
  | _, [], hv, _ => hv
  | M, t :: _, hv, ⟨h, hw⟩ =>
      have hv' : Valid4 (apply M t) :=
        step4_preserves_valid hv (rawStep5_to_rawStep4 hv (legalStep_rawStep5 h))
      legalPath_valid (M := apply M t) hv' hw

end Entelia.Execution
