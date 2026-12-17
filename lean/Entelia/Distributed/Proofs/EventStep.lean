/-
  Entelia Distributed Execution Model — Proofs: an event as a Distributed Execution Model transition
  (`spec/distributed.md`: locality of transitions and distributed executions)

  The conditions under which an event, with its party's choices, is a Distributed Execution Model transition
  at a state (`EventStep`): the premises of the transition of its label, for the event's own executor and
  with its commit's record realized from that state's arrivals. They give the transition, and at
  a reachable state a transition of the event's label to the event's effect gives them back.
-/

import Entelia.Distributed.DistributedExecution
import Entelia.Distributed.Proofs.Simulation

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- The event is a Distributed Execution Model transition at `s`, for its own executor. -/
def EventStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s : DEMState W X U E C) : Event W X U E C → Prop
  | .acquire cre _ x a => s.right cre = none ∧ (identities M0 s.k.J).executor a = some cre ∧
      Executable M0 s.k a ∧ ¬ s.issued x
  | .release cre w x => ∃ n obs Λ, s.right cre = some ⟨w, x, n, Λ, obs⟩
  | .revoke _ => True
  | .commit cre w x n a lw t next => ∃ Λ obs ρ r, s.right cre = some ⟨w, x, n, Λ, obs⟩ ∧
      (identities M0 s.k.J).executor a = some cre ∧ LocalExecutionAtCount ℓ n Λ lw r ∧
      Realize ℓ M0 s.k a cre obs lw (recordAt M0 s cre lw t) ρ ∧
      NextRight w x n obs ρ r (next.map fun Λ'' => ⟨w, x, n + 1, Λ'', obs⟩)
  | .commitEmpty cre w x n a V => ∃ Λ obs, s.right cre = some ⟨w, x, n, Λ, obs⟩ ∧
      (identities M0 s.k.J).executor a = some cre ∧ Λ.AsContext V ∧ a ∈ s.k.M.2.dom
  | .forget i => i ≤ s.k.J.length

variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem observedPosition_of {s : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
    {Λ : LocalView E C} (h : s.right cre = some ⟨w, x, n, Λ, obs⟩) : observedPosition s cre = obs := by
  simp [observedPosition, h]

/-- An event step is the Distributed Execution Model transition of its label to its effect. -/
theorem eventStep_demStep {s : DEMState W X U E C} {e : Event W X U E C} (h : EventStep ℓ M0 s e) :
    DEMStep ℓ M0 s e.label (applyEvent M0 s e) := by
  cases e with
  | acquire cre w x a => obtain ⟨h1, h2, h3, h4⟩ := h; exact DEMStep.acquire h1 h2 h3 h4
  | release cre w x => obtain ⟨n, obs, Λ, h1⟩ := h; exact DEMStep.release h1
  | revoke cre => exact DEMStep.revoke
  | commit cre w x n a lw t next =>
    obtain ⟨Λ, obs, ρ, r, hr, hid, hlx, hreal, hnext⟩ := h
    have hcom : Commit ℓ M0 s.k a (recordAt M0 s cre lw t)
        ⟨applyPath s.k.M (recordAt M0 s cre lw t), s.k.J ++ [⟨s.k.η, cre, recordAt M0 s cre lw t, none⟩], s.k.η⟩ :=
      ⟨cre, hreal.2, hid, rfl, rfl⟩
    have := DEMStep.commit hr hid hlx hreal hcom hnext
    show DEMStep ℓ M0 s (.commit cre w x n lw) _
    simpa only [applyEvent, observedPosition_of hr] using this
  | commitEmpty cre w x n a V =>
    obtain ⟨Λ, obs, hr, hid, hctx, hdom⟩ := h
    have hemp : EmptyCommit M0 s.k a V ⟨s.k.M, s.k.J ++ [⟨s.k.η, cre, [], some V⟩], s.k.η⟩ :=
      ⟨cre, hdom, hid, rfl, rfl, rfl⟩
    have := DEMStep.commitEmpty (ℓ := ℓ) (w := w) (x := x) (n := n) hr hid hctx hemp
    show DEMStep ℓ M0 s (.commit cre w x n []) _
    simpa only [applyEvent, hr, Option.map_some] using this
  | forget i => exact DEMStep.forget h

/-- At a valid state, a Distributed Execution Model transition of an event's label with the journal and the
    right of the event's effect, with the event's executor holding the right's identity, is an event
    step. -/
theorem eventStep_of_step {s s' : DEMState W X U E C} {e : Event W X U E C} (hV : ValidE ℓ M0 s.k)
    (hid : ∀ cre a, e.rightOf = some cre → e.actor = some a → (identities M0 s.k.J).executor a = some cre)
    (h : DEMStep ℓ M0 s e.label s') (hJs : s'.k.J = (applyEvent M0 s e).k.J)
    (hrs : ∀ cre, e.rightOf = some cre → s'.right cre = (applyEvent M0 s e).right cre) : EventStep ℓ M0 s e := by
  have hinj := hV.2.2.2.2.2.1
  cases e with
  | acquire cre w x a =>
    have ha := hid cre a rfl rfl
    cases h with
    | acquire h1 h2 h3 h4 =>
      rename_i a'
      have := hinj a a' cre ha h2
      subst this
      exact ⟨h1, h2, h3, h4⟩
  | release cre w x =>
    cases h with
    | release h1 => exact ⟨_, _, _, h1⟩
  | revoke cre => trivial
  | commit cre w x n a lw t next =>
    have ha := hid cre a rfl rfl
    cases h with
    | commit hr hid' hlx hreal hcom hnext =>
      have haa := hinj a _ cre ha hid'
      subst haa
      obtain ⟨cre', hex, hid'', hJ, _⟩ := hcom
      have hJ' := hJs.symm
      simp only [applyEvent] at hJ'
      rw [hJ] at hJ'
      have hrec := List.append_cancel_left hJ'
      simp only [List.cons.injEq, Record.mk.injEq, and_true] at hrec
      obtain ⟨_, _, htt⟩ := hrec
      have hright := (hrs cre rfl).symm
      simp only [applyEvent, setAt_self, observedPosition_of hr] at hright
      rw [← htt] at hreal
      refine ⟨_, _, _, _, hr, ha, hlx, hreal, ?_⟩
      rw [hright]; exact hnext
    | commitEmpty hr hid' hctx hemp =>
      obtain ⟨_, _, _, _, hJ, _⟩ := hemp
      have hJ' := hJs.symm
      simp only [applyEvent] at hJ'
      rw [hJ] at hJ'
      have hrec := List.append_cancel_left hJ'
      simp at hrec
  | commitEmpty cre w x n a V =>
    have ha := hid cre a rfl rfl
    cases h with
    | commit hr hid' hlx hreal hcom hnext =>
      obtain ⟨_, _, _, hJ, _⟩ := hcom
      have hJ' := hJs.symm
      simp only [applyEvent] at hJ'
      rw [hJ] at hJ'
      have hrec := List.append_cancel_left hJ'
      simp at hrec
    | commitEmpty hr hid' hctx hemp =>
      have haa := hinj a _ cre ha hid'
      subst haa
      obtain ⟨_, hdom, _, _, hJ, _⟩ := hemp
      have hJ' := hJs.symm
      simp only [applyEvent] at hJ'
      rw [hJ] at hJ'
      have hrec := List.append_cancel_left hJ'
      simp only [List.cons.injEq, Record.mk.injEq, Option.some.injEq, and_true, true_and] at hrec
      rw [← hrec.2] at hctx
      exact ⟨_, _, hr, ha, hctx, hdom⟩
  | forget i =>
    cases h with
    | forget h1 => exact h1

/-- At a valid state, a Distributed Execution Model transition of an event's label to its effect, with the
    event's executor holding the right's identity, is an event step. -/
theorem eventStep_of_demStep {s : DEMState W X U E C} {e : Event W X U E C} (hV : ValidE ℓ M0 s.k)
    (hid : ∀ cre a, e.rightOf = some cre → e.actor = some a → (identities M0 s.k.J).executor a = some cre)
    (h : DEMStep ℓ M0 s e.label (applyEvent M0 s e)) : EventStep ℓ M0 s e :=
  eventStep_of_step hV hid h rfl (fun _ _ => rfl)

end Entelia.Distributed
