/-
  Concrete Execution Model — Proofs: distributed segments of a Concrete Execution Model (`spec/cem.md`:
  allocation names from rights, `spec/distributed.md` locality of transitions and distributed executions)

  A valid segment whose commits choose the allocation names of their rights (allocation names from rights)
  refines to a Concrete Execution Model run (`segment_refines_cem`). The run realizes each commit from its
  party's record by recomputing read remainders only (`rerealize`), which keeps every allocated name
  (`prescribedNames_rerealize`); every other transition is a Distributed Execution Model one. Nothing of the
  Concrete Execution Model changes.
-/

import Entelia.CEM.Machine
import Entelia.Distributed.Proofs.Refinement

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

theorem allocatedName_eraseRemainder (t : GlobalStep U (ChannelName E0 X) C) :
    allocatedName (eraseRemainder t) = allocatedName t := by
  cases t <;> rfl

/-- Recomputing read remainders keeps the allocated names. -/
theorem prescribedNames_rerealize {x : X} {n : Nat} :
    ∀ (lw : List (LocalStep (ChannelName E0 X) C)) (α : Endpoint (ChannelName E0 X) → C)
      (t : List (GlobalStep U (ChannelName E0 X) C)) (i : Nat),
      PrescribedNames x n i t → PrescribedNames x n i (rerealize α lw t)
  | [], _, t, i, _ => by cases t <;> trivial
  | s :: _, _, [], _, _ => by cases s <;> trivial
  | s :: lw, α, t :: w, i, ⟨h0, h1⟩ => by
    cases s <;> cases t <;>
      exact ⟨fun e he => h0 e (by revert he; simp [allocatedName, eraseRemainder]),
        prescribedNames_rerealize lw _ w (i + 1) h1⟩

/-- An event step whose commit chooses the names of its right is a Concrete Execution Model transition. -/
theorem eventStep_cemStep {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}
    {s : DEMState W X U (ChannelName E0 X) C} {e : Event W X U (ChannelName E0 X) C} (h : EventStep ℓ M0 s e)
    (hn : ∀ cre w x n a lw t next, e = .commit cre w x n a lw t next → lw ≠ [] → PrescribedNames x n 1 t) :
    CEMStep ℓ M0 s e.label (applyEvent M0 s e) := by
  cases e with
  | commit cre w x n a lw t next =>
    cases lw with
    | nil => exact .other (eventStep_demStep h) (fun _ _ _ _ _ heq => by cases heq; rfl)
    | cons l lw =>
      obtain ⟨Λ, obs, ρ, r, hr, hid, hlx, hreal, hnext⟩ := h
      have hcom : Commit ℓ M0 s.k a (recordAt M0 s cre (l :: lw) t)
          ⟨applyPath s.k.M (recordAt M0 s cre (l :: lw) t),
            s.k.J ++ [⟨s.k.η, cre, recordAt M0 s cre (l :: lw) t, none⟩], s.k.η⟩ :=
        ⟨cre, hreal.2, hid, rfl, rfl⟩
      have := CEMStep.commit hr hid hlx hreal hcom hnext
        (prescribedNames_rerealize _ _ _ _ (hn cre w x n a (l :: lw) t next rfl (List.cons_ne_nil _ _)))
      show CEMStep ℓ M0 s (.commit cre w x n (l :: lw)) _
      simpa only [applyEvent, observedPosition_of hr] using this
  | _ => exact .other (eventStep_demStep h) (fun _ _ _ _ _ heq => by cases heq <;> rfl)

/-- **A distributed segment of a Concrete Execution Model.** A valid restore-free segment from a Concrete
    Execution Model-reachable state, whose every non-empty commit chooses the allocation names of its right,
    is a Concrete Execution Model run: each event is the Concrete Execution Model transition of its label. -/
theorem segment_refines_cem {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}
    {s0 : DEMState W X U (ChannelName E0 X) C} {es : List (Event W X U (ChannelName E0 X) C)}
    {knows : Nat → Nat → Bool} (V : ValidSegment ℓ M0 s0 es knows) (hv : Valid4 M0)
    (hs0 : CEMReachable ℓ M0 s0)
    (hn : ∀ (j : Nat) cre w x n a lw t next, es[j]? = some (Event.commit cre w x n a lw t next : Event W X U (ChannelName E0 X) C) → lw ≠ [] →
      PrescribedNames x n 1 t) :
    (∀ m e, es[m]? = some e →
      CEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) m) e.label (runOn M0 s0 es (fun _ => true) (m + 1))) ∧
      CEMReachable ℓ M0 (runOn M0 s0 es (fun _ => true) es.length) := by
  have hall : KnowledgeClosed knows (fun _ => true) := fun _ _ _ _ => rfl
  have hg := goodRun_closed V.toCoherentSegment hv (cem_steps_toDistributed hs0) es.length
    (fun j e _ he => ⟨V.local_step j e he, fun cre a hc ha => V.actor_identity j e cre a he hc ha⟩) _ hall
  have hstep : ∀ m e, es[m]? = some e →
      CEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) m) e.label (runOn M0 s0 es (fun _ => true) (m + 1)) := by
    intro m e he
    have hm : m < es.length := (List.getElem?_eq_some_iff.1 he).1
    rw [runOn_succ_apply he rfl]
    exact eventStep_cemStep (hg m hm e he rfl).1 (fun cre w x n a lw t next hce hne => by
      subst hce; exact hn m cre w x n a lw t next he hne)
  refine ⟨hstep, ?_⟩
  have : ∀ m, m ≤ es.length → CEMReachable ℓ M0 (runOn M0 s0 es (fun _ => true) m) := by
    intro m
    induction m with
    | zero => intro _; exact hs0
    | succ m ih =>
      intro hm
      obtain ⟨e, he⟩ : ∃ e, es[m]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact steps_snoc (ih (by omega)) ⟨_, hstep m e he⟩
  exact this _ (Nat.le_refl _)

end Entelia.CEM
