/-
  Entelia Distributed Execution Model — Proofs: a segment from what its parties represent
  (`spec/distributed.md`: locality of transitions and distributed executions)

  A party need not replay its information: a representation of it on views (restorable points and the
  Store's representation), a summary with the arrivals of its held rights at their views, decides its event.
  The `RepStep` of that representation with the event's label, records and right is the event's transition
  on its information (`stepOnInformation_of_representation`). So a coherent segment whose every
  event is such a step of its party's representation is a Distributed Execution Model run
  (`segment_refines_of_representations`).
-/

import Entelia.Distributed.Proofs.Refinement
import Entelia.Distributed.Proofs.Locality

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C} {s0 : DEMState W X U E C} {es : List (Event W X U E C)}
  {knows : Nat → Nat → Bool}

theorem Event.label_ne_restore (e : Event W X U E C) (i : Nat) : e.label ≠ .restore i := by
  cases e <;> simp [Event.label]

/-- The step of an event decided by a representation of its information: a `RepStep` of a
    representation on views of a reachable state, with the event's label, appending the event's
    records and giving its right, with the event's executor holding the right's identity in the
    represented summary, is the event's transition there. -/
theorem stepOnInformation_of_representation (hv : Valid4 M0) {j : Nat} {e : Event W X U E C}
    (hs : DEMReachable ℓ M0 (info M0 s0 es knows j)) {r r' : Representation W X U E C} {o : Option (Record U E C)}
    (hR : RepresentsOnViews M0 r (info M0 s0 es knows j)) (hst : RepStep ℓ r e.label o r')
    (hJ : (info M0 s0 es knows j).k.J ++ o.toList = (applyEvent M0 (info M0 s0 es knows j) e).k.J)
    (hright : ∀ cre, e.rightOf = some cre → r'.right cre = (applyEvent M0 (info M0 s0 es knows j) e).right cre)
    (hid : ∀ cre a, e.rightOf = some cre → e.actor = some a → r.current.identities.executor a = some cre) :
    StepOnInformation ℓ M0 s0 es knows j e := by
  obtain ⟨s', h', hR', hJ'⟩ := representationOnViews_sound hv hs hR hst
  have hid' : ∀ cre a, e.rightOf = some cre → e.actor = some a →
      (identities M0 (info M0 s0 es knows j).k.J).executor a = some cre := by
    intro cre a hc ha
    have := hid cre a hc ha
    rwa [hR.current] at this
  have hstep := eventStep_of_step (relatedInvariant_of_reachable hv hs).1 hid' h'
    ((hJ' (Event.label_ne_restore e)).trans hJ) (fun cre hc => by rw [← hR'.right]; exact hright cre hc)
  exact ⟨eventStep_demStep hstep, hid'⟩

/-- **A segment from what its parties represent.** A coherent restore-free segment whose every
    event is, on its information when that is reachable, a `RepStep` of a representation on views
    of it, with the event's records, right and identity, is a Distributed Execution Model run. -/
theorem segment_refines_of_representations (V : CoherentSegment M0 s0 es knows) (hv : Valid4 M0)
    (hs0 : DEMReachable ℓ M0 s0)
    (hrep : ∀ j e, es[j]? = some e → DEMReachable ℓ M0 (info M0 s0 es knows j) →
      ∃ (r r' : Representation W X U E C) (o : Option (Record U E C)),
        RepresentsOnViews M0 r (info M0 s0 es knows j) ∧ RepStep ℓ r e.label o r' ∧
        (info M0 s0 es knows j).k.J ++ o.toList = (applyEvent M0 (info M0 s0 es knows j) e).k.J ∧
        (∀ cre, e.rightOf = some cre → r'.right cre = (applyEvent M0 (info M0 s0 es knows j) e).right cre) ∧
        (∀ cre a, e.rightOf = some cre → e.actor = some a → r.current.identities.executor a = some cre)) :
    (∀ m e, es[m]? = some e →
      DEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) m) e.label (runOn M0 s0 es (fun _ => true) (m + 1)) ∧
        AcquireAgrees (runOn M0 s0 es (fun _ => true) m) (info M0 s0 es knows m) e) ∧
      DEMReachable ℓ M0 (runOn M0 s0 es (fun _ => true) es.length) := by
  have hloc : ∀ n, ∀ j e, j < n → es[j]? = some e → StepOnInformation ℓ M0 s0 es knows j e := by
    intro n
    induction n with
    | zero => intro j e hj; exact absurd hj (Nat.not_lt_zero j)
    | succ n ih =>
      intro j e hj he
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih j e hj he
      · have hT := knowledgeClosed_known V j
        have hs := runOn_reachable hs0 (goodRun_closed V hv hs0 j ih _ hT) j (Nat.le_refl j)
        obtain ⟨r, r', o, hR, hst, hJ, hright, hid⟩ := hrep j e he hs
        exact stepOnInformation_of_representation hv hs hR hst hJ hright hid
  exact coherent_segment_refines V hv hs0 (hloc es.length)

end Entelia.Distributed
