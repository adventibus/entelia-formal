/-
  Entelia DEM — acceptance runs for restorable points and the Store's representation
  (`spec/distributed.md` D10, D13)

  On the run of `Entelia.Distributed.Run` (`C = (ℕ, max, 0)`, not cancellative):
  - Arrivals from the representation. Right `0` is held from position `1` while right `1`
    commits a write of `3` on `0⁻`. In every representation of that state the accumulated
    arrivals of right `0` on `0⁺` are `3`, though the payload `5 + 3 = 5` does not show
    them; right `0`'s commit is a transition of the representation, realized from them.
  - Restorable points. After the restore to `1`, point `0` is forgotten. A restore to `0` is
    refused; a second restore, to `1`, is accepted and opens generation `2`.
  - Bounded representation. With every earlier point forgotten, a representation keeps one
    saved summary, the current one, and no record of the journal.
-/

import Entelia.Distributed.Run
import Entelia.Distributed.Proofs.Representation

namespace Entelia.Distributed.Run

open Entelia.Foundation Entelia.Execution Entelia.Distributed

/-! ### Arrivals from the representation -/

theorem reachable4 : DEMReachable ℓ M0 s4 :=
  .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .step ⟨_, step3⟩ <| .single ⟨_, step4⟩

/-- D4 on the journal: right `0`, observed at `1`, has the arrival `3` on `0⁺`. -/
theorem arrivals_journal : arrivals k2.J 1 cre0 (identities M0 k2.J).channel ⟨0, .pos⟩ = (3 : MaxNat) := by
  decide

/-- Every representation of the state holds the arrival `3` of right `0` on `0⁺`, kept exactly
    though the payload does not show it. -/
theorem arrivals_represented (r : Representation Nat Nat Nat Nat MaxNat) (hR : Represents M0 r s4) :
    r.arrivals cre0 ⟨0, .pos⟩ = (3 : MaxNat) ∧ (5 : MaxNat) + 3 = 5 := by
  refine ⟨?_, rfl⟩
  rw [hR.arrivals cre0 _ rfl ⟨0, .pos⟩ (by decide)]
  exact arrivals_journal

/-- Right `0`'s commit is a transition of every representation of the state, realized from
    its accumulated arrivals, appending the record the DEM appends. -/
theorem commit_from_representation (r : Representation Nat Nat Nat Nat MaxNat) (hR : Represents M0 r s4) :
    ∃ o r', RepStep ℓ r (.commit cre0 0 0 0 lw0a) o r' ∧ Represents M0 r' s5 ∧ s5.k.J = s4.k.J ++ o.toList := by
  obtain ⟨o, r', hst, hR', hJ⟩ := representation_complete valid_M0 reachable4 hR step5
  exact ⟨o, r', hst, hR', hJ fun _ h => by cases h⟩

/-! ### Restorable points -/

def s21 : S := { s20 with forgotten := fun f => s20.forgotten f ∨ f = 0 }

theorem step21 : DEMStep ℓ M0 s20 (.forget 0) s21 := DEMStep.forget (by decide)

/-- Point `0` is forgotten: a restore to it is refused. -/
theorem restore_forgotten_refused (s' : S) : ¬ DEMStep ℓ M0 s21 (.restore 0) s' :=
  fun h => (restore_restorable h).2 (Or.inr rfl)

def k10 : EMState Nat Nat MaxNat := ⟨replay M0 (k9.J.take 1), k9.J.take 1, 2⟩
def s22 : S := { k := k10, right := fun _ => none, issued := s21.issued, forgotten := fun f => s21.forgotten f ∧ f < 1 }

/-- Point `1` is restorable: a second restore is accepted and opens generation `2`. -/
theorem step22 : DEMStep ℓ M0 s21 (.restore 1) s22 :=
  DEMStep.restore ⟨by decide, rfl⟩ (fun h => by rcases h with ⟨_, h⟩ | h <;> simp_all)

theorem run_restorable : DEMReachable ℓ M0 s22 :=
  StateMachine.Steps.trans run (.step ⟨_, step21⟩ <| .single ⟨_, step22⟩)

/-- After the two restores: generation `2`, one record, `0` forgotten, `1` restorable. -/
theorem restored_twice :
    s22.k.η = 2 ∧ s22.k.J.length = 1 ∧ ¬ Restorable s22 0 ∧ Restorable s22 1 :=
  ⟨rfl, rfl, fun h => h.2 ⟨Or.inr rfl, by decide⟩, ⟨by decide, fun h => absurd h.2 (by decide)⟩⟩

/-! ### Bounded representation -/

/-- With point `0` forgotten, every representation of the state keeps one saved summary,
    the current one. -/
theorem one_saved_summary (r : Representation Nat Nat Nat Nat MaxNat) (hR : Represents M0 r s22) (i : Nat) :
    r.saved i = if i = 1 then some (summarize M0 s22.k.J) else none :=
  saved_only_current hR (fun i hi => ⟨Or.inr (by simp [s22, k10] at hi; omega), by simp [s22, k10] at hi; omega⟩)
    (fun h => absurd h.2 (by decide)) i

/-- The state is represented. -/
theorem represented22 : ∃ r : Representation Nat Nat Nat Nat MaxNat, Represents M0 r s22 :=
  represented_of_reachable valid_M0 run_restorable

end Entelia.Distributed.Run
