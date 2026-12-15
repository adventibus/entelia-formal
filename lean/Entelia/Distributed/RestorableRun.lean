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
  - Forgetting under a held right. While right `0` is held and right `1`'s arrival is pending,
    every point up to the current one is forgotten. The held right still commits, its arrival
    taken from a representation on views; the new point is the only restorable one, and a
    restore to the forgotten current point is refused.
  - Bounded history. From the state with both rights held, the horizon is moved to the current
    point `2` by forgets, with the rights unchanged: only `2` is restorable, and every
    representation derives its saved summaries from the base at `2` and no kept record. The
    issued identities `{0, 1}` are the sequential counter `2`.
-/

import Entelia.Distributed.Run
import Entelia.Distributed.Proofs.Representation
import Entelia.Distributed.Proofs.Locality
import Entelia.Distributed.Proofs.Retention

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

/-! ### Forgetting under a held right -/

/-- Points `0`, `1` and the current point `2` forgotten, with both rights held. -/
def s4a : S := { s4 with forgotten := fun f => s4.forgotten f ∨ f = 0 }
def s4b : S := { s4a with forgotten := fun f => s4a.forgotten f ∨ f = 1 }
def s4c : S := { s4b with forgotten := fun f => s4b.forgotten f ∨ f = 2 }

theorem forget0 : DEMStep ℓ M0 s4 (.forget 0) s4a := DEMStep.forget (by decide)
theorem forget1 : DEMStep ℓ M0 s4a (.forget 1) s4b := DEMStep.forget (by decide)
theorem forget2 : DEMStep ℓ M0 s4b (.forget 2) s4c := DEMStep.forget (by decide)

theorem reachable4c : DEMReachable ℓ M0 s4c :=
  StateMachine.Steps.trans reachable4 (.step ⟨_, forget0⟩ <| .step ⟨_, forget1⟩ <| .single ⟨_, forget2⟩)

/-- No point is restorable, not even the current one; both rights are still held. -/
theorem nothing_restorable (i : Nat) :
    ¬ Restorable s4c i ∧ s4c.right cre0 = some ⟨0, 0, 0, Λ0, 1⟩ ∧ s4c.right cre1 = some ⟨1, 1, 2, Λ1b, 0⟩ := by
  refine ⟨fun ⟨hi, hn⟩ => hn ?_, rfl, rfl⟩
  show ((s4.forgotten i ∨ i = 0) ∨ i = 1) ∨ i = 2
  match i, (hi : i ≤ 2) with
  | 0, _ => exact Or.inl (Or.inl (Or.inr rfl))
  | 1, _ => exact Or.inl (Or.inr rfl)
  | 2, _ => exact Or.inr rfl
  | n + 3, h => exact absurd h (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 n)))

/-- A restore to the forgotten current point is refused. -/
theorem restore_current_refused (s' : S) : ¬ DEMStep ℓ M0 s4c (.restore 2) s' :=
  fun h => (restore_restorable h).2 (Or.inr rfl)

def s5c : S := { s5 with forgotten := s4c.forgotten }

/-- The held right commits after the forgets, with the commit of the full history. -/
theorem commit_after_forget : DEMStep ℓ M0 s4c (.commit cre0 0 0 0 lw0a) s5c :=
  DEMStep.commit (a := 0) (ρ := id) (t := t0a) (r := some Λ0') rfl (by decide) ⟨localExecution0a, fun h => by simp [lw0a] at h⟩
    ⟨⟨by
        show GlobalStep.read ⟨0, .neg⟩ 3 5 =
          GlobalStep.read ⟨0, .neg⟩ (0 + arrivals k2.J 1 cre0 (identities M0 k2.J).channel ⟨0, .pos⟩) 5
        rw [arrival_hidden.2.2.2]; rfl, rfl, rfl⟩, exec0a⟩
    ⟨cre0, exec0a, by decide, rfl, rfl⟩ ⟨Λ0', viewAfterCommit_id _, rfl⟩

/-- After the commit, the new point `3` is the only restorable one. -/
theorem only_new_point (i : Nat) : Restorable s5c i ↔ i = 3 := by
  rw [restorable_commit (forgottenWithin_of_reachable reachable4c) commit_after_forget i]
  exact ⟨fun h => h.elim (fun h' => absurd h' ((nothing_restorable i).1)) id, Or.inr⟩

/-- On views: every representation of the state that keeps arrivals only at the views of
    held rights has right `0`'s arrival `3`, and takes its commit to a representation on views
    of the state after it. -/
theorem commit_from_view_representation (r : Representation Nat Nat Nat Nat MaxNat)
    (hR : RepresentsOnViews M0 r s4c) :
    r.arrivals cre0 ⟨0, .pos⟩ = (3 : MaxNat) ∧
      ∃ o r', RepStep ℓ r (.commit cre0 0 0 0 lw0a) o r' ∧ RepresentsOnViews M0 r' s5c := by
  refine ⟨?_, ?_⟩
  · rw [hR.arrivals cre0 _ rfl ⟨0, .pos⟩ (by decide : ownerOf k1.M ⟨0, .pos⟩ = some 0)]; exact arrivals_journal
  · obtain ⟨o, r', hst, hR', _⟩ := representationOnViews_complete valid_M0 reachable4c hR commit_after_forget
    exact ⟨o, r', hst, hR'⟩

/-! ### Bounded history -/

/-- Nothing is forgotten in the state with both rights held: the horizon is `0`. -/
theorem horizon4 : HorizonAt s4 0 :=
  ⟨Nat.zero_le _, fun _ => ⟨fun h => (h : False).elim, fun h => absurd h (Nat.not_lt_zero _)⟩⟩

/-- The horizon moves to the current point `2` by forgets, with both rights held and unchanged:
    only `2` stays restorable, the state is reachable, and every representation of it derives
    its saved summaries from the base at `2`, keeping no record. -/
theorem horizon_under_held_rights :
    ∃ s', (distributed ℓ M0).Steps s4 s' ∧ HorizonAt s' 2 ∧ s'.right = s4.right ∧
      (∀ i, Restorable s' i ↔ i = 2) ∧ DEMReachable ℓ M0 s' ∧
      ∀ r : Representation Nat Nat Nat Nat MaxNat, Represents M0 r s' →
        r.saved = horizonSaved (summarize M0 k2.J) 2 [] := by
  obtain ⟨s', hs', hH, hk, hr, _⟩ := horizon_advance (ℓ := ℓ) (M0 := M0) 2 horizon4 (by decide)
  have hreach : DEMReachable ℓ M0 s' := StateMachine.Steps.trans reachable4 hs'
  have hlen : s'.k.J.length = 2 := by rw [hk]; decide
  refine ⟨s', hs', hH, hr, fun i => ?_, hreach, fun r hR => ?_⟩
  · rw [restorable_horizon hH, hlen]
    exact ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => ⟨Nat.le_of_eq h.symm, Nat.le_of_eq h⟩⟩
  · rw [horizon_represents_of_reachable valid_M0 hreach hR hH, hk]
    rfl

/-- The issued identities of the state, `{1, 0}`, are the sequential counter `2`; every
    representation keeps them as that counter. -/
theorem sequential4 : SequentialIssue s4 2 := fun x => by
  show ((False ∨ x = 1) ∨ x = 0) ↔ x < 2
  constructor
  · rintro ((h | h) | h) <;> first | exact h.elim | omega
  · intro h; omega

theorem issued_counter4 (r : Representation Nat Nat Nat Nat MaxNat) (hR : Represents M0 r s4) :
    r.issued = fun x => x < 2 :=
  issued_watermark hR sequential4

end Entelia.Distributed.Run
