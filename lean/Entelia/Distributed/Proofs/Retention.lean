/-
  Entelia DEM — Proofs: bounded history (`spec/distributed.md` D13, D-R5–D-R7)

  Realizations of D13, with no new state or transition. A horizon `H` is the policy in which the
  forgotten points are exactly those below `H` and the current point stays restorable; moving it
  is a path of `forget` transitions. Under it the Store keeps the summary at `H` and the journal
  after `H`: every restorable summary is their fold, and the kept records are the logical
  journal's. A sequential realization of right identities keeps the issued identities as one
  counter.
-/

import Entelia.Distributed.Proofs.Representation
import Entelia.Execution.Proofs.Invariant

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-! ## D-R5: the horizon policy -/

/-- D13: `s` has the horizon `H`: the forgotten points are exactly those below `H`, and `H` is
    within the journal, so the current point is restorable. A policy of D13, not a state. -/
def HorizonAt (s : DEMState W X U E C) (H : Nat) : Prop :=
  H ≤ s.k.J.length ∧ ∀ f, s.forgotten f ↔ f < H

/-- D-R5: under a horizon `H`, the restorable points are `H, …, |J|`. -/
theorem restorable_horizon {s : DEMState W X U E C} {H : Nat} (hH : HorizonAt s H) (i : Nat) :
    Restorable s i ↔ H ≤ i ∧ i ≤ s.k.J.length := by
  simp only [Restorable, hH.2, Nat.not_lt]
  exact And.comm

/-- D-R5: the initial state has the horizon `0`. -/
theorem horizon_init : HorizonAt (distributedInit (W := W) (X := X) M0) 0 :=
  ⟨Nat.zero_le _, fun f => by simp [distributedInit]⟩

/-- D-R5: every transition other than `forget` keeps the horizon. A restore is enabled only at
    a point not below it, so the horizon never moves back. -/
theorem horizon_step {s s' : DEMState W X U E C} {l : Label W X U E C} {H : Nat}
    (hH : HorizonAt s H) (h : DEMStep ℓ M0 s l s') (hl : ∀ i, l ≠ .forget i) : HorizonAt s' H := by
  cases l with
  | commit cre w x n lw =>
    obtain ⟨hlen, hfor⟩ := commit_length h
    exact ⟨by rw [hlen]; exact Nat.le_succ_of_le hH.1, by rw [hfor]; exact hH.2⟩
  | restore i =>
    cases h with
    | restore hr hi0 =>
      obtain ⟨hi, rfl⟩ := hr
      have hHi : H ≤ i := Nat.not_lt.1 fun hlt => hi0 ((hH.2 i).2 hlt)
      refine ⟨?_, fun f => ?_⟩
      · show H ≤ (s.k.J.take i).length
        rw [List.length_take]
        exact Nat.le_min.2 ⟨hHi, hH.1⟩
      · show s.forgotten f ∧ f < i ↔ f < H
        rw [hH.2 f]
        exact ⟨fun hf => hf.1, fun hf => ⟨hf, Nat.lt_of_lt_of_le hf hHi⟩⟩
  | forget i => exact absurd rfl (hl i)
  | acquire => cases h; exact hH
  | release => cases h; exact hH
  | revoke => cases h; exact hH

/-- D-R5: moving the horizon from `H` to `H + d` within the journal is a path of `forget`
    transitions, which changes neither the EM state, nor the rights, nor the issued identities. -/
theorem horizon_advance :
    ∀ (d : Nat) {s : DEMState W X U E C} {H : Nat}, HorizonAt s H → H + d ≤ s.k.J.length →
      ∃ s', (distributed ℓ M0).Steps s s' ∧ HorizonAt s' (H + d) ∧
        s'.k = s.k ∧ s'.right = s.right ∧ s'.issued = s.issued
  | 0, s, _, hH, _ => ⟨s, .refl s, hH, rfl, rfl, rfl⟩
  | d + 1, s, H, hH, hd => by
    have hstep : DEMStep ℓ M0 s (.forget H) { s with forgotten := fun f => s.forgotten f ∨ f = H } :=
      DEMStep.forget (by omega)
    have hH1 : HorizonAt { s with forgotten := fun f => s.forgotten f ∨ f = H } (H + 1) := by
      refine ⟨by show H + 1 ≤ s.k.J.length; omega, fun f => ?_⟩
      show s.forgotten f ∨ f = H ↔ f < H + 1
      rw [hH.2 f]
      constructor
      · rintro (hf | hf) <;> omega
      · intro hf; omega
    obtain ⟨s', hs', hH', hk, hr, hi⟩ :=
      horizon_advance d hH1 (by show H + 1 + d ≤ s.k.J.length; omega)
    have hsum : H + 1 + d = H + (d + 1) := by omega
    exact ⟨s', .step ⟨_, hstep⟩ hs', hsum ▸ hH', hk, hr, hi⟩

/-! ## D-R6: the horizon representation -/

/-- D13: the saved summaries a Store derives from a base summary at `H` and the records kept
    after `H`: the fold of the kept records, at the points `H, …, H + |kept|`. -/
def horizonSaved (base : Summary U E C) (H : Nat) (kept : List (Record U E C)) (i : Nat) :
    Option (Summary U E C) :=
  if H ≤ i ∧ i ≤ H + kept.length then some ((kept.take (i - H)).foldl summaryStep base) else none

/-- `take (m + n) = take m ++ take n ∘ drop m`, proved by induction (the library's form uses
    choice). -/
theorem take_add_drop {α : Type} : ∀ (l : List α) (m n : Nat),
    l.take (m + n) = l.take m ++ (l.drop m).take n
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | a :: l, m + 1, n => by
    rw [Nat.add_right_comm, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons,
      take_add_drop l m n, List.cons_append]

/-- D-R6: under a horizon, the derived summary at a restorable point is that of its prefix
    (`summarize_append`, E-Σ1), and there is none at any other point. -/
theorem horizon_saved {s : DEMState W X U E C} {H : Nat} (hH : HorizonAt s H)
    (hJ : LegalHistory ℓ M0 s.k.J) (i : Nat) :
    (Restorable s i →
      horizonSaved (summarize M0 (s.k.J.take H)) H (s.k.J.drop H) i = some (summarize M0 (s.k.J.take i))) ∧
    (¬ Restorable s i → horizonSaved (summarize M0 (s.k.J.take H)) H (s.k.J.drop H) i = none) := by
  have hlen : H + (s.k.J.drop H).length = s.k.J.length := by
    rw [List.length_drop]; have := hH.1; omega
  constructor
  · intro hr
    have hi := (restorable_horizon hH i).1 hr
    have htake : s.k.J.take i = s.k.J.take H ++ (s.k.J.drop H).take (i - H) := by
      have h := take_add_drop s.k.J H (i - H)
      rwa [Nat.add_sub_cancel' hi.1] at h
    have hlegal : LegalHistory ℓ M0 (s.k.J.take H ++ (s.k.J.drop H).take (i - H)) := by
      rw [← htake]; exact legalFrom_take i hJ
    have hcond : H ≤ i ∧ i ≤ H + (s.k.J.drop H).length := by rw [hlen]; exact hi
    simp only [horizonSaved, hcond, and_self, ↓reduceIte]
    rw [htake, summarize_append _ _ hlegal]
  · intro hr
    have hcond : ¬ (H ≤ i ∧ i ≤ H + (s.k.J.drop H).length) := by
      rw [hlen]; exact fun hi => hr ((restorable_horizon hH i).2 hi)
    simp only [horizonSaved, hcond, ↓reduceIte]

/-- D-R6: a representation of a state with a horizon `H` has exactly the saved summaries that
    the base at `H` and the records after `H` determine. So D-R2 applies to a Store that keeps
    only these, beside the other components of the representation. -/
theorem horizon_represents {r : Representation W X U E C} {s : DEMState W X U E C} {H : Nat}
    (hR : Represents M0 r s) (hH : HorizonAt s H) (hJ : LegalHistory ℓ M0 s.k.J) :
    r.saved = horizonSaved (summarize M0 (s.k.J.take H)) H (s.k.J.drop H) := by
  funext i
  by_cases hi : H ≤ i ∧ i ≤ s.k.J.length
  · have hr := (restorable_horizon hH i).2 hi
    rw [(hR.saved i).1 hr, (horizon_saved hH hJ i).1 hr]
  · have hr : ¬ Restorable s i := fun h => hi ((restorable_horizon hH i).1 h)
    rw [(hR.saved i).2 hr, (horizon_saved hH hJ i).2 hr]

/-- D-R6, for a reachable state. -/
theorem horizon_represents_of_reachable (hv : Valid4 M0) {r : Representation W X U E C}
    {s : DEMState W X U E C} {H : Nat} (hs : DEMReachable ℓ M0 s) (hR : Represents M0 r s)
    (hH : HorizonAt s H) :
    r.saved = horizonSaved (summarize M0 (s.k.J.take H)) H (s.k.J.drop H) :=
  horizon_represents hR hH (reachableFacts hv hs).legal

/-- D-R6: the records a horizon representation keeps, read from position `a`, are the logical
    journal's records from `a`. Summaries do not determine records, so a record query needs
    the kept records themselves. -/
theorem horizon_records (J : List (Record U E C)) {H a : Nat} (ha : H ≤ a) (m : Nat) :
    ((J.drop H).drop (a - H)).take m = (J.drop a).take m := by
  rw [List.drop_drop, Nat.add_sub_cancel' ha]

/-! ## D-R7: a sequential realization of right identities -/

/-- D13: the issued identities are exactly those below `next`. With `X = ℕ`, a realization that
    issues `next` at every acquire keeps `Issued` as this one counter. -/
def SequentialIssue (s : DEMState W Nat U E C) (next : Nat) : Prop := ∀ x, s.issued x ↔ x < next

/-- D-R7: nothing is issued initially. -/
theorem sequentialIssue_init : SequentialIssue (distributedInit (W := W) M0) 0 :=
  fun x => by simp [distributedInit]

/-- D-R7: `next` is fresh. -/
theorem sequentialIssue_fresh {s : DEMState W Nat U E C} {next : Nat} (hI : SequentialIssue s next) :
    ¬ s.issued next :=
  fun h => Nat.lt_irrefl _ ((hI next).1 h)

/-- D-R7: an acquire of `next` advances the counter by one. -/
theorem sequentialIssue_acquire {s s' : DEMState W Nat U E C} {cre : ExecutorIdentity U} {w : W}
    {next : Nat} (hI : SequentialIssue s next) (h : DEMStep ℓ M0 s (.acquire cre w next) s') :
    SequentialIssue s' (next + 1) := by
  cases h
  intro y
  show s.issued y ∨ y = next ↔ y < next + 1
  rw [hI y]
  constructor
  · rintro (hy | hy) <;> omega
  · intro hy; omega

/-- D-R7: every other transition, restore included, keeps the counter. -/
theorem sequentialIssue_step {s s' : DEMState W Nat U E C} {l : Label W Nat U E C} {next : Nat}
    (hI : SequentialIssue s next) (h : DEMStep ℓ M0 s l s') (hl : ∀ cre w x, l ≠ .acquire cre w x) :
    SequentialIssue s' next := by
  cases h with
  | acquire => exact absurd rfl (hl _ _ _)
  | release => exact hI
  | revoke => exact hI
  | commit => exact hI
  | commitEmpty => exact hI
  | restore => exact hI
  | forget => exact hI

/-- D-R7: in a sequential realization, a representation's issued identities are the counter's. -/
theorem issued_watermark {r : Representation W Nat U E C} {s : DEMState W Nat U E C} {next : Nat}
    (hR : Represents M0 r s) (hI : SequentialIssue s next) : r.issued = fun x => x < next := by
  rw [hR.issued]
  funext x
  exact propext (hI x)

end Entelia.Distributed
