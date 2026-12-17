/-
  Entelia Distributed Execution Model — Proofs: bounded history (`spec/distributed.md`: restorable points
  and the Store's representation, the results on the horizon)

  Realizations of restorable points and the Store's representation, with no new state or transition. A
  horizon `H` is the policy in which the forgotten points are exactly those below `H` and the current point
  stays restorable; moving it is a path of `forget` transitions. Under it the Store keeps the summary at `H`
  and the journal after `H`: every restorable summary is their fold, and the kept records are the logical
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

/-! ## Persistence of the horizon: the horizon policy -/

/-- Restorable points and the Store's representation: `s` has the horizon `H`: the forgotten points are
    exactly those below `H`, and `H` is within the journal, so the current point is restorable. A policy of
    restorable points and the Store's representation, not a state. -/
def HorizonAt (s : DEMState W X U E C) (H : Nat) : Prop :=
  H ≤ s.k.J.length ∧ ∀ f, s.forgotten f ↔ f < H

/-- Persistence of the horizon: under a horizon `H`, the restorable points are `H, …, |J|`. -/
theorem restorable_horizon {s : DEMState W X U E C} {H : Nat} (hH : HorizonAt s H) (i : Nat) :
    Restorable s i ↔ H ≤ i ∧ i ≤ s.k.J.length := by
  simp only [Restorable, hH.2, Nat.not_lt]
  exact And.comm

/-- Persistence of the horizon: the initial state has the horizon `0`. -/
theorem horizon_init : HorizonAt (distributedInit (W := W) (X := X) M0) 0 :=
  ⟨Nat.zero_le _, fun f => by simp [distributedInit]⟩

/-- Persistence of the horizon: every transition other than `forget` keeps the horizon. A restore is enabled
    only at a point not below it, so the horizon never moves back. -/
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

/-- Persistence of the horizon: moving the horizon from `H` to `H + d` within the journal is a path of
    `forget` transitions, which changes neither the Atomic Execution Model state, nor the rights, nor the
    issued identities. -/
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

/-! ## Representation under a horizon: the horizon representation -/

/-- Restorable points and the Store's representation: the saved summaries a Store derives from a base
    summary at `H` and the records kept after `H`: the fold of the kept records, at the points
    `H, …, H + |kept|`. -/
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

/-- Representation under a horizon: under a horizon, the derived summary at a restorable point is that of
    its prefix (`summarize_append`, extension of a summary), and there is none at any other point. -/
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

/-- Representation under a horizon: a representation of a state with a horizon `H` has exactly the saved
    summaries that the base at `H` and the records after `H` determine. So exactness of the representation
    applies to a Store that keeps only these, beside the other components of the representation. -/
theorem horizon_represents {r : Representation W X U E C} {s : DEMState W X U E C} {H : Nat}
    (hR : Represents M0 r s) (hH : HorizonAt s H) (hJ : LegalHistory ℓ M0 s.k.J) :
    r.saved = horizonSaved (summarize M0 (s.k.J.take H)) H (s.k.J.drop H) := by
  funext i
  by_cases hi : H ≤ i ∧ i ≤ s.k.J.length
  · have hr := (restorable_horizon hH i).2 hi
    rw [(hR.saved i).1 hr, (horizon_saved hH hJ i).1 hr]
  · have hr : ¬ Restorable s i := fun h => hi ((restorable_horizon hH i).1 h)
    rw [(hR.saved i).2 hr, (horizon_saved hH hJ i).2 hr]

/-- Representation under a horizon, for a reachable state. -/
theorem horizon_represents_of_reachable (hv : Valid4 M0) {r : Representation W X U E C}
    {s : DEMState W X U E C} {H : Nat} (hs : DEMReachable ℓ M0 s) (hR : Represents M0 r s)
    (hH : HorizonAt s H) :
    r.saved = horizonSaved (summarize M0 (s.k.J.take H)) H (s.k.J.drop H) :=
  horizon_represents hR hH (reachableFacts hv hs).legal

/-- Representation under a horizon: the records a horizon representation keeps, read from position `a`, are
    the logical journal's records from `a`. Summaries do not determine records, so a record query needs
    the kept records themselves. -/
theorem horizon_records (J : List (Record U E C)) {H a : Nat} (ha : H ≤ a) (m : Nat) :
    ((J.drop H).drop (a - H)).take m = (J.drop a).take m := by
  rw [List.drop_drop, Nat.add_sub_cancel' ha]

/-! ## Representation under a horizon: the horizon representation under transitions

The Store's base and kept records change only as follows: a commit appends its record to the
kept records; a restore to `i` cuts the kept records at `i`; moving the horizon folds the first
kept records into the base and drops them. The base is otherwise unchanged. -/

/-- `drop H ∘ take i = take (i - H) ∘ drop H` for `H ≤ i`, proved by induction (the library's
    form uses choice). -/
theorem drop_take_sub {α : Type} : ∀ (l : List α) (H i : Nat), H ≤ i →
    (l.take i).drop H = (l.drop H).take (i - H)
  | l, 0, i, _ => by simp
  | [], _ + 1, _, _ => by simp
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, H + 1, i + 1, h => by
    rw [List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons, Nat.add_sub_add_right]
    exact drop_take_sub l H i (Nat.le_of_succ_le_succ h)

/-- Representation under a horizon, commit: the journal gains one record; the base is unchanged and the kept
    records gain that record. -/
theorem horizon_commit {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X}
    {n : Nat} {lw : List (LocalStep E C)} {H : Nat} (hH : HorizonAt s H)
    (h : DEMStep ℓ M0 s (.commit cre w x n lw) s') :
    ∃ rec, s'.k.J = s.k.J ++ [rec] ∧ s'.k.J.take H = s.k.J.take H ∧
      s'.k.J.drop H = s.k.J.drop H ++ [rec] := by
  have hJ : ∃ rec, s'.k.J = s.k.J ++ [rec] := by
    cases h with
    | commit _ _ _ _ hc _ => obtain ⟨_, _, _, hJ, _⟩ := hc; exact ⟨_, hJ⟩
    | commitEmpty _ _ _ hce => obtain ⟨_, _, _, _, hJ, _⟩ := hce; exact ⟨_, hJ⟩
  obtain ⟨rec, hJ⟩ := hJ
  exact ⟨rec, hJ, by rw [hJ, List.take_append_of_le_length hH.1],
    by rw [hJ, List.drop_append_of_le_length hH.1]⟩

/-- Representation under a horizon, commit: every representation after the commit has the saved summaries of
    the same base and the kept records extended by the commit's record. -/
theorem horizon_represents_commit {r' : Representation W X U E C} {s s' : DEMState W X U E C}
    {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat} {lw : List (LocalStep E C)} {H : Nat}
    (hH : HorizonAt s H) (h : DEMStep ℓ M0 s (.commit cre w x n lw) s') (hR' : Represents M0 r' s')
    (hJ' : LegalHistory ℓ M0 s'.k.J) :
    ∃ rec, s'.k.J = s.k.J ++ [rec] ∧
      r'.saved = horizonSaved (summarize M0 (s.k.J.take H)) H (s.k.J.drop H ++ [rec]) := by
  obtain ⟨rec, hJ, ht, hd⟩ := horizon_commit hH h
  refine ⟨rec, hJ, ?_⟩
  rw [horizon_represents hR' (horizon_step hH h fun _ hc => by cases hc) hJ', ht, hd]

/-- Representation under a horizon, restore to `i`: `i` is not below the horizon; the base is unchanged and
    the kept records are cut at `i`. -/
theorem horizon_restore {s s' : DEMState W X U E C} {i H : Nat} (hH : HorizonAt s H)
    (h : DEMStep ℓ M0 s (.restore i) s') :
    H ≤ i ∧ s'.k.J.take H = s.k.J.take H ∧ s'.k.J.drop H = (s.k.J.drop H).take (i - H) := by
  cases h with
  | restore hr hi0 =>
    obtain ⟨_, rfl⟩ := hr
    have hHi : H ≤ i := Nat.not_lt.1 fun hlt => hi0 ((hH.2 i).2 hlt)
    refine ⟨hHi, ?_, drop_take_sub _ _ _ hHi⟩
    show (s.k.J.take i).take H = s.k.J.take H
    rw [List.take_take, Nat.min_eq_left hHi]

/-- Representation under a horizon, restore: every representation after the restore has the saved summaries
    of the same base and the kept records cut at `i`. -/
theorem horizon_represents_restore {r' : Representation W X U E C} {s s' : DEMState W X U E C}
    {i H : Nat} (hH : HorizonAt s H) (h : DEMStep ℓ M0 s (.restore i) s') (hR' : Represents M0 r' s')
    (hJ' : LegalHistory ℓ M0 s'.k.J) :
    r'.saved = horizonSaved (summarize M0 (s.k.J.take H)) H ((s.k.J.drop H).take (i - H)) := by
  obtain ⟨_, ht, hd⟩ := horizon_restore hH h
  rw [horizon_represents hR' (horizon_step hH h fun _ hc => by cases hc) hJ', ht, hd]

/-- Representation under a horizon, moving the horizon by `d`: the new base is the fold of the first `d`
    kept records into the old base, and the new kept records are the rest. -/
theorem horizon_base_advance (J : List (Record U E C)) (hJ : LegalHistory ℓ M0 J) (H d : Nat) :
    summarize M0 (J.take (H + d)) = ((J.drop H).take d).foldl summaryStep (summarize M0 (J.take H)) ∧
      J.drop (H + d) = (J.drop H).drop d := by
  have ht := take_add_drop J H d
  have hlegal : LegalHistory ℓ M0 (J.take H ++ (J.drop H).take d) := by
    rw [← ht]; exact legalFrom_take _ hJ
  exact ⟨by rw [ht, summarize_append _ _ hlegal], by rw [List.drop_drop]⟩

/-- Representation under a horizon, moving the horizon: after the forgets of `horizon_advance`, every
    representation has the saved summaries of the advanced base and the remaining kept records. -/
theorem horizon_represents_advance (hv : Valid4 M0) {s : DEMState W X U E C} {H d : Nat}
    (hs : DEMReachable ℓ M0 s) (hH : HorizonAt s H) (hd : H + d ≤ s.k.J.length) :
    ∃ s', (distributed ℓ M0).Steps s s' ∧ HorizonAt s' (H + d) ∧ s'.k = s.k ∧ s'.right = s.right ∧
      ∀ r : Representation W X U E C, Represents M0 r s' →
        r.saved = horizonSaved (((s.k.J.drop H).take d).foldl summaryStep (summarize M0 (s.k.J.take H)))
          (H + d) ((s.k.J.drop H).drop d) := by
  obtain ⟨s', hs', hH', hk, hr, _⟩ := horizon_advance (ℓ := ℓ) (M0 := M0) d hH hd
  have hreach : DEMReachable ℓ M0 s' := StateMachine.Steps.trans hs hs'
  have hJ := (reachableFacts hv hs).legal
  obtain ⟨hb, hk'⟩ := horizon_base_advance s.k.J hJ H d
  refine ⟨s', hs', hH', hk, hr, fun r hR => ?_⟩
  rw [horizon_represents_of_reachable hv hreach hR hH', hk, hb, hk']

/-! ## The issued-right counter: a sequential realization of right identities -/

/-- Restorable points and the Store's representation: the issued identities are exactly those below `next`.
    With `X = ℕ`, a realization that issues `next` at every acquire keeps `Issued` as this one counter. -/
def SequentialIssue (s : DEMState W Nat U E C) (next : Nat) : Prop := ∀ x, s.issued x ↔ x < next

/-- The issued-right counter: nothing is issued initially. -/
theorem sequentialIssue_init : SequentialIssue (distributedInit (W := W) M0) 0 :=
  fun x => by simp [distributedInit]

/-- The issued-right counter: `next` is fresh. -/
theorem sequentialIssue_fresh {s : DEMState W Nat U E C} {next : Nat} (hI : SequentialIssue s next) :
    ¬ s.issued next :=
  fun h => Nat.lt_irrefl _ ((hI next).1 h)

/-- The issued-right counter: an acquire of `next` advances the counter by one. -/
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

/-- The issued-right counter: every other transition, restore included, keeps the counter. -/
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

/-- The issued-right counter: in a sequential realization, a representation's issued identities are the
counter's. -/
theorem issued_watermark {r : Representation W Nat U E C} {s : DEMState W Nat U E C} {next : Nat}
    (hR : Represents M0 r s) (hI : SequentialIssue s next) : r.issued = fun x => x < next := by
  rw [hR.issued]
  funext x
  exact propext (hI x)

/-! ## Representation under a horizon to the issued-right counter with exactness of the representation: the
horizon store suffices -/

/-- Representation under a horizon to the issued-right counter: a representation whose saved summaries are
    the horizon fold and whose issued identities are the counter's represents the state, given its current
    summary, generation, rights and arrivals: the base summary, the kept records and the counter replace the
    saved and issued components. -/
theorem represents_of_horizon_store {r : Representation W Nat U E C} {s : DEMState W Nat U E C} {H next : Nat}
    (hH : HorizonAt s H) (hJ : LegalHistory ℓ M0 s.k.J) (hI : SequentialIssue s next)
    (hcur : r.current = summarize M0 s.k.J) (hgen : r.generation = s.k.η)
    (hsaved : r.saved = horizonSaved (summarize M0 (s.k.J.take H)) H (s.k.J.drop H))
    (hiss : r.issued = fun x => x < next) (hright : r.right = s.right)
    (harr : ∀ cre rt, s.right cre = some rt → ∀ p, ((identities M0 s.k.J).channel p.channel).isSome →
      r.arrivals cre p = arrivals s.k.J rt.observedAt cre (identities M0 s.k.J).channel p) :
    Represents M0 r s := by
  refine ⟨hcur, hgen, fun i => ?_, hright, ?_, harr⟩
  · rw [hsaved]; exact horizon_saved hH hJ i
  · rw [hiss]; funext x; exact propext (hI x).symm

/-- Representation under a horizon: under a horizon, the current summary is the fold of all kept records
into the base. -/
theorem horizon_current {s : DEMState W X U E C} {H : Nat} (hH : HorizonAt s H)
    (hJ : LegalHistory ℓ M0 s.k.J) :
    summarize M0 s.k.J = (s.k.J.drop H).foldl summaryStep (summarize M0 (s.k.J.take H)) := by
  have hr : Restorable s s.k.J.length := (restorable_horizon hH _).2 ⟨hH.1, Nat.le_refl _⟩
  have h := (horizon_saved hH hJ _).1 hr
  have hlen : H + (s.k.J.drop H).length = s.k.J.length := by
    rw [List.length_drop]; have := hH.1; omega
  have hcond : H ≤ s.k.J.length ∧ s.k.J.length ≤ H + (s.k.J.drop H).length := ⟨hH.1, by rw [hlen]; exact Nat.le_refl _⟩
  simp only [horizonSaved, hcond, and_self, ↓reduceIte, Option.some.injEq] at h
  have htk : (s.k.J.drop H).take (s.k.J.length - H) = s.k.J.drop H :=
    List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)
  rw [htk] at h
  rw [h, List.take_of_length_le (Nat.le_refl _)]

/-- **Exactness of the representation for the horizon store.** Two reachable states of a sequential
    realization with one horizon `H`, one base summary at `H`, the same kept records and the same counter,
    and the same generation, rights and arrivals at held views, have one representation: so they have
    the same transitions, with the same appended records, to states with one representation
    (exactness of the representation). The Store needs the base, the kept records and the counter, not every
    restorable summary or issued identity. -/
theorem horizon_store_sufficient (hv : Valid4 M0) {s1 s2 s1' : DEMState W Nat U E C} {l : Label W Nat U E C}
    {r : Representation W Nat U E C} {H next : Nat}
    (hs1 : DEMReachable ℓ M0 s1) (hs2 : DEMReachable ℓ M0 s2) (hR1 : Represents M0 r s1)
    (hH1 : HorizonAt s1 H) (hH2 : HorizonAt s2 H) (hI1 : SequentialIssue s1 next) (hI2 : SequentialIssue s2 next)
    (hbase : summarize M0 (s1.k.J.take H) = summarize M0 (s2.k.J.take H)) (hkept : s1.k.J.drop H = s2.k.J.drop H)
    (hgen : s1.k.η = s2.k.η) (hright : s1.right = s2.right)
    (harr : ∀ cre rt, s2.right cre = some rt → ∀ p, ((identities M0 s2.k.J).channel p.channel).isSome →
      r.arrivals cre p = arrivals s2.k.J rt.observedAt cre (identities M0 s2.k.J).channel p)
    (h : DEMStep ℓ M0 s1 l s1') :
    ∃ (s2' : DEMState W Nat U E C) (r' : Representation W Nat U E C) (o : Option (Record U E C)),
      DEMStep ℓ M0 s2 l s2' ∧ Represents M0 r' s1' ∧ Represents M0 r' s2' ∧
      ((∀ i, l ≠ .restore i) → s1'.k.J = s1.k.J ++ o.toList ∧ s2'.k.J = s2.k.J ++ o.toList) := by
  have hJ1 := (reachableFacts hv hs1).legal
  have hJ2 := (reachableFacts hv hs2).legal
  have hR2 : Represents M0 r s2 := by
    refine represents_of_horizon_store hH2 hJ2 hI2 ?_ (hR1.generation.trans hgen) ?_
      (issued_watermark hR1 hI1) (hR1.right.trans hright) harr
    · rw [hR1.current, horizon_current hH1 hJ1, horizon_current hH2 hJ2, hbase, hkept]
    · rw [horizon_represents hR1 hH1 hJ1, hbase, hkept]
  exact representation_sufficient hv hs1 hs2 hR1 hR2 h

end Entelia.Distributed
