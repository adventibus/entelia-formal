/-
  Entelia Distributed Execution Model — Proofs: journals of runs on sets of events (`spec/distributed.md`:
  locality of transitions and distributed executions)

  The journal of a run on all the events, and the journal of a run on the events one party
  knows, have the same records for the events in both, up to the remainders of reads: each run
  realizes a commit from its own arrivals. Arrivals and identities read records only through
  what they write and allocate, so they are compared through the records kept and those left
  out.
-/

import Entelia.Distributed.Proofs.OtherCommits
import Entelia.Distributed.DistributedExecution
import Entelia.Distributed.Proofs.Rerealize

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- A record with its reads' remainders forgotten. -/
def eraseRecord (r : Record U E C) : Record U E C :=
  { r with steps := r.steps.map eraseRemainder }

theorem writesTo_erase (q : Endpoint E) :
    ∀ w : List (GlobalStep U E C), writesTo q (w.map eraseRemainder) = writesTo q w
  | [] => rfl
  | t :: w => by
    rw [List.map_cons, writesTo_cons, writesTo_cons q t, writesTo_erase q w]
    cases t <;> rfl

theorem identitiesStep_erase (g i n : Nat) (ι : Identities U E) (t : GlobalStep U E C) :
    identitiesStep g i n ι (eraseRemainder t) = identitiesStep g i n ι t := by
  cases t <;> rfl

theorem identitiesPath_erase (g i : Nat) :
    ∀ (n : Nat) (ι : Identities U E) (w : List (GlobalStep U E C)),
      identitiesPath g i n ι (w.map eraseRemainder) = identitiesPath g i n ι w
  | _, _, [] => rfl
  | n, ι, t :: w => by
    simp only [List.map_cons, identitiesPath]
    rw [identitiesStep_erase, identitiesPath_erase g i (n + 1) _ w]

/-- What a record adds to the arrivals of the right of `cre` at `p`. -/
theorem increment_erase (r : Record U E C) (cre : ExecutorIdentity U) (p : Endpoint E) :
    (if (eraseRecord r).actorIdentity = cre then 0 else writesTo p.dual (eraseRecord r).steps) =
      (if r.actorIdentity = cre then 0 else writesTo p.dual r.steps) := by
  simp only [eraseRecord, writesTo_erase]

/-! ## Kept and left-out records -/

/-- The elements of `l` at the positions where `b` is true. -/
def keepOn {α : Type} : List α → List Bool → List α
  | x :: l, true :: b => x :: keepOn l b
  | _ :: l, false :: b => keepOn l b
  | _, _ => []

/-- The number of `true` in a list. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: b => countTrue b + 1
  | false :: b => countTrue b

theorem keepOn_append {α : Type} (x : α) (c : Bool) :
    ∀ (l : List α) (b : List Bool), l.length = b.length →
      keepOn (l ++ [x]) (b ++ [c]) = keepOn l b ++ (if c then [x] else [])
  | [], [], _ => by cases c <;> rfl
  | y :: l, true :: b, h => by
    simp only [List.cons_append, keepOn, keepOn_append x c l b (by simpa using h), List.cons_append]
  | _ :: l, false :: b, h => by
    simp only [List.cons_append, keepOn, keepOn_append x c l b (by simpa using h)]

theorem keepOn_append' {α : Type} :
    ∀ (l l' : List α) (b b' : List Bool), l.length = b.length →
      keepOn (l ++ l') (b ++ b') = keepOn l b ++ keepOn l' b'
  | [], _, [], _, _ => rfl
  | _ :: l, l', true :: b, b', h => by
    simp only [List.cons_append, keepOn, keepOn_append' l l' b b' (by simpa using h)]
  | _ :: l, l', false :: b, b', h => by
    simp only [List.cons_append, keepOn, keepOn_append' l l' b b' (by simpa using h)]

theorem keepOn_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (b : List Bool), keepOn (l.map f) b = (keepOn l b).map f
  | [], _ => by cases ‹List Bool› <;> rfl
  | _ :: _, [] => rfl
  | _ :: l, true :: b => by simp only [List.map_cons, keepOn, keepOn_map f l b]
  | _ :: l, false :: b => by simp only [List.map_cons, keepOn, keepOn_map f l b]

theorem map_const_replicate {α β : Type} (c : β) : ∀ l : List α, l.map (fun _ => c) = List.replicate l.length c
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.length_cons, List.replicate_succ, map_const_replicate c l]

theorem map_replicate {β γ : Type} (f : β → γ) (c : β) : ∀ n, (List.replicate n c).map f = List.replicate n (f c)
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, List.map_cons, map_replicate f c n]

theorem keepOn_replicate_true {α : Type} : ∀ (l : List α), keepOn l (List.replicate l.length true) = l
  | [] => rfl
  | _ :: l => by simp only [List.length_cons, List.replicate_succ, keepOn, keepOn_replicate_true l]

theorem keepOn_replicate_false {α : Type} : ∀ (l : List α), keepOn l (List.replicate l.length false) = []
  | [] => rfl
  | _ :: l => by simp only [List.length_cons, List.replicate_succ, keepOn, keepOn_replicate_false l]

theorem countTrue_append (c : Bool) : ∀ b : List Bool, countTrue (b ++ [c]) = countTrue b + (if c then 1 else 0)
  | [] => by cases c <;> rfl
  | true :: b => by simp only [List.cons_append, countTrue, countTrue_append c b]; omega
  | false :: b => by simp only [List.cons_append, countTrue, countTrue_append c b]

theorem length_keepOn {α : Type} : ∀ (l : List α) (b : List Bool), l.length = b.length →
    (keepOn l b).length = countTrue b
  | [], [], _ => rfl
  | _ :: l, true :: b, h => by simp only [keepOn, countTrue, List.length_cons, length_keepOn l b (by simpa using h)]
  | _ :: l, false :: b, h => by simp only [keepOn, countTrue, length_keepOn l b (by simpa using h)]

theorem countTrue_take_le : ∀ (b : List Bool) (c : Nat), countTrue (b.take c) ≤ countTrue b
  | [], _ => by simp [countTrue]
  | _ :: _, 0 => Nat.zero_le _
  | true :: b, c + 1 => by simp only [List.take_succ_cons, countTrue]; have := countTrue_take_le b c; omega
  | false :: b, c + 1 => by simp only [List.take_succ_cons, countTrue]; exact countTrue_take_le b c

theorem countTrue_take_mono : ∀ (b : List Bool) {c c' : Nat}, c ≤ c' → countTrue (b.take c) ≤ countTrue (b.take c')
  | [], _, _, _ => by simp [countTrue]
  | _ :: _, 0, _, _ => by simp [countTrue]
  | _ :: _, _ + 1, 0, h => absurd h (by omega)
  | true :: b, c + 1, c' + 1, h => by
    simp only [List.take_succ_cons, countTrue]; have := countTrue_take_mono b (Nat.le_of_succ_le_succ h); omega
  | false :: b, c + 1, c' + 1, h => by
    simp only [List.take_succ_cons, countTrue]; exact countTrue_take_mono b (Nat.le_of_succ_le_succ h)

/-- The sum of `f` over a list. -/
def sumOf {α : Type} (f : α → C) (l : List α) : C := (l.map f).foldr (· + ·) 0

theorem sumOf_cons {α : Type} (f : α → C) (x : α) (l : List α) : sumOf f (x :: l) = f x + sumOf f l := rfl

/-- A sum over a suffix splits into the sum over the kept elements and the sum over the others,
    each from the corresponding position. -/
theorem sumOf_drop_keepOn {α : Type} (f : α → C) :
    ∀ (l : List α) (b : List Bool) (c : Nat), l.length = b.length →
      sumOf f (l.drop c) =
        sumOf f ((keepOn l b).drop (countTrue (b.take c))) +
          sumOf f ((keepOn l (b.map not)).drop (countTrue ((b.map not).take c)))
  | [], [], _, _ => by simp [sumOf, keepOn]
  | x :: l, true :: b, 0, h => by
    have := sumOf_drop_keepOn f l b 0 (by simpa using h)
    simp only [List.drop_zero, List.take_zero, countTrue, List.map_cons, Bool.not_true, keepOn] at this ⊢
    rw [sumOf_cons, sumOf_cons, this, CommMonoid.add_assoc]
  | x :: l, false :: b, 0, h => by
    have := sumOf_drop_keepOn f l b 0 (by simpa using h)
    simp only [List.drop_zero, List.take_zero, countTrue, List.map_cons, Bool.not_false, keepOn] at this ⊢
    rw [sumOf_cons, sumOf_cons, this, ← CommMonoid.add_assoc, CommMonoid.add_comm (f x), CommMonoid.add_assoc]
  | _ :: l, true :: b, c + 1, h => by
    have := sumOf_drop_keepOn f l b c (by simpa using h)
    simpa only [List.drop_succ_cons, List.take_succ_cons, countTrue, List.map_cons, Bool.not_true, keepOn]
      using this
  | _ :: l, false :: b, c + 1, h => by
    have := sumOf_drop_keepOn f l b c (by simpa using h)
    simpa only [List.drop_succ_cons, List.take_succ_cons, countTrue, List.map_cons, Bool.not_false, keepOn]
      using this

/-- The arrivals of a journal as a sum over the suffix after the cut. -/
theorem arrivals_eq_sumOf (J : List (Record U E C)) (obs : Nat) (cre : ExecutorIdentity U)
    (κ : E → Option (ChannelIdentity E)) (p : Endpoint E) :
    arrivals J obs cre κ p =
      sumOf (fun j : Record U E C => if j.actorIdentity = cre then 0 else writesTo p.dual j.steps)
        (J.drop (max obs (allocIndex (κ p.channel)))) := rfl

theorem sumOf_erase (cre : ExecutorIdentity U) (p : Endpoint E) (l : List (Record U E C)) :
    sumOf (fun j : Record U E C => if j.actorIdentity = cre then 0 else writesTo p.dual j.steps)
        (l.map eraseRecord) =
      sumOf (fun j : Record U E C => if j.actorIdentity = cre then 0 else writesTo p.dual j.steps) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, sumOf_cons, sumOf_cons, ih, increment_erase]

theorem drop_map {α β : Type} (f : α → β) : ∀ (l : List α) (c : Nat), (l.map f).drop c = (l.drop c).map f
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | _ :: l, c + 1 => by simp only [List.map_cons, List.drop_succ_cons]; exact drop_map f l c

/-! ## The journal of a run -/

section Run

variable {M0 : RawState4 U E C} {s0 : DEMState W X U E C} {es : List (Event W X U E C)}

/-- The record an event appends, up to read remainders, in generation `η`: none, or one. -/
def Event.shape (η : Nat) : Event W X U E C → List (Record U E C)
  | .commit cre _ _ _ _ lw t _ => [⟨η, cre, (rerealize (fun _ => 0) lw t).map eraseRemainder, none⟩]
  | .commitEmpty cre _ _ _ _ V => [⟨η, cre, [], some V⟩]
  | _ => []

/-- The records, up to read remainders, of the events at the positions `< m` selected by `S`. -/
def shapes (es : List (Event W X U E C)) (S : Nat → Bool) (η : Nat) : Nat → List (Record U E C)
  | 0 => []
  | m + 1 => shapes es S η m ++ (if S m then ((es[m]?).map (Event.shape η)).getD [] else [])

theorem runOn_zero (S : Nat → Bool) : runOn M0 s0 es S 0 = s0 := rfl

theorem runOn_succ_apply {S : Nat → Bool} {m : Nat} {e : Event W X U E C} (he : es[m]? = some e) (hS : S m = true) :
    runOn M0 s0 es S (m + 1) = applyEvent M0 (runOn M0 s0 es S m) e := by
  simp only [runOn, he, hS, if_true]

theorem runOn_succ_skip {S : Nat → Bool} {m : Nat} (h : ∀ e, es[m]? = some e → S m = false) :
    runOn M0 s0 es S (m + 1) = runOn M0 s0 es S m := by
  cases he : es[m]? with
  | none => simp only [runOn, he]
  | some e => simp only [runOn, he, h e he, Bool.false_eq_true, if_false]

theorem applyEvent_generation (s : DEMState W X U E C) (e : Event W X U E C) : (applyEvent M0 s e).k.η = s.k.η := by
  cases e <;> rfl

/-- The generation is constant along a run. -/
theorem runOn_generation (S : Nat → Bool) : ∀ m, (runOn M0 s0 es S m).k.η = s0.k.η
  | 0 => rfl
  | m + 1 => by
    cases he : es[m]? with
    | none => rw [runOn_succ_skip (fun e h => by simp [he] at h)]; exact runOn_generation S m
    | some e =>
      cases hS : S m with
      | false => rw [runOn_succ_skip (fun _ _ => hS)]; exact runOn_generation S m
      | true => rw [runOn_succ_apply he hS, applyEvent_generation]; exact runOn_generation S m

theorem applyEvent_journal (s : DEMState W X U E C) (e : Event W X U E C) :
    (applyEvent M0 s e).k.J.map eraseRecord = s.k.J.map eraseRecord ++ e.shape s.k.η := by
  cases e with
  | commit cre w x n a lw t next =>
    simp only [applyEvent, Event.shape, List.map_append, List.map_cons, List.map_nil, eraseRecord, recordAt,
      rerealize_erase _ (fun _ => (0 : C)) lw t]
  | commitEmpty => simp [applyEvent, Event.shape, eraseRecord]
  | acquire => simp [applyEvent, Event.shape]
  | release => simp [applyEvent, Event.shape]
  | revoke => simp [applyEvent, Event.shape]
  | forget => simp [applyEvent, Event.shape]

/-- The journal of a run: the initial journal, then the records of the selected commits, up to
    read remainders. -/
theorem runOn_journal (S : Nat → Bool) :
    ∀ m, (runOn M0 s0 es S m).k.J.map eraseRecord = s0.k.J.map eraseRecord ++ shapes es S s0.k.η m
  | 0 => by simp [runOn, shapes]
  | m + 1 => by
    cases he : es[m]? with
    | none =>
      rw [runOn_succ_skip (fun e h => by simp [he] at h), runOn_journal S m]
      simp [shapes, he]
    | some e =>
      cases hS : S m with
      | false =>
        rw [runOn_succ_skip (fun _ _ => hS), runOn_journal S m]
        simp [shapes, hS]
      | true =>
        rw [runOn_succ_apply he hS, applyEvent_journal, runOn_journal S m, runOn_generation]
        simp [shapes, hS, he]

theorem runOn_journal_length (S : Nat → Bool) (m : Nat) :
    (runOn M0 s0 es S m).k.J.length = s0.k.J.length + (shapes es S s0.k.η m).length := by
  have := congrArg List.length (runOn_journal (M0 := M0) (s0 := s0) (es := es) S m)
  simpa using this

/-! ## Two runs, one on a subset of the other's events -/

/-- For each record of the run on `S` below `m`, whether its event is in `T`. -/
def keptMask (es : List (Event W X U E C)) (S T : Nat → Bool) (η : Nat) : Nat → List Bool
  | 0 => []
  | m + 1 => keptMask es S T η m ++
      (if S m then (((es[m]?).map (Event.shape η)).getD []).map (fun _ => T m) else [])

theorem length_keptMask (S T : Nat → Bool) (η : Nat) :
    ∀ m, (keptMask es S T η m).length = (shapes es S η m).length
  | 0 => rfl
  | m + 1 => by
    simp only [keptMask, shapes, List.length_append, length_keptMask S T η m]
    split <;> simp

/-- The records of the run on `T ⊆ S` are those of the run on `S` that the mask keeps. -/
theorem keepOn_shapes {S T : Nat → Bool} (η : Nat) :
    ∀ m, (∀ i < m, T i = true → S i = true) → keepOn (shapes es S η m) (keptMask es S T η m) = shapes es T η m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [shapes, keptMask]
    rw [keepOn_append' _ _ _ _ (length_keptMask S T η m).symm,
      keepOn_shapes η m (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    congr 1
    cases hT : T m with
    | true =>
      rw [h m (Nat.lt_succ_self m) hT]
      simp only [if_true]
      rw [map_const_replicate, keepOn_replicate_true]
    | false =>
      cases hS : S m with
      | false => rfl
      | true =>
        simp only [if_true, Bool.false_eq_true, if_false]
        rw [map_const_replicate, keepOn_replicate_false]

/-- The records the mask leaves out are those of events of `S` not in `T`. -/
theorem mem_keepOn_dropped {S T : Nat → Bool} (η : Nat) :
    ∀ m (r : Record U E C), r ∈ keepOn (shapes es S η m) ((keptMask es S T η m).map not) →
      ∃ i < m, S i = true ∧ T i = false ∧ ∃ e, es[i]? = some e ∧ r ∈ e.shape η
  | 0, _, h => by simp [shapes, keepOn] at h
  | m + 1, r, h => by
    simp only [shapes, keptMask, List.map_append] at h
    rw [keepOn_append' _ _ _ _ (by simp [length_keptMask])] at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, hi, h1⟩ := mem_keepOn_dropped η m r h
      exact ⟨i, Nat.lt_succ_of_lt hi, h1⟩
    · cases hS : S m with
      | false => simp [hS, keepOn] at h
      | true =>
        cases hT : T m with
        | true =>
          simp only [hS, hT, if_true] at h
          rw [map_const_replicate, map_replicate, Bool.not_true, keepOn_replicate_false] at h
          cases h
        | false =>
          simp only [hS, hT, if_true] at h
          cases he : es[m]? with
          | none => simp [he, keepOn] at h
          | some e =>
            simp only [he, Option.map_some, Option.getD_some] at h
            rw [map_const_replicate, map_replicate, Bool.not_false, keepOn_replicate_true] at h
            exact ⟨m, Nat.lt_succ_self m, hS, hT, e, he, h⟩

end Run

end Entelia.Distributed
