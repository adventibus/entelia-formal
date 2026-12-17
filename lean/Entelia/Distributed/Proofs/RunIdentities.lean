/-
  Entelia Distributed Execution Model — Proofs: identities and arrivals of two runs (`spec/distributed.md`:
  locality of transitions and distributed executions)

  The journal of the run on the events a target knows keeps some records of the journal of the
  run on all of them. A channel allocated by a kept record has, in the shorter journal, the
  allocation index of that record there; arrivals split into the kept records' and the others'.
-/

import Entelia.Distributed.Proofs.RunJournal
import Entelia.Execution.Proofs.Commit
import Entelia.Execution.Proofs.IdentityOccurrence

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-! ## Counting kept records -/

theorem countTrue_take_max (b : List Bool) (x y : Nat) :
    countTrue (b.take (max x y)) = max (countTrue (b.take x)) (countTrue (b.take y)) := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (countTrue_take_mono b h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (countTrue_take_mono b h)]

theorem countTrue_take_append (b b' : List Bool) {k : Nat} (hk : k ≤ b.length) :
    countTrue ((b ++ b').take k) = countTrue (b.take k) := by
  rw [List.take_append_of_le_length hk]

theorem countTrue_take_length : ∀ b : List Bool, countTrue (b.take b.length) = countTrue b
  | b => by rw [List.take_length]

theorem countTrue_replicate_true : ∀ n, countTrue (List.replicate n true) = n
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, countTrue, countTrue_replicate_true n]

/-! ## Channel identities along one record -/

/-- A record that does not allocate or close `c` keeps its identity. -/
theorem identitiesPath_channel_kept {g i : Nat} {c : E} :
    ∀ {n : Nat} {ι : Identities U E} {w : List (GlobalStep U E C)},
      (∀ t ∈ w, StepChannel t c → ReadsOrWrites t) → (identitiesPath g i n ι w).channel c = ι.channel c
  | _, _, [], _ => rfl
  | n, ι, t :: w, h => by
    simp only [identitiesPath]
    rw [identitiesPath_channel_kept (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    have ht := h t (List.mem_cons_self ..)
    cases t with
    | spawn a b v e σ =>
      have : c ≠ e := fun he => (ht he).elim
      simp [identitiesStep, updateAt, this]
    | duplicate a b q f σ =>
      have : c ≠ f := fun he => (ht (.inr he)).elim
      simp [identitiesStep, updateAt, this]
    | close e =>
      have : c ≠ e := fun he => (ht he).elim
      simp [identitiesStep, updateAt, this]
    | _ => rfl

/-- The allocation indices of a channel along the same record numbered `i` in one journal and
    `i'` in another, related by `F`. -/
theorem allocIndex_identitiesPath {g i i' : Nat} {c : E} {F : Nat → Nat} (hF0 : F 0 = 0) (hF : F i = i') :
    ∀ {n : Nat} {ι ι' : Identities U E} {w : List (GlobalStep U E C)},
      allocIndex (ι'.channel c) = F (allocIndex (ι.channel c)) →
      allocIndex ((identitiesPath g i' n ι' w).channel c) = F (allocIndex ((identitiesPath g i n ι w).channel c))
  | _, _, _, [], h => h
  | n, ι, ι', t :: w, h => by
    simp only [identitiesPath]
    apply allocIndex_identitiesPath hF0 hF
    cases t with
    | spawn a b v e σ =>
      by_cases he : c = e
      · simp [identitiesStep, updateAt, he, allocIndex, hF]
      · simpa [identitiesStep, updateAt, he] using h
    | duplicate a b q f σ =>
      by_cases he : c = f
      · simp [identitiesStep, updateAt, he, allocIndex, hF]
      · simpa [identitiesStep, updateAt, he] using h
    | close e =>
      by_cases he : c = e
      · simp [identitiesStep, updateAt, he, allocIndex, hF0]
      · simpa [identitiesStep, updateAt, he] using h
    | _ => exact h

/-! ## Arrivals of two journals -/

/-- Arrivals in a journal split into those of the records a mask keeps, which are the arrivals
    of the journal of kept records at the corresponding cut, and those of the others. -/
theorem arrivals_split {JG JI : List (Record U E C)} {b : List Bool} (hlen : JG.length = b.length)
    (hJ : JI.map eraseRecord = keepOn (JG.map eraseRecord) b) {oG oI : Nat} {cre : ExecutorIdentity U}
    {κG κI : E → Option (ChannelIdentity E)} {p : Endpoint E}
    (hcut : countTrue (b.take (max oG (allocIndex (κG p.channel)))) = max oI (allocIndex (κI p.channel))) :
    arrivals JG oG cre κG p =
      arrivals JI oI cre κI p +
        sumOf (fun j : Record U E C => if j.actorIdentity = cre then 0 else writesTo p.dual j.steps)
          ((keepOn (JG.map eraseRecord) (b.map not)).drop
            (countTrue ((b.map not).take (max oG (allocIndex (κG p.channel)))))) := by
  rw [arrivals_eq_sumOf, arrivals_eq_sumOf, ← sumOf_erase, ← drop_map,
    sumOf_drop_keepOn _ _ b _ (by simpa using hlen), ← hJ, hcut, drop_map, sumOf_erase]

/-! ## Executors and declared contexts -/

/-- An identity no step of a record creates or ends is kept by it. -/
theorem identities_append_executor_kept {M0 : RawState4 U E C} (J : List (Record U E C)) (r : Record U E C) {y : U}
    (h : ∀ t ∈ r.steps, ¬ CreatesOrEnds t y) :
    (identities M0 (J ++ [r])).executor y = (identities M0 J).executor y := by
  rw [identities_append_single]; exact identitiesPath_executor_untouched h

/-- The same record, up to read remainders, appended at the same position of journals with the
    same identity of `y`, keeps it the same. -/
theorem identities_append_executor_same {M0 : RawState4 U E C} (J J' : List (Record U E C)) (r r' : Record U E C)
    {y : U} (hr : eraseRecord r = eraseRecord r') (hl : J.length = J'.length)
    (h : (identities M0 J).executor y = (identities M0 J').executor y) :
    (identities M0 (J ++ [r])).executor y = (identities M0 (J' ++ [r'])).executor y := by
  rw [identities_append_single, identities_append_single, hl]
  have hg : (eraseRecord r).generation = (eraseRecord r').generation := by rw [hr]
  have hs : (eraseRecord r).steps = (eraseRecord r').steps := by rw [hr]
  simp only [eraseRecord] at hg hs
  rw [hg, ← identitiesPath_erase, hs, identitiesPath_erase]
  exact identitiesPath_executor_congr h

end Entelia.Distributed
