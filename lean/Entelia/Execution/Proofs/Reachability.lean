/-
  Entelia Atomic Execution Model — Proofs: initial validity, refinement of commits, inheritance by
  restriction, and the generation part of identity safety (stage theorem proofs)
-/

import Entelia.Execution.Proofs.Commit

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem executionPath_legalPath {a : U} :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ a M w → LegalPath ℓ M w
  | _, [], _ => trivial
  | _, _ :: _, ⟨hl, _, hw⟩ => ⟨hl, executionPath_legalPath hw⟩

/-- A commit or an empty commit appends one record of the current generation and keeps the
    generation; otherwise the step is a restore. -/
theorem emStep_append_or_restore {k k' : EMState U E C} (h : EMStep ℓ M0 k k') :
    (∃ r : Record U E C, k'.J = k.J ++ [r] ∧ r.generation = k.η ∧ k'.η = k.η) ∨
      (∃ i, Restore M0 k i k') := by
  rcases h with ⟨a, w, cre, _, _, hJ, hη⟩ | ⟨a, V, cre, _, _, _, hJ, hη⟩ | hr
  · exact Or.inl ⟨_, hJ, rfl, hη⟩
  · exact Or.inl ⟨_, hJ, rfl, hη⟩
  · exact Or.inr hr

/-- Refinement of commits (refinement). -/
theorem commit_refines_m5 : CommitRefinesM5 ℓ M0 := by
  intro k k' a w ⟨_, ⟨_, hw, hM⟩, _⟩
  rw [hM]; exact legalPath_steps (executionPath_legalPath hw)

/-- Inheritance by restriction (restriction). -/
theorem restriction_reachable : RestrictionReachable ℓ M0 := by
  intro R hR k hk
  unfold EMReachable
  suffices h : ∀ s t, (StateMachine.mk R).Steps s t → (em ℓ M0).Steps s t from h _ _ hk
  intro s t hst
  induction hst with
  | refl => exact .refl _
  | step hs _ ih =>
    obtain ⟨a, w, hc⟩ := hR _ _ hs
    exact .step (Or.inl ⟨a, w, hc⟩) ih

/-- Initial validity. -/
theorem initial_validity : InitialValidity ℓ M0 := by
  intro hv
  refine ⟨hv, trivial, rfl, fun _ h => absurd h List.not_mem_nil, ?_, ?_, ?_, ?_⟩
  · intro a; simp [identities, identitiesFrom, initialIdentities, init]
  · intro a b c ha hb
    simp only [identities, identitiesFrom, initialIdentities, init] at ha hb
    split at ha <;> split at hb <;> simp_all
    rw [← hb] at ha; cases ha; rfl
  · intro e; simp [identities, identitiesFrom, initialIdentities, init]
  · intro e f r he hf
    simp only [identities, identitiesFrom, initialIdentities, init] at he hf
    split at he <;> split at hf <;> simp_all
    rw [← hf] at he; cases he; rfl

/-- Every record of a reachable state has a generation at most the current one. -/
theorem reach_generation_le {k : EMState U E C} (hk : EMReachable ℓ M0 k) : ∀ j ∈ k.J, j.generation ≤ k.η := by
  unfold EMReachable at hk
  suffices h : ∀ k k' : EMState U E C, (em ℓ M0).Steps k k' →
      (∀ j ∈ k.J, j.generation ≤ k.η) → ∀ j ∈ k'.J, j.generation ≤ k'.η from
    h _ _ hk (fun _ h => absurd h List.not_mem_nil)
  intro k k' hs
  induction hs with
  | refl => exact id
  | step hst _ ih =>
    intro hg; apply ih
    rcases emStep_append_or_restore hst with ⟨r, hJ, hr, hη⟩ | ⟨i, _, rfl⟩
    · rw [hJ, hη]; intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · exact hg j hj
      · simp at hj; rw [hj, hr]; exact Nat.le_refl _
    · intro j hj; exact Nat.le_succ_of_le (hg j (List.mem_of_mem_take hj))

/-- Along a run, a record at index `i` either survives or is replaced only by records of a
    strictly later generation. -/
theorem steps_record_stable {k : EMState U E C} (hg : ∀ j ∈ k.J, j.generation ≤ k.η) :
    ∀ {k' : EMState U E C}, (em ℓ M0).Steps k k' →
      k.η ≤ k'.η ∧ (∀ j ∈ k'.J, j.generation ≤ k'.η) ∧
      ∀ (i : Nat) (j : Record U E C), k.J[i]? = some j →
        k'.J[i]? = some j ∨ (j.generation < k'.η ∧ ∀ j', k'.J[i]? = some j' → j.generation < j'.generation) := by
  intro k' hs
  -- reverse induction: extend the invariant one step at the end
  have key : ∀ k1 k2 : EMState U E C, (em ℓ M0).Steps k k1 → EMStep ℓ M0 k1 k2 →
      (k.η ≤ k1.η ∧ (∀ j ∈ k1.J, j.generation ≤ k1.η) ∧
        ∀ (i : Nat) (j : Record U E C), k.J[i]? = some j →
          k1.J[i]? = some j ∨ (j.generation < k1.η ∧ ∀ j', k1.J[i]? = some j' → j.generation < j'.generation)) →
      (k.η ≤ k2.η ∧ (∀ j ∈ k2.J, j.generation ≤ k2.η) ∧
        ∀ (i : Nat) (j : Record U E C), k.J[i]? = some j →
          k2.J[i]? = some j ∨ (j.generation < k2.η ∧ ∀ j', k2.J[i]? = some j' → j.generation < j'.generation)) := by
    intro k1 k2 _ hst ⟨hη, hg1, hi⟩
    rcases emStep_append_or_restore hst with ⟨r, hJ, hr, hη2⟩ | ⟨m, hm, rfl⟩
    · rw [hJ, hη2]
      refine ⟨hη, fun j hj => ?_, fun i j hj => ?_⟩
      · rcases List.mem_append.1 hj with hj | hj
        · exact hg1 j hj
        · simp at hj; rw [hj, hr]; exact Nat.le_refl _
      · rcases hi i j hj with h | ⟨hlt, hgt⟩
        · left; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
        · right; refine ⟨hlt, fun j' hj' => ?_⟩
          by_cases hil : i < k1.J.length
          · rw [List.getElem?_append_left hil] at hj'; exact hgt j' hj'
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hil)] at hj'
            rcases Nat.eq_zero_or_pos (i - k1.J.length) with h0 | h0
            · rw [h0] at hj'; simp at hj'; rw [← hj', hr]; exact hlt
            · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
              rw [hn] at hj'; simp at hj'
    · refine ⟨Nat.le_succ_of_le hη, fun j hj => Nat.le_succ_of_le (hg1 j (List.mem_of_mem_take hj)),
        fun i j hj => ?_⟩
      simp only [List.getElem?_take]
      rcases hi i j hj with h | ⟨hlt, hgt⟩
      · by_cases him : i < m
        · left; simp [him, h]
        · right
          refine ⟨Nat.lt_succ_of_le (hg1 j (List.mem_of_getElem? h)), fun j' hj' => ?_⟩
          simp [him] at hj'
      · right
        refine ⟨Nat.lt_succ_of_lt hlt, fun j' hj' => ?_⟩
        by_cases him : i < m
        · simp [him] at hj'; exact hgt j' hj'
        · simp [him] at hj'
  -- forward induction on `Steps`, generalizing the start
  suffices h : ∀ k1 k2 : EMState U E C, (em ℓ M0).Steps k1 k2 →
      ∀ k0, (em ℓ M0).Steps k0 k1 → k0 = k →
      (k.η ≤ k1.η ∧ (∀ j ∈ k1.J, j.generation ≤ k1.η) ∧
        ∀ (i : Nat) (j : Record U E C), k.J[i]? = some j →
          k1.J[i]? = some j ∨ (j.generation < k1.η ∧ ∀ j', k1.J[i]? = some j' → j.generation < j'.generation)) →
      (k.η ≤ k2.η ∧ (∀ j ∈ k2.J, j.generation ≤ k2.η) ∧
        ∀ (i : Nat) (j : Record U E C), k.J[i]? = some j →
          k2.J[i]? = some j ∨ (j.generation < k2.η ∧ ∀ j', k2.J[i]? = some j' → j.generation < j'.generation)) from
    h k k' hs k (.refl _) rfl ⟨Nat.le_refl _, hg, fun _ _ h => Or.inl h⟩
  intro k1 k2 hs12
  induction hs12 with
  | refl => intro _ _ _ h; exact h
  | step hst _ ih =>
    intro k0 h01 h0 hinv
    subst h0
    exact ih k0 (h01.trans (.single hst)) rfl (key _ _ h01 hst hinv)

/-- Identity safety, third part: an index and a generation determine the record along a run. -/
theorem record_determined_by_generation {k k' : EMState U E C} (hk : EMReachable ℓ M0 k) (hs : (em ℓ M0).Steps k k')
    (i : Nat) (j j' : Record U E C) (hj : k.J[i]? = some j) (hj' : k'.J[i]? = some j')
    (hgen : j.generation = j'.generation) : j = j' := by
  rcases (steps_record_stable (reach_generation_le hk) hs).2.2 i j hj with h | ⟨_, hgt⟩
  · rw [hj'] at h; cases h; rfl
  · exact absurd hgen (Nat.ne_of_lt (hgt j' hj'))

end Entelia.Execution
