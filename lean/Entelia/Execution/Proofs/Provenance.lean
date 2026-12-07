/-
  Entelia EM — Proofs: provenance of references, E-D3 and E-T3 provenance (stage E-L4)
-/

import Entelia.Execution.Proofs.Invariant

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem identitiesPath_executor_allocated {g i : Nat} {c : U} {g' i' n' : Nat} :
    ∀ {n : Nat} {ι : Identities U E} {w : List (GlobalStep U E C)},
      (identitiesPath g i n ι w).executor c = some (.allocated g' i' n') →
      ι.executor c = some (.allocated g' i' n') ∨
        (g' = g ∧ i' = i ∧ n ≤ n' ∧ ∃ a v e σ, w[n' - n]? = some (GlobalStep.spawn a c v e σ))
  | _, _, [], h => Or.inl h
  | n, ι, t :: w, h => by
    simp only [identitiesPath] at h
    rcases identitiesPath_executor_allocated h with h1 | ⟨rfl, rfl, hn, a, v, e, σ, hw⟩
    · cases t with
      | spawn a b v e σ =>
        simp only [identitiesStep, updateAt] at h1
        split at h1
        · next hcb =>
          subst hcb; cases h1
          exact Or.inr ⟨rfl, rfl, Nat.le_refl _, a, v, e, σ, by simp⟩
        · exact Or.inl h1
      | terminate b =>
        simp only [identitiesStep, updateAt] at h1
        split at h1
        · simp at h1
        · exact Or.inl h1
      | compute => exact Or.inl h1
      | write => exact Or.inl h1
      | read => exact Or.inl h1
      | duplicate => exact Or.inl h1
      | transfer => exact Or.inl h1
      | close => exact Or.inl h1
    · refine Or.inr ⟨rfl, rfl, by omega, a, v, e, σ, ?_⟩
      rw [show n' - n = (n' - (n + 1)) + 1 by omega]; simpa using hw

theorem identitiesPath_channel_allocated {g i : Nat} {f : E} {g' i' n' : Nat} :
    ∀ {n : Nat} {ι : Identities U E} {w : List (GlobalStep U E C)},
      (identitiesPath g i n ι w).channel f = some (.allocated g' i' n') →
      ι.channel f = some (.allocated g' i' n') ∨
        (g' = g ∧ i' = i ∧ n ≤ n' ∧
          ((∃ a c v σ, w[n' - n]? = some (GlobalStep.spawn a c v f σ)) ∨
           (∃ a c q σ, w[n' - n]? = some (GlobalStep.duplicate a c q f σ))))
  | _, _, [], h => Or.inl h
  | n, ι, t :: w, h => by
    simp only [identitiesPath] at h
    rcases identitiesPath_channel_allocated h with h1 | ⟨rfl, rfl, hn, hw⟩
    · cases t with
      | spawn a b v e σ =>
        simp only [identitiesStep, updateAt] at h1
        split at h1
        · next hfe =>
          subst hfe; cases h1
          exact Or.inr ⟨rfl, rfl, Nat.le_refl _, Or.inl ⟨a, b, v, σ, by simp⟩⟩
        · exact Or.inl h1
      | duplicate a b q e σ =>
        simp only [identitiesStep, updateAt] at h1
        split at h1
        · next hfe =>
          subst hfe; cases h1
          exact Or.inr ⟨rfl, rfl, Nat.le_refl _, Or.inr ⟨a, b, q, σ, by simp⟩⟩
        · exact Or.inl h1
      | close e =>
        simp only [identitiesStep, updateAt] at h1
        split at h1
        · simp at h1
        · exact Or.inl h1
      | compute => exact Or.inl h1
      | write => exact Or.inl h1
      | read => exact Or.inl h1
      | transfer => exact Or.inl h1
      | terminate => exact Or.inl h1
    · refine Or.inr ⟨rfl, rfl, by omega, ?_⟩
      rw [show n' - n = (n' - (n + 1)) + 1 by omega]; simpa using hw

theorem identitiesFrom_executor_allocated {c : U} {g' i' n' : Nat} :
    ∀ {i : Nat} {ι : Identities U E} {J : List (Record U E C)},
      (identitiesFrom i ι J).executor c = some (.allocated g' i' n') →
      ι.executor c = some (.allocated g' i' n') ∨
        (i ≤ i' ∧ ∃ j, J[i' - i]? = some j ∧ j.generation = g' ∧
          ∃ a v e σ, j.steps[n' - 1]? = some (GlobalStep.spawn a c v e σ))
  | _, _, [], h => Or.inl h
  | i, ι, j :: J, h => by
    simp only [identitiesFrom] at h
    rcases identitiesFrom_executor_allocated h with h1 | ⟨hi, j', hj', hg, hs⟩
    · rcases identitiesPath_executor_allocated h1 with h2 | ⟨rfl, rfl, _, hs⟩
      · exact Or.inl h2
      · exact Or.inr ⟨Nat.le_refl _, j, by simp, rfl, hs⟩
    · refine Or.inr ⟨by omega, j', ?_, hg, hs⟩
      rw [show i' - i = (i' - (i + 1)) + 1 by omega]; simpa using hj'

theorem identitiesFrom_channel_allocated {f : E} {g' i' n' : Nat} :
    ∀ {i : Nat} {ι : Identities U E} {J : List (Record U E C)},
      (identitiesFrom i ι J).channel f = some (.allocated g' i' n') →
      ι.channel f = some (.allocated g' i' n') ∨
        (i ≤ i' ∧ ∃ j, J[i' - i]? = some j ∧ j.generation = g' ∧
          ((∃ a c v σ, j.steps[n' - 1]? = some (GlobalStep.spawn a c v f σ)) ∨
           (∃ a c q σ, j.steps[n' - 1]? = some (GlobalStep.duplicate a c q f σ))))
  | _, _, [], h => Or.inl h
  | i, ι, j :: J, h => by
    simp only [identitiesFrom] at h
    rcases identitiesFrom_channel_allocated h with h1 | ⟨hi, j', hj', hg, hs⟩
    · rcases identitiesPath_channel_allocated h1 with h2 | ⟨rfl, rfl, _, hs⟩
      · exact Or.inl h2
      · exact Or.inr ⟨Nat.le_refl _, j, by simp, rfl, hs⟩
    · refine Or.inr ⟨by omega, j', ?_, hg, hs⟩
      rw [show i' - i = (i' - (i + 1)) + 1 by omega]; simpa using hj'

theorem identities_executor_allocated {J : List (Record U E C)} {c : U} {g i n : Nat}
    (h : (identities M0 J).executor c = some (.allocated g i n)) :
    ∃ j, J[i - 1]? = some j ∧ j.generation = g ∧
      ∃ a v e σ, j.steps[n - 1]? = some (GlobalStep.spawn a c v e σ) := by
  rcases identitiesFrom_executor_allocated h with h1 | ⟨_, hj⟩
  · simp only [initialIdentities] at h1; split at h1 <;> simp at h1
  · exact hj

theorem identities_channel_allocated {J : List (Record U E C)} {f : E} {g i n : Nat}
    (h : (identities M0 J).channel f = some (.allocated g i n)) :
    ∃ j, J[i - 1]? = some j ∧ j.generation = g ∧
      ((∃ a c v σ, j.steps[n - 1]? = some (GlobalStep.spawn a c v f σ)) ∨
       (∃ a c q σ, j.steps[n - 1]? = some (GlobalStep.duplicate a c q f σ))) := by
  rcases identitiesFrom_channel_allocated h with h1 | ⟨_, hj⟩
  · simp only [initialIdentities] at h1; split at h1 <;> simp at h1
  · exact hj

/-- E-D3 (reference safety). -/
theorem identity_safety : IdentitySafety ℓ M0 := by
  intro _ k hk
  exact ⟨fun c g i n h => identities_executor_allocated h, fun f g i n h => identities_channel_allocated h,
    fun k' hs i j j' hj hj' hg => record_determined_by_generation hk hs i j j' hj hj' hg⟩

theorem identitiesPath_executor_initial {g i : Nat} {c a0 : U} :
    ∀ {n : Nat} {ι : Identities U E} {w : List (GlobalStep U E C)},
      (identitiesPath g i n ι w).executor c = some (.initial a0) → ι.executor c = some (.initial a0)
  | _, _, [], h => h
  | n, ι, t :: w, h => by
    have h1 := identitiesPath_executor_initial (w := w) h
    cases t with
    | spawn a b v e σ =>
      simp only [identitiesStep, updateAt] at h1; split at h1
      · cases h1
      · exact h1
    | terminate b =>
      simp only [identitiesStep, updateAt] at h1; split at h1
      · cases h1
      · exact h1
    | compute => exact h1
    | write => exact h1
    | read => exact h1
    | duplicate => exact h1
    | transfer => exact h1
    | close => exact h1

theorem identitiesFrom_executor_initial {c a0 : U} :
    ∀ {i : Nat} {ι : Identities U E} {J : List (Record U E C)},
      (identitiesFrom i ι J).executor c = some (.initial a0) → ι.executor c = some (.initial a0)
  | _, _, [], h => h
  | _, _, _ :: _, h => identitiesPath_executor_initial (identitiesFrom_executor_initial h)

/-- Commits and restores keep the journal legal, replaying to the state, with generations
    bounded; no validity of `M0` is needed. -/
theorem reach_legalHistory {k : EMState U E C} (hk : EMReachable ℓ M0 k) :
    LegalHistory ℓ M0 k.J ∧ replay M0 k.J = k.M ∧ ∀ j ∈ k.J, j.generation ≤ k.η := by
  unfold EMReachable at hk
  suffices h : ∀ k1 k2 : EMState U E C, (em ℓ M0).Steps k1 k2 →
      (LegalHistory ℓ M0 k1.J ∧ replay M0 k1.J = k1.M ∧ ∀ j ∈ k1.J, j.generation ≤ k1.η) →
      LegalHistory ℓ M0 k2.J ∧ replay M0 k2.J = k2.M ∧ ∀ j ∈ k2.J, j.generation ≤ k2.η from
    h _ _ hk ⟨trivial, rfl, fun _ h => absurd h List.not_mem_nil⟩
  intro k1 k2 hs
  induction hs with
  | refl => exact id
  | step hst _ ih =>
    intro ⟨hJ, hr, hg⟩; apply ih
    have hr' : replayFrom M0 _ = _ := hr
    rcases hst with ⟨a, w, cre, hex, hcre, hJ', hη⟩ | ⟨a, V, cre, ha, hcre, hM, hJ', hη⟩ |
        ⟨m, hm, rfl⟩
    · have hM := hex.2.2
      refine ⟨?_, ?_, ?_⟩
      · rw [hJ']
        refine legalFrom_append_single _ hJ (Nat.zero_le _) hg (declaredContext_commit hex.1) ⟨a, Or.inl hex.1, ?_, hcre⟩
        simp only [hr']; exact hex.2.1
      · rw [hJ', replay, replayFrom_append_single, ← replay, hr, hM]
      · rw [hJ', hη]; intro j hj
        rcases List.mem_append.1 hj with hj | hj
        · exact hg j hj
        · simp at hj; rw [hj]; exact Nat.le_refl _
    · refine ⟨?_, ?_, ?_⟩
      · rw [hJ']
        refine legalFrom_append_single _ hJ (Nat.zero_le _) hg rfl ⟨a, ?_, trivial, hcre⟩
        exact Or.inr (by simp only [hr']; exact ha)
      · rw [hJ', replay, replayFrom_append_single, ← replay, hr, hM]; rfl
      · rw [hJ', hη]; intro j hj
        rcases List.mem_append.1 hj with hj | hj
        · exact hg j hj
        · simp at hj; rw [hj]; exact Nat.le_refl _
    · exact ⟨legalFrom_take m hJ, rfl,
        fun j hj => Nat.le_succ_of_le (hg j (List.mem_of_mem_take hj))⟩

theorem legalFrom_identitiesValid :
    ∀ {M : RawState4 U E C} {ι : Identities U E} {i g : Nat} {J : List (Record U E C)},
      LegalFrom ℓ M ι i g J → IdentitiesValid M ι → AllocatedBefore i 1 ι → IdentitiesValid (replayFrom M J) (identitiesFrom i ι J)
  | _, _, _, _, [], _, hok, _ => hok
  | _, _, i, _, j :: _, ⟨_, _, ⟨_, _, hw, _⟩, hrest⟩, hok, hb => by
    simp only [replayFrom, identitiesFrom]
    exact legalFrom_identitiesValid hrest (identitiesValid_path (executionPath_legalPath hw) hok hb) (allocatedBefore_identitiesPath j.steps hb)

theorem identitiesValid_initial : IdentitiesValid M0 (initialIdentities M0) := by
  refine ⟨fun a => ?_, fun a b c ha hb => ?_, fun e => ?_, fun e f r he hf => ?_⟩
  · simp [initialIdentities]
  · simp only [initialIdentities] at ha hb; split at ha <;> split at hb <;> simp_all
    rw [← hb] at ha; cases ha; rfl
  · simp [initialIdentities]
  · simp only [initialIdentities] at he hf; split at he <;> split at hf <;> simp_all
    rw [← hf] at he; cases he; rfl

/-- E-T3 (provenance). -/
theorem executor_provenance : ExecutorProvenance ℓ M0 := by
  intro k hk c hc
  obtain ⟨hJ, hr, _⟩ := reach_legalHistory hk
  have hok := legalFrom_identitiesValid hJ identitiesValid_initial allocatedBefore_initialIdentities
  have hc' : c ∈ (replay M0 k.J).2.dom := by rw [hr]; exact hc
  obtain ⟨r, hrc⟩ := Option.isSome_iff_exists.1 ((hok.1 c).2 hc')
  cases r with
  | initial a0 =>
    left
    have h0 := identitiesFrom_executor_initial (i := 1) (J := k.J) hrc
    simp only [initialIdentities] at h0
    split at h0
    · next hm => cases h0; exact ⟨c, hrc, rfl, hm⟩
    · simp at h0
  | allocated g i n =>
    right
    obtain ⟨j, hj, hg, a, v, e, σ, hs⟩ := identities_executor_allocated hrc
    exact ⟨g, i, n, j, hrc, hj, hg, a, v, e, σ, hs⟩

end Entelia.Execution
