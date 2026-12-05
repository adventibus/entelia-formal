/-
  Entelia EM — Proofs: provenance of references, E-D3 and E-T3 provenance (stage E-L4)
-/

import Entelia.Execution.Proofs.Valid

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem idPath_exec_alloc {g i : Nat} {c : U} {g' i' n' : Nat} :
    ∀ {n : Nat} {ι : Ids U E} {w : List (TStep U E C)},
      (idPath g i n ι w).exec c = some (.alloc g' i' n') →
      ι.exec c = some (.alloc g' i' n') ∨
        (g' = g ∧ i' = i ∧ n ≤ n' ∧ ∃ a v e σ, w[n' - n]? = some (TStep.spawn a c v e σ))
  | _, _, [], h => Or.inl h
  | n, ι, t :: w, h => by
    simp only [idPath] at h
    rcases idPath_exec_alloc h with h1 | ⟨rfl, rfl, hn, a, v, e, σ, hw⟩
    · cases t with
      | spawn a b v e σ =>
        simp only [idStep, upd] at h1
        split at h1
        · next hcb =>
          subst hcb; cases h1
          exact Or.inr ⟨rfl, rfl, Nat.le_refl _, a, v, e, σ, by simp⟩
        · exact Or.inl h1
      | rede b =>
        simp only [idStep, upd] at h1
        split at h1
        · simp at h1
        · exact Or.inl h1
      | comp => exact Or.inl h1
      | write => exact Or.inl h1
      | read => exact Or.inl h1
      | dup => exact Or.inl h1
      | xfer => exact Or.inl h1
      | redc => exact Or.inl h1
    · refine Or.inr ⟨rfl, rfl, by omega, a, v, e, σ, ?_⟩
      rw [show n' - n = (n' - (n + 1)) + 1 by omega]; simpa using hw

theorem idPath_chan_alloc {g i : Nat} {f : E} {g' i' n' : Nat} :
    ∀ {n : Nat} {ι : Ids U E} {w : List (TStep U E C)},
      (idPath g i n ι w).chan f = some (.alloc g' i' n') →
      ι.chan f = some (.alloc g' i' n') ∨
        (g' = g ∧ i' = i ∧ n ≤ n' ∧
          ((∃ a c v σ, w[n' - n]? = some (TStep.spawn a c v f σ)) ∨
           (∃ a c q σ, w[n' - n]? = some (TStep.dup a c q f σ))))
  | _, _, [], h => Or.inl h
  | n, ι, t :: w, h => by
    simp only [idPath] at h
    rcases idPath_chan_alloc h with h1 | ⟨rfl, rfl, hn, hw⟩
    · cases t with
      | spawn a b v e σ =>
        simp only [idStep, upd] at h1
        split at h1
        · next hfe =>
          subst hfe; cases h1
          exact Or.inr ⟨rfl, rfl, Nat.le_refl _, Or.inl ⟨a, b, v, σ, by simp⟩⟩
        · exact Or.inl h1
      | dup a b q e σ =>
        simp only [idStep, upd] at h1
        split at h1
        · next hfe =>
          subst hfe; cases h1
          exact Or.inr ⟨rfl, rfl, Nat.le_refl _, Or.inr ⟨a, b, q, σ, by simp⟩⟩
        · exact Or.inl h1
      | redc e =>
        simp only [idStep, upd] at h1
        split at h1
        · simp at h1
        · exact Or.inl h1
      | comp => exact Or.inl h1
      | write => exact Or.inl h1
      | read => exact Or.inl h1
      | xfer => exact Or.inl h1
      | rede => exact Or.inl h1
    · refine Or.inr ⟨rfl, rfl, by omega, ?_⟩
      rw [show n' - n = (n' - (n + 1)) + 1 by omega]; simpa using hw

theorem idsFrom_exec_alloc {c : U} {g' i' n' : Nat} :
    ∀ {i : Nat} {ι : Ids U E} {J : List (Record U E C)},
      (idsFrom i ι J).exec c = some (.alloc g' i' n') →
      ι.exec c = some (.alloc g' i' n') ∨
        (i ≤ i' ∧ ∃ j, J[i' - i]? = some j ∧ j.gen = g' ∧
          ∃ a v e σ, j.steps[n' - 1]? = some (TStep.spawn a c v e σ))
  | _, _, [], h => Or.inl h
  | i, ι, j :: J, h => by
    simp only [idsFrom] at h
    rcases idsFrom_exec_alloc h with h1 | ⟨hi, j', hj', hg, hs⟩
    · rcases idPath_exec_alloc h1 with h2 | ⟨rfl, rfl, _, hs⟩
      · exact Or.inl h2
      · exact Or.inr ⟨Nat.le_refl _, j, by simp, rfl, hs⟩
    · refine Or.inr ⟨by omega, j', ?_, hg, hs⟩
      rw [show i' - i = (i' - (i + 1)) + 1 by omega]; simpa using hj'

theorem idsFrom_chan_alloc {f : E} {g' i' n' : Nat} :
    ∀ {i : Nat} {ι : Ids U E} {J : List (Record U E C)},
      (idsFrom i ι J).chan f = some (.alloc g' i' n') →
      ι.chan f = some (.alloc g' i' n') ∨
        (i ≤ i' ∧ ∃ j, J[i' - i]? = some j ∧ j.gen = g' ∧
          ((∃ a c v σ, j.steps[n' - 1]? = some (TStep.spawn a c v f σ)) ∨
           (∃ a c q σ, j.steps[n' - 1]? = some (TStep.dup a c q f σ))))
  | _, _, [], h => Or.inl h
  | i, ι, j :: J, h => by
    simp only [idsFrom] at h
    rcases idsFrom_chan_alloc h with h1 | ⟨hi, j', hj', hg, hs⟩
    · rcases idPath_chan_alloc h1 with h2 | ⟨rfl, rfl, _, hs⟩
      · exact Or.inl h2
      · exact Or.inr ⟨Nat.le_refl _, j, by simp, rfl, hs⟩
    · refine Or.inr ⟨by omega, j', ?_, hg, hs⟩
      rw [show i' - i = (i' - (i + 1)) + 1 by omega]; simpa using hj'

theorem ids_exec_alloc {J : List (Record U E C)} {c : U} {g i n : Nat}
    (h : (ids M0 J).exec c = some (.alloc g i n)) :
    ∃ j, J[i - 1]? = some j ∧ j.gen = g ∧
      ∃ a v e σ, j.steps[n - 1]? = some (TStep.spawn a c v e σ) := by
  rcases idsFrom_exec_alloc h with h1 | ⟨_, hj⟩
  · simp only [ids0] at h1; split at h1 <;> simp at h1
  · exact hj

theorem ids_chan_alloc {J : List (Record U E C)} {f : E} {g i n : Nat}
    (h : (ids M0 J).chan f = some (.alloc g i n)) :
    ∃ j, J[i - 1]? = some j ∧ j.gen = g ∧
      ((∃ a c v σ, j.steps[n - 1]? = some (TStep.spawn a c v f σ)) ∨
       (∃ a c q σ, j.steps[n - 1]? = some (TStep.dup a c q f σ))) := by
  rcases idsFrom_chan_alloc h with h1 | ⟨_, hj⟩
  · simp only [ids0] at h1; split at h1 <;> simp at h1
  · exact hj

/-- E-D3 (reference safety). -/
theorem e_D3 : E_D3 ℓ M0 := by
  intro _ k hk
  exact ⟨fun c g i n h => ids_exec_alloc h, fun f g i n h => ids_chan_alloc h,
    fun k' hs i j j' hj hj' hg => a_D3_stable hk hs i j j' hj hj' hg⟩

theorem idPath_exec_gen {g i : Nat} {c a0 : U} :
    ∀ {n : Nat} {ι : Ids U E} {w : List (TStep U E C)},
      (idPath g i n ι w).exec c = some (.gen a0) → ι.exec c = some (.gen a0)
  | _, _, [], h => h
  | n, ι, t :: w, h => by
    have h1 := idPath_exec_gen (w := w) h
    cases t with
    | spawn a b v e σ =>
      simp only [idStep, upd] at h1; split at h1
      · cases h1
      · exact h1
    | rede b =>
      simp only [idStep, upd] at h1; split at h1
      · cases h1
      · exact h1
    | comp => exact h1
    | write => exact h1
    | read => exact h1
    | dup => exact h1
    | xfer => exact h1
    | redc => exact h1

theorem idsFrom_exec_gen {c a0 : U} :
    ∀ {i : Nat} {ι : Ids U E} {J : List (Record U E C)},
      (idsFrom i ι J).exec c = some (.gen a0) → ι.exec c = some (.gen a0)
  | _, _, [], h => h
  | _, _, _ :: _, h => idPath_exec_gen (idsFrom_exec_gen h)

/-- Commits and restores keep the journal legal, replaying to the state, with generations
    bounded; no validity of `M0` is needed. -/
theorem reach_hist {k : EState U E C} (hk : Reach ℓ M0 k) :
    LegalHistory ℓ M0 k.J ∧ replay M0 k.J = k.M ∧ ∀ j ∈ k.J, j.gen ≤ k.η := by
  unfold Reach at hk
  suffices h : ∀ k1 k2 : EState U E C, (em ℓ M0).Steps k1 k2 →
      (LegalHistory ℓ M0 k1.J ∧ replay M0 k1.J = k1.M ∧ ∀ j ∈ k1.J, j.gen ≤ k1.η) →
      LegalHistory ℓ M0 k2.J ∧ replay M0 k2.J = k2.M ∧ ∀ j ∈ k2.J, j.gen ≤ k2.η from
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
        refine legalFrom_append_single _ hJ (Nat.zero_le _) hg (decl_commit hex.1) ⟨a, Or.inl hex.1, ?_, hcre⟩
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

theorem legalFrom_dom :
    ∀ {M : RawState4 U E C} {ι : Ids U E} {i g : Nat} {J : List (Record U E C)},
      LegalFrom ℓ M ι i g J → IdOK M ι → Bound i 1 ι → IdOK (replayFrom M J) (idsFrom i ι J)
  | _, _, _, _, [], _, hok, _ => hok
  | _, _, i, _, j :: _, ⟨_, _, ⟨_, _, hw, _⟩, hrest⟩, hok, hb => by
    simp only [replayFrom, idsFrom]
    exact legalFrom_dom hrest (idOK_path (execPath_legalPath hw) hok hb) (bound_idPath j.steps hb)

theorem idOK_ids0' : IdOK M0 (ids0 M0) := by
  refine ⟨fun a => ?_, fun a b c ha hb => ?_, fun e => ?_, fun e f r he hf => ?_⟩
  · simp [ids0]
  · simp only [ids0] at ha hb; split at ha <;> split at hb <;> simp_all
    rw [← hb] at ha; cases ha; rfl
  · simp [ids0]
  · simp only [ids0] at he hf; split at he <;> split at hf <;> simp_all
    rw [← hf] at he; cases he; rfl

/-- E-T3 (provenance). -/
theorem a_T3_prov : A_T3_prov ℓ M0 := by
  intro k hk c hc
  obtain ⟨hJ, hr, _⟩ := reach_hist hk
  have hok := legalFrom_dom hJ idOK_ids0' bound_ids0
  have hc' : c ∈ (replay M0 k.J).2.dom := by rw [hr]; exact hc
  obtain ⟨r, hrc⟩ := Option.isSome_iff_exists.1 ((hok.1 c).2 hc')
  cases r with
  | gen a0 =>
    left
    have h0 := idsFrom_exec_gen (i := 1) (J := k.J) hrc
    simp only [ids0] at h0
    split at h0
    · next hm => cases h0; exact ⟨c, hrc, rfl, hm⟩
    · simp at h0
  | alloc g i n =>
    right
    obtain ⟨j, hj, hg, a, v, e, σ, hs⟩ := ids_exec_alloc hrc
    exact ⟨g, i, n, j, hrc, hj, hg, a, v, e, σ, hs⟩

end Entelia.Execution
