/-
  Entelia EM — Proofs: Worker semantics (`spec/execution.md` E12.5): E-SP, E-X1, E-X2, E-B.
-/

import Entelia.Execution.Proofs.Prov
import Entelia.Execution.Worker

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-! ## Journal lemmas -/

theorem lastDecl_append (cre : Cre U) (J : List (Record U E C)) (r : Record U E C) :
    lastDecl cre (J ++ [r]) = if r.cre = cre then r.decl else lastDecl cre J := by
  unfold lastDecl; rw [List.foldl_append]; rfl

/-- An empty commit keeps the identities. -/
theorem ids_empty {k k' : EState U E C} {a : U} {V : LocalView E C}
    (h : CommitEmpty M0 k a V k') : ids M0 k'.J = ids M0 k.J := by
  obtain ⟨cre, _, _, _, hJ, _⟩ := h
  rw [hJ, ids_append_single]; rfl

/-- The identity of a live executor is unique in a valid state. -/
theorem cre_ne {k : EState U E C} (hV : ValidE ℓ M0 k) {a b : U} {ca cb : Cre U}
    (ha : (ids M0 k.J).exec a = some ca) (hb : (ids M0 k.J).exec b = some cb) (hab : b ≠ a) :
    ca ≠ cb := by
  intro h; subst h; exact hab (hV.2.2.2.2.2.1 b a ca hb ha)

theorem dom_of_ids {k : EState U E C} (hV : ValidE ℓ M0 k) {a : U} {c : Cre U}
    (h : (ids M0 k.J).exec a = some c) : a ∈ k.M.2.dom :=
  (hV.2.2.2.2.1 a).1 (by rw [h]; rfl)

/-! ## E-SP -/

theorem e_SP1 : E_SP1 ℓ M0 := by
  intro k k'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem e_SP2 : E_SP2 ℓ M0 := by
  intro k k' a V h
  have hids := ids_empty h
  obtain ⟨cre, ha, hcre, hM, hJ, hη⟩ := h
  have hrep : replay M0 k'.J = replay M0 k.J := by
    rw [hJ, replay, replayFrom_append_single]; rfl
  refine ⟨hM, hη, hrep, hids, fun ⟨hv, hL, hr, hg, h1, h2, h3, h4⟩ => ?_⟩
  have hr' : replayFrom M0 k.J = k.M := hr
  refine ⟨hM ▸ hv, ?_, by rw [hrep, hr, hM], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ]
    refine legalFrom_append_single _ hL (Nat.zero_le _) hg rfl ⟨a, ?_, trivial, hcre⟩
    exact Or.inr (by simp only [hr']; exact ha)
  · rw [hJ, hη]; intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · exact hg j hj
    · simp at hj; rw [hj]; exact Nat.le_refl _
  · rw [hids, hM]; exact h1
  · rw [hids]; exact h2
  · rw [hids, hM]; exact h3
  · rw [hids]; exact h4

/-- Records that are not empty. -/
abbrev nonEmpty (j : Record U E C) : Bool := !j.steps.isEmpty

theorem replayFrom_filter :
    ∀ (M : RawState4 U E C) (J : List (Record U E C)),
      replayFrom M (J.filter nonEmpty) = replayFrom M J
  | _, [] => rfl
  | M, j :: J => by
    by_cases hj : j.steps = []
    · have : nonEmpty j = false := by simp [nonEmpty, hj]
      rw [List.filter_cons_of_neg (by simp [this])]
      simp only [replayFrom, hj, applyPath]; exact replayFrom_filter M J
    · have : nonEmpty j = true := by simp [nonEmpty, hj]
      rw [List.filter_cons_of_pos this]
      simp only [replayFrom]; exact replayFrom_filter _ J

theorem replayFrom_congr :
    ∀ (M : RawState4 U E C) (J J' : List (Record U E C)),
      J.map (·.steps) = J'.map (·.steps) → replayFrom M J = replayFrom M J'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | M, j :: J, j' :: J', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [replayFrom, h.1]; exact replayFrom_congr _ J J' h.2

theorem filter_take {α : Type} (p : α → Bool) :
    ∀ (J : List α) (i : Nat), (J.filter p).take ((J.take i).filter p).length = (J.take i).filter p
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: J, i + 1 => by
    simp only [List.take_succ_cons, List.filter_cons]
    split
    · simp only [List.length_cons, List.take_succ_cons]; rw [filter_take p J i]
    · exact filter_take p J i

theorem steps_of_pairs {J J' : List (Record U E C)}
    (h : J.map (fun j => (j.gen, j.steps)) = J'.map (fun j => (j.gen, j.steps))) :
    J.map (·.steps) = J'.map (·.steps) := by
  have := congrArg (List.map Prod.snd) h
  simpa [List.map_map, Function.comp_def] using this

theorem reach_trans {k1 k2 : EState U E C} (h1 : Reach ℓ M0 k1) (h : EStep ℓ M0 k1 k2) :
    Reach ℓ M0 k2 := StateMachine.Steps.trans h1 (.single h)

theorem reach_of_ne {k : EState U E C} (h : (emNE ℓ M0).Steps (init M0) k) : Reach ℓ M0 k := by
  unfold Reach
  suffices h : ∀ s t, (emNE ℓ M0).Steps s t → (em ℓ M0).Steps s t from h _ _ ‹_›
  intro s t hs
  induction hs with
  | refl => exact .refl _
  | step hst _ ih => exact .step ((e_SP1 _ _).1 hst) ih

theorem e_SP3 : E_SP3 ℓ M0 := by
  intro hv k hk
  let P : EState U E C → Prop := fun k => Reach ℓ M0 k ∧
    ∃ k0 : EState U E C, (emNE ℓ M0).Steps (init M0) k0 ∧ k0.M = k.M ∧ k0.η = k.η ∧
      k0.J.map (fun j => (j.gen, j.steps)) = (k.J.filter nonEmpty).map (fun j => (j.gen, j.steps))
  suffices h : ∀ k1 k2, (em ℓ M0).Steps k1 k2 → P k1 → P k2 from
    (h _ _ hk ⟨.refl _, init M0, .refl _, rfl, rfl, rfl⟩).2
  intro k1 k2 hs
  induction hs with
  | refl => exact id
  | @step s t _ hst _ ih =>
    intro ⟨hr, k0, h0, hM, hη, hJ⟩
    apply ih
    refine ⟨reach_trans hr hst, ?_⟩
    have hVs := e_S2 hv s hr
    have hV0 := e_S2 hv k0 (reach_of_ne h0)
    rcases hst with ⟨a, w, cre, hex, hcre, hJ', hη'⟩ | ⟨a, V, cre, _, _, hM', hJ', hη'⟩ |
        ⟨i, hi, rfl⟩
    · have ha0 : a ∈ k0.M.2.dom := hM ▸ dom_of_ids hVs hcre
      obtain ⟨cre0, hcre0⟩ := Option.isSome_iff_exists.1 ((hV0.2.2.2.2.1 a).2 ha0)
      let k0' : EState U E C := ⟨t.M, k0.J ++ [⟨k0.η, cre0, w, none⟩], k0.η⟩
      have hc0 : Commit ℓ M0 k0 a w k0' := ⟨cre0, by rw [hM]; exact hex, hcre0, rfl, rfl⟩
      refine ⟨k0', h0.trans (.single (Or.inl ⟨a, w, hc0⟩)), rfl, by simp [k0', hη, hη'], ?_⟩
      have hw : nonEmpty (⟨s.η, cre, w, none⟩ : Record U E C) = true := by
        simp [nonEmpty, hex.1]
      simp only [k0', hJ', List.filter_append, List.map_append, hJ, List.filter_cons_of_pos hw,
        List.filter_nil, List.map_cons, List.map_nil, hη]
    · refine ⟨k0, h0, by rw [hM, hM'], by rw [hη, hη'], ?_⟩
      have hw : nonEmpty (⟨s.η, cre, [], some V⟩ : Record U E C) = false := by simp [nonEmpty]
      rw [hJ', List.filter_append, List.filter_cons_of_neg (by simp [hw]), List.filter_nil,
        List.append_nil]; exact hJ
    · let i0 := ((s.J.take i).filter nonEmpty).length
      have hft := filter_take nonEmpty s.J i
      have hmap : (k0.J.take i0).map (fun j => (j.gen, j.steps)) =
          ((s.J.take i).filter nonEmpty).map (fun j => (j.gen, j.steps)) := by
        rw [List.map_take, hJ, ← List.map_take, hft]
      have hi0 : i0 ≤ k0.J.length := by
        have hl := congrArg List.length hJ
        simp only [List.length_map] at hl
        have := congrArg List.length hft
        rw [List.length_take] at this
        rw [hl]; omega
      let k0' : EState U E C := ⟨replay M0 (k0.J.take i0), k0.J.take i0, k0.η + 1⟩
      refine ⟨k0', h0.trans (.single (Or.inr ⟨i0, hi0, rfl⟩)), ?_, by simp [k0', hη], hmap⟩
      show replay M0 (k0.J.take i0) = replay M0 (s.J.take i)
      unfold replay
      rw [replayFrom_congr M0 _ _ (steps_of_pairs hmap), replayFrom_filter]

/-! ## E-X1, E-X2 -/

theorem e_X1_commit : E_X1_commit ℓ M0 := by
  intro _ k k' a w hV hc ha'
  have hc' := hc
  obtain ⟨cre, _, hcre, hJ, _⟩ := hc
  have ha := dom_of_ids hV hcre
  have hids : (ids M0 k'.J).exec a = (ids M0 k.J).exec a := (e_T1 k k' a w hc').1 a ha ha'
  refine ⟨cre, ha', by rw [hids, hcre], fun V hV' => ?_⟩
  rw [hJ, lastDecl_append] at hV'
  simp at hV'

theorem e_X1_empty : E_X1_empty M0 := by
  intro k k' a V h
  have hids := ids_empty h
  obtain ⟨cre, ha, hcre, hM, hJ, _⟩ := h
  have hlast : lastDecl cre k'.J = some V := by rw [hJ, lastDecl_append]; simp
  constructor
  · rintro ⟨cre', _, hc', hne⟩
    rw [hids, hcre] at hc'; cases hc'
    rw [← hM]; exact hne V hlast
  · intro hne
    refine ⟨cre, hM ▸ ha, by rw [hids]; exact hcre, fun V' hV' => ?_⟩
    rw [hlast] at hV'; cases hV'; rw [hM]; exact hne

theorem e_X1_other : E_X1_other ℓ M0 := by
  intro _ k k' a b hV hst hba hb hb'
  rcases hst with ⟨w, hc⟩ | ⟨V, he⟩
  · have hids := (e_T1 k k' a w hc).1 b hb hb'
    obtain ⟨crea, _, hcrea, hJ, _⟩ := hc
    refine ⟨hids, fun cre hcre => ?_⟩
    rw [hJ, lastDecl_append]
    simp [cre_ne hV hcrea hcre hba]
  · have hids := ids_empty he
    obtain ⟨crea, _, hcrea, _, hJ, _⟩ := he
    refine ⟨by rw [hids], fun cre hcre => ?_⟩
    rw [hJ, lastDecl_append]
    simp [cre_ne hV hcrea hcre hba]

theorem e_X2 : E_X2 ℓ M0 := by
  intro hv k k' a hV hst hex hne hd' hnr hoth
  obtain ⟨crea, hda, hcrea, hdecl⟩ := hex
  rcases hst with ⟨c, w, hc⟩ | ⟨c, V, he⟩ | hr
  · by_cases hca : c = a
    · subst hca; exact e_X1_commit hv k k' c w hV hc hd'
    · have hV' := e_S1 hv k k' hV (Or.inl ⟨c, w, hc⟩)
      obtain ⟨cre', hcre'⟩ := Option.isSome_iff_exists.1 ((hV'.2.2.2.2.1 a).2 hd')
      exact ⟨cre', hd', hcre', fun V hV1 hV2 => hoth c w hca hc ⟨cre', V, hcre', hV1, hV2⟩⟩
  · by_cases hca : c = a
    · subst hca; exact absurd ⟨V, he⟩ hne
    · obtain ⟨hids, hlast⟩ := e_X1_other hv k k' c a hV (Or.inr ⟨V, he⟩) (Ne.symm hca) hda hd'
      obtain ⟨_, _, _, hM, _, _⟩ := he
      refine ⟨crea, hd', by rw [hids]; exact hcrea, fun V' hV' => ?_⟩
      rw [hlast crea hcrea] at hV'; rw [hM]; exact hdecl V' hV'
  · exact absurd hr hnr

/-! ## E-B -/

theorem e_B_step : E_B_step ℓ M0 := by
  intro k k' h
  rcases h with ⟨_, _, _, _, _, hJ, hη⟩ | ⟨_, _, _, _, _, _, hJ, hη⟩ | ⟨i, _, rfl⟩
  · right; refine ⟨hη.symm, ?_⟩; simp [Basis, hJ]
  · right; refine ⟨hη.symm, ?_⟩; simp [Basis, hJ]
  · left; simp [Basis]

theorem basisLt_trans {p q r : Nat × Nat} (h1 : BasisLt p q) (h2 : BasisLt q r) :
    BasisLt p r := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans l1 l2⟩

theorem basis_steps {k k' : EState U E C} (h : (em ℓ M0).Steps k k') :
    k = k' ∨ BasisLt (Basis k) (Basis k') := by
  induction h with
  | refl => exact Or.inl rfl
  | step hst _ ih =>
    rcases ih with rfl | hlt
    · exact Or.inr (e_B_step _ _ hst)
    · exact Or.inr (basisLt_trans (e_B_step _ _ hst) hlt)

theorem e_B : E_B ℓ M0 := by
  intro _ k1 k2 k3 _ _ h12 h23 _ heq
  have hlt : BasisLt (Basis k1) (Basis k3) := by
    rcases basis_steps h23 with rfl | h
    · exact e_B_step _ _ h12
    · exact basisLt_trans (e_B_step _ _ h12) h
  rw [heq] at hlt
  rcases hlt with h | ⟨_, h⟩ <;> exact Nat.lt_irrefl _ h

theorem appliedAt_step {k k' : EState U E C} {b : Nat × Nat} (h : AppliedAt ℓ M0 k b k') :
    b = Basis k ∧ EStep ℓ M0 k k' := by
  rcases h with ⟨a, w, hb, hc⟩ | ⟨a, V, hb, he⟩
  · exact ⟨hb, Or.inl ⟨a, w, hc⟩⟩
  · exact ⟨hb, Or.inr (Or.inl ⟨a, V, he⟩)⟩

theorem e_B_proposal : E_B_proposal ℓ M0 := by
  intro b k0 k1 k2 k3 k4 h01 h12 h23 h34
  obtain ⟨hb1, hs12⟩ := appliedAt_step h12
  obtain ⟨hb3, hs34⟩ := appliedAt_step h34
  exact e_B k0 k1 k2 k3 k4 h01 hs12 h23 hs34 (hb1.symm.trans hb3)

end Entelia.Execution
