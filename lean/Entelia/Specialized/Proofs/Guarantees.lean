/-
  Entelia Typed Program Model — Proofs of type stability, typed creation and preservation of other executors
  (stage proofs)

  type stability is proved with an invariant over every prefix of the journal (`TypeStablePrefixes`), so
  that it survives restore: a restored state is the replay of a prefix. The invariant is a proof
  device; it adds nothing to the Typed Program Model.
-/

import Entelia.Specialized.Proofs.ExecutionPaths

namespace Entelia.Specialized

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {I : Instance E C} {M0 : RawState4 U E C}

/-! ## Typed creation and preservation of other executors -/

theorem typed_creation : TypedCreation (W := W) (X := X) I M0 := by
  intro hP s s' cre w x n lw hst hconf b hb' hb
  cases hst with
  | commit hR hid hlx hreal hcom hnext =>
    obtain ⟨_, ⟨_, hw, hM⟩, _, _, _⟩ := hcom
    simp only [hM] at hb' ⊢
    obtain ⟨v, e, σ, hm⟩ := path_dom_new hw hb' hb
    obtain ⟨m, ht⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e', hs⟩ := realizationWalk_spawn hreal.1 hm
    obtain ⟨τ, st, _, hB⟩ := hconf _ hR
    exact ⟨v, e', σ, hs, path_lookup_spawn hw ht, hP.childrenTyped τ _ lw v e' σ hB hs⟩
  | commitEmpty hR hid hrep hce =>
    obtain ⟨_, _, _, hM, _, _⟩ := hce
    exact absurd (by simpa [hM] using hb') hb

theorem other_executors_preserved : OtherExecutorsPreserved (W := W) (X := X) I M0 := by
  intro s s' cre w x n lw hst b c d hb hc hd
  have hbd : b ∈ s.k.M.2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
  cases hst with
  | @commit _ _ _ _ _ _ _ a ρ t r k' _ hR hid hlx hreal hcom hnext =>
    obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
    have hba : b ≠ a := fun h => hc (by subst h; rw [hb] at hid; exact Option.some.inj hid)
    have hb' : b ∈ (applyPath s.k.M t).2.dom := Decidable.byContradiction fun h =>
      hba (path_dom_removed hw hbd h)
    show (identities M0 k'.J).executor b = some c ∧ k'.M.2.lookup b = some d
    rw [identities_commit hJ, hM, path_identities_executor hw hbd hb', path_lookup_other hw hba hbd]
    exact ⟨hb, hd⟩
  | @commitEmpty _ _ _ _ _ _ _ V k' hR hid hrep hce =>
    have hids := identities_emptyCommit hce
    obtain ⟨_, _, _, hM, _, _⟩ := hce
    show (identities M0 k'.J).executor b = some c ∧ k'.M.2.lookup b = some d
    rw [hids, hM]
    exact ⟨hb, hd⟩

/-! ## Type stability -/

/-- Type stability at the replay of a journal. -/
def TypeStableAt (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) (J : List (Record U E C)) :
    Prop :=
  ∀ b c d, (identities M0 J).executor b = some c → A c → (replay M0 J).2.lookup b = some d →
    ∃ d0 τ s0, creationData M0 J c = some d0 ∧ I.dec d0 = some ⟨τ, s0⟩ ∧ I.Init τ s0 ∧
      typeOf I d = some τ

/-- Type stability at the replay of every prefix of the journal. -/
def TypeStablePrefixes (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) (J : List (Record U E C)) :
    Prop :=
  ∀ i ≤ J.length, TypeStableAt I M0 A (J.take i)

theorem typeStablePrefixes_take {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} (h : TypeStablePrefixes I M0 A J) (m : Nat) :
    TypeStablePrefixes I M0 A (J.take m) := by
  intro i hi
  rw [List.take_take]
  have : min i m = i := by simp [List.length_take] at hi; omega
  rw [this]
  exact h i (by simp [List.length_take] at hi; omega)

theorem typeStablePrefixes_append {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} {r : Record U E C}
    (h : TypeStablePrefixes I M0 A J) (h' : TypeStableAt I M0 A (J ++ [r])) : TypeStablePrefixes I M0 A (J ++ [r]) := by
  intro i hi
  by_cases hle : i ≤ J.length
  · rw [List.take_append_of_le_length hle]; exact h i hle
  · have : i = J.length + 1 := by simp at hi; omega
    subst this
    rw [List.take_of_length_le (by simp)]
    exact h'

theorem typeStableAt_of_prefixes {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} (h : TypeStablePrefixes I M0 A J) : TypeStableAt I M0 A J := by
  have := h J.length (Nat.le_refl _)
  rwa [List.take_length] at this

theorem typeOf_of_dec {d : C} {τ : I.T} {s0 : I.S τ} (h : I.dec d = some ⟨τ, s0⟩) :
    typeOf I d = some τ := by
  simp [typeOf, h]

theorem typeStablePrefixes_nil {A : ExecutorIdentity U → Prop} (hinit : InitiallyTyped I M0 A) : TypeStablePrefixes I M0 A [] := by
  intro i _
  simp only [List.take_nil]
  intro b c d hb hA hd
  have hb' : (if b ∈ M0.2.dom then some (ExecutorIdentity.initial b) else none) = some c := hb
  split at hb'
  · cases hb'
    obtain ⟨τ, s0, hdec, hI⟩ := hinit b d hd hA
    exact ⟨d, τ, s0, hd, hdec, hI, typeOf_of_dec hdec⟩
  · cases hb'

/-- The invariant across one conforming transition. -/
theorem typeStablePrefixes_step (hv : Valid4 M0) {A : ExecutorIdentity U → Prop} (hP : I.WellFormed)
    {s s' : DEMState W X U E C} {l : Label W X U E C} (hs : DEMReachable I.ℓ M0 s)
    (hst : ConformingStep I M0 A s l s') (hI : TypeStablePrefixes I M0 A s.k.J) : TypeStablePrefixes I M0 A s'.k.J := by
  obtain ⟨hst, hconf⟩ := hst
  have hs' : DEMReachable I.ℓ M0 s' := distributedReachable_step hs ⟨l, hst⟩
  have hV : ValidE I.ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s hs)
  have hV' : ValidE I.ℓ M0 s'.k := reachable_valid hv s'.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s' hs')
  have hPJ := typeStableAt_of_prefixes hI
  cases hst with
  | acquire => exact hI
  | release => exact hI
  | revoke => exact hI
  | forget => exact hI
  | restore hr =>
    obtain ⟨_, rfl⟩ := hr
    exact typeStablePrefixes_take hI _
  | @commitEmpty cre w x n obs Λ a V k' hR hid hrep hce =>
    have hids := identities_emptyCommit hce
    obtain ⟨cre', _, _, hM, hJ, _⟩ := hce
    show TypeStablePrefixes I M0 A k'.J
    rw [hJ] at hids ⊢
    refine typeStablePrefixes_append hI ?_
    intro b c d hb hA hd
    have hr' : replay M0 (s.k.J ++ [⟨s.k.η, cre', [], some V⟩]) = replay M0 s.k.J := by
      have h1 := hV'.2.2.1; have h2 := hV.2.2.1
      rw [hJ] at h1; rw [h1, hM, h2]
    rw [hids] at hb; rw [hr'] at hd
    obtain ⟨d0, τ, s0, hc, h1, h2, h3⟩ := hPJ b c d hb hA hd
    exact ⟨d0, τ, s0, creationData_append _ hc, h1, h2, h3⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR hid hlx hreal hcom hnext =>
    have hcom0 := hcom
    obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
    have hids := identities_commit (M0 := M0) hJ
    show TypeStablePrefixes I M0 A k'.J
    have hrep' : replay M0 k'.J = k'.M := hV'.2.2.1
    have hrep : replay M0 s.k.J = s.k.M := hV.2.2.1
    rw [hJ] at hids hrep' ⊢
    refine typeStablePrefixes_append hI ?_
    intro b c d hb hA hd
    rw [hrep', hM] at hd
    rw [hids] at hb
    have hb' : b ∈ (applyPath s.k.M t).2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
    by_cases hbd : b ∈ s.k.M.2.dom
    · rw [path_identities_executor hw hbd hb'] at hb
      by_cases hba : b = a
      · subst hba
        have hc : c = cre := by rw [hid] at hb; exact (Option.some.inj hb).symm
        subst hc
        obtain ⟨τ, st, hdec, hB⟩ := hconf _ _ _ _ _ rfl (Or.inl hA) _ hR
        obtain ⟨hobs, a0, ha0, hpriv, _⟩ := held_views_related (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) hv s hs
          c _ hR
        have ha0b : a0 = b := hV.2.2.2.2.2.1 a0 b c ha0 hid
        subst ha0b
        obtain ⟨d0, τ0, s0, hc0, h1, h2, h3⟩ := hPJ a0 c Λ.data hid hA (by rw [hrep]; exact hpriv)
        have hτ : τ0 = τ := by rw [typeOf_of_dec hdec] at h3; exact (Option.some.inj h3).symm
        subst hτ
        refine ⟨d0, τ0, s0, creationData_append _ hc0, h1, h2, ?_⟩
        cases r with
        | none =>
          have hterm := localExecutionPath_none_terminate hlx.1.2
          exact absurd hb' (path_rede_gone hw (realizationWalk_terminate hreal.1 hterm))
        | some Λ' =>
          obtain ⟨Λ'', hupd, _⟩ := hnext
          have hrel := own_commit_keeps_related (ℓ := I.ℓ) (M0 := M0) Λ Λ' Λ'' obs s.k k' c a0 lw t ρ hV hobs
            ⟨a0, ha0, hpriv, ‹_›⟩ hid hlx.1 hreal hcom0 hupd
          obtain ⟨a1, ha1, hpriv1, _⟩ := hrel
          have hb1 : (identities M0 k'.J).executor a0 = some c := by
            rw [hJ, hids, path_identities_executor hw hbd hb']; exact hb
          have ha1b : a1 = a0 := hV'.2.2.2.2.2.1 a1 a0 c ha1 hb1
          subst ha1b
          rw [hM] at hpriv1
          rw [hpriv1] at hd
          cases hd
          rw [hupd.1]
          exact hP.typeKept τ0 Λ Λ' lw hB hlx.1
      · rw [path_lookup_other hw hba hbd] at hd
        obtain ⟨d0, τ, s0, hc, h1, h2, h3⟩ := hPJ b c d hb hA (by rw [hrep]; exact hd)
        exact ⟨d0, τ, s0, creationData_append _ hc, h1, h2, h3⟩
    · have hnone : (identities M0 s.k.J).executor b = none := by
        cases h : (identities M0 s.k.J).executor b with
        | none => rfl
        | some _ => exact absurd ((hV.2.2.2.2.1 b).1 (by rw [h]; rfl)) hbd
      rcases idPath_exec_cases hb with h1 | ⟨m, rfl⟩
      · rw [hnone] at h1; cases h1
      rcases identitiesPath_executor_allocated hb with h1 | ⟨_, _, _, a', v, e, σ, ht⟩
      · rw [hnone] at h1; cases h1
      have hdv : d = v := by rw [path_lookup_spawn hw ht] at hd; exact (Option.some.inj hd).symm
      subst hdv
      have hcr : Creates M0 A s { s with k := k', right := setAt s.right cre r' } :=
        ⟨b, m, by show (identities M0 k'.J).executor b = _; rw [hJ, hids]; exact hb, hA⟩
      obtain ⟨τ, st, _, hB⟩ := hconf _ _ _ _ _ rfl (Or.inr hcr) _ hR
      obtain ⟨e', hs⟩ := realizationWalk_spawn hreal.1 (List.mem_of_getElem? ht)
      obtain ⟨τ', s0, hdec, hIn⟩ := hP.childrenTyped τ Λ lw d e' σ hB hs
      refine ⟨d, τ', s0, ?_, hdec, hIn, typeOf_of_dec hdec⟩
      simp only [creationData, Nat.add_sub_cancel, List.getElem?_concat_length, ↓reduceIte]
      rw [show m - 1 = m - 1 from rfl, ht]

theorem distributedReachable_of_conformingSteps {A : ExecutorIdentity U → Prop} {s1 s2 : DEMState W X U E C}
    (h : (sem I M0 A).Steps s1 s2) (h1 : DEMReachable I.ℓ M0 s1) : DEMReachable I.ℓ M0 s2 := by
  induction h with
  | refl => exact h1
  | step hst _ ih => obtain ⟨l, hst, _⟩ := hst; exact ih (distributedReachable_step h1 ⟨l, hst⟩)

/-- Type stability. -/
theorem type_stability : TypeStability (W := W) (X := X) I M0 := by
  intro hv A hP hinit s hs b c d hb hA hd
  have hinv : ∀ s1 s2 : DEMState W X U E C, (sem I M0 A).Steps s1 s2 → DEMReachable I.ℓ M0 s1 →
      TypeStablePrefixes I M0 A s1.k.J → TypeStablePrefixes I M0 A s2.k.J := by
    intro s1 s2 h
    induction h with
    | refl => exact fun _ => id
    | step hst hrest ih =>
      obtain ⟨l, hst⟩ := hst
      exact fun h1 hI => ih (distributedReachable_step h1 ⟨l, hst.1⟩) (typeStablePrefixes_step hv hP h1 hst hI)
  have hI := hinv _ _ hs (.refl _) (typeStablePrefixes_nil hinit)
  have hV : ValidE I.ℓ M0 s.k :=
    reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s (distributedReachable_of_conformingSteps hs (.refl _)))
  exact typeStableAt_of_prefixes hI b c d hb hA (by rw [hV.2.2.1]; exact hd)

end Entelia.Specialized
