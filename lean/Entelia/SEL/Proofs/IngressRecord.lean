/-
  Entelia-SEL — Proofs: SEL-16, the ingress record (`reports/2026-12-08-sel-revision-5-draft.md`
  D4.3)

  `ingress_record_correctness : IngressRecordCorrectness U`, the stated proposition, unchanged.

  The proof pattern of SEL-3: the history is linked from creation data with an empty record,
  so each commit starts from what the previous one ended with (`linked_view_data`). I0
  (`RecordMonotone`) carries an entry forward (`record_forward`), and a backward search finds
  the commit that introduced an entry, with its admitted input (`record_introduced`). A
  dispatch makes the commit end with `dispatched` (I1), which every later commit keeps, while a
  dispatch needs `accepted` or no entry in its view: so dispatches in two commits are
  impossible, and I1's uniqueness covers one commit. Only I0–I2 are used; the principal,
  delegation and route clauses (I4) are not.
-/

import Entelia.SEL.Proofs.AdminAuthorityProvenance

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace UserExecutor

variable {K Usr Cl Q Key Inp Rcpt Act Tgt : Type} {U : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt}
variable {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}

/-- A data predicate carried by every commit is carried from the end of commit `i` to the end of
    every later commit. -/
theorem final_forward (hl : Linked (some v) h) {P : C → Prop}
    (hstep : ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → P cm.view.data → P Λ'.data)
    {i : Nat} {cmi : CommittedExecution E C} {Λi : LocalView E C} (hi : h[i]? = some cmi)
    (hfi : commitFinalView cmi = some Λi) (hP : P Λi.data) :
    ∀ (n : Nat), ∀ cm Λ', h[i + n]? = some cm → commitFinalView cm = some Λ' → P Λ'.data := by
  intro n
  induction n with
  | zero =>
    intro cm Λ' hk hf
    rw [Nat.add_zero, hi] at hk
    cases hk
    rw [hfi] at hf
    cases hf
    exact hP
  | succ n ih =>
    intro cm Λ' hk hf
    cases linked_view_data hl hk with
    | inl h0 => exact absurd h0.1 (by omega)
    | inr h1 =>
      obtain ⟨k0, c, Λ, hk0, hc, hfc, hd⟩ := h1
      have hk0' : k0 = i + n := by omega
      subst hk0'
      have := ih c Λ hc hfc
      rw [hd] at this
      exact hstep cm (mem_of_getElem?_some hk) Λ' hf this

theorem accepted_step (hc : U.Contract h) {κ : Key} {m : Inp} :
    ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' →
      (U.record cm.view.data κ = some (.accepted m) ∨ ∃ r, U.record cm.view.data κ = some (.dispatched m r)) →
      (U.record Λ'.data κ = some (.accepted m) ∨ ∃ r, U.record Λ'.data κ = some (.dispatched m r)) := by
  intro cm hcm Λ' hf hP
  have hmon := hc.monotone cm hcm Λ' hf κ
  rcases hP with ha | ⟨r, hd⟩
  · exact hmon.2.1 m ha
  · exact .inr ⟨r, hmon.1 m r hd⟩

/-- An entry at the end of commit `k` was introduced by a commit `i ≤ k` with no entry in its
    view, whose new entry has the same input. -/
theorem record_introduced (hl : Linked (some v) h) (hv : U.RecordEmpty v) (hc : U.Contract h) {κ : Key} :
    ∀ (k : Nat), ∀ cm Λ' e, h[k]? = some cm → commitFinalView cm = some Λ' → U.record Λ'.data κ = some e →
      ∃ (i : Nat), ∃ cmi Λi e₁, i ≤ k ∧ h[i]? = some cmi ∧ commitFinalView cmi = some Λi ∧
        U.record cmi.view.data κ = none ∧ U.record Λi.data κ = some e₁ ∧ e₁.input = e.input := by
  intro k
  induction k with
  | zero =>
    intro cm Λ' e hk hf he
    rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨k0, _, _, hk0, _⟩
    · refine ⟨0, cm, Λ', e, Nat.le_refl _, hk, hf, ?_, he, rfl⟩
      rw [hd]; exact hv κ
    · cases hk0
  | succ k ih =>
    intro cm Λ' e hk hf he
    cases hview : U.record cm.view.data κ with
    | none => exact ⟨k + 1, cm, Λ', e, Nat.le_refl _, hk, hf, hview, he, rfl⟩
    | some e' =>
      have hmon := hc.monotone cm (mem_of_getElem?_some hk) Λ' hf κ
      have hin : e.input = e'.input := by
        cases e' with
        | dispatched m r =>
          rw [hmon.1 m r hview] at he
          cases he; rfl
        | accepted m =>
          rcases hmon.2.1 m hview with ha | ⟨r, hd⟩
          · rw [ha] at he; cases he; rfl
          · rw [hd] at he; cases he; rfl
      rcases linked_view_data hl hk with h0 | ⟨k0, c, Λ, hk0, hcc, hfc, hd⟩
      · exact absurd h0.1 (by omega)
      · cases hk0
        rw [← hd] at hview
        obtain ⟨i, cmi, Λi, e₁, hi, rest⟩ := ih c Λ e' hcc hfc hview
        exact ⟨i, cmi, Λi, e₁, Nat.le_succ_of_le hi, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
          rest.2.2.2.2.trans hin.symm⟩

end UserExecutor

/-- **SEL-16 (keyed ingress)**, the stated proposition `IngressRecordCorrectness`. -/
theorem ingress_record_correctness {K Usr Cl Q Key Inp Rcpt Act Tgt : Type}
    (U : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt) : IngressRecordCorrectness U := by
  intro v h hl hv hc κ
  -- (i) and (ii): forward
  have hacc : ∀ (i : Nat), ∀ cmi Λi m, h[i]? = some cmi → commitFinalView cmi = some Λi →
      U.record Λi.data κ = some (.accepted m) →
      ∀ (k : Nat), ∀ cm Λ', i ≤ k → h[k]? = some cm → commitFinalView cm = some Λ' →
        U.record Λ'.data κ = some (.accepted m) ∨ ∃ r, U.record Λ'.data κ = some (.dispatched m r) := by
    intro i cmi Λi m hi hfi ha k cm Λ' hik hk hf
    have := UserExecutor.final_forward hl
      (P := fun d => U.record d κ = some (.accepted m) ∨ ∃ r, U.record d κ = some (.dispatched m r))
      (UserExecutor.accepted_step hc) hi hfi (Or.inl ha) (k - i) cm Λ'
      (by rw [Nat.add_sub_cancel' hik]; exact hk) hf
    exact this
  have hdisp : ∀ (i : Nat), ∀ cmi Λi m r, h[i]? = some cmi → commitFinalView cmi = some Λi →
      U.record Λi.data κ = some (.dispatched m r) →
      ∀ (k : Nat), ∀ cm Λ', i ≤ k → h[k]? = some cm → commitFinalView cm = some Λ' →
        U.record Λ'.data κ = some (.dispatched m r) := by
    intro i cmi Λi m r hi hfi hd k cm Λ' hik hk hf
    exact UserExecutor.final_forward hl (P := fun d => U.record d κ = some (.dispatched m r))
      (fun cm hcm Λ' hf hP => (hc.monotone cm hcm Λ' hf κ).1 m r hP) hi hfi hd (k - i) cm Λ'
      (by rw [Nat.add_sub_cancel' hik]; exact hk) hf
  -- a dispatch at `i` makes every later view `dispatched`
  have hlater : ∀ (i j : Nat), ∀ cmi cmj moi p a, i < j → h[i]? = some cmi → h[j]? = some cmj →
      U.DispatchIn cmi κ moi p a → ∃ m r, U.record cmj.view.data κ = some (.dispatched m r) := by
    intro i j cmi cmj moi p a hij hi hj hdi
    obtain ⟨m, -, -, -, hfin, -⟩ := (hc.dispatch cmi (mem_of_getElem?_some hi) κ).1 moi p a hdi
    rcases linked_view_data hl hj with h0 | ⟨k0, c, Λ, hk0, hcc, hfc, hd⟩
    · exact absurd h0.1 (by omega)
    · rcases Nat.lt_or_ge i k0 with hik | hik
      · -- the end of commit `i` has `dispatched`, kept to the end of `k0`
        obtain ⟨Λi, hfi, r, hr⟩ := hfin
        have := hdisp i cmi Λi m r hi hfi hr k0 c Λ (Nat.le_of_lt hik) hcc hfc
        rw [hd] at this
        exact ⟨m, r, this⟩
      · have hk0' : k0 = i := by omega
        subst hk0'
        rw [hi] at hcc; cases hcc
        obtain ⟨Λi, hfi, r, hr⟩ := hfin
        rw [hfc] at hfi; cases hfi
        rw [hd] at hr
        exact ⟨m, r, hr⟩
  refine ⟨hacc, hdisp, ?_, ?_⟩
  · -- (ii) one dispatch occurrence in the history
    intro i j cmi cmj moi moj p p' a a' hi hj hdi hdj
    have hview : ∀ (i j : Nat), ∀ cmi cmj moi moj p p' a a', i < j → h[i]? = some cmi → h[j]? = some cmj →
        U.DispatchIn cmi κ moi p a → U.DispatchIn cmj κ moj p' a' → False := by
      intro i j cmi cmj moi moj p p' a a' hij hi hj hdi hdj
      obtain ⟨m, r, hmr⟩ := hlater i j cmi cmj moi p a hij hi hj hdi
      obtain ⟨m', hv', -⟩ := (hc.dispatch cmj (mem_of_getElem?_some hj) κ).1 moj p' a' hdj
      rcases hv' with hv' | hv' <;> rw [hmr] at hv' <;> cases hv'
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact (hview i j cmi cmj moi moj p p' a a' hij hi hj hdi hdj).elim
    · subst hij
      rw [hi] at hj; cases hj
      obtain ⟨-, -, -, -, -, huniq⟩ := (hc.dispatch cmi (mem_of_getElem?_some hi) κ).1 moi p a hdi
      exact ⟨rfl, (huniq moj p' a' hdj).symm⟩
    · exact (hview j i cmj cmi moj moi p' p a' a hij hj hi hdj hdi).elim
  · -- (iii) grounding
    intro j cmj mo p a hj hdj
    obtain ⟨m, hv', ha, hroute, hfin, -⟩ := (hc.dispatch cmj (mem_of_getElem?_some hj) κ).1 mo p a hdj
    refine ⟨m, ha, hroute, ?_⟩
    rcases hv' with hacc' | hnone
    · rcases linked_view_data hl hj with ⟨-, hd⟩ | ⟨k0, c, Λ, hk0, hcc, hfc, hd⟩
      · rw [hd, hv κ] at hacc'; cases hacc'
      · rw [← hd] at hacc'
        obtain ⟨i, cmi, Λi, e₁, hi, hcmi, hfi, hnone, he₁, hin⟩ :=
          UserExecutor.record_introduced hl hv hc k0 c Λ _ hcc hfc hacc'
        obtain ⟨u₀, hp, hb⟩ := (hc.monotone cmi (mem_of_getElem?_some hcmi) Λi hfi κ).2.2 hnone e₁ he₁
        refine ⟨i, cmi, Λi, e₁, by omega, hcmi, hfi, hnone, he₁, hin, u₀, hp, ?_⟩
        rw [hin] at hb
        exact hb
    · -- the dispatching commit admits the input itself
      obtain ⟨Λ', hf, r, hr⟩ := hfin
      obtain ⟨u₀, hp, hb⟩ := (hc.monotone cmj (mem_of_getElem?_some hj) Λ' hf κ).2.2 hnone _ hr
      exact ⟨j, cmj, Λ', _, Nat.le_refl _, hj, hf, hnone, hr, rfl, u₀, hp, hb⟩

end

end Entelia.SEL
