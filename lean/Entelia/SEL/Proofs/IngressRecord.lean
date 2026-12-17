/-
  Entelia-SEL — Proofs: ingress record correctness, the ingress record (`spec/sel.md`
  the User Executor contract)

  `ingress_record_correctness : IngressRecordCorrectness U`, the stated proposition, unchanged.

  The proof pattern of Tool record correctness: the history is linked from creation data with an empty record,
  so each commit starts from what the previous one ended with (`linked_view_data`). Key retention
  (`RecordMonotone`) carries an entry forward (`record_forward`), and a backward search finds
  the commit that introduced an entry, with its admitted input (`record_introduced`). A
  dispatch makes the commit end with `dispatched` (dispatch from acceptance), which every later commit
  keeps, while a dispatch needs `accepted` or no entry in its view: so dispatches in two commits are
  impossible, and dispatch from acceptance's uniqueness covers one commit. Only the ingress record clauses
  are used; the principal, delegation and route clauses (stable principal and delegations) are not.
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

/-- A retired key with no entry keeps no entry and stays retired. -/
theorem retired_step (hc : U.Contract h) {κ : Key} :
    ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' →
      (U.record cm.view.data κ = none ∧ U.retired cm.view.data κ) →
      (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ) := by
  intro cm hcm Λ' hf ⟨hn, hr⟩
  have hmon := hc.monotone cm hcm Λ' hf κ
  refine ⟨?_, hmon.2.2.2.1 hr⟩
  cases he : U.record Λ'.data κ with
  | none => rfl
  | some e => exact ((hmon.2.2.1 hn e he).1 (hmon.2.2.2.1 hr)).elim

theorem dispatched_step (hc : U.Contract h) {κ : Key} {m : Inp} {r : Rcpt} :
    ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' →
      (U.record cm.view.data κ = some (.dispatched m r) ∨ (U.record cm.view.data κ = none ∧ U.retired cm.view.data κ)) →
      (U.record Λ'.data κ = some (.dispatched m r) ∨ (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ)) := by
  intro cm hcm Λ' hf hP
  rcases hP with hd | hn
  · exact (hc.monotone cm hcm Λ' hf κ).1 m r hd
  · exact .inr (retired_step hc cm hcm Λ' hf hn)

theorem accepted_step (hc : U.Contract h) {κ : Key} {m : Inp} :
    ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' →
      (U.record cm.view.data κ = some (.accepted m) ∨ (∃ r, U.record cm.view.data κ = some (.dispatched m r)) ∨
        (U.record cm.view.data κ = none ∧ U.retired cm.view.data κ)) →
      (U.record Λ'.data κ = some (.accepted m) ∨ (∃ r, U.record Λ'.data κ = some (.dispatched m r)) ∨
        (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ)) := by
  intro cm hcm Λ' hf hP
  have hmon := hc.monotone cm hcm Λ' hf κ
  rcases hP with ha | ⟨r, hd⟩ | hn
  · rcases hmon.2.1 m ha with h1 | ⟨r, h1, -⟩ | h1
    · exact .inl h1
    · exact .inr (.inl ⟨r, h1⟩)
    · exact .inr (.inr h1)
  · rcases hmon.1 m r hd with h1 | h1
    · exact .inr (.inl ⟨r, h1⟩)
    · exact .inr (.inr h1)
  · exact .inr (.inr (retired_step hc cm hcm Λ' hf hn))

/-- **A retired key is never dispatched** (key retention with dispatch from acceptance): a commit whose view
    has the key retired writes no dispatch for it. With `retired_step`, an accepted input removed with its
    key retired (a cancelled request) is never dispatched afterwards. -/
theorem retired_never_dispatched (hc : U.Contract h) {cm : CommittedExecution E C} (hcm : cm ∈ h) {κ : Key}
    (hret : U.retired cm.view.data κ) {mo : MessageOccurrence Msg} {p : Endpoint E} {a : Act} :
    ¬ U.DispatchIn cm κ mo p a := by
  intro hd
  obtain ⟨m, hv, -, -, ⟨Λ', hf, r, hr⟩, -⟩ := (hc.dispatch cm hcm κ).1 mo p a hd
  have hmon := hc.monotone cm hcm Λ' hf κ
  have hret' := hmon.2.2.2.1 hret
  rcases hv with hv | hv
  · rcases hmon.2.1 m hv with h1 | ⟨r', -, hn⟩ | ⟨h1, -⟩
    · rw [h1] at hr; cases hr
    · exact hn hret'
    · rw [h1] at hr; cases hr
  · exact (hmon.2.2.1 hv _ hr).1 hret'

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
          rcases hmon.1 m r hview with h1 | ⟨h1, -⟩ <;> rw [h1] at he <;> cases he
          rfl
        | accepted m =>
          rcases hmon.2.1 m hview with ha | ⟨r, hd, -⟩ | ⟨hn, -⟩
          · rw [ha] at he; cases he; rfl
          · rw [hd] at he; cases he; rfl
          · rw [hn] at he; cases he
      rcases linked_view_data hl hk with h0 | ⟨k0, c, Λ, hk0, hcc, hfc, hd⟩
      · exact absurd h0.1 (by omega)
      · cases hk0
        rw [← hd] at hview
        obtain ⟨i, cmi, Λi, e₁, hi, rest⟩ := ih c Λ e' hcc hfc hview
        exact ⟨i, cmi, Λi, e₁, Nat.le_succ_of_le hi, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
          rest.2.2.2.2.trans hin.symm⟩

end UserExecutor

/-- **Ingress record correctness (keyed ingress)**, the stated proposition `IngressRecordCorrectness`. -/
theorem ingress_record_correctness {K Usr Cl Q Key Inp Rcpt Act Tgt : Type}
    (U : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt) : IngressRecordCorrectness U := by
  intro v h hl hv hc κ
  -- (i) and (ii): forward
  have hacc : ∀ (i : Nat), ∀ cmi Λi m, h[i]? = some cmi → commitFinalView cmi = some Λi →
      U.record Λi.data κ = some (.accepted m) →
      ∀ (k : Nat), ∀ cm Λ', i ≤ k → h[k]? = some cm → commitFinalView cm = some Λ' →
        U.record Λ'.data κ = some (.accepted m) ∨ (∃ r, U.record Λ'.data κ = some (.dispatched m r)) ∨
          (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ) := by
    intro i cmi Λi m hi hfi ha k cm Λ' hik hk hf
    have := UserExecutor.final_forward hl
      (P := fun d => U.record d κ = some (.accepted m) ∨ (∃ r, U.record d κ = some (.dispatched m r)) ∨
        (U.record d κ = none ∧ U.retired d κ))
      (UserExecutor.accepted_step hc) hi hfi (Or.inl ha) (k - i) cm Λ'
      (by rw [Nat.add_sub_cancel' hik]; exact hk) hf
    exact this
  have hdisp : ∀ (i : Nat), ∀ cmi Λi m r, h[i]? = some cmi → commitFinalView cmi = some Λi →
      U.record Λi.data κ = some (.dispatched m r) →
      ∀ (k : Nat), ∀ cm Λ', i ≤ k → h[k]? = some cm → commitFinalView cm = some Λ' →
        U.record Λ'.data κ = some (.dispatched m r) ∨ (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ) := by
    intro i cmi Λi m r hi hfi hd k cm Λ' hik hk hf
    exact UserExecutor.final_forward hl
      (P := fun d => U.record d κ = some (.dispatched m r) ∨ (U.record d κ = none ∧ U.retired d κ))
      (UserExecutor.dispatched_step hc) hi hfi (.inl hd) (k - i) cm Λ'
      (by rw [Nat.add_sub_cancel' hik]; exact hk) hf
  -- a dispatch at `i` makes every later view `dispatched`
  have hlater : ∀ (i j : Nat), ∀ cmi cmj moi p a, i < j → h[i]? = some cmi → h[j]? = some cmj →
      U.DispatchIn cmi κ moi p a → (∃ m r, U.record cmj.view.data κ = some (.dispatched m r)) ∨
        (U.record cmj.view.data κ = none ∧ U.retired cmj.view.data κ) := by
    intro i j cmi cmj moi p a hij hi hj hdi
    obtain ⟨m, -, -, -, hfin, -⟩ := (hc.dispatch cmi (mem_of_getElem?_some hi) κ).1 moi p a hdi
    rcases linked_view_data hl hj with h0 | ⟨k0, c, Λ, hk0, hcc, hfc, hd⟩
    · exact absurd h0.1 (by omega)
    · rcases Nat.lt_or_ge i k0 with hik | hik
      · -- the end of commit `i` has `dispatched`, kept to the end of `k0`
        obtain ⟨Λi, hfi, r, hr⟩ := hfin
        have := hdisp i cmi Λi m r hi hfi hr k0 c Λ (Nat.le_of_lt hik) hcc hfc
        rw [hd] at this
        rcases this with h1 | h1
        · exact .inl ⟨m, r, h1⟩
        · exact .inr h1
      · have hk0' : k0 = i := by omega
        subst hk0'
        rw [hi] at hcc; cases hcc
        obtain ⟨Λi, hfi, r, hr⟩ := hfin
        rw [hfc] at hfi; cases hfi
        rw [hd] at hr
        exact .inl ⟨m, r, hr⟩
  refine ⟨hacc, hdisp, ?_, ?_⟩
  · -- (ii) one dispatch occurrence in the history
    intro i j cmi cmj moi moj p p' a a' hi hj hdi hdj
    have hview : ∀ (i j : Nat), ∀ cmi cmj moi moj p p' a a', i < j → h[i]? = some cmi → h[j]? = some cmj →
        U.DispatchIn cmi κ moi p a → U.DispatchIn cmj κ moj p' a' → False := by
      intro i j cmi cmj moi moj p p' a a' hij hi hj hdi hdj
      obtain ⟨m', hv', -, -, ⟨Λj, hfj, r', hrj⟩, -⟩ := (hc.dispatch cmj (mem_of_getElem?_some hj) κ).1 moj p' a' hdj
      rcases hlater i j cmi cmj moi p a hij hi hj hdi with ⟨m, r, hmr⟩ | ⟨hn, hret⟩
      · rcases hv' with hv' | hv' <;> rw [hmr] at hv' <;> cases hv'
      · have hmj := hc.monotone cmj (mem_of_getElem?_some hj) Λj hfj κ
        exact (hmj.2.2.1 hn _ hrj).1 (hmj.2.2.2.1 hret)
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
        obtain ⟨-, u₀, hp, hb⟩ := (hc.monotone cmi (mem_of_getElem?_some hcmi) Λi hfi κ).2.2.1 hnone e₁ he₁
        refine ⟨i, cmi, Λi, e₁, by omega, hcmi, hfi, hnone, he₁, hin, u₀, hp, ?_⟩
        rw [hin] at hb
        exact hb
    · -- the dispatching commit admits the input itself
      obtain ⟨Λ', hf, r, hr⟩ := hfin
      obtain ⟨-, u₀, hp, hb⟩ := (hc.monotone cmj (mem_of_getElem?_some hj) Λ' hf κ).2.2.1 hnone _ hr
      exact ⟨j, cmj, Λ', _, Nat.le_refl _, hj, hf, hnone, hr, rfl, u₀, hp, hb⟩

end

end Entelia.SEL
