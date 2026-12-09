/-
  Entelia-SEL — Proofs: SEL-14, admin authority provenance (`reports/2026-12-08-sel-revision-5-draft.md`
  D3.2)

  `admin_authority_provenance : AdminAuthorityProvenance R`, the stated proposition, unchanged.

  The history is linked from creation data, so commit `k + 1` starts from the data commit `k`
  ended with (`linked_getElem`) and commit `0` from `v`. An admin end at the end of commit `k`
  is in its view (then, by induction, initial or granted earlier) or not (then `AdminAdded`
  gives the `grantAdmin` of commit `k`).
-/

import Entelia.SEL.CompositionStatements
import Entelia.SEL.Proofs.ToolRecord

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- In a history linked from `v`, the view data of commit `k`: `v` for `k = 0`, otherwise the
    data commit `k - 1` ended with. -/
theorem linked_view_data {v : C} {h : List (CommittedExecution E C)} (hl : Linked (some v) h)
    {k : Nat} {c' : CommittedExecution E C} (hk : h[k]? = some c') :
    (k = 0 ∧ c'.view.data = v) ∨
      ∃ k0 c Λ, k = k0 + 1 ∧ h[k0]? = some c ∧ commitFinalView c = some Λ ∧ Λ.data = c'.view.data := by
  cases k with
  | zero =>
    have := (linked_getElem hl).1 c' hk
    exact .inl ⟨rfl, (Option.some.inj this).symm⟩
  | succ k0 =>
    obtain ⟨c, hc⟩ := getElem?_of_le hk (Nat.le_succ k0)
    have hlk := (linked_getElem hl).2 k0 c c' hc hk
    cases hf : commitFinalView c with
    | none => rw [hf] at hlk; cases hlk
    | some Λ =>
      rw [hf] at hlk
      exact .inr ⟨k0, c, Λ, rfl, hc, hf, Option.some.inj hlk⟩

namespace StandardRegistry

variable {N K Key Req : Type} (R : StandardRegistry N K E Msg Key Req)

theorem admin_origin {v : C} {h : List (CommittedExecution E C)} (hl : Linked (some v) h)
    (hA : R.AdminAdded h) :
    ∀ (k : Nat), ∀ cm Λ' e, h[k]? = some cm → commitFinalView cm = some Λ' → R.admin Λ'.data e →
      R.admin v e ∨ ∃ (i : Nat), ∃ cmi, i ≤ k ∧ h[i]? = some cmi ∧ R.GrantsAdmin cmi e := by
  intro k
  induction k with
  | zero =>
    intro cm Λ' e hk hf he
    rcases hA cm (mem_of_getElem?_some hk) Λ' e hf he with hv | hg
    · rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨k0, _, _, hk0, _⟩
      · rw [hd] at hv; exact .inl hv
      · cases hk0
    · exact .inr ⟨0, cm, Nat.le_refl _, hk, hg⟩
  | succ k ih =>
    intro cm Λ' e hk hf he
    rcases hA cm (mem_of_getElem?_some hk) Λ' e hf he with hv | hg
    · cases linked_view_data hl hk with
      | inl h0 => exact absurd h0.1 (Nat.succ_ne_zero k)
      | inr h1 =>
        obtain ⟨k0, c, Λ, hk0, hc, hfc, hd⟩ := h1
        cases hk0
        rw [← hd] at hv
        rcases ih c Λ e hc hfc hv with h0 | ⟨i, cmi, hi, hcmi, hg⟩
        · exact .inl h0
        · exact .inr ⟨i, cmi, Nat.le_succ_of_le hi, hcmi, hg⟩
    · exact .inr ⟨k + 1, cm, Nat.le_refl _, hk, hg⟩

end StandardRegistry

/-- **SEL-14 (admin authority provenance)**, the stated proposition `AdminAuthorityProvenance`. -/
theorem admin_authority_provenance {N K Key Req : Type} (R : StandardRegistry N K E Msg Key Req) :
    AdminAuthorityProvenance R :=
  fun _ _ hl hA => R.admin_origin hl hA

end

end Entelia.SEL
