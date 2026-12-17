/-
  Entelia-SEL — Proofs: member record soundness (member record grounding), migration correctness (d) (Attach
  grounding), response correctness (b) delegated (delegated response grounding)
  (`spec/sel.md`: the member record, member migration, the User Interaction contract)

  `member_record_grounding`, `attach_grounding`, `delegated_response_grounding`: the stated
  propositions (migration correctness (d) and response correctness (b) carry a distinct-executor
  hypothesis).

  * member record soundness: member record is linked from data with no member records, so a backward search
    finds the commit that added `e` (`member_introduced`): an Attach, or a `member` notice read
    through `e`. The notice was written through `ē` by a retained commit (message provenance,
    `read_written_at_or_before`); retention of the writer's environment and of the registry's end
    over the interval gives the parent relation at `j` (Core's `reg`).
  * migration correctness (d), response correctness (b): the message read was written through the other end
    by a strictly earlier retained commit of another executor (`read_written_earlier`), whose retained
    history satisfies `MovedInDetach` (resp. `ResponsesAuthorized`).
-/

import Entelia.SEL.Proofs.RunOrder
import Entelia.SEL.Proofs.AdminAuthorityProvenance

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

/-! ## The member record on a history -/

section History

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace StandardRegistry

variable {N K Key Req : Type} (R : StandardRegistry N K E Msg Key Req)

/-- A member record at the end of a commit of a history linked from data with no member
    records was added by an earlier or the same commit: on a `member` notice read through it, or
    by an Attach. -/
theorem member_introduced {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}
    (hl : Linked (some v) h) (hv : ∀ e', ¬ R.members v e') (hM : R.MemberRecord h) :
    ∀ (k : Nat), ∀ cm Λ' e, h[k]? = some cm → commitFinalView cm = some Λ' → R.members Λ'.data e →
      ∃ cmi ∈ h, (∃ μ, R.notice μ = some .member ∧ ReadsMessage cmi e μ) ∨ R.Attaches cmi e := by
  intro k
  induction k with
  | zero =>
    intro cm Λ' e hk hf he
    rcases (hM cm (mem_of_getElem?_some hk) Λ' e hf).1 he with hve | hadd
    · exfalso
      rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨k0, _, _, hk0, _⟩
      · rw [hd] at hve; exact hv e hve
      · cases hk0
    · exact ⟨cm, mem_of_getElem?_some hk, hadd⟩
  | succ k ih =>
    intro cm Λ' e hk hf he
    rcases (hM cm (mem_of_getElem?_some hk) Λ' e hf).1 he with hve | hadd
    · cases linked_view_data hl hk with
      | inl h0 => exact absurd h0.1 (Nat.succ_ne_zero k)
      | inr h1 =>
        obtain ⟨k0, c, Λ, hk0, hc, hfc, hd⟩ := h1
        cases hk0
        rw [← hd] at hve
        exact ih c Λ e hc hfc hve
    · exact ⟨cm, mem_of_getElem?_some hk, hadd⟩

end StandardRegistry

end History

/-! ## Statements over runs -/

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {N K Key Req : Type}

/-- **Member record soundness (member record grounding)**, the stated proposition `MemberRecordGrounding`. -/
theorem member_record_grounding (ℓ : C → C → Prop) (M0 : RawState4 U E C) (ρM : EnvironmentInterpretation E C)
    (R : StandardRegistry N K E Msg Key Req) : MemberRecordGrounding (W := W) ℓ M0 ρM R := by
  intro tr j creR cm Λ' e hrun hcan hj ⟨v, hl, hv⟩ hM hlast hf he
  have hcm : cm ∈ retainedHistory creR (tr.take j) := List.mem_of_getLast? hlast
  obtain ⟨k, hk⟩ := exists_getElem?_of_mem hcm
  obtain ⟨cmi, hcmi, hnotice | hatt⟩ := R.member_introduced hl hv hM k cm Λ' e hk hf he
  · obtain ⟨μ, hμn, i, u, w, hi, hμ⟩ := hnotice
    obtain ⟨creW, c', hc', -, i0, u0, v0, hi0, hv0⟩ := read_written_at_or_before hrun hcan hj hcmi hi hμ
    refine .inr ⟨creW, c', hc', μ, hμn, ⟨i0, u0, v0, hi0, hv0⟩, fun _ hEnv hHold => ?_⟩
    have hlt := (retained_commitsAt j hc').2
    obtain ⟨href, hown⟩ := hEnv j (by omega) (Nat.le_refl _)
    have hR := hHold j (by omega) (Nat.le_refl _)
    exact ⟨href, hown, by rw [Endpoint.dual_dual]; exact hR⟩
  · exact .inl ⟨cmi, hcmi, hatt⟩

/-- **Migration correctness (d) (Attach grounding)**, the stated proposition `AttachGrounding`. -/
theorem attach_grounding (ℓ : C → C → Prop) (M0 : RawState4 U E C) (R : StandardRegistry N K E Msg Key Req) :
    AttachGrounding (W := W) ℓ M0 R := by
  intro tr j creR2 cm e hrun hcan hj hcm hdet μ qb μm _ hmoved hread hself
  obtain ⟨i, u, w, hi, hμ⟩ := hread
  obtain ⟨creS, cms, hcms, -, hlt, hw⟩ := read_written_earlier hrun hcan hj hcm hi hμ hself
  have hMD := hdet creS cms hcms qb.dual μm μ e hmoved hw
  obtain ⟨k, hk⟩ := exists_getElem?_of_mem hcms
  obtain ⟨htr, hoff, ro, hro, hcons, hle⟩ := hMD k cms hk qb.dual μm μ e hmoved hw
  exact ⟨creS, k, cms, hk, hlt, htr, hoff, ro, hro, hcons, hle⟩

/-- **Response correctness (b), delegated responses**, the stated proposition `DelegatedResponseGrounding`. -/
theorem delegated_response_grounding {K Usr Cl Q Key Inp Rcpt Act Tgt Ans : Type} (ℓ : C → C → Prop)
    (M0 : RawState4 U E C) (Ux : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt)
    (response : Msg → Option (E × Usr × Ans)) (responseOf : Inp → Option (E × Ans)) (respond : E → Q) :
    DelegatedResponseGrounding (W := W) ℓ M0 Ux response responseOf respond := by
  intro tr j creI cm p μ ι u r hrun hcan hj hcm hresp hread hauth hself
  obtain ⟨i, u', w, hi, hμ⟩ := hread
  obtain ⟨creS, cms, hcms, -, hlt, hw⟩ := read_written_earlier hrun hcan hj hcm hi hμ hself
  have hRA := hauth creS cms hcms p.dual μ ι u r hresp hw
  exact ⟨creS, cms, hcms, hlt, hw, hRA cms hcms p.dual μ ι u r hresp hw⟩

end Run

end Entelia.SEL
