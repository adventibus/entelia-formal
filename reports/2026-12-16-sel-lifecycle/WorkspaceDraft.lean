import Entelia.SEL
set_option linter.unusedSectionVars false
namespace Entelia.SEL.Draft2
open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core Entelia.SEL

section
variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]
local notation "C" => MessageMultiset Msg
variable {S Key Op Scope Out Cred : Type} (W : Workspace E Msg S Key Op Scope Out Cred)

/-- W0 with T0's closed-channel rule. -/
def ScopeRecordKept (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat) cm sc sc', h[k]? = some cm → W.viewScopes cm = some sc → W.finalScopes cm = some sc' →
    (∀ e σ, sc e = some σ → sc' e = some σ ∨ (sc' e = none ∧ Tool.ClosedBy h k e)) ∧
    ∀ e σ, sc e = none → sc' e = some σ →
      (∀ (i : Nat) ci, i < k → h[i]? = some ci → ¬ Tool.ClosesChannel ci e) ∧
      ∃ (j : Nat), ∃ cb f sg κ, cm.steps[j]? = some (LocalStep.duplicate cb f sg) ∧ e = ⟨f, sg⟩ ∧
        W.Introduces cm cb κ (.narrow σ) (.narrowed ⟨f, sg.flip⟩)

variable {W} {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}

theorem scope_forward (hl : Linked (some v) h) (hd : W.ScopesDecode h) (hk : ScopeRecordKept W h) {e : Endpoint E} {σ : Scope}
    {i : Nat} {ci : CommittedExecution E (MessageMultiset Msg)} {sci : Endpoint E → Option Scope}
    (hi : h[i]? = some ci) (hfi : W.finalScopes ci = some sci) (hei : sci e = some σ) :
    ∀ (n : Nat) cj scj, h[i + n]? = some cj → W.finalScopes cj = some scj →
      scj e = some σ ∨ (scj e = none ∧ Tool.ClosedBy h (i + n) e) := by
  intro n
  induction n with
  | zero =>
    intro cj scj hj hfj
    rw [Nat.add_zero, hi] at hj; cases hj
    rw [hfi] at hfj; cases hfj
    exact .inl hei
  | succ n ih =>
    intro cj scj hj hfj
    have hj' : h[i + n + 1]? = some cj := hj
    obtain ⟨cp, hp⟩ := getElem?_of_le hj' (Nat.le_succ (i + n))
    obtain ⟨scv, hv⟩ := (hd cj (mem_of_getElem?_some hj')).1
    have hfp : W.finalScopes cp = some scv := by rw [W.finalScopes_eq_viewScopes hl hp hj']; exact hv
    rcases ih cp scv hp hfp with h1 | ⟨h1, a, ca, ha, hca, hcl⟩
    · exact (hk _ cj scv scj hj' hv hfj).1 e σ h1
    · refine .inr ⟨?_, a, ca, Nat.le_succ_of_le ha, hca, hcl⟩
      cases hs : scj e with
      | none => rfl
      | some σ' => exact (((hk _ cj scv scj hj' hv hfj).2 e σ' h1 hs).1 a ca (Nat.lt_succ_of_le ha) hca hcl).elim

/-- SEL-6's first conjunct is kept: a scope is set by at most one commit, after removals too. -/
theorem set_once (hl : Linked (some v) h) (hd : W.ScopesDecode h) (hk : ScopeRecordKept W h) :
    ∀ (i j : Nat) cmi cmj e σi σj, h[i]? = some cmi → h[j]? = some cmj →
      W.SetsScope cmi e σi → W.SetsScope cmj e σj → i = j := by
  have key : ∀ (i j : Nat) cmi cmj e σi σj, i < j → h[i]? = some cmi → h[j]? = some cmj →
      W.SetsScope cmi e σi → W.SetsScope cmj e σj → False := by
    intro i j cmi cmj e σi σj hij hi hj ⟨_, sci', _, hfi, _, hei⟩ ⟨scj, scj', hvj, hfj, hej, hej'⟩
    obtain ⟨n, rfl⟩ : ∃ n, j = i + n + 1 := ⟨j - i - 1, by omega⟩
    obtain ⟨cp, hp⟩ := getElem?_of_le hj (Nat.le_succ (i + n))
    have hfp : W.finalScopes cp = some scj := by rw [W.finalScopes_eq_viewScopes hl hp hj]; exact hvj
    rcases scope_forward hl hd hk hi hfi hei n cp scj hp hfp with h1 | ⟨_, a, ca, ha, hca, hcl⟩
    · rw [hej] at h1; cases h1
    · exact ((hk _ cmj scj scj' hj hvj hfj).2 e σj hej hej').1 a ca (Nat.lt_succ_of_le ha) hca hcl
  intro i j cmi cmj e σi σj hi hj hsi hsj
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (key i j cmi cmj e σi σj hij hi hj hsi hsj).elim
  · exact hij
  · exact (key j i cmj cmi e σj σi hij hj hi hsj hsi).elim
end

section Run
variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]
local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- SEL10's "BoundAuthorized for `u`" on the delegated path, from existing contracts only: the
    responder is the User executor's principal, or held a delegation for responding to `ι` when
    that executor admitted the response. -/
theorem delegated_responder_bound {K Usr Cl Q Key Inp Rcpt Act Tgt Ans : Type} {ℓ : C → C → Prop} {M0 : RawState4 U E C}
    {Ux : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt} {response : Msg → Option (E × Usr × Ans)}
    {responseOf : Inp → Option (E × Ans)} {respond : E → Q} {tr : List (TraceStep W X U E C)} {j : Nat} {creI : ExecutorIdentity U}
    {cm : CommittedExecution E C} {p : Endpoint E} {μ : Msg} {ι : E} {u : Usr} {r : Ans}
    (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) (hj : j ≤ tr.length) (hcm : cm ∈ retainedHistory creI (tr.take j))
    (hresp : response μ = some (ι, u, r)) (hread : ReadsMessage cm p μ)
    (hself : ∀ cm' ∈ retainedHistory creI (tr.take j), ¬ WritesMessage cm' p.dual μ)
    (hU : ∀ creS, ∀ cms ∈ retainedHistory creS (tr.take j), ∀ p' μ' ι' u' r', response μ' = some (ι', u', r') → WritesMessage cms p' μ' →
      Ux.ResponsesAuthorized response responseOf respond (retainedHistory creS (tr.take j)) ∧
      Ux.Contract (retainedHistory creS (tr.take j)) ∧
      ∃ v, Linked (some v) (retainedHistory creS (tr.take j)) ∧ Ux.RecordEmpty v) :
    ∃ creS, ∃ cms ∈ retainedHistory creS (tr.take j), cms.traceIndex < cm.traceIndex ∧ WritesMessage cms p.dual μ ∧
      ∃ v u₀, Linked (some v) (retainedHistory creS (tr.take j)) ∧ Ux.principal v = some u₀ ∧
        ∃ cmi ∈ retainedHistory creS (tr.take j), u = u₀ ∨ Ux.delegations cmi.view.data u (respond ι) := by
  obtain ⟨creS, cms, hcms, hlt, hw, κ, e, hrec, -, hdec, c, hau, -⟩ := delegated_response_grounding (W := W) ℓ M0 Ux response responseOf respond
    tr j creI cm p μ ι u r hrun hcan hj hcm hresp hread (fun a b d p' μ' ι' u' r' h1 h2 => (hU a b d p' μ' ι' u' r' h1 h2).1) hself
  obtain ⟨-, hC, v, hl, hv⟩ := hU creS cms hcms p.dual μ ι u r hresp hw
  obtain ⟨k, hk⟩ := exists_getElem?_of_mem hcms
  have fin : ∀ (k : Nat) (c0 : CommittedExecution E C) Λ', (retainedHistory creS (tr.take j))[k]? = some c0 → commitFinalView c0 = some Λ' →
      Ux.record Λ'.data κ = some e → ∃ u₀, Ux.principal v = some u₀ ∧
        ∃ cmi ∈ retainedHistory creS (tr.take j), u = u₀ ∨ Ux.delegations cmi.view.data u (respond ι) := by
    intro k c0 Λ' hk0 hf he
    obtain ⟨i, cmi, -, hi, -, u₀, hu₀, u', c', hau', -, hor⟩ := UserExecutor.entry_authorized hl hv hC hk0 hf he
    rw [hau] at hau'; cases hau'
    rw [hdec] at hor
    exact ⟨u₀, hu₀, cmi, mem_of_getElem?_some hi, hor⟩
  have : ∃ u₀, Ux.principal v = some u₀ ∧ ∃ cmi ∈ retainedHistory creS (tr.take j), u = u₀ ∨ Ux.delegations cmi.view.data u (respond ι) := by
    rcases hrec with hview | ⟨Λ', hf, he⟩
    · rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨k0, c0, Λ, -, hc0, hfc, hd⟩
      · rw [hd] at hview; rw [hv κ] at hview; cases hview
      · rw [← hd] at hview; exact fin k0 c0 Λ hc0 hfc hview
    · exact fin k cms Λ' hk hf he
  obtain ⟨u₀, hu₀, hrest⟩ := this
  exact ⟨creS, cms, hcms, hlt, hw, v, u₀, hl, hu₀, hrest⟩
end Run
#print axioms set_once
#print axioms delegated_responder_bound
end Entelia.SEL.Draft2
