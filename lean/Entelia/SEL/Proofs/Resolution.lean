/-
  Entelia-SEL — Proofs: resolution correctness (a), (b), bounded and non-branching forwarding
  (`spec/sel.md`: hierarchical resolution; the rest of resolution correctness is derived, the theorems of
  the library)

  Occurrences are Core's `MessageOccurrence` (message provenance's multiset occurrences, copy index included);
  no other occurrence model is used.

  * `forward_nonbranching` (step 2, (b)): in a commit with `ForwardRuleIn`, every forward
    occurrence is for a resolve occurrence read in the same commit, for a name with no local
    entry (a local refusal is never forwarded), with budget one more; distinct forward
    occurrences are for distinct read occurrences and carry distinct keys.
  * `forward_copies`: a forward message is written with exactly one copy, so with
    `ForwardKeysFresh` the registry writes it once in its history; by message provenance
    (`message_provenance`: occurrences read at a place are at most those written there) it is
    read at most once upstream. A read occurrence therefore has at most one forward successor
    and a forward occurrence at most one reading successor: the forwards caused by one request
    form a path, not a tree.
  * `forwarding_chain_bounded` ((a)): along a chain of hops in which each hop's forward is for
    its read and the next hop reads that forward's message, the budget decreases by one per
    hop, so a chain from a request with budget `k` has at most `k` forwards. No completion is
    claimed.
-/

import Entelia.SEL.Proofs.IngressRecord

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace StandardRegistry

variable {N K Key Req : Type} (R : StandardRegistry N K E Msg Key Req)

/-- The forward occurrence `wo` of commit `cm` is for the resolve occurrence `ro` read in `cm`:
    the same name, with budget one less. -/
def ForwardOf (cm : CommittedExecution E C) (ro wo : MessageOccurrence Msg) : Prop :=
  ∃ d κ' n k' ρ κ, R.ForwardWrite cm d wo κ' n k' ∧ R.ResolveRead cm ρ ro κ n (k' + 1)

variable {R}

/-- **Non-branching forwarding, local refusal final (resolution correctness (b))**: the forward occurrences of
    a commit inject into its resolve read occurrences; each is for a name with no local entry,
    admitted by `Fwd`, and distinct forward occurrences carry distinct keys. -/
theorem forward_nonbranching {cm : CommittedExecution E C} (hF : R.ForwardRuleIn cm) :
    ∃ src : MessageOccurrence Msg → MessageOccurrence Msg,
      (∀ d wo κ' n k', R.ForwardWrite cm d wo κ' n k' →
        R.ForwardOf cm (src wo) wo ∧ R.core.entry cm.view.data n = none ∧ ∃ ρ, R.fwd cm.view ρ n) ∧
      (∀ d d' wo wo' κ₁ κ₂ n₁ n₂ k₁ k₂, R.ForwardWrite cm d wo κ₁ n₁ k₁ → R.ForwardWrite cm d' wo' κ₂ n₂ k₂ →
        src wo = src wo' → wo = wo') ∧
      (∀ d d' wo wo' κ' n₁ n₂ k₁ k₂, R.ForwardWrite cm d wo κ' n₁ k₁ → R.ForwardWrite cm d' wo' κ' n₂ k₂ →
        wo = wo') := by
  obtain ⟨src, hsrc, hinj⟩ := hF
  refine ⟨src, fun d wo κ' n k' hw => ?_, fun d d' wo wo' κ₁ κ₂ n₁ n₂ k₁ k₂ hw hw' hs =>
    hinj d d' wo wo' κ₁ κ₂ n₁ n₂ k₁ k₂ hw hw' (.inl hs),
    fun d d' wo wo' κ' n₁ n₂ k₁ k₂ hw hw' => hinj d d' wo wo' κ' κ' n₁ n₂ k₁ k₂ hw hw' (.inr rfl)⟩
  obtain ⟨ρ, κ, hread, hentry, hfwd, -, -⟩ := hsrc d wo κ' n k' hw
  exact ⟨⟨d, κ', n, k', ρ, κ, hw, hread⟩, hentry, ρ, hfwd⟩

/-- A forward message is written with exactly one copy in its step: two copies would be two
    forward occurrences with one key. -/
theorem forward_copies {cm : CommittedExecution E C} (hF : R.ForwardRuleIn cm) {d : Endpoint E}
    {wo : MessageOccurrence Msg} {κ' : Key} {n : N} {k' : Nat} (hw : R.ForwardWrite cm d wo κ' n k')
    {d0 v : C} (hs : stepAt [cm] wo.step = some (LocalStep.write d d0 v)) :
    MessageMultiset.count wo.message v = 1 := by
  obtain ⟨-, -, -, huniq⟩ := forward_nonbranching hF
  obtain ⟨hρ, ⟨hstep, d1, v1, hs1, hcopy⟩, q', hcall, hres⟩ := hw
  rw [hs] at hs1
  injection hs1 with hs1
  injection hs1 with _ _ hv
  subst hv
  have hfw : ∀ c, c < MessageMultiset.count wo.message v →
      R.ForwardWrite cm d ⟨wo.step, wo.message, c⟩ κ' n k' := fun c hc =>
    ⟨hρ, ⟨hstep, d0, v, hs, hc⟩, q', hcall, hres⟩
  rcases Nat.lt_or_ge 1 (MessageMultiset.count wo.message v) with h2 | h1
  · have := huniq d d _ _ κ' n n k' k' (hfw 0 (by omega)) (hfw 1 h2)
    injection this with _ _ h01
    cases h01
  · omega

/-- **Bounded forwarding (resolution correctness (a))**: hops `0, …, m` with registries sharing the call and
    resolve decoders; at each hop `i < m` the forward `wo i` of commit `cm i` is for its read
    `ro i`, and hop `i + 1` reads that forward's message. If hop `0` reads `resolve(n, k)`, every
    hop `i ≤ m` reads `resolve(n, k - i)`, and `m ≤ k`. -/
theorem forwarding_chain_bounded (Rs : Nat → StandardRegistry N K E Msg Key Req)
    (hcall : ∀ i, (Rs i).protocol.call = (Rs 0).protocol.call) (hres : ∀ i, (Rs i).resolve = (Rs 0).resolve)
    (cm : Nat → CommittedExecution E C) (ro wo : Nat → MessageOccurrence Msg) (m : Nat)
    (hhop : ∀ i < m, (Rs i).ForwardOf (cm i) (ro i) (wo i))
    (hlink : ∀ i < m, (ro (i + 1)).message = (wo i).message)
    {n : N} {k : Nat} {ρ : Endpoint E} {κ : Key} (h0 : (Rs 0).ResolveRead (cm 0) ρ (ro 0) κ n k) :
    m ≤ k ∧ ∀ i ≤ m, ∃ κi q, (Rs 0).protocol.call (ro i).message = some (κi, q) ∧
      (Rs 0).resolve q = some (n, k - i) := by
  have key : ∀ i ≤ m, i ≤ k ∧ ∃ κi q, (Rs 0).protocol.call (ro i).message = some (κi, q) ∧
      (Rs 0).resolve q = some (n, k - i) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨-, q, hc, hr⟩ := h0
      exact ⟨Nat.zero_le _, κ, q, hc, by rw [Nat.sub_zero]; exact hr⟩
    | succ i ih =>
      intro hi
      obtain ⟨hik, κi, q, hc, hr⟩ := ih (by omega)
      obtain ⟨d, κ', n', k', ρ', κ'', ⟨-, -, q', hc', hr'⟩, -, q'', hc'', hr''⟩ := hhop i (by omega)
      rw [hcall i] at hc' hc''
      rw [hres i] at hr' hr''
      rw [hc] at hc''
      injection hc'' with hc''
      injection hc'' with _ hq
      subst hq
      rw [hr] at hr''
      injection hr'' with hr''
      injection hr'' with hn hk
      subst hn
      refine ⟨by omega, κ', q', by rw [hlink i (by omega)]; exact hc', ?_⟩
      rw [hr']
      congr 2
      omega
  exact ⟨(key m (Nat.le_refl _)).1, fun i hi => (key i hi).2⟩

end StandardRegistry

end

end Entelia.SEL
