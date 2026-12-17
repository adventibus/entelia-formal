/-
  Entelia-SEL — Proofs: resolution correctness (c), the registry's link of binding provenance
  (`spec/sel.md`: hierarchical resolution)

  On one standard registry's history, from its contract alone (no new hypothesis):
  * `forward_origin`: on a history linked from data with no outstanding forward
    (`ForwardEmpty`), every entry `F(κ') = (ρ, κ)` of a commit's view was recorded by a forward
    with key `κ'` written in an earlier commit. That forward was for a resolve request with key
    `κ`, read through `ρ` in that commit, for a name with no local entry, with budget one more,
    admitted by `Fwd` (`ForwardRecordIn`, `ForwardRuleIn`);
  * `resolve_answer_provenance` (one hop of resolution correctness (c)): every ok-binding answer `reply(κ,
    ok(bound g))` the registry writes through `c̄` answers a resolve request `call(κ, q)` read
    through `c̄` at or before it and accepted, and is written in a commit that transfers `g` over
    `c̄`. In that commit, `g` is either
    - a fresh binding: the new end of a dup across the entry of `q`'s name in a committed table;
      or
    - passed on: the upstream answer `reply(κ', ok(bound g₀))` read through the environment
      endpoint `d` for the outstanding forward `F(κ') = (c̄, κ)` (`g = g₀` or a dup across
      `g₀`). That forward was written through an environment endpoint in an earlier commit, for
      a request with key `κ` read through `c̄`, for a name with no local entry, admitted by
      `Fwd`.

  The chain (resolution correctness (c) along `r₀, r₁, …`) applies this link at each registry and call
  correspondence (`call_correspondence`) across each forwarding channel, with the upstream registry as replier
  and `ResolveResult` as its result relation. The requester's caller discipline (common executor contracts)
  identifies the request a forward was written for with the request answered; Pv1 and Pv3 are call
  correspondence's run hypotheses (hierarchical resolution).
-/

import Entelia.SEL.Proofs.Resolution

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace StandardRegistry

variable {N K Key Req : Type} {R : StandardRegistry N K E Msg Key Req}

/-- A forward recorded at commit `k₀`, with key `κ'`, for the resolve request with key `κ` read
    through `ρ` in that commit. -/
def ForwardRecorded (R : StandardRegistry N K E Msg Key Req) (cm₀ : CommittedExecution E C) (κ' : Key)
    (ρ : Endpoint E) (κ : Key) : Prop :=
  ∃ d wo n k' ro, R.ForwardWrite cm₀ d wo κ' n k' ∧ R.ResolveRead cm₀ ρ ro κ n (k' + 1) ∧
    R.core.entry cm₀.view.data n = none ∧ R.fwd cm₀.view ρ n

/-- Every outstanding forward of a commit's view was recorded by a forward of an earlier commit,
    on a history linked from data with no outstanding forward. -/
theorem forward_origin {v : C} {h : List (CommittedExecution E C)} (hl : Linked (some v) h)
    (hv : R.ForwardEmpty v) (hF : R.ForwardRule h) :
    ∀ (k : Nat), ∀ cm κ' ρ κ, h[k]? = some cm → R.forward cm.view.data κ' = some (ρ, κ) →
      ∃ k₀ cm₀, k₀ < k ∧ h[k₀]? = some cm₀ ∧ R.ForwardRecorded cm₀ κ' ρ κ := by
  intro k
  induction k with
  | zero =>
    intro cm κ' ρ κ hk he
    rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨_, _, _, h0, _⟩
    · rw [hd, hv κ'] at he; cases he
    · cases h0
  | succ k ih =>
    intro cm κ' ρ κ hk he
    rcases linked_view_data hl hk with ⟨h0, -⟩ | ⟨k0, c, Λ, hk0, hc, hfc, hd⟩
    · cases h0
    injection hk0 with hk0; subst hk0
    rw [← hd] at he
    obtain ⟨hrule, hrec⟩ := hF.1 c (mem_of_getElem?_some hc)
    have fresh : R.forward c.view.data κ' ≠ some (ρ, κ) →
        ∃ k₀ cm₀, k₀ < k + 1 ∧ h[k₀]? = some cm₀ ∧ R.ForwardRecorded cm₀ κ' ρ κ := fun hin => by
      obtain ⟨d, mo, n, k', hw⟩ := (hrec Λ hfc κ').1 (ρ, κ) he hin
      obtain ⟨src, hsrc, -⟩ := hrule
      obtain ⟨ρ', κ'', hread, hentry, hfwd, -, hfin⟩ := hsrc d mo κ' n k' hw
      have he' := he
      rw [hfin Λ hfc] at he'
      injection he' with he'; injection he' with hρ hκ; subst hρ hκ
      exact ⟨k, c, Nat.lt_succ_self _, hc, d, mo, n, k', src mo, hw, hread, hentry, hfwd⟩
    cases hfv : R.forward c.view.data κ' with
    | none => exact fresh (by rw [hfv]; intro h0; cases h0)
    | some x =>
      obtain ⟨ρx, κx⟩ := x
      rcases (hrec Λ hfc κ').2 ρx κx hfv with hk | ⟨hn, -⟩
      · rw [hk] at he
        injection he with he; injection he with hρ hκ; subst hρ hκ
        obtain ⟨k₀, cm₀, hlt, hk₀, hr⟩ := ih c κ' ρx κx hc hfv
        exact ⟨k₀, cm₀, Nat.lt_succ_of_lt hlt, hk₀, hr⟩
      · rw [hn] at he; cases he

/-- **Caller discipline on the forwarding channel** (call correspondence's (common executor contracts) for
    the registry's own forwards): in a history with `ForwardRule`, two forward occurrences with the same key
    are the same occurrence, so they carry the same request. -/
theorem forward_key_unique {h : List (CommittedExecution E C)} (hF : R.ForwardRule h) {i j : Nat}
    {cmi cmj : CommittedExecution E C} (hi : h[i]? = some cmi) (hj : h[j]? = some cmj) {d d' : Endpoint E}
    {moi moj : MessageOccurrence Msg} {κ' : Key} {ni nj : N} {ki kj : Nat}
    (hwi : R.ForwardWrite cmi d moi κ' ni ki) (hwj : R.ForwardWrite cmj d' moj κ' nj kj) :
    i = j ∧ moi = moj := by
  have hij := hF.2 i j cmi cmj d d' moi moj κ' ni nj ki kj hi hj hwi hwj
  subst hij
  rw [hi] at hj; injection hj with hj; subst hj
  obtain ⟨-, -, -, huniq⟩ := forward_nonbranching (hF.1 cmi (mem_of_getElem?_some hi)).1
  exact ⟨rfl, huniq d d' moi moj κ' ni nj ki kj hwi hwj⟩

/-- **One hop of resolution correctness (c)** (binding provenance at a registry): every ok-binding answer the
    registry writes through `c̄` answers an accepted resolve request read through `c̄` no later,
    and its commit transfers the binding over `c̄`. The binding is a fresh one by the local
    table, or passed on from the upstream answer to a forward recorded earlier for a request
    with the same key through `c̄`, for a name with no local entry, admitted by `Fwd`. -/
theorem resolve_answer_provenance {v : C} {h : List (CommittedExecution E C)} (hl : Linked (some v) h)
    (hv : R.ForwardEmpty v) (hC : R.Contract h) {cb : Endpoint E} {mo : MessageOccurrence Msg} {κ : Key}
    {g : Endpoint E} (hw : WriteOccurrence h mo cb) (hr : R.protocol.reply mo.message = some (κ, .ok (.bound g))) :
    ∃ ro q n k, ReadOccurrence h ro cb ∧ R.protocol.call ro.message = some (κ, q) ∧ R.resolve q = some (n, k) ∧
      ro.step.1 ≤ mo.step.1 ∧ (∃ Λ, viewAt h ro.step = some Λ ∧ R.resolveAccepts Λ cb q) ∧
      ∃ cm, h[mo.step.1]? = some cm ∧ (∃ (j : Nat), cm.steps[j]? = some (LocalStep.transfer g cb)) ∧
        ((∃ (i : Nat), ∃ e f σ, cm.steps[i]? = some (LocalStep.duplicate e f σ) ∧ g = ⟨f, σ⟩ ∧
            (R.core.entry cm.view.data n = some e ∨
              ∃ Λ', commitFinalView cm = some Λ' ∧ R.core.entry Λ'.data n = some e)) ∨
         ∃ g₀ d κ' μ, R.ρE.registryRef cm.view.data = some (.endpoint d) ∧
           R.protocol.reply μ = some (κ', .ok (.bound g₀)) ∧ ReadsMessage cm d μ ∧
           (g = g₀ ∨ ∃ (i : Nat), ∃ f σ, cm.steps[i]? = some (LocalStep.duplicate g₀ f σ) ∧ g = ⟨f, σ⟩) ∧
           ∃ k₀ cm₀, k₀ < mo.step.1 ∧ h[k₀]? = some cm₀ ∧ R.ForwardRecorded cm₀ κ' cb κ) := by
  obtain ⟨ro, q, hro, hcall, hle, hacc, cm, hcm, hrs⟩ := hC.resolve cb mo κ (.bound g) hw hr
  obtain ⟨n, k, hres, htr, hcase⟩ := hrs
  refine ⟨ro, q, n, k, hro, hcall, hres, hle, hacc, cm, hcm, htr, ?_⟩
  rcases hcase with hloc | ⟨g₀, ⟨d, κ', μ, hd, hfw, hrep, hrd, -⟩, hg⟩
  · exact .inl hloc
  · obtain ⟨k₀, cm₀, hlt, hk₀, hrec⟩ := forward_origin hl hv hC.forward mo.step.1 cm κ' cb κ hcm hfw
    exact .inr ⟨g₀, d, κ', μ, hd, hrep, hrd, hg, k₀, cm₀, hlt, hk₀, hrec⟩

end StandardRegistry

end

end Entelia.SEL
