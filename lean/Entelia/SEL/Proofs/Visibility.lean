/-
  Entelia-SEL — Proofs: authorized observation through the User executor (`spec/sel.md`: the User Executor
  contract egress, authorized observation)

  What a user can see of a Session through its User executor (`UserExecutor.Visible`, the
  egress relation) is authorized, on any history linked from creation data with an
  empty record that satisfies the User executor contract:
  * every visible item (a key's status or its recorded task result) is about an input that was
    admitted, in the commit introducing its record entry, as `BoundAuthorized` for the
    executor's creation principal and the delegations of that commit's view;
  * it is visible only to that principal or to an observer the observer policy admits for that
    input: the principal is the creation principal throughout (stable principal and delegations).
  With `visible_result_grounded` (Session.lean), a visible new task result is moreover read as a
  reply through the endpoint of the original dispatch. No definition is added: these compose
  key retention (`RecordMonotone`), stable principal and delegations (`PrincipalStable`),
  `record_introduced` (ingress record correctness) and `principal_constant`.
-/

import Entelia.SEL.Proofs.IngressRecord
import Entelia.SEL.Proofs.SessionReady

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

namespace UserExecutor

variable {K Usr Cl Q Key Inp Rcpt Act Tgt Res : Type} {U : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt}
variable {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}

/-- The record entry of a key at the end of commit `k` was introduced by a commit `i ≤ k` that
    admitted its input as `BoundAuthorized` for the creation principal. -/
theorem entry_authorized (hl : Linked (some v) h) (hv : U.RecordEmpty v) (hc : U.Contract h) {κ : Key}
    {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)} {Λ' : LocalView E (MessageMultiset Msg)}
    {e : Ingress.Entry Inp Rcpt} (hk : h[k]? = some cm) (hf : commitFinalView cm = some Λ')
    (he : U.record Λ'.data κ = some e) :
    ∃ (i : Nat), ∃ cmi, i ≤ k ∧ h[i]? = some cmi ∧ U.record cmi.view.data κ = none ∧
      ∃ u₀, U.principal v = some u₀ ∧
        BoundAuthorized U.authorization U.cred U.dec u₀ (U.delegations cmi.view.data) e.input := by
  obtain ⟨i, cmi, Λi, e₁, hik, hi, hfi, hnone, he₁, hin⟩ := record_introduced hl hv hc k cm Λ' e hk hf he
  obtain ⟨u₀, hu₀, hb⟩ := ((hc.monotone cmi (mem_of_getElem?_some hi) Λi hfi κ).2.2.1 hnone e₁ he₁).2
  have hp := (principal_constant U.principal hl hc.principal i cmi hi).1
  refine ⟨i, cmi, hik, hi, hnone, u₀, ?_, ?_⟩
  · rw [← hp]; exact hu₀
  · rw [← hin]; exact hb

/-- **Authorized observation, status.** On a history linked from creation data `v` with an empty
    record and satisfying the User executor contract, a key's status visible to `u` at the end of
    commit `k` is about an input admitted, by the commit introducing its entry, as
    `BoundAuthorized` for the creation principal `u₀`, and `u` is `u₀` or an observer the policy
    admits for that input. -/
theorem visible_status_authorized (hl : Linked (some v) h) (hv : U.RecordEmpty v) (hc : U.Contract h)
    {R : TaskResults Msg Key Res} {policy : Usr → Usr → Inp → Prop} {u : Usr} {κ : Key} {e : Ingress.Entry Inp Rcpt}
    {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)} {Λ' : LocalView E (MessageMultiset Msg)}
    (hk : h[k]? = some cm) (hf : commitFinalView cm = some Λ') (hvis : U.Visible R policy u Λ'.data (.status κ e)) :
    ∃ u₀, U.principal v = some u₀ ∧ (u = u₀ ∨ policy u₀ u e.input) ∧
      ∃ (i : Nat), ∃ cmi, i ≤ k ∧ h[i]? = some cmi ∧ U.record cmi.view.data κ = none ∧
        BoundAuthorized U.authorization U.cred U.dec u₀ (U.delegations cmi.view.data) e.input := by
  obtain ⟨he, u₁, hu₁, hobs⟩ := hvis
  obtain ⟨i, cmi, hik, hi, hnone, u₀, hu₀, hb⟩ := entry_authorized hl hv hc hk hf he
  have hp := (principal_constant U.principal hl hc.principal k cm hk).2 Λ' hf
  have : u₁ = u₀ := Option.some.inj (hu₁.symm.trans (hp.trans hu₀))
  subst this
  exact ⟨u₁, hu₀, hobs, i, cmi, hik, hi, hnone, hb⟩

/-- **Authorized observation, task result.** The same for a recorded task result visible to `u`:
    it belongs to a key whose input was admitted as `BoundAuthorized` for the creation principal
    `u₀`, and `u` is `u₀` or an observer the policy admits for that input. -/
theorem visible_result_authorized (hl : Linked (some v) h) (hv : U.RecordEmpty v) (hc : U.Contract h)
    {R : TaskResults Msg Key Res} {policy : Usr → Usr → Inp → Prop} {u : Usr} {κ : Key} {r : Res}
    {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)} {Λ' : LocalView E (MessageMultiset Msg)}
    (hk : h[k]? = some cm) (hf : commitFinalView cm = some Λ') (hvis : U.Visible R policy u Λ'.data (.result κ r)) :
    ∃ e u₀, U.record Λ'.data κ = some e ∧ U.principal v = some u₀ ∧ (u = u₀ ∨ policy u₀ u e.input) ∧
      ∃ (i : Nat), ∃ cmi, i ≤ k ∧ h[i]? = some cmi ∧ U.record cmi.view.data κ = none ∧
        BoundAuthorized U.authorization U.cred U.dec u₀ (U.delegations cmi.view.data) e.input := by
  obtain ⟨-, e, u₁, he, hu₁, hobs⟩ := hvis
  obtain ⟨i, cmi, hik, hi, hnone, u₀, hu₀, hb⟩ := entry_authorized hl hv hc hk hf he
  have hp := (principal_constant U.principal hl hc.principal k cm hk).2 Λ' hf
  have : u₁ = u₀ := Option.some.inj (hu₁.symm.trans (hp.trans hu₀))
  subst this
  exact ⟨e, u₁, he, hu₀, hobs, i, cmi, hik, hi, hnone, hb⟩

end UserExecutor

end

end Entelia.SEL
