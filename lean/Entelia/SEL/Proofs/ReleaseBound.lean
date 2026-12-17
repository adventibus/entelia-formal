/-
  Entelia-SEL — Proofs: release bounds (`spec/sel.md`: the call protocol, the Tool contract's record
  retention clause, the User Executor contract's key retention clause)

  The released keys of a Tool's end and the retired keys of a User executor are abstract sets
  (`Tool.released`, `UserExecutor.retired`), which only grow (a Tool's while the end's channel
  is open). With ordered keys (`ℕ`), a
  realization may keep each as one bound: a key is released exactly when it is below the bound
  of its end (`Tool.ReleaseBound`), and retired exactly when it is below the executor's bound
  (`UserExecutor.RetireBound`). Record retention and key retention then make the bound nondecreasing: a
  Tool's along every commit that does not close the end's channel, which may drop it
  (`releaseBound_monotone`), a User executor's along every commit (`retireBound_monotone`), and a Tool's
  bound passes a key only in a commit that reads a release of that key through the end
  (`releaseBound_grounded`). Like the issued-right counter for issued identities, this is a statement about
  such realizations; the contracts keep general keys.
-/

import Entelia.SEL.Proofs.IngressRecord

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace Tool

variable {S Req Res : Type} {T : Tool E Msg S Nat Req Res}

/-- A Tool with keys in `ℕ` keeps its released keys as one bound per end: `κ` is released for `c̄`
    in data `d` exactly when `κ < low d c̄`. A predicate on a realization, not a contract. -/
def ReleaseBound (T : Tool E Msg S Nat Req Res) (low : C → Endpoint E → Nat) : Prop :=
  ∀ d cb κ, T.released d cb κ ↔ κ < low d cb

/-- Under record retention, a release bound never decreases along a commit by which the end's channel is not
    closed (by it or an earlier commit): it is monotone over the end's lifetime. -/
theorem releaseBound_monotone {low : C → Endpoint E → Nat} (hb : T.ReleaseBound low)
    {h : List (CommittedExecution E C)} (hc : T.Contract h) {k : Nat} {cm : CommittedExecution E C}
    (hk : h[k]? = some cm) {Λ' : LocalView E C} (hf : commitFinalView cm = some Λ') (cb : Endpoint E)
    (hopen : ¬ ClosedBy h k cb) :
    low cm.view.data cb ≤ low Λ'.data cb := by
  obtain ⟨⟨st, hv⟩, hdec⟩ := hc.decode cm (mem_of_getElem?_some hk)
  obtain ⟨st', hst'⟩ := hdec Λ' hf
  have hfs : T.finalState cm = some st' := by simp only [finalState, hf, Option.bind_some]; exact hst'
  rcases Nat.lt_or_ge (low Λ'.data cb) (low cm.view.data cb) with hlt | hge
  · rcases (hc.monotone k cm st st' hk hv hfs cb (low Λ'.data cb)).1 ((hb _ _ _).2 hlt) with ⟨Λ, hΛ, hr⟩ | hcl
    · rw [hf] at hΛ; cases hΛ
      exact absurd ((hb _ _ _).1 hr) (Nat.lt_irrefl _)
    · exact absurd hcl hopen
  · exact hge

/-- Under record retention, a key passes below a release bound only in a commit that reads a release of that
    key through the end. -/
theorem releaseBound_grounded {low : C → Endpoint E → Nat} (hb : T.ReleaseBound low)
    {h : List (CommittedExecution E C)} (hc : T.Contract h) {k : Nat} {cm : CommittedExecution E C}
    (hk : h[k]? = some cm) {Λ' : LocalView E C} (hf : commitFinalView cm = some Λ') {cb : Endpoint E} {κ : Nat}
    (hnew : κ < low Λ'.data cb) (hold : ¬ κ < low cm.view.data cb) :
    ∃ ro, ReadOccurrence h ro cb ∧ T.releases ro.message κ ∧ ro.step.1 = k := by
  obtain ⟨⟨st, hv⟩, hdec⟩ := hc.decode cm (mem_of_getElem?_some hk)
  obtain ⟨st', hst'⟩ := hdec Λ' hf
  have hfs : T.finalState cm = some st' := by simp only [finalState, hf, Option.bind_some]; exact hst'
  rcases (hc.monotone k cm st st' hk hv hfs cb κ).2.1 ⟨Λ', hf, (hb _ _ _).2 hnew⟩ with hr | hr
  · exact absurd ((hb _ _ _).1 hr) hold
  · exact hr

end Tool

namespace UserExecutor

variable {K Usr Cl Q Inp Rcpt Act Tgt : Type} {U : UserExecutor E Msg K Usr Cl Q Nat Inp Rcpt Act Tgt}

/-- A User executor with keys in `ℕ` keeps its retired keys as one bound: `κ` is retired in data
    `d` exactly when `κ < low d`. A predicate on a realization, not a contract. -/
def RetireBound (U : UserExecutor E Msg K Usr Cl Q Nat Inp Rcpt Act Tgt) (low : C → Nat) : Prop :=
  ∀ d κ, U.retired d κ ↔ κ < low d

/-- Under key retention, a retirement bound never decreases along a commit. -/
theorem retireBound_monotone {low : C → Nat} (hb : U.RetireBound low)
    {h : List (CommittedExecution E C)} (hc : U.Contract h) {cm : CommittedExecution E C} (hm : cm ∈ h)
    {Λ' : LocalView E C} (hf : commitFinalView cm = some Λ') :
    low cm.view.data ≤ low Λ'.data := by
  rcases Nat.lt_or_ge (low Λ'.data) (low cm.view.data) with hlt | hge
  · have := (hc.monotone cm hm Λ' hf (low Λ'.data)).2.2.2.1 ((hb _ _).2 hlt)
    exact absurd ((hb _ _).1 this) (Nat.lt_irrefl _)
  · exact hge

end UserExecutor

end

end Entelia.SEL
