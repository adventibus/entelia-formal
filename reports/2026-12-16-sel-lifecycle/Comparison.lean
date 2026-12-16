/-
  Comparison of the SEL10 and SEL11 contracts with those of v0.1.2. Outside the build; check it from
  `lean/` with `lake env lean ../reports/2026-12-16-sel-lifecycle/Comparison.lean`.

  `V012` holds the v0.1.2 definitions, verbatim. The theorems:
  * `contract_of_old`: a history that satisfied the v0.1.2 User Interaction contract satisfies the
    present one, for the same Tool, identities and questions, and the responder read from the
    former status;
  * `visible_of_old`: what was visible is visible;
  * `scopes_of_old`: a history of a run that satisfied v0.1.2's W0 satisfies the present W0. The added
    clause (no scope for a channel closed earlier) holds on every run with canonical names
    (`closed_not_allocated`);
  * `workspace_of_old`: hence the whole Workspace contract.
-/

import Entelia.SEL

set_option linter.unusedSectionVars false

namespace Entelia.SEL.V012

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace UserInteraction

/-- SEL10: a question with its allowed responders `A` and observers `Obs`. -/
structure Ask (Qn Usr : Type) where
  question : Qn
  responders : List Usr
  observers : List Usr

/-- SEL10: the status of a request identity. -/
inductive Status (Usr Ans : Type) where
  | pending
  | resolved (u : Usr) (r : Ans)

end UserInteraction

/-- SEL10: a User Interaction service: its Tool, the request identity of a call and the status of
    an identity read from its state, the stored direct-response input of an identity and the
    response `(ι, r)` an input submits, the external relations and the response decision, the delegation ends read from data, and the
    delegated response messages `(ι, u, r)`. -/
structure UserInteractionService (E Msg S Key Qn Usr Ans Inp K Cl Q : Type) where
  tool : Tool E Msg S Key (UserInteraction.Ask Qn Usr) Ans
  identity : S → Endpoint E → Key → Option E
  status : S → E → Option (UserInteraction.Status Usr Ans)
  evidence : S → E → Option Inp
  responseOf : Inp → Option (E × Ans)
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  respond : E → Q
  delegationEnd : MessageMultiset Msg → Endpoint E → Prop
  response : Msg → Option (E × Usr × Ans)

namespace UserInteractionService

variable {S Key Qn Usr Ans Inp K Cl Q : Type} (UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q)

/-- SEL10 `𝓕_UI(s, ask(q, A, Obs), s', r)`: some identity is pending in `s` and resolved in `s'`
    as `resolved(u, r)` with `u ∈ A`. -/
def ResolvesPending (s : S) (q : UserInteraction.Ask Qn Usr) (s' : S) (r : Ans) : Prop :=
  ∃ ι u, UI.status s ι = some .pending ∧ UI.status s' ι = some (.resolved u r) ∧ u ∈ q.responders

/-- SEL10: the Tool's external semantics is `𝓕_UI`, and its class is non-repeatable (T2 then
    requires the intent before the result). -/
def ToolFits : Prop :=
  (∀ s q s' r, UI.tool.F s q s' r → UI.ResolvesPending s q s' r) ∧ UI.tool.effectClass = .nonRepeatable

/-- SEL10, request identity: a commit that introduces `intent(q)` for `(c̄, κ)` records an identity
    `ι` for `(c̄, κ)`, allocates the channel `ι` in a spawn or dup step, and has `ι` pending at its
    end and unknown in its view. -/
def IdentityAllocated (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ cb κ q, st.record cb κ = none → st'.record cb κ = some (.intent q) →
      ∃ ι, UI.identity st'.state cb κ = some ι ∧ UI.status st.state ι = none ∧
        UI.status st'.state ι = some .pending ∧
        ∃ (j : Nat), (∃ p σ, cm.steps[j]? = some (LocalStep.duplicate p ι σ)) ∨
          ∃ v σ, cm.steps[j]? = some (LocalStep.spawn v ι σ)

/-- SEL10: distinct calls have distinct identities, at the end of every commit. -/
def IdentityInjective (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st', UI.tool.finalState cm = some st' → ∀ cb κ cb' κ' ι,
    UI.identity st'.state cb κ = some ι → UI.identity st'.state cb' κ' = some ι → cb = cb' ∧ κ = κ'

/-- SEL10, the result and the call's identity: a commit that introduces `done(q, r)` for `(c̄, κ)`
    (not `done` in its view) turns the identity recorded for `(c̄, κ)` in its view from pending
    into `resolved(u, r)` with `u ∈ A`. -/
def ResultFromIdentity (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ cb κ q r, st'.record cb κ = some (.done q r) → (∀ q' r', st.record cb κ ≠ some (.done q' r')) →
      ∃ ι u, UI.identity st.state cb κ = some ι ∧ UI.status st.state ι = some .pending ∧
        UI.status st'.state ι = some (.resolved u r) ∧ u ∈ q.responders

/-- SEL10: a recorded identity is kept by every commit that does not end the executor (it is the
    same in the pending and resolved statuses). -/
def IdentityKept (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ cb κ ι, UI.identity st.state cb κ = some ι → UI.identity st'.state cb κ = some ι

/-- SEL10, responses: a commit that turns `ι` from pending into `resolved(u, r)` admits the
    response directly (the stored input for `ι` submitted `(ι, r)` and has a credential
    verifying to `u`, allowed the response to `ι`) or delegated (it reads, through a delegation
    end of its view, a response message `(ι, u, r)`). A resolved identity is never changed. -/
def ResponseAdmitted (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ ι,
      (∀ u r, UI.status st.state ι = some (.resolved u r) → UI.status st'.state ι = some (.resolved u r)) ∧
      ∀ u r, UI.status st.state ι = some .pending → UI.status st'.state ι = some (.resolved u r) →
        (∃ m c, UI.evidence st'.state ι = some m ∧ UI.responseOf m = some (ι, r) ∧
            UI.authorization.auth (UI.cred m) = some (u, c) ∧ UI.authorization.allow u c (UI.respond ι)) ∨
          ∃ p μ, UI.delegationEnd cm.view.data p ∧ ReadsMessage cm p μ ∧ UI.response μ = some (ι, u, r)

/-- SEL10, the status and the Tool record in the other direction: a commit
    * gives an identity a status only by making it pending, for a call `(c̄, κ)` with no record
      entry in its view, `intent(q)` at its end and that identity recorded for it;
    * resolves a pending identity `ι` with `(u, r)` only for the call `(c̄, κ)` it is recorded
      for in the view, whose entry `intent(q)` in the view becomes `done(q, r)`, `u ∈ A`.
    So no identity appears resolved without its pending question, and no resolution is
    detached from its call's record. -/
def StatusFromRecord (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' → ∀ ι,
    (∀ s', UI.status st.state ι = none → UI.status st'.state ι = some s' →
      s' = .pending ∧ ∃ cb κ q, st.record cb κ = none ∧ st'.record cb κ = some (.intent q) ∧
        UI.identity st'.state cb κ = some ι) ∧
    ∀ u r, UI.status st.state ι = some .pending → UI.status st'.state ι = some (.resolved u r) →
      ∃ cb κ q, UI.identity st.state cb κ = some ι ∧ st.record cb κ = some (.intent q) ∧
        st'.record cb κ = some (.done q r) ∧ u ∈ q.responders

/-- SEL10: the User Interaction contract on a retained history: the Tool contract T0–T3 (kept
    unchanged), and the identity, result, status and response clauses. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  tool : UI.tool.Contract h
  allocated : UI.IdentityAllocated h
  injective : UI.IdentityInjective h
  result : UI.ResultFromIdentity h
  status : UI.StatusFromRecord h
  kept : UI.IdentityKept h
  admitted : UI.ResponseAdmitted h


/-- SEL10 observation: what an observer may see of a request identity `ι`:
    its question while pending, or its resolution. -/
inductive Observation (E Qn Usr Ans : Type) where
  | pending (ι : E) (q : UserInteraction.Ask Qn Usr)
  | resolved (ι : E) (q : UserInteraction.Ask Qn Usr) (u : Usr) (r : Ans)

/-- SEL10 `Obs`, as an interface relation `Visible(u, d, item)`: an item is visible to an
    authenticated principal `u` in committed data `d` only if it is recorded there (the identity
    `ι` of a call `(c̄, κ)` whose entry is `intent(q)` with `ι` pending, or `done(q, r)` with `ι`
    resolved by `u'` with `r`) and `u ∈ Obs` of that call's question. Authentication stays with
    `Auth`; reading committed data through the External API is not a commit (CEM K4). -/
def Visible (u : Usr) (d : C) : Observation E Qn Usr Ans → Prop
  | .pending ι q => ∃ st cb κ, UI.tool.decode d = some st ∧ UI.identity st.state cb κ = some ι ∧
      st.record cb κ = some (.intent q) ∧ UI.status st.state ι = some .pending ∧ u ∈ q.observers
  | .resolved ι q u' r => ∃ st cb κ, UI.tool.decode d = some st ∧ UI.identity st.state cb κ = some ι ∧
      st.record cb κ = some (.done q r) ∧ UI.status st.state ι = some (.resolved u' r) ∧ u ∈ q.observers

end UserInteractionService

end Entelia.SEL.V012

namespace Entelia.SEL.Comparison

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core Entelia.SEL

section Interaction

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

variable {S Key Qn Usr Ans Inp K Cl Q : Type}

/-- A v0.1.2 service read as a present one: the question carries its two lists, and the responder is
    the former status's. -/
def ofOld (UI : V012.UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q) :
    UserInteractionService E Msg S Key (V012.UserInteraction.Ask Qn Usr) Usr Ans Inp K Cl Q where
  tool := UI.tool
  mayRespond q u := u ∈ q.responders
  mayObserve q u := u ∈ q.observers
  identity := UI.identity
  responder s cb κ := (UI.identity s cb κ).bind fun ι => (UI.status s ι).bind fun
    | .resolved u _ => some u
    | .pending => none
  evidence s cb κ := (UI.identity s cb κ).bind (UI.evidence s)
  responseOf := UI.responseOf
  authorization := UI.authorization
  cred := UI.cred
  respond := UI.respond
  delegationEnd := UI.delegationEnd
  response := UI.response

variable {UI : V012.UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q}
variable {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}

/-- Under the old contract every recorded call has an identity, at every view. -/
theorem old_identity_final (hc : UI.Contract h) (hcl : UI.tool.effectClass = .nonRepeatable)
    {cm : CommittedExecution E (MessageMultiset Msg)} (hm : cm ∈ h) {st st' : Tool.State S E Key (V012.UserInteraction.Ask Qn Usr) Ans}
    (hv : UI.tool.viewState cm = some st) (hf : UI.tool.finalState cm = some st')
    (ih : ∀ cb κ, st.record cb κ ≠ none → ∃ ι, UI.identity st.state cb κ = some ι) :
    ∀ cb κ, st'.record cb κ ≠ none → ∃ ι, UI.identity st'.state cb κ = some ι := by
  intro cb κ hne
  cases h0 : st.record cb κ with
  | some e => obtain ⟨ι, hι⟩ := ih cb κ (by rw [h0]; simp); exact ⟨ι, hc.kept cm hm st st' hv hf cb κ ι hι⟩
  | none =>
    cases h1 : st'.record cb κ with
    | none => exact absurd h1 hne
    | some e =>
      cases e with
      | intent q => obtain ⟨ι, hι, -⟩ := hc.allocated cm hm st st' hv hf cb κ q h0 h1; exact ⟨ι, hι⟩
      | done q r =>
        have := (hc.tool.introduced cm hm st st' hv hf cb κ q r h1 (by intro _ _ hh; rw [h0] at hh; cases hh)).2 hcl
        rw [h0] at this; cases this

theorem old_identity_view (hl : Linked (some v) h) (h0 : ∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0)
    (hc : UI.Contract h) (hcl : UI.tool.effectClass = .nonRepeatable) :
    ∀ (k : Nat) cm st, h[k]? = some cm → UI.tool.viewState cm = some st →
      ∀ cb κ, st.record cb κ ≠ none → ∃ ι, UI.identity st.state cb κ = some ι := by
  intro k
  induction k with
  | zero =>
    intro cm st hk hv cb κ hne
    obtain ⟨st0, hd, he⟩ := h0
    rw [UI.tool.viewState_zero hl hk, hd] at hv; cases hv
    exact absurd (he cb κ) hne
  | succ k ih =>
    intro cm st hk hv
    obtain ⟨cp, hp⟩ := getElem?_of_le hk (Nat.le_succ k)
    obtain ⟨stp, hvp⟩ := (hc.tool.decode cp (mem_of_getElem?_some hp)).1
    have hfp : UI.tool.finalState cp = some st := by rw [UI.tool.finalState_eq_viewState hl hp hk]; exact hv
    exact old_identity_final hc hcl (mem_of_getElem?_some hp) hvp hfp (ih cp stp hp hvp)

theorem contract_of_old (hl : Linked (some v) h) (h0 : ∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0)
    (hcl : UI.tool.effectClass = .nonRepeatable) (hc : UI.Contract h) : (ofOld UI).Contract h where
  tool := hc.tool
  nonRepeatable := hcl
  allocated := by
    intro cm hm st st' hv hf cb κ q hn hi
    obtain ⟨ι, hι, -, -, hal⟩ := hc.allocated cm hm st st' hv hf cb κ q hn hi
    exact ⟨ι, hι, hal⟩
  injective := fun cm hm st' hf cb κ cb' κ' ι _ _ h1 h2 => hc.injective cm hm st' hf cb κ cb' κ' ι h1 h2
  kept := by
    intro cm hm st st' hv hf cb κ
    obtain ⟨k, hk⟩ := exists_getElem?_of_mem hm
    have hid := old_identity_view hl h0 hc hcl k cm st hk hv
    refine fun _ => ⟨fun hne => ?_, fun q r hd => ?_⟩
    · obtain ⟨ι, hι⟩ := hid cb κ hne
      exact (hc.kept cm hm st st' hv hf cb κ ι hι).trans hι.symm
    · obtain ⟨ι, hι⟩ := hid cb κ (by rw [hd]; simp)
      have hι' := hc.kept cm hm st st' hv hf cb κ ι hι
      show (UI.identity st'.state cb κ).bind _ = (UI.identity st.state cb κ).bind _
      rw [hι, hι']
      simp only [Option.bind_some]
      obtain ⟨h1, -⟩ := hc.admitted cm hm st st' hv hf ι
      obtain ⟨h2, h3⟩ := hc.status cm hm st st' hv hf ι
      cases hs : UI.status st.state ι with
      | none =>
        cases hs' : UI.status st'.state ι with
        | none => rfl
        | some s' => obtain ⟨rfl, -⟩ := h2 s' hs hs'; rfl
      | some s =>
        cases s with
        | resolved u r' => rw [h1 u r' hs]
        | pending =>
          cases hs' : UI.status st'.state ι with
          | none => rfl
          | some s' =>
            cases s' with
            | pending => rfl
            | resolved u r' =>
              obtain ⟨cb', κ', q', hi', hrec, hdone, -⟩ := h3 u r' hs hs'
              have hin := hc.injective cm hm st' hf cb κ cb' κ' ι hι' (hc.kept cm hm st st' hv hf cb' κ' ι hi')
              obtain ⟨rfl, rfl⟩ := hin
              rw [hd] at hrec; cases hrec
  admitted := by
    intro cm hm st st' hv hf cb κ q r hd hnd
    obtain ⟨ι, u, hi, hp, hres, hu⟩ := hc.result cm hm st st' hv hf cb κ q r hd hnd
    have hi' := hc.kept cm hm st st' hv hf cb κ ι hi
    refine ⟨ι, u, hi, ?_, hu, ?_⟩
    · show (UI.identity st'.state cb κ).bind _ = _
      rw [hi']
      simp [hres]
    · rcases (hc.admitted cm hm st st' hv hf ι).2 u r hp hres with ⟨m, c, he, hrest⟩ | hd
      · refine .inl ⟨m, c, ?_, hrest⟩
        show (UI.identity st'.state cb κ).bind _ = _
        rw [hi']; exact he
      · exact .inr hd

/-- What an observer might see under v0.1.2, it may see now. -/
def itemOfOld : V012.UserInteractionService.Observation E Qn Usr Ans →
    UserInteractionService.Observation E (V012.UserInteraction.Ask Qn Usr) Usr Ans
  | .pending ι q => .pending ι q
  | .resolved ι q u r => .resolved ι q u r

theorem visible_of_old {w : Usr} {d : MessageMultiset Msg} {item : V012.UserInteractionService.Observation E Qn Usr Ans}
    (hv : UI.Visible w d item) : (ofOld UI).Visible w d (itemOfOld item) := by
  cases item with
  | pending ι q =>
    obtain ⟨st, cb, κ, hd, hi, hr, -, ho⟩ := hv
    exact ⟨⟨st, cb, κ, hd, hi, hr⟩, ho⟩
  | resolved ι q u r =>
    obtain ⟨st, cb, κ, hd, hi, hr, hs, ho⟩ := hv
    refine ⟨⟨st, cb, κ, hd, hi, hr, ?_⟩, ho⟩
    show (UI.identity st.state cb κ).bind _ = _
    rw [hi]; simp [hs]

end Interaction

section Scopes

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
  {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}

/-- On a run with canonical names, no retained commit allocates the channel of an end that an earlier
    retained commit of the same executor closed. -/
theorem closed_not_allocated (hrun : RunHypotheses ℓ M0 tr) (hN : InitialNames M0) (hcan : CanonicalNamesAll tr)
    {cre : ExecutorIdentity U} {t : Nat} (ht : t ≤ tr.length) {i k : Nat} {ci ck : CommittedExecution E C}
    (hik : i < k) (hi : (retainedHistory cre (tr.take t))[i]? = some ci) (hk : (retainedHistory cre (tr.take t))[k]? = some ck)
    {p : Endpoint E} (hcl : Tool.ClosesChannel ci p) (ha : CommittedExecution.Allocates ck p.channel) : False := by
  have hci : ci ∈ retainedHistory cre (tr.take t) := List.mem_of_getElem? hi
  have hck : ck ∈ retainedHistory cre (tr.take t) := List.mem_of_getElem? hk
  have hjp := pairwise_getElem? (retained_journal_order hrun t ht cre) hi hk hik
  have hti : ci.traceIndex < ck.traceIndex := retained_trace_order hrun ht hck hci hjp
  -- the allocated name is `(x, n, ·)` of the right of `ck`
  obtain ⟨⟨st', w', x', n', r', hst', hl', -, -⟩, htk⟩ := retained_commitsAt t hck
  obtain ⟨m, sl, hm, he⟩ : ∃ (m : Nat), ∃ sl, ck.steps[m]? = some sl ∧ localAllocatedName sl = some p.channel := by
    obtain ⟨m, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ := ha <;> exact ⟨m, _, h, rfl⟩
  obtain ⟨r, hr, rfl, rfl, hname⟩ := alloc_step_name hrun hcan hst' hl' hm he
  -- the record of `ci` is in the journal at `ck`
  have htk' : ck.traceIndex ≤ tr.length := Nat.le_of_lt (Nat.lt_of_lt_of_le htk ht)
  have hci' : ci ∈ retainedHistory cre (tr.take ck.traceIndex) :=
    retained_between (t - ck.traceIndex) ck.traceIndex
      (by rw [Nat.add_sub_cancel' (Nat.le_of_lt htk)]; exact hci) hti
  obtain ⟨-, -, htake⟩ := retained_prefix hrun cre ck.traceIndex htk' ci hci'
  obtain ⟨⟨st, w, x, n, r0, hst, hl, -, -⟩, -⟩ := retained_commitsAt t hci
  obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
  rw [hl] at hstep
  obtain ⟨c, hc, hno⟩ := hcl
  have hne : ci.steps ≠ [] := fun h0 => by rw [h0] at hc; simp at hc
  obtain ⟨obs, Λ, a, α, tg, ρ, -, -, hwalk, -, hcom⟩ := cemStep_commit_realization hstep hne
  have hclose : tg[c]? = some (GlobalStep.close p.channel) := close_realized_actual hwalk hc hno
  obtain ⟨cre', ⟨-, hpath, -⟩, -, hJ, -⟩ := hcom
  obtain ⟨hlive, -⟩ := executionPath_legal_at hpath hclose
  have hin : ∀ rec ∈ st.pre.k.J ++ [(⟨st.pre.k.η, cre', tg, none⟩ : Record U E C)],
      rec ∈ (stateAt M0 tr ck.traceIndex).k.J := by
    intro rec hrec
    rw [← hJ, hpost, ← htake] at hrec
    exact List.mem_of_mem_take hrec
  have hold : ∀ rec ∈ (stateAt M0 tr ck.traceIndex).k.J, ∀ s ∈ rec.steps, allocatedName s ≠ some p.channel := by
    intro rec hrec s hs hse
    obtain ⟨y, m', i', hy, -, hlt⟩ := freshnessInvariant_of_reachable (coreRun_reachable hrun.1 ck.traceIndex) rec hrec s hs _ hse
    rw [hname] at hy; cases hy
    exact Nat.lt_irrefl _ (hlt cre r hr rfl)
  have hVi : replay M0 st.pre.k.J = st.pre.k.M := by
    rw [hpre]
    exact (reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _
        (coreRun_reachable_distributed hrun.1 ci.traceIndex))).2.2.1
  rcases mem_L_applyPath _ _ _ hlive with h1 | ⟨s, hs, hse⟩
  · rw [← hVi] at h1
    rcases mem_L_replay M0 _ _ h1 with h0 | ⟨rec, hrec, s, hs, hse⟩
    · obtain ⟨e0, he0⟩ := hN _ h0
      rw [hname] at he0; cases he0
    · exact hold rec (hin rec (List.mem_append_left _ hrec)) s hs hse
  · exact hold _ (hin _ (List.mem_append_right _ List.mem_cons_self)) s (List.mem_of_mem_take hs) hse

variable {S Key Op Scope Out Cred : Type} (Wk : Workspace (ChannelName E0 X) Msg S Key Op Scope Out Cred)

/-- W0 of v0.1.2: scope entries are kept for the executor's life. -/
def OldScopeRecordKept (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ sc sc', Wk.viewScopes cm = some sc → Wk.finalScopes cm = some sc' →
    (∀ e σ, sc e = some σ → sc' e = some σ) ∧
    ∀ e σ, sc e = none → sc' e = some σ →
      ∃ (j : Nat), ∃ cb f sg κ, cm.steps[j]? = some (LocalStep.duplicate cb f sg) ∧ e = ⟨f, sg⟩ ∧
        Wk.Introduces cm cb κ (.narrow σ) (.narrowed ⟨f, sg.flip⟩)

theorem scopes_of_old (hrun : RunHypotheses ℓ M0 tr) (hN : InitialNames M0) (hcan : CanonicalNamesAll tr)
    {cre : ExecutorIdentity U} {t : Nat} (ht : t ≤ tr.length) (hk : OldScopeRecordKept Wk (retainedHistory cre (tr.take t))) :
    Wk.ScopeRecordKept (retainedHistory cre (tr.take t)) := by
  intro k cm sc sc' hcm hv hf
  obtain ⟨h1, h2⟩ := hk cm (List.mem_of_getElem? hcm) sc sc' hv hf
  refine ⟨fun e σ h => .inl (h1 e σ h), fun e σ h h' => ?_⟩
  obtain ⟨j, cb, f, sg, κ, hj, rfl, hint⟩ := h2 e σ h h'
  exact ⟨fun i ci hi hci hcl => closed_not_allocated hrun hN hcan ht hi hci hcm hcl ⟨j, .inl ⟨cb, sg, hj⟩⟩,
    j, cb, f, sg, κ, hj, rfl, hint⟩

/-- A Workspace history that satisfied the v0.1.2 contract satisfies the present one. The other
    clauses are unchanged; v0.1.2's Tool part is this one with no release and no released key. -/
theorem workspace_of_old (hrun : RunHypotheses ℓ M0 tr) (hN : InitialNames M0) (hcan : CanonicalNamesAll tr)
    {cre : ExecutorIdentity U} {t : Nat} (ht : t ≤ tr.length)
    (htool : Wk.tool.Contract (retainedHistory cre (tr.take t))) (hd : Wk.ScopesDecode (retainedHistory cre (tr.take t)))
    (hk : OldScopeRecordKept Wk (retainedHistory cre (tr.take t))) (hn : Wk.NarrowingIntroduced (retainedHistory cre (tr.take t)))
    (ho : Wk.OperationsWithinScope (retainedHistory cre (tr.take t)))
    (ha : Wk.AttachmentWithinScope (retainedHistory cre (tr.take t))) : Wk.Contract (retainedHistory cre (tr.take t)) :=
  ⟨htool, hd, scopes_of_old Wk hrun hN hcan ht hk, hn, ho, ha⟩

end Scopes

#print axioms contract_of_old
#print axioms visible_of_old
#print axioms closed_not_allocated
#print axioms scopes_of_old
#print axioms workspace_of_old

end Entelia.SEL.Comparison
