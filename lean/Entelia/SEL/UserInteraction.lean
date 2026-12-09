/-
  Entelia-SEL — User Interaction service (`reports/2026-12-08-sel-revision-5-draft.md` D6,
  revision 5 L1; definitions only)

  A User Interaction executor is a Tool (T0–T3) of the non-repeatable class whose record entry
  for a call is `intent(ask(…))` while the question is pending and `done(ask(…), r)` once
  resolved. The human decision is an input the service accepts, not an external invocation
  its Worker performs, so `H_NR` is vacuous for it (as for narrowing, SEL11) and an open intent may
  be completed by any later activation.

  * Request identity: a channel name `ι` allocated in the commit that introduces the intent
    (`IdentityAllocated`), kept (`IdentityKept`), and distinct for distinct calls
    (`IdentityInjective`); read as one name of the run under CanonicalNames (CEM G3), a
    hypothesis of the theorems that use it.
  * `𝓕_UI` (`ResolvesPending`) and, tied to the exact record entry, `ResultFromIdentity`: a
    commit introduces `done(q, r)` for `(c̄, κ)` only with the state change that turns the
    identity recorded **for `(c̄, κ)`** from pending into `resolved(u, r)`, `u` an allowed
    responder.
  * `StatusFromRecord`, the other direction: an identity gets a status only as pending with
    its call's new intent, and a pending identity is resolved only together with its call's
    `intent(q)` becoming `done(q, r)`.
  * `ResponseAdmitted`: a resolution of `ι` with `(u, r)` is admitted directly (a stored input
    that submitted `(ι, r)` and whose credential verifies to `u`, allowed the response) or
    delegated (a response message `(ι, u, r)` read through a recorded delegation end; its
    grounding in the User executor's authorized input is `DelegatedResponseGrounding`, with
    `UserExecutor.ResponsesAuthorized`).

  SEL-18: (a), (c) from SEL-3 (one introducing commit per key, results kept, per retained
  history) with `ResultFromIdentity` and `IdentityInjective`; (b) direct from
  `ResponseAdmitted`, delegated from `DelegatedResponseGrounding`. Observation through the External API (`Obs`) is an interface
  condition with no definition here.
-/

import Entelia.SEL.Registry
import Entelia.SEL.Tool

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace UserInteraction

/-- D6: a question with its allowed responders `A` and observers `Obs`. -/
structure Ask (Qn Usr : Type) where
  question : Qn
  responders : List Usr
  observers : List Usr

/-- D6: the status of a request identity. -/
inductive Status (Usr Ans : Type) where
  | pending
  | resolved (u : Usr) (r : Ans)

end UserInteraction

/-- D6: a User Interaction service: its Tool, the request identity of a call and the status of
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

/-- D6 `𝓕_UI(s, ask(q, A, Obs), s', r)`: some identity is pending in `s` and resolved in `s'`
    as `resolved(u, r)` with `u ∈ A`. -/
def ResolvesPending (s : S) (q : UserInteraction.Ask Qn Usr) (s' : S) (r : Ans) : Prop :=
  ∃ ι u, UI.status s ι = some .pending ∧ UI.status s' ι = some (.resolved u r) ∧ u ∈ q.responders

/-- D6: the Tool's external semantics is `𝓕_UI`, and its class is non-repeatable (T2 then
    requires the intent before the result). -/
def ToolFits : Prop :=
  (∀ s q s' r, UI.tool.F s q s' r → UI.ResolvesPending s q s' r) ∧ UI.tool.effectClass = .nonRepeatable

/-- D6, request identity: a commit that introduces `intent(q)` for `(c̄, κ)` records an identity
    `ι` for `(c̄, κ)`, allocates the channel `ι` in a spawn or dup step, and has `ι` pending at its
    end and unknown in its view. -/
def IdentityAllocated (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ cb κ q, st.record cb κ = none → st'.record cb κ = some (.intent q) →
      ∃ ι, UI.identity st'.state cb κ = some ι ∧ UI.status st.state ι = none ∧
        UI.status st'.state ι = some .pending ∧
        ∃ (j : Nat), (∃ p σ, cm.steps[j]? = some (LocalStep.duplicate p ι σ)) ∨
          ∃ v σ, cm.steps[j]? = some (LocalStep.spawn v ι σ)

/-- D6: distinct calls have distinct identities, at the end of every commit. -/
def IdentityInjective (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st', UI.tool.finalState cm = some st' → ∀ cb κ cb' κ' ι,
    UI.identity st'.state cb κ = some ι → UI.identity st'.state cb' κ' = some ι → cb = cb' ∧ κ = κ'

/-- D6, the result and the call's identity: a commit that introduces `done(q, r)` for `(c̄, κ)`
    (not `done` in its view) turns the identity recorded for `(c̄, κ)` in its view from pending
    into `resolved(u, r)` with `u ∈ A`. -/
def ResultFromIdentity (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ cb κ q r, st'.record cb κ = some (.done q r) → (∀ q' r', st.record cb κ ≠ some (.done q' r')) →
      ∃ ι u, UI.identity st.state cb κ = some ι ∧ UI.status st.state ι = some .pending ∧
        UI.status st'.state ι = some (.resolved u r) ∧ u ∈ q.responders

/-- D6: a recorded identity is kept by every commit that does not end the executor (it is the
    same in the pending and resolved statuses). -/
def IdentityKept (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ cb κ ι, UI.identity st.state cb κ = some ι → UI.identity st'.state cb κ = some ι

/-- D6, responses: a commit that turns `ι` from pending into `resolved(u, r)` admits the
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

/-- D6, the status and the Tool record in the other direction: a commit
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

/-- D6: the User Interaction contract on a retained history: the Tool contract T0–T3 (kept
    unchanged), and the identity, result, status and response clauses. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  tool : UI.tool.Contract h
  allocated : UI.IdentityAllocated h
  injective : UI.IdentityInjective h
  result : UI.ResultFromIdentity h
  status : UI.StatusFromRecord h
  kept : UI.IdentityKept h
  admitted : UI.ResponseAdmitted h


/-- D6 observation (eighteenth review): what an observer may see of a request identity `ι`:
    its question while pending, or its resolution. -/
inductive Observation (E Qn Usr Ans : Type) where
  | pending (ι : E) (q : UserInteraction.Ask Qn Usr)
  | resolved (ι : E) (q : UserInteraction.Ask Qn Usr) (u : Usr) (r : Ans)

/-- D6 `Obs`, as an interface relation `Visible(u, d, item)`: an item is visible to an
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

end Entelia.SEL
