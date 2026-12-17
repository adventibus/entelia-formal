/-
  Entelia-SEL — User Interaction service (`spec/sel.md`: the User Interaction contract; definitions only)

  A User Interaction executor is a Tool (the Tool contract) of the non-repeatable class. The Tool record is
  the only state of a question: `intent(q)` while it is pending, `done(q, r)` once it is
  resolved, and no entry once record retention lets the result go. The human decision is an input the service
  accepts, not an external invocation its Worker performs, so `H_NR` is vacuous for it (as for
  narrowing, the Workspace contract) and an open intent may be completed by any later activation.

  A call's entry comes with two facts, its request identity and, once resolved, its responder:

  * `IdentityAllocated`: a new intent has an identity `ι`, the name of a channel allocated in the
    same commit;
  * `IdentityInjective`: distinct recorded calls have distinct identities;
  * `KeptWithEntry`: the identity does not change while the entry is recorded, and the responder
    does not change while the result is. How long the entry is recorded is record retention's alone;
  * `ResponseAdmitted`: a commit introduces `done(q, r)` for a call only by a response to the
    call's identity, from a principal the question allows, admitted directly (a stored input
    that submitted `(ι, r)` and whose credential verifies to that principal, allowed the
    response) or delegated (a response message `(ι, u, r)` read through a recorded delegation
    end).

  A question is data of the call; who may answer and who may observe it are read from it
  (`mayRespond`, `mayObserve`). They are the asker's restriction. A question that restricts
  nobody is read as allowing everybody, and the authorization of the response still applies.

  Response correctness is `InteractionCorrectness` (over the whole retained history, also after an entry was
  removed) and `DelegatedResponseGrounding` (who admitted a delegated response, when, and for
  whom).
-/

import Entelia.SEL.Registry
import Entelia.SEL.Tool

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- The User Interaction contract: a User Interaction service: its Tool, whose requests are the questions;
    who may answer and who may observe a question; the request identity, the responder and the stored
    direct-response input of a call, read from the Tool state; the response `(ι, r)` an input
    submits; the external relations and the response decision; the delegation ends read from data
    and the delegated response messages `(ι, u, r)`. -/
structure UserInteractionService (E Msg S Key Qn Usr Ans Inp K Cl Q : Type) where
  tool : Tool E Msg S Key Qn Ans
  mayRespond : Qn → Usr → Prop
  mayObserve : Qn → Usr → Prop
  identity : S → Endpoint E → Key → Option E
  responder : S → Endpoint E → Key → Option Usr
  evidence : S → Endpoint E → Key → Option Inp
  responseOf : Inp → Option (E × Ans)
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  respond : E → Q
  delegationEnd : MessageMultiset Msg → Endpoint E → Prop
  response : Msg → Option (E × Usr × Ans)

/-- A commit allocates the channel `ι` by a dup or spawn step. -/
def CommittedExecution.Allocates (cm : CommittedExecution E C) (ι : E) : Prop :=
  ∃ (j : Nat), (∃ p σ, cm.steps[j]? = some (LocalStep.duplicate p ι σ)) ∨
    ∃ v σ, cm.steps[j]? = some (LocalStep.spawn v ι σ)

namespace UserInteractionService

variable {S Key Qn Usr Ans Inp K Cl Q : Type} (UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q)

/-- The User Interaction contract, request identity: a commit that introduces `intent(q)` for `(c̄, κ)`
    records an identity for `(c̄, κ)` and allocates the channel of that name. -/
def IdentityAllocated (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ cb κ q, st.record cb κ = none → st'.record cb κ = some (.intent q) →
      ∃ ι, UI.identity st'.state cb κ = some ι ∧ CommittedExecution.Allocates cm ι

/-- The User Interaction contract: distinct recorded calls have distinct identities, at the end of every
commit. -/
def IdentityInjective (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st', UI.tool.finalState cm = some st' → ∀ cb κ cb' κ' ι,
    st'.record cb κ ≠ none → st'.record cb' κ' ≠ none →
    UI.identity st'.state cb κ = some ι → UI.identity st'.state cb' κ' = some ι → cb = cb' ∧ κ = κ'

/-- The User Interaction contract: while a call's entry is recorded, in the view and at the end of a commit,
    its identity is the same; and while its result is, so is its responder. -/
def KeptWithEntry (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' → ∀ cb κ,
    st'.record cb κ ≠ none →
      (st.record cb κ ≠ none → UI.identity st'.state cb κ = UI.identity st.state cb κ) ∧
      ∀ q r, st.record cb κ = some (.done q r) → UI.responder st'.state cb κ = UI.responder st.state cb κ

/-- The User Interaction contract: a response `(ι, u, r)` to the call `(c̄, κ)` is admitted by a commit with
    final Tool state `s'`: directly, by the stored input of the call, which submitted `(ι, r)` with a
    credential verifying to `u`, allowed the response to `ι`; or delegated, by a response message
    `(ι, u, r)` read through a delegation end of the view. -/
def Admits (cm : CommittedExecution E C) (s' : S) (cb : Endpoint E) (κ : Key) (ι : E) (u : Usr) (r : Ans) : Prop :=
  (∃ m c, UI.evidence s' cb κ = some m ∧ UI.responseOf m = some (ι, r) ∧
      UI.authorization.auth (UI.cred m) = some (u, c) ∧ UI.authorization.allow u c (UI.respond ι)) ∨
    ∃ p μ, UI.delegationEnd cm.view.data p ∧ ReadsMessage cm p μ ∧ UI.response μ = some (ι, u, r)

/-- The User Interaction contract, responses: a commit that introduces `done(q, r)` for `(c̄, κ)` (not
    `done` in its view) has the call's identity `ι` in its view, records a responder `u` the question
    allows, and admits the response `(ι, u, r)`. -/
def ResponseAdmitted (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' →
    ∀ cb κ q r, st'.record cb κ = some (.done q r) → (∀ q' r', st.record cb κ ≠ some (.done q' r')) →
      ∃ ι u, UI.identity st.state cb κ = some ι ∧ UI.responder st'.state cb κ = some u ∧
        UI.mayRespond q u ∧ UI.Admits cm st'.state cb κ ι u r

/-- The User Interaction contract: the Tool contract (kept
    unchanged) for a non-repeatable Tool, so a result needs the intent before it (result introduction), and
    the identity and response clauses. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  tool : UI.tool.Contract h
  nonRepeatable : UI.tool.effectClass = .nonRepeatable
  allocated : UI.IdentityAllocated h
  injective : UI.IdentityInjective h
  kept : UI.KeptWithEntry h
  admitted : UI.ResponseAdmitted h

/-! ## What a commit records -/

/-- A commit ends with the call `(c̄, κ)` recorded under the identity `ι`. -/
def RecordedAs (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (ι : E) : Prop :=
  ∃ st', UI.tool.finalState cm = some st' ∧ st'.record cb κ ≠ none ∧ UI.identity st'.state cb κ = some ι

/-! ## Observation -/

/-- The User Interaction contract observation: what an observer may see of a request identity `ι`:
    its question while pending, or its resolution. -/
inductive Observation (E Qn Usr Ans : Type) where
  | pending (ι : E) (q : Qn)
  | resolved (ι : E) (q : Qn) (u : Usr) (r : Ans)

/-- The question of an item. -/
def Observation.question {E Qn Usr Ans : Type} : Observation E Qn Usr Ans → Qn
  | .pending _ q => q
  | .resolved _ q _ _ => q

/-- Committed data `d` record an item: the identity `ι` of a call `(c̄, κ)` whose entry is
    `intent(q)`, or `done(q, r)` with responder `u`. -/
def Records (d : C) : Observation E Qn Usr Ans → Prop
  | .pending ι q => ∃ st cb κ, UI.tool.decode d = some st ∧ UI.identity st.state cb κ = some ι ∧
      st.record cb κ = some (.intent q)
  | .resolved ι q u r => ∃ st cb κ, UI.tool.decode d = some st ∧ UI.identity st.state cb κ = some ι ∧
      st.record cb κ = some (.done q r) ∧ UI.responder st.state cb κ = some u

/-- The User Interaction contract `Obs`, as an interface relation `Visible(u, d, item)`: an item is visible
    to an authenticated principal `u` in committed data `d` only if it is recorded there and its
    question lets `u` observe it. Authentication stays with `Auth`; reading committed data
    through the External API is not a commit (the execution and external interfaces). -/
def Visible (u : Usr) (d : C) (item : Observation E Qn Usr Ans) : Prop :=
  UI.Records d item ∧ UI.mayObserve item.question u

end UserInteractionService

end Entelia.SEL
