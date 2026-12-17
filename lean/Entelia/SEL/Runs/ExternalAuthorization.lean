/-
  Entelia-SEL — Realization check the agentic runs, external authorization (`spec/sel.md`: the Auth Service,
  the acceptance runs)

  The Auth Service is an instance of the generic Tool witness (`ToolWitness.authorized`, the Auth Service):
  its external semantics is narrowed to results related to their requests by `AuthRelation`.
  Its the Tool contract over a run are the generic Tool witness's, exercised on runs the agentic runs
  (`Agentic`) and the recovery and confinement runs (`Recovery`); this file checks the Auth Service
  relations of a concrete instance, which decide what an Auth Service may answer.

  Concrete relations (a deployment's, outside the model; choices of this check):
  * credentials: `1` verifies to alice (`1`), `2` to bob (`2`), any other fails;
  * `Allow(u, c, access(r, σ)) ⟺ u = alice ∧ (r, σ) = (10, 0)`;
  * the consent flow `7` is started for `(alice, 10, 0)` and completed externally (consent
    through the External API); the credential reference `100` is for `(alice, 10, 0)`;
  * no delegation.

  Computed: `consent_flow` (alice's request gives the pending flow, its completion gives the
  credential), `incomplete_flow_no_credential`, `wrong_resource_refused` (no credential and no
  flow for a resource alice is not allowed, so the reference `100` cannot be answered for it),
  `unauthorized_user_no_credential` (bob authenticates but has no `Allow(u, c, access(r, σ))`,
  so the service answers him neither a credential nor a flow), `invalid_credential_no_identity`.
  Application of the general theorem: `auth_sound` (`ToolWitness.authorized_sound`, the Auth Service).
-/

import Entelia.SEL.Witness.ToolInstances

namespace Entelia.SEL.Runs.ExternalAuthorization

open Entelia.Foundation Entelia.CEM Entelia.SEL Entelia.SEL.Witness

abbrev E := ChannelName Nat Nat

/-- Requests and results: credentials, users, decisions `(r, σ)`, resources, scopes,
    references and flows are numbers; claims are trivial; there is no delegation context. -/
abbrev Rq := Auth.Request Nat Nat Unit (Nat × Nat) Empty Nat Nat Nat Nat
abbrev Rt := Auth.Result Nat Unit Nat Nat

def authOf : Nat → Option (Nat × Unit)
  | 1 => some (1, ())
  | 2 => some (2, ())
  | _ => none

/-- The deployment's relations. -/
def Rel : Auth.Relations Nat Nat Unit (Nat × Nat) Empty Nat Nat Nat Nat where
  authorization := ⟨authOf, fun u _ q => u = 1 ∧ q = (10, 0)⟩
  access r σ := (r, σ)
  delegates _ _ _ _ := False
  credentialFor ι u r σ := ι = 100 ∧ u = 1 ∧ r = 10 ∧ σ = 0
  flowFor f u r σ := f = 7 ∧ u = 1 ∧ r = 10 ∧ σ = 0
  completed f := f = 7

/-- The protocol of the check's messages (no messages are exchanged here). -/
def protocol : Call.Protocol Nat Nat Rq Rt := ⟨fun _ => none, fun _ => none⟩

/-- The underlying Tool witness: any result, the service state unchanged. -/
def WB : ToolWitness E Nat Nat Nat Rq Rt where
  F s _ s' _ := s' = s
  effectClass := .idempotent
  protocol := protocol
  accepts _ _ _ := True
  okMessage _ _ := 0
  uncertainMessage _ := 0
  enc _ := 0
  decode _ := none

/-- The Auth Service instance. -/
def WA : ToolWitness E Nat Nat Nat Rq Rt := WB.authorized Rel

/-- **The Auth Service for the instance** (`ToolWitness.authorized_sound`): every result its external
    semantics introduces is related to its request. -/
theorem auth_sound : Auth.Sound Rel WA.tool := ToolWitness.authorized_sound Rel WB

/-- Computed: alice's request for `(10, 0)` may be answered with the pending consent flow `7`;
    once the flow is completed, `resolveAuthorization 7` may be answered with the credential
    reference `100`. -/
theorem consent_flow : WA.F 0 (.acquireCredential 1 10 0) 0 (.pending 7) ∧
    WA.F 0 (.resolveAuthorization 7) 0 (.credential 100) :=
  ⟨⟨rfl, 1, ⟨rfl, rfl, (), rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, 1, 10, 0, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩⟩

/-- Computed: a flow not completed gives no credential. -/
theorem incomplete_flow_no_credential (s s' ι : Nat) : ¬ WA.F s (.resolveAuthorization 8) s' (.credential ι) := by
  rintro ⟨-, h, -⟩
  have h8 : (8 : Nat) = 7 := h
  exact absurd h8 (by decide)

/-- Computed: for a resource alice is not allowed (`11`), the service answers neither a
    credential (in particular not the reference `100`, which is for resource `10`) nor a flow. -/
theorem wrong_resource_refused (s s' ι f : Nat) :
    ¬ WA.F s (.acquireCredential 1 11 0) s' (.credential ι) ∧ ¬ WA.F s (.acquireCredential 1 11 0) s' (.pending f) := by
  constructor
  · rintro ⟨-, u, ⟨-, -, c, -, -, h⟩, -⟩
    exact absurd (h : ((11 : Nat), (0 : Nat)) = (10, 0)) (by decide)
  · rintro ⟨-, u, ⟨-, -, c, -, -, h⟩, -⟩
    exact absurd (h : ((11 : Nat), (0 : Nat)) = (10, 0)) (by decide)

/-- Computed: bob authenticates (`Auth(2) = (bob, ())`), but has no
    `Allow(u, c, access(10, 0))`: the service answers his request neither a credential nor a
    flow. -/
theorem unauthorized_user_no_credential (s s' ι f : Nat) :
    WA.F s (.authenticate 2) s (.identity 2 ()) ∧
    ¬ WA.F s (.acquireCredential 2 10 0) s' (.credential ι) ∧ ¬ WA.F s (.acquireCredential 2 10 0) s' (.pending f) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨-, u, ⟨-, -, c, ha, hal⟩, -⟩
    cases ha
    exact absurd hal.1 (by decide)
  · rintro ⟨-, u, ⟨-, -, c, ha, hal⟩, -⟩
    cases ha
    exact absurd hal.1 (by decide)

/-- Computed: a credential that does not verify establishes no identity. -/
theorem invalid_credential_no_identity (s s' u : Nat) (c : Unit) : ¬ WA.F s (.authenticate 9) s' (.identity u c) := by
  rintro ⟨-, h⟩
  cases h

end Entelia.SEL.Runs.ExternalAuthorization
