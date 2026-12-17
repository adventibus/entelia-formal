/-
  Entelia-SEL — Realization run: an abstract credential flow from the Auth Service to an MCP
  adapter (`spec/sel.md`: the Auth Service, external functionality; acceptance criteria row the agentic runs)

  One Concrete Execution Model run connecting credential acquisition at an Auth Service to a call of an MCP
  adapter. A Concrete Execution Model instance with three types, all Standard Programs:
  * the Auth Service: the Auth instance (the Auth Service, `ToolWitness.authorized`) of a Tool witness
    whose external semantics keeps the service state (`s' = s`), so its results are exactly
    those `AuthRelation` relates to their requests under the deployment's relations `Rel`
    (as in `ExternalAuthorization.lean`: credential `1` verifies to alice (`1`),
    `Allow(alice, access(10, 0))` only, the consent flow `7` for `(alice, 10, 0)`, completed
    externally, and the credential reference `100` for `(alice, 10, 0)`); idempotent;
  * the MCP adapter: the described instance (external functionality, `ToolWitness.described`) of a Tool
    witness with `𝓕(s, q, s', r) ⟺ s' = s + 1 ∧ r = input(q) + 10`, non-repeatable, one declared tool
    `fetch` with result contract `r = input(q) + 10`. A call carries a credential reference, a
    resource, a scope and an input. Its acceptance policy (a witness choice, not an SEL
    concept) accepts a call only if the deployment's relation `CredentialFor` holds for the
    call's reference, resource and scope for some user: the same external relation the Auth
    Service answers by, shared by the deployment;
  * a scripted client (a witness choice, not an SEL concept) that writes one message per
    commit, chosen from what it has read: `acquireCredential(1, 10, 0)`; then
    `resolveAuthorization(f)` for the flow `f` it was answered; then an MCP call carrying the
    reference `ι` it was answered, for resource `10`; then a call with the same reference for
    resource `11`. It records the flows, references and results it reads.

  What stays abstract: whether an implementation's results are those of `𝓕` (`H_MCP`, `H_𝓕T`),
  how credentials are verified and consent is obtained (`H_auth`, the external completion of
  the flow), and that committed data holds only opaque references (`H_cred`), as the Auth Service and
  external functionality state. No authentication protocol, OAuth flow, MCP server or transport is modelled.

  The initial configuration (a configuration provisioning reaches; the bootstrap run shows provisioning by
  configuration): the client `c` (`0`), the Auth Service `A` (`1`) and the MCP adapter `M`
  (`2`), with channels `e₀` (`c` holds `e₀⁺`, `A` holds `e₀⁻`) and `e₁` (`c` holds `e₁⁺`, `M`
  holds `e₁⁻`). The run (27 Concrete Execution Model transitions):
  1–3. `c` writes `acall(1, acquireCredential(1, 10, 0))`;
  4–7. `A` reads it and records the intent, then completes it with `pending(7)` and replies;
  8–10. `c` reads the flow `7` and writes `acall(2, resolveAuthorization(7))`, a new key;
  11–14. `A` records the intent and completes it with `credential(100)`: the flow is
     completed (externally), so `AuthRelation` relates the request to the reference;
  15–17. `c` reads the reference `100` and writes `mcall(1, ⟨100, 10, 0, 5⟩)` to `M`;
  18–21. `M` accepts it (`CredentialFor(100, alice, 10, 0)`), records the intent, completes it
     with `15` and replies `mok(1, 15)`;
  22–24. `c` reads the result and writes `mcall(2, ⟨100, 11, 0, 5⟩)`: the same reference for a
     resource it was not issued for;
  25–27. `M` reads the call and does not accept it: nothing is recorded or replied.

  Computed on the run: `pending_then_credential`, `credential_used`, `mcp_result_received`,
  `wrong_resource_not_recorded`, `wrong_resource_not_accepted`. Applications of the general
  theorems: program refinement (`programs`), type stability (`typed_run`), the Tool contract for both
  services on their retained histories at every prefix of the run (`auth_satisfies_contract_throughout`,
  `mcp_satisfies_contract_throughout`), the Auth Service for the Auth instance (`auth_sound`,
  `ToolWitness.authorized_sound`) and description soundness for the MCP adapter
  (`mcp_described`, `ToolWitness.described_sound`).
-/

import Entelia.SEL.Witness.ToolInstances
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.CredentialFlow

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.SEL Entelia.SEL.Witness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ToolState
deriving instance DecidableEq for Entelia.SEL.Auth.Request
deriving instance DecidableEq for Entelia.SEL.Auth.Result

/-! ## Requests, results and messages -/

abbrev E := ChannelName Nat Nat

/-- Auth requests and results: credentials, users, decisions `(r, σ)`, resources, scopes,
    references and flows are numbers; claims are trivial; no delegation context. -/
abbrev Rq := Auth.Request Nat Nat Unit (Nat × Nat) Empty Nat Nat Nat Nat
abbrev Rt := Auth.Result Nat Unit Nat Nat

/-- An MCP call: a credential reference, a resource, a scope and the tool's input. -/
structure MReq where
  cred : Nat
  res : Nat
  sc : Nat
  input : Nat
  deriving DecidableEq

/-- The client's state: its phase, and the flows, references and results it read. -/
structure ClState where
  k : Nat
  flows : List Nat
  creds : List Nat
  results : List Nat
  deriving DecidableEq

abbrev ATS := ToolState Nat E Nat Rq Rt
abbrev MTS := ToolState Nat E Nat MReq Nat

/-- Messages: the three states, Auth calls and replies, MCP calls and replies. -/
inductive Msg where
  | cl (x : ClState)
  | auth (x : ATS)
  | mcp (x : MTS)
  | acall (κ : Nat) (q : Rq)
  | aok (κ : Nat) (r : Rt)
  | aunc (κ : Nat)
  | mcall (κ : Nat) (q : MReq)
  | mok (κ r : Nat)
  | munc (κ : Nat)
  deriving DecidableEq

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l
def sg (μ : Msg) : D := MessageMultiset.single μ

inductive Ty where
  | cl
  | auth
  | mcp
  deriving DecidableEq

def St : Ty → Type
  | .cl => ClState
  | .auth => ATS
  | .mcp => MTS

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.cl, x⟩ => .cl x
  | ⟨.auth, x⟩ => .auth x
  | ⟨.mcp, x⟩ => .mcp x

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .cl x => some ⟨.cl, x⟩
  | .auth x => some ⟨.auth, x⟩
  | .mcp x => some ⟨.mcp, x⟩
  | _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.cl, _⟩ => rfl
  | ⟨.auth, _⟩ => rfl
  | ⟨.mcp, _⟩ => rfl

def Init : (τ : Ty) → St τ → Prop
  | .cl, x => x.k = 0 ∧ x.flows = [] ∧ x.creds = [] ∧ x.results = []
  | .auth, x => x.record = [] ∧ x.queue = []
  | .mcp, x => x.record = [] ∧ x.queue = []

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

def e0 : E := .initial 0
def e1 : E := .initial 1
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

/-! ## The deployment's relations and the Auth Service -/

def authOf : Nat → Option (Nat × Unit)
  | 1 => some (1, ())
  | 2 => some (2, ())
  | _ => none

/-- The deployment's relations (outside the model; as in `ExternalAuthorization.lean`). -/
def Rel : Auth.Relations Nat Nat Unit (Nat × Nat) Empty Nat Nat Nat Nat where
  authorization := ⟨authOf, fun u _ q => u = 1 ∧ q = (10, 0)⟩
  access r σ := (r, σ)
  delegates _ _ _ _ := False
  credentialFor ι u r σ := ι = 100 ∧ u = 1 ∧ r = 10 ∧ σ = 0
  flowFor f u r σ := f = 7 ∧ u = 1 ∧ r = 10 ∧ σ = 0
  completed f := f = 7

def authEnc (x : ATS) : D := mk [.auth x]

def authDec (d : D) : Option ATS :=
  match MessageMultiset.theOnly d with
  | some (.auth x) => some x
  | _ => none

theorem authDec_enc (x : ATS) : authDec (authEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.auth x)) with
    | some (.auth x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

def aprotocol : Call.Protocol Msg Nat Rq Rt where
  call
    | .acall κ q => some (κ, q)
    | _ => none
  reply
    | .aok κ r => some (κ, .ok r)
    | .aunc κ => some (κ, .uncertain)
    | _ => none

/-- The underlying Tool witness: the service state unchanged, every call accepted. -/
def WB : ToolWitness E Msg Nat Nat Rq Rt where
  F s _ s' _ := s' = s
  effectClass := .idempotent
  protocol := aprotocol
  accepts _ _ _ := True
  okMessage := .aok
  uncertainMessage := .aunc
  enc := authEnc
  decode := authDec

/-- The Auth Service: the Auth instance of `WB` under `Rel`. -/
def WA : ToolWitness E Msg Nat Nat Rq Rt := WB.authorized Rel

theorem aReplies : WA.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- **The Auth Service for the instance** (`ToolWitness.authorized_sound`): every result its external
    semantics introduces is related to its request by `AuthRelation`. -/
theorem auth_sound : Auth.Sound Rel WA.tool := ToolWitness.authorized_sound Rel WB

/-! ## The MCP adapter -/

def mcpEnc (x : MTS) : D := mk [.mcp x]

def mcpDec (d : D) : Option MTS :=
  match MessageMultiset.theOnly d with
  | some (.mcp x) => some x
  | _ => none

theorem mcpDec_enc (x : MTS) : mcpDec (mcpEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.mcp x)) with
    | some (.mcp x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

def mprotocol : Call.Protocol Msg Nat MReq Nat where
  call
    | .mcall κ q => some (κ, q)
    | _ => none
  reply
    | .mok κ r => some (κ, .ok r)
    | .munc κ => some (κ, .uncertain)
    | _ => none

/-- The MCP server's one advertised tool. -/
inductive MOp where
  | fetch
  deriving DecidableEq

/-- The description: `fetch` is declared, any input, result `input + 10`. -/
def OM : Operations MReq Nat MOp := ⟨fun _ => some .fetch, fun _ => True, fun _ _ => True, fun _ q r => r = q.input + 10⟩

/-- The underlying Tool witness: a call is accepted only with a reference the deployment issued
    for its resource and scope (`CredentialFor`, the relation the Auth Service answers by). -/
def WM0 : ToolWitness E Msg Nat Nat MReq Nat where
  F s q s' r := s' = s + 1 ∧ r = q.input + 10
  effectClass := .nonRepeatable
  protocol := mprotocol
  accepts _ _ q := ∃ u, Rel.credentialFor q.cred u q.res q.sc
  okMessage := .mok
  uncertainMessage := .munc
  enc := mcpEnc
  decode := mcpDec

/-- The MCP adapter: the described instance of `WM0`. -/
def WM : ToolWitness E Msg Nat Nat MReq Nat := WM0.described OM

theorem mReplies : WM.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- **Description soundness for the MCP adapter** (`ToolWitness.described_sound`). -/
theorem mcp_described : OM.Sound WM.tool := ToolWitness.described_sound OM WM0

/-! ## The client -/

def clEnc (x : ClState) : D := mk [.cl x]

/-- The client's next message, from what it has read. -/
def script (x : ClState) : Option (Endpoint E × Msg) :=
  match x.k, x.flows, x.creds with
  | 0, _, _ => some (e0p, .acall 1 (.acquireCredential 1 10 0))
  | 1, f :: _, _ => some (e0p, .acall 2 (.resolveAuthorization f))
  | 2, _, ι :: _ => some (e1p, .mcall 1 ⟨ι, 10, 0, 5⟩)
  | 3, _, ι :: _ => some (e1p, .mcall 2 ⟨ι, 11, 0, 5⟩)
  | _, _, _ => none

/-- The client records the flows, references and results it reads. -/
def ClState.record (x : ClState) : Msg → ClState
  | .aok _ (.pending f) => { x with flows := f :: x.flows }
  | .aok _ (.credential ι) => { x with creds := ι :: x.creds }
  | .mok _ r => { x with results := r :: x.results }
  | _ => x

def clP : StandardProgram I0 Ty.cl where
  X := ClState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cl x) => some x
    | _ => none
  enc := clEnc
  Init x := x.k = 0 ∧ x.flows = [] ∧ x.creds = [] ∧ x.results = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x.record μ
  T _ x o x' := ∃ p μ, script x = some (p, μ) ∧ x' = { x with k := x.k + 1 } ∧
    o = [.compute (clEnc x + MessageMultiset.single μ), .write p (clEnc x) (MessageMultiset.single μ)]
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .cl => clP.Translation
  | .auth => (WA.program I0 Ty.auth).Translation
  | .mcp => (WM.program I0 Ty.mcp).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def programOf : (τ : I.T) → StandardProgram I τ
  | .cl => clP.reindex I Ty.cl
  | .auth => WA.program I Ty.auth
  | .mcp => WM.program I Ty.mcp

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .cl => (StandardProgram.reindex_translation (P := clP) (I' := I) (τ' := Ty.cl) rfl).symm
  | .auth => (StandardProgram.reindex_translation (P := WA.program I0 Ty.auth) (I' := I) (τ' := Ty.auth) rfl).symm
  | .mcp => (StandardProgram.reindex_translation (P := WM.program I0 Ty.mcp) (I' := I) (τ' := Ty.mcp) rfl).symm

theorem typeOf_single_enc (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .cl => {
      dec_enc := fun _ => rfl
      typed := fun x => typeOf_single_enc ⟨.cl, x⟩
      admit_agree := fun _ _ _ _ _ h => h
      h_agree := fun _ _ _ _ _ _ h => h
      t_agree := fun _ _ _ _ _ _ h => h
      rest_agree := fun _ _ _ _ h => h
      spawns_typed := by
        rintro _ x o _ v e σ ⟨_, _, _, _, rfl⟩ hs
        simp at hs
      no_read := by
        rintro _ x o _ p u v ⟨_, _, _, _, rfl⟩ hs
        simp at hs }
  | .auth => ToolWitness.wellFormed authDec_enc (fun x => typeOf_single_enc ⟨.auth, x⟩) (fun _ _ _ _ _ h => h)
  | .mcp => ToolWitness.wellFormed mcpDec_enc (fun x => typeOf_single_enc ⟨.mcp, x⟩) (fun _ _ _ _ _ h => h)

/-- Program refinement for this instance: the client, the Auth Service and the MCP adapter are Typed Program
Model types. -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem keptFor_all : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => instance_program_eq τ)
    (fun τ _ => wellFormed τ)

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def c0 : ClState := ⟨0, [], [], []⟩
def a0 : ATS := ⟨0, [], []⟩
def m0 : MTS := ⟨0, [], []⟩

def M0 : RawState4 Nat E D :=
  ((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 0 2,
    ((FinMap.single 0 (clEnc c0)).insert 1 (authEnc a0)).insert 2 (mcpEnc m0))

def creC : ExecutorIdentity Nat := .initial 0
def creA : ExecutorIdentity Nat := .initial 1
def creM : ExecutorIdentity Nat := .initial 2

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e1 ∨ c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl <;> cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e1 ∨ c = e0
  · rcases hc with rfl | rfl <;> cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## The messages and states along the run -/

def rq1 : Rq := .acquireCredential 1 10 0
def rq2 : Rq := .resolveAuthorization 7
def mq1 : MReq := ⟨100, 10, 0, 5⟩
def mq2 : MReq := ⟨100, 11, 0, 5⟩

def q1 : Msg := .acall 1 rq1
def r1 : Msg := .aok 1 (.pending 7)
def q2 : Msg := .acall 2 rq2
def r2 : Msg := .aok 2 (.credential 100)
def q3 : Msg := .mcall 1 mq1
def r3 : Msg := .mok 1 15
def q4 : Msg := .mcall 2 mq2

def c1 : ClState := ⟨1, [], [], []⟩
def c1r : ClState := ⟨1, [7], [], []⟩
def c2 : ClState := ⟨2, [7], [], []⟩
def c2r : ClState := ⟨2, [7], [100], []⟩
def c3 : ClState := ⟨3, [7], [100], []⟩
def c3r : ClState := ⟨3, [7], [100], [15]⟩
def c4 : ClState := ⟨4, [7], [100], [15]⟩

def a1 : ATS := ⟨0, [], [(e0n, 1, rq1)]⟩
def a2 : ATS := ⟨0, [(e0n, 1, .intent rq1)], []⟩
def a3 : ATS := ⟨0, [(e0n, 1, .done rq1 (.pending 7)), (e0n, 1, .intent rq1)], []⟩
def a4 : ATS := ⟨0, [(e0n, 1, .done rq1 (.pending 7)), (e0n, 1, .intent rq1)], [(e0n, 2, rq2)]⟩
def a5 : ATS := ⟨0, [(e0n, 2, .intent rq2), (e0n, 1, .done rq1 (.pending 7)), (e0n, 1, .intent rq1)], []⟩
def a6 : ATS :=
  ⟨0, [(e0n, 2, .done rq2 (.credential 100)), (e0n, 2, .intent rq2), (e0n, 1, .done rq1 (.pending 7)),
    (e0n, 1, .intent rq1)], []⟩

def m1 : MTS := ⟨0, [], [(e1n, 1, mq1)]⟩
def m2 : MTS := ⟨0, [(e1n, 1, .intent mq1)], []⟩
def m3 : MTS := ⟨1, [(e1n, 1, .done mq1 15), (e1n, 1, .intent mq1)], []⟩

/-! ## 1–3. The client asks for a credential -/

def ΛC0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, ΛC0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC0_data : ΛC0.data = clEnc c0 := by decide

def lwC1 : List (LocalStep E D) := [.compute (clEnc c0 + sg q1), .write e0p (clEnc c0) (sg q1), .compute (clEnc c1)]
def ΛC1 : LocalView E D := lrun ΛC0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c0 + sg q1), .write e0p (clEnc c0) (sg q1), .compute 0 (clEnc c1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, ΛC1, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 ΛC0 lwC1 (some ΛC1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC1] at h⟩

theorem client_conforms_1 : clP.Translation ΛC0 lwC1 :=
  ⟨c0, by rw [ΛC0_data]; rfl, Or.inr ⟨[], ΛC0, c0, [], _, c1, [.compute (clEnc c1)], .nil _ _,
    Or.inr ⟨e0p, q1, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C1.1⟩⟩

theorem realized_C1 : Execution ℓ k0.M 0 tC1 (applyPath k0.M tC1) :=
  ⟨by simp [tC1], ⟨⟨clEnc c0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creC 0 0 0 lwC1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC1) (r := some ΛC1) rfl (by decide) committable_C1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C1⟩ ⟨creC, realized_C1, by decide, rfl, rfl⟩ ⟨ΛC1, viewAfterCommit_id _, rfl⟩
    (by simp [tC1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creC none }

theorem step3 : CEMStep ℓ M0 s2 (.release creC 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 4–7. The Auth Service answers a pending consent flow -/

def ΛA0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creA (some ⟨1, 1, 0, ΛA0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creA 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA0_data : ΛA0.data = authEnc a0 := by decide

def lwA1 : List (LocalStep E D) := [.read e0n 0 (sg q1), .compute (authEnc a1), .compute (authEnc a2)]
def ΛA1 : LocalView E D := lrun ΛA0 lwA1
def tA1 : List (GlobalStep Nat E D) := [.read e0p 0 (sg q1), .compute 1 (authEnc a1), .compute 1 (authEnc a2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tA1, k1.J ++ [⟨k1.η, creA, tA1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creA (some ⟨1, 1, 1, ΛA1, 1⟩) }

theorem committable_A1 : LocalExecutionAtCount ℓ 0 ΛA0 lwA1 (some ΛA1) :=
  ⟨⟨by simp [lwA1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwA1] at h⟩

theorem auth_conforms_1 : (WA.program I Ty.auth).Translation ΛA0 lwA1 := by
  refine ⟨a0, by rw [ΛA0_data]; exact authDec_enc a0, Or.inr ⟨lwA1.take 2, lrun ΛA0 (lwA1.take 2), a1,
    [.channel e0n (sg q1)], [], a2, [.compute (authEnc a2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 1, rq1, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩,
    rfl, _, committable_A1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WA.program I Ty.auth) (x1 := a1) ⟨e0n, q1, rfl⟩
    ⟨e0n, q1, rfl, Or.inr ⟨1, rq1, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_A1 : Execution ℓ k1.M 1 tA1 (applyPath k1.M tA1) :=
  ⟨by simp [tA1], ⟨⟨by decide, by decide, authEnc a0, by decide⟩, by decide,
    ⟨authEnc a0 + sg q1, by decide, trivial⟩, rfl, ⟨authEnc a1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creA 1 1 0 lwA1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tA1) (r := some ΛA1) rfl (by decide) committable_A1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A1⟩ ⟨creA, realized_A1, by decide, rfl, rfl⟩ ⟨ΛA1, viewAfterCommit_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])

theorem ΛA1_data : ΛA1.data = authEnc a2 := by decide

def lwA2 : List (LocalStep E D) := [.compute (authEnc a3 + sg r1), .write e0n (authEnc a3) (sg r1), .compute (authEnc a3)]
def ΛA2 : LocalView E D := lrun ΛA1 lwA2
def tA2 : List (GlobalStep Nat E D) :=
  [.compute 1 (authEnc a3 + sg r1), .write e0n (authEnc a3) (sg r1), .compute 1 (authEnc a3)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tA2, k2.J ++ [⟨k2.η, creA, tA2, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creA (some ⟨1, 1, 2, ΛA2, 1⟩) }

theorem committable_A2 : LocalExecutionAtCount ℓ 1 ΛA1 lwA2 (some ΛA2) :=
  ⟨⟨by simp [lwA2], trivial, ⟨(by decide : ownerOf k1.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwA2] at h⟩

theorem auth_conforms_2 : (WA.program I Ty.auth).Translation ΛA1 lwA2 :=
  ⟨a2, by rw [ΛA1_data]; exact authDec_enc a2, Or.inr ⟨[], ΛA1, a2, [], _, a3, [.compute (authEnc a3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, rq1, 0, .pending 7, rfl,
      ⟨rfl, 1, ⟨rfl, rfl, (), rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_A2.1⟩⟩

theorem realized_A2 : Execution ℓ k2.M 1 tA2 (applyPath k2.M tA2) :=
  ⟨by simp [tA2], ⟨⟨authEnc a2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨authEnc a3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creA 1 1 1 lwA2) s6 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tA2) (r := some ΛA2) rfl (by decide) committable_A2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A2⟩ ⟨creA, realized_A2, by decide, rfl, rfl⟩ ⟨ΛA2, viewAfterCommit_id _, rfl⟩
    (by simp [tA2, PrescribedNames, allocatedName])

def s7 : S := { s6 with right := setAt s6.right creA none }

theorem step7 : CEMStep ℓ M0 s6 (.release creA 1 1) s7 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 8–10. The client asks for the flow's completion -/

def ΛC2 : LocalView E D := observe k3 0
def s8 : S :=
  { s7 with right := setAt s7.right creC (some ⟨0, 2, 0, ΛC2, 3⟩), issued := fun y => s7.issued y ∨ y = 2 }

theorem step8 : CEMStep ℓ M0 s7 (.acquire creC 0 2) s8 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC2_data : ΛC2.data = clEnc c1 := by decide

def lwC2 : List (LocalStep E D) :=
  [.read e0p 0 (sg r1), .compute (clEnc c1r), .compute (clEnc c1r + sg q2), .write e0p (clEnc c1r) (sg q2),
    .compute (clEnc c2)]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg r1), .compute 0 (clEnc c1r), .compute 0 (clEnc c1r + sg q2), .write e0p (clEnc c1r) (sg q2),
    .compute 0 (clEnc c2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tC2, k3.J ++ [⟨k3.η, creC, tC2, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creC (some ⟨0, 2, 1, ΛC3, 3⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], ⟨(by decide : ownerOf k3.M e0p = some 0), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k3.M e0p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwC2] at h⟩

theorem client_conforms_2 : clP.Translation ΛC2 lwC2 := by
  refine ⟨c1, by rw [ΛC2_data]; rfl, Or.inr ⟨lwC2.take 2, lrun ΛC2 (lwC2.take 2), c1r,
    [.channel e0p (sg r1)], _, c2, [.compute (clEnc c2)], ?_,
    Or.inr ⟨e0p, q2, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C2.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := c1r) ⟨e0p, r1, rfl⟩ ⟨e0p, r1, rfl, rfl⟩ (.nil _ _)

theorem realized_C2 : Execution ℓ k3.M 0 tC2 (applyPath k3.M tC2) :=
  ⟨by simp [tC2], ⟨⟨by decide, by decide, clEnc c1, by decide⟩, by decide,
    ⟨clEnc c1 + sg r1, by decide, trivial⟩, rfl, ⟨clEnc c1r, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨clEnc c1r, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creC 0 2 0 lwC2) s9 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩ ⟨ΛC3, viewAfterCommit_id _, rfl⟩
    (by simp [tC2, PrescribedNames, allocatedName])

def s10 : S := { s9 with right := setAt s9.right creC none }

theorem step10 : CEMStep ℓ M0 s9 (.release creC 0 2) s10 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 11–14. The Auth Service answers the credential reference -/

def ΛA3 : LocalView E D := observe k4 1
def s11 : S :=
  { s10 with right := setAt s10.right creA (some ⟨1, 3, 0, ΛA3, 4⟩), issued := fun y => s10.issued y ∨ y = 3 }

theorem step11 : CEMStep ℓ M0 s10 (.acquire creA 1 3) s11 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA3_data : ΛA3.data = authEnc a3 := by decide

def lwA3 : List (LocalStep E D) := [.read e0n 0 (sg q2), .compute (authEnc a4), .compute (authEnc a5)]
def ΛA4 : LocalView E D := lrun ΛA3 lwA3
def tA3 : List (GlobalStep Nat E D) := [.read e0p 0 (sg q2), .compute 1 (authEnc a4), .compute 1 (authEnc a5)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tA3, k4.J ++ [⟨k4.η, creA, tA3, none⟩], k4.η⟩
def s12 : S := { s11 with k := k5, right := setAt s11.right creA (some ⟨1, 3, 1, ΛA4, 4⟩) }

theorem committable_A3 : LocalExecutionAtCount ℓ 0 ΛA3 lwA3 (some ΛA4) :=
  ⟨⟨by simp [lwA3], ⟨(by decide : ownerOf k4.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwA3] at h⟩

theorem auth_conforms_3 : (WA.program I Ty.auth).Translation ΛA3 lwA3 := by
  refine ⟨a3, by rw [ΛA3_data]; exact authDec_enc a3, Or.inr ⟨lwA3.take 2, lrun ΛA3 (lwA3.take 2), a4,
    [.channel e0n (sg q2)], [], a5, [.compute (authEnc a5)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 2, rq2, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩,
    rfl, _, committable_A3.1⟩⟩
  exact StandardProgram.Intake.channel (P := WA.program I Ty.auth) (x1 := a4) ⟨e0n, q2, rfl⟩
    ⟨e0n, q2, rfl, Or.inr ⟨2, rq2, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_A3 : Execution ℓ k4.M 1 tA3 (applyPath k4.M tA3) :=
  ⟨by simp [tA3], ⟨⟨by decide, by decide, authEnc a3, by decide⟩, by decide,
    ⟨authEnc a3 + sg q2, by decide, trivial⟩, rfl, ⟨authEnc a4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step12 : CEMStep ℓ M0 s11 (.commit creA 1 3 0 lwA3) s12 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tA3) (r := some ΛA4) rfl (by decide) committable_A3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A3⟩ ⟨creA, realized_A3, by decide, rfl, rfl⟩ ⟨ΛA4, viewAfterCommit_id _, rfl⟩
    (by simp [tA3, PrescribedNames, allocatedName])

theorem ΛA4_data : ΛA4.data = authEnc a5 := by decide

def lwA4 : List (LocalStep E D) := [.compute (authEnc a6 + sg r2), .write e0n (authEnc a6) (sg r2), .compute (authEnc a6)]
def ΛA5 : LocalView E D := lrun ΛA4 lwA4
def tA4 : List (GlobalStep Nat E D) :=
  [.compute 1 (authEnc a6 + sg r2), .write e0n (authEnc a6) (sg r2), .compute 1 (authEnc a6)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tA4, k5.J ++ [⟨k5.η, creA, tA4, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creA (some ⟨1, 3, 2, ΛA5, 4⟩) }

theorem committable_A4 : LocalExecutionAtCount ℓ 1 ΛA4 lwA4 (some ΛA5) :=
  ⟨⟨by simp [lwA4], trivial, ⟨(by decide : ownerOf k4.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwA4] at h⟩

theorem auth_conforms_4 : (WA.program I Ty.auth).Translation ΛA4 lwA4 :=
  ⟨a5, by rw [ΛA4_data]; exact authDec_enc a5, Or.inr ⟨[], ΛA4, a5, [], _, a6, [.compute (authEnc a6)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 2, rq2, 0, .credential 100, rfl,
      ⟨rfl, rfl, 1, 10, 0, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_A4.1⟩⟩

theorem realized_A4 : Execution ℓ k5.M 1 tA4 (applyPath k5.M tA4) :=
  ⟨by simp [tA4], ⟨⟨authEnc a5, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨authEnc a6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creA 1 3 1 lwA4) s13 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tA4) (r := some ΛA5) rfl (by decide) committable_A4
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A4⟩ ⟨creA, realized_A4, by decide, rfl, rfl⟩ ⟨ΛA5, viewAfterCommit_id _, rfl⟩
    (by simp [tA4, PrescribedNames, allocatedName])

def s14 : S := { s13 with right := setAt s13.right creA none }

theorem step14 : CEMStep ℓ M0 s13 (.release creA 1 3) s14 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 15–17. The client calls the MCP adapter with the reference it was answered -/

def ΛC4 : LocalView E D := observe k6 0
def s15 : S :=
  { s14 with right := setAt s14.right creC (some ⟨0, 4, 0, ΛC4, 6⟩), issued := fun y => s14.issued y ∨ y = 4 }

theorem step15 : CEMStep ℓ M0 s14 (.acquire creC 0 4) s15 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC4_data : ΛC4.data = clEnc c2 := by decide

def lwC3 : List (LocalStep E D) :=
  [.read e0p 0 (sg r2), .compute (clEnc c2r), .compute (clEnc c2r + sg q3), .write e1p (clEnc c2r) (sg q3),
    .compute (clEnc c3)]
def ΛC5 : LocalView E D := lrun ΛC4 lwC3
def tC3 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg r2), .compute 0 (clEnc c2r), .compute 0 (clEnc c2r + sg q3), .write e1p (clEnc c2r) (sg q3),
    .compute 0 (clEnc c3)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tC3, k6.J ++ [⟨k6.η, creC, tC3, none⟩], k6.η⟩
def s16 : S := { s15 with k := k7, right := setAt s15.right creC (some ⟨0, 4, 1, ΛC5, 6⟩) }

theorem committable_C3 : LocalExecutionAtCount ℓ 0 ΛC4 lwC3 (some ΛC5) :=
  ⟨⟨by simp [lwC3], ⟨(by decide : ownerOf k6.M e0p = some 0), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k6.M e1p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwC3] at h⟩

theorem client_conforms_3 : clP.Translation ΛC4 lwC3 := by
  refine ⟨c2, by rw [ΛC4_data]; rfl, Or.inr ⟨lwC3.take 2, lrun ΛC4 (lwC3.take 2), c2r,
    [.channel e0p (sg r2)], _, c3, [.compute (clEnc c3)], ?_,
    Or.inr ⟨e1p, q3, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C3.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := c2r) ⟨e0p, r2, rfl⟩ ⟨e0p, r2, rfl, rfl⟩ (.nil _ _)

theorem realized_C3 : Execution ℓ k6.M 0 tC3 (applyPath k6.M tC3) :=
  ⟨by simp [tC3], ⟨⟨by decide, by decide, clEnc c2, by decide⟩, by decide,
    ⟨clEnc c2 + sg r2, by decide, trivial⟩, rfl, ⟨clEnc c2r, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨clEnc c2r, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step16 : CEMStep ℓ M0 s15 (.commit creC 0 4 0 lwC3) s16 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC3) (r := some ΛC5) rfl (by decide) committable_C3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_C3⟩ ⟨creC, realized_C3, by decide, rfl, rfl⟩ ⟨ΛC5, viewAfterCommit_id _, rfl⟩
    (by simp [tC3, PrescribedNames, allocatedName])

def s17 : S := { s16 with right := setAt s16.right creC none }

theorem step17 : CEMStep ℓ M0 s16 (.release creC 0 4) s17 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 18–21. The MCP adapter accepts the call and answers it -/

def ΛM0 : LocalView E D := observe k7 2
def s18 : S :=
  { s17 with right := setAt s17.right creM (some ⟨2, 5, 0, ΛM0, 7⟩), issued := fun y => s17.issued y ∨ y = 5 }

theorem step18 : CEMStep ℓ M0 s17 (.acquire creM 2 5) s18 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creM) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛM0_data : ΛM0.data = mcpEnc m0 := by decide

def lwM1 : List (LocalStep E D) := [.read e1n 0 (sg q3), .compute (mcpEnc m1), .compute (mcpEnc m2)]
def ΛM1 : LocalView E D := lrun ΛM0 lwM1
def tM1 : List (GlobalStep Nat E D) := [.read e1p 0 (sg q3), .compute 2 (mcpEnc m1), .compute 2 (mcpEnc m2)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tM1, k7.J ++ [⟨k7.η, creM, tM1, none⟩], k7.η⟩
def s19 : S := { s18 with k := k8, right := setAt s18.right creM (some ⟨2, 5, 1, ΛM1, 7⟩) }

theorem committable_M1 : LocalExecutionAtCount ℓ 0 ΛM0 lwM1 (some ΛM1) :=
  ⟨⟨by simp [lwM1], ⟨(by decide : ownerOf k7.M e1n = some 2), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwM1] at h⟩

/-- The call carries the reference `100`, issued for alice, resource `10` and scope `0`. -/
theorem accepts_mq1 (Λ : LocalView E D) (p : Endpoint E) : WM.accepts Λ p mq1 :=
  ⟨⟨1, rfl, rfl, rfl, rfl⟩, .fetch, rfl, trivial, trivial⟩

theorem mcp_conforms_1 : (WM.program I Ty.mcp).Translation ΛM0 lwM1 := by
  refine ⟨m0, by rw [ΛM0_data]; exact mcpDec_enc m0, Or.inr ⟨lwM1.take 2, lrun ΛM0 (lwM1.take 2), m1,
    [.channel e1n (sg q3)], [], m2, [.compute (mcpEnc m2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e1n, 1, mq1, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩,
    rfl, _, committable_M1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WM.program I Ty.mcp) (x1 := m1) ⟨e1n, q3, rfl⟩
    ⟨e1n, q3, rfl, Or.inr ⟨1, mq1, rfl, accepts_mq1 _ _, rfl⟩⟩ (.nil _ _)

theorem realized_M1 : Execution ℓ k7.M 2 tM1 (applyPath k7.M tM1) :=
  ⟨by simp [tM1], ⟨⟨by decide, by decide, mcpEnc m0, by decide⟩, by decide,
    ⟨mcpEnc m0 + sg q3, by decide, trivial⟩, rfl, ⟨mcpEnc m1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step19 : CEMStep ℓ M0 s18 (.commit creM 2 5 0 lwM1) s19 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM1) (r := some ΛM1) rfl (by decide) committable_M1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M1⟩ ⟨creM, realized_M1, by decide, rfl, rfl⟩ ⟨ΛM1, viewAfterCommit_id _, rfl⟩
    (by simp [tM1, PrescribedNames, allocatedName])

theorem ΛM1_data : ΛM1.data = mcpEnc m2 := by decide

def lwM2 : List (LocalStep E D) := [.compute (mcpEnc m3 + sg r3), .write e1n (mcpEnc m3) (sg r3), .compute (mcpEnc m3)]
def ΛM2 : LocalView E D := lrun ΛM1 lwM2
def tM2 : List (GlobalStep Nat E D) :=
  [.compute 2 (mcpEnc m3 + sg r3), .write e1n (mcpEnc m3) (sg r3), .compute 2 (mcpEnc m3)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tM2, k8.J ++ [⟨k8.η, creM, tM2, none⟩], k8.η⟩
def s20 : S := { s19 with k := k9, right := setAt s19.right creM (some ⟨2, 5, 2, ΛM2, 7⟩) }

theorem committable_M2 : LocalExecutionAtCount ℓ 1 ΛM1 lwM2 (some ΛM2) :=
  ⟨⟨by simp [lwM2], trivial, ⟨(by decide : ownerOf k7.M e1n = some 2), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwM2] at h⟩

theorem mcp_conforms_2 : (WM.program I Ty.mcp).Translation ΛM1 lwM2 :=
  ⟨m2, by rw [ΛM1_data]; exact mcpDec_enc m2, Or.inr ⟨[], ΛM1, m2, [], _, m3, [.compute (mcpEnc m3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e1n, 1, mq1, 1, 15, rfl, ⟨⟨rfl, rfl⟩, .fetch, rfl, trivial, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_M2.1⟩⟩

theorem realized_M2 : Execution ℓ k8.M 2 tM2 (applyPath k8.M tM2) :=
  ⟨by simp [tM2], ⟨⟨mcpEnc m2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨mcpEnc m3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creM 2 5 1 lwM2) s20 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM2) (r := some ΛM2) rfl (by decide) committable_M2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M2⟩ ⟨creM, realized_M2, by decide, rfl, rfl⟩ ⟨ΛM2, viewAfterCommit_id _, rfl⟩
    (by simp [tM2, PrescribedNames, allocatedName])

def s21 : S := { s20 with right := setAt s20.right creM none }

theorem step21 : CEMStep ℓ M0 s20 (.release creM 2 5) s21 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 22–24. The client reads the result and tries the reference for another resource -/

def ΛC6 : LocalView E D := observe k9 0
def s22 : S :=
  { s21 with right := setAt s21.right creC (some ⟨0, 6, 0, ΛC6, 9⟩), issued := fun y => s21.issued y ∨ y = 6 }

theorem step22 : CEMStep ℓ M0 s21 (.acquire creC 0 6) s22 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC6_data : ΛC6.data = clEnc c3 := by decide

def lwC4 : List (LocalStep E D) :=
  [.read e1p 0 (sg r3), .compute (clEnc c3r), .compute (clEnc c3r + sg q4), .write e1p (clEnc c3r) (sg q4),
    .compute (clEnc c4)]
def ΛC7 : LocalView E D := lrun ΛC6 lwC4
def tC4 : List (GlobalStep Nat E D) :=
  [.read e1n 0 (sg r3), .compute 0 (clEnc c3r), .compute 0 (clEnc c3r + sg q4), .write e1p (clEnc c3r) (sg q4),
    .compute 0 (clEnc c4)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tC4, k9.J ++ [⟨k9.η, creC, tC4, none⟩], k9.η⟩
def s23 : S := { s22 with k := k10, right := setAt s22.right creC (some ⟨0, 6, 1, ΛC7, 9⟩) }

theorem committable_C4 : LocalExecutionAtCount ℓ 0 ΛC6 lwC4 (some ΛC7) :=
  ⟨⟨by simp [lwC4], ⟨(by decide : ownerOf k9.M e1p = some 0), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k9.M e1p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwC4] at h⟩

theorem client_conforms_4 : clP.Translation ΛC6 lwC4 := by
  refine ⟨c3, by rw [ΛC6_data]; rfl, Or.inr ⟨lwC4.take 2, lrun ΛC6 (lwC4.take 2), c3r,
    [.channel e1p (sg r3)], _, c4, [.compute (clEnc c4)], ?_,
    Or.inr ⟨e1p, q4, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C4.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := c3r) ⟨e1p, r3, rfl⟩ ⟨e1p, r3, rfl, rfl⟩ (.nil _ _)

theorem realized_C4 : Execution ℓ k9.M 0 tC4 (applyPath k9.M tC4) :=
  ⟨by simp [tC4], ⟨⟨by decide, by decide, clEnc c3, by decide⟩, by decide,
    ⟨clEnc c3 + sg r3, by decide, trivial⟩, rfl, ⟨clEnc c3r, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨clEnc c3r, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step23 : CEMStep ℓ M0 s22 (.commit creC 0 6 0 lwC4) s23 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC4) (r := some ΛC7) rfl (by decide) committable_C4
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_C4⟩ ⟨creC, realized_C4, by decide, rfl, rfl⟩ ⟨ΛC7, viewAfterCommit_id _, rfl⟩
    (by simp [tC4, PrescribedNames, allocatedName])

def s24 : S := { s23 with right := setAt s23.right creC none }

theorem step24 : CEMStep ℓ M0 s23 (.release creC 0 6) s24 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 25–27. The MCP adapter does not accept the call for another resource -/

def ΛM3 : LocalView E D := observe k10 2
def s25 : S :=
  { s24 with right := setAt s24.right creM (some ⟨2, 7, 0, ΛM3, 10⟩), issued := fun y => s24.issued y ∨ y = 7 }

theorem step25 : CEMStep ℓ M0 s24 (.acquire creM 2 7) s25 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creM) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛM3_data : ΛM3.data = mcpEnc m3 := by decide

def lwM3 : List (LocalStep E D) := [.read e1n 0 (sg q4), .compute (mcpEnc m3), .compute (mcpEnc m3)]
def ΛM4 : LocalView E D := lrun ΛM3 lwM3
def tM3 : List (GlobalStep Nat E D) := [.read e1p 0 (sg q4), .compute 2 (mcpEnc m3), .compute 2 (mcpEnc m3)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tM3, k10.J ++ [⟨k10.η, creM, tM3, none⟩], k10.η⟩
def s26 : S := { s25 with k := k11, right := setAt s25.right creM (some ⟨2, 7, 1, ΛM4, 10⟩) }

theorem committable_M3 : LocalExecutionAtCount ℓ 0 ΛM3 lwM3 (some ΛM4) :=
  ⟨⟨by simp [lwM3], ⟨(by decide : ownerOf k10.M e1n = some 2), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwM3] at h⟩

theorem mcp_conforms_3 : (WM.program I Ty.mcp).Translation ΛM3 lwM3 := by
  refine ⟨m3, by rw [ΛM3_data]; exact mcpDec_enc m3, Or.inr ⟨lwM3.take 2, lrun ΛM3 (lwM3.take 2), m3,
    [.channel e1n (sg q4)], [], m3, [.compute (mcpEnc m3)], ?_,
    Or.inl ⟨rfl, rfl, by simp⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_M3.1⟩⟩
  exact StandardProgram.Intake.channel (P := WM.program I Ty.mcp) (x1 := m3) ⟨e1n, q4, rfl⟩
    ⟨e1n, q4, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_M3 : Execution ℓ k10.M 2 tM3 (applyPath k10.M tM3) :=
  ⟨by simp [tM3], ⟨⟨by decide, by decide, mcpEnc m3, by decide⟩, by decide,
    ⟨mcpEnc m3 + sg q4, by decide, trivial⟩, rfl, ⟨mcpEnc m3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step26 : CEMStep ℓ M0 s25 (.commit creM 2 7 0 lwM3) s26 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM3) (r := some ΛM4) rfl (by decide) committable_M3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M3⟩ ⟨creM, realized_M3, by decide, rfl, rfl⟩ ⟨ΛM4, viewAfterCommit_id _, rfl⟩
    (by simp [tM3, PrescribedNames, allocatedName])

def s27 : S := { s26 with right := setAt s26.right creM none }

theorem step27 : CEMStep ℓ M0 s26 (.release creM 2 7) s27 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## Computed on the run -/

/-- Computed: the Auth Service first answered the pending consent flow `7` for the credential
    request (key `1`), then, under the new key `2`, the credential reference `100` for the
    flow's completion; both results are in its committed record, and the client recorded the
    flow and the reference. -/
theorem pending_then_credential : k6.M.2.lookup 1 = some (authEnc a6) ∧
    recordOf e0n 1 a6.record = some (.done rq1 (.pending 7)) ∧
    recordOf e0n 2 a6.record = some (.done rq2 (.credential 100)) ∧
    k7.M.2.lookup 0 = some (clEnc c3) ∧ c3.flows = [7] ∧ c3.creds = [100] :=
  ⟨by decide, rfl, rfl, by decide, rfl, rfl⟩

/-- Computed: the call the client wrote to the MCP adapter carries the reference it was
    answered, for the resource and scope the reference was issued for. -/
theorem credential_used : (observe k7 2).incoming e1n = sg q3 ∧ mq1.cred = 100 ∧
    Rel.credentialFor mq1.cred 1 mq1.res mq1.sc :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

/-- Computed: the MCP adapter recorded and answered the call (`15 = 5 + 10`, its declared
    result), and the client read and recorded the result. -/
theorem mcp_result_received : recordOf e1n 1 m3.record = some (.done mq1 15) ∧
    k10.M.2.lookup 0 = some (clEnc c4) ∧ c4.results = [15] :=
  ⟨rfl, by decide, rfl⟩

/-- Computed: the MCP adapter does not accept a call carrying the reference `100` for resource
    `11`: no user has a credential reference `100` for it. -/
theorem wrong_resource_not_accepted (Λ : LocalView E D) (p : Endpoint E) : ¬ WM.accepts Λ p mq2 := by
  rintro ⟨⟨u, -, -, h, -⟩, -⟩
  exact absurd (h : (11 : Nat) = 10) (by decide)

/-- Computed: after reading that call, the MCP adapter's committed state is unchanged: nothing
    is recorded for key `2` and nothing is replied. -/
theorem wrong_resource_not_recorded : k11.M.2.lookup 2 = some (mcpEnc m3) ∧ recordOf e1n 2 m3.record = none ∧
    m3.queue = [] ∧ (observe k11 0).incoming e1p = 0 :=
  ⟨by decide, rfl, rfl, by decide⟩

/-! ## The run conforms: a typed Concrete Execution Model run (type stability) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creA ∨ c = creM

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc c0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, c0, rfl, trivial, ⟨rfl, rfl, rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (authEnc a0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.auth, a0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (mcpEnc m0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.mcp, m0, rfl, trivial, ⟨rfl, rfl⟩⟩

def ConformingStep (s s' : S) : Prop := ∃ l, ConformingCEMStep I M0 Conforming (fun _ => True) s l s'

theorem conformingStep_of_not_commit {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : ConformingStep s s' :=
  ⟨l, h, fun cre w x n lw he => absurd he (hl cre w x n lw)⟩

theorem conformingStep_of_commit {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    {r0 : Right Nat Nat E D} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s')
    (hR : s.right cre = some r0) {τ : Ty} {st : St τ}
    (hd : (MessageMultiset.theOnly r0.view.data).bind decM = some ⟨τ, st⟩)
    (hB : I.program τ r0.view lw) : ConformingStep s s' := by
  refine ⟨_, h, fun cre' w' x' n' lw' he => ?_⟩
  injection he with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  refine ⟨fun _ r hr => by rw [hR] at hr; cases hr; exact ⟨τ, st, hd, hB⟩, ?_⟩
  intro _ _ _ _ v e σ hm
  obtain ⟨τ', s0, h1, h2⟩ := programs.childrenTyped τ _ lw v e σ hB (List.mem_of_getElem? hm)
  exact ⟨τ', s0, h1, trivial, h2⟩

theorem cl_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : clP.Translation Λ lw) : I.program .cl Λ lw := h
theorem auth_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WA.program I Ty.auth).Translation Λ lw) :
    I.program .auth Λ lw := by rw [instance_program_eq .auth]; exact h
theorem mcp_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WM.program I Ty.mcp).Translation Λ lw) :
    I.program .mcp Λ lw := by rw [instance_program_eq .mcp]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s27 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := c0) (by rw [ΛC0_data]; rfl) (cl_prog client_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .auth) (st := a0) (by rw [ΛA0_data]; rfl) (auth_prog auth_conforms_1)) <|
  .step (conformingStep_of_commit step6 rfl (τ := .auth) (st := a2) (by rw [ΛA1_data]; rfl) (auth_prog auth_conforms_2)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step9 rfl (τ := .cl) (st := c1) (by rw [ΛC2_data]; rfl) (cl_prog client_conforms_2)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step12 rfl (τ := .auth) (st := a3) (by rw [ΛA3_data]; rfl) (auth_prog auth_conforms_3)) <|
  .step (conformingStep_of_commit step13 rfl (τ := .auth) (st := a5) (by rw [ΛA4_data]; rfl) (auth_prog auth_conforms_4)) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step15 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step16 rfl (τ := .cl) (st := c2) (by rw [ΛC4_data]; rfl) (cl_prog client_conforms_3)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step18 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step19 rfl (τ := .mcp) (st := m0) (by rw [ΛM0_data]; rfl) (mcp_prog mcp_conforms_1)) <|
  .step (conformingStep_of_commit step20 rfl (τ := .mcp) (st := m2) (by rw [ΛM1_data]; rfl) (mcp_prog mcp_conforms_2)) <|
  .step (conformingStep_of_not_commit step21 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step23 rfl (τ := .cl) (st := c3) (by rw [ΛC6_data]; rfl) (cl_prog client_conforms_4)) <|
  .step (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step25 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step26 rfl (τ := .mcp) (st := m3) (by rw [ΛM3_data]; rfl) (mcp_prog mcp_conforms_3)) <|
  .single (conformingStep_of_not_commit step27 (fun _ _ _ _ _ h => by cases h))

/-- Type stability on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k11.J).executor b = some c → Conforming c → k11.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k11.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩, ⟨s1, .commit creC 0 0 0 lwC1, s2⟩, ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creA 1 1, s4⟩, ⟨s4, .commit creA 1 1 0 lwA1, s5⟩, ⟨s5, .commit creA 1 1 1 lwA2, s6⟩,
   ⟨s6, .release creA 1 1, s7⟩,
   ⟨s7, .acquire creC 0 2, s8⟩, ⟨s8, .commit creC 0 2 0 lwC2, s9⟩, ⟨s9, .release creC 0 2, s10⟩,
   ⟨s10, .acquire creA 1 3, s11⟩, ⟨s11, .commit creA 1 3 0 lwA3, s12⟩, ⟨s12, .commit creA 1 3 1 lwA4, s13⟩,
   ⟨s13, .release creA 1 3, s14⟩,
   ⟨s14, .acquire creC 0 4, s15⟩, ⟨s15, .commit creC 0 4 0 lwC3, s16⟩, ⟨s16, .release creC 0 4, s17⟩,
   ⟨s17, .acquire creM 2 5, s18⟩, ⟨s18, .commit creM 2 5 0 lwM1, s19⟩, ⟨s19, .commit creM 2 5 1 lwM2, s20⟩,
   ⟨s20, .release creM 2 5, s21⟩,
   ⟨s21, .acquire creC 0 6, s22⟩, ⟨s22, .commit creC 0 6 0 lwC4, s23⟩, ⟨s23, .release creC 0 6, s24⟩,
   ⟨s24, .acquire creM 2 7, s25⟩, ⟨s25, .commit creM 2 7 0 lwM3, s26⟩, ⟨s26, .release creM 2 7, s27⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15,
    rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22,
    rfl, step23, rfl, step24, rfl, step25, rfl, step26, rfl, step27, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The Tool contracts on the run (applications of the general theorem) -/

/-- **The Tool contract for the Auth Service on the run**, on its retained history at every prefix
    (`ToolWitness.satisfies_contract_throughout`). -/
theorem auth_satisfies_contract_throughout : SatisfiedThroughout (fun h => WA.tool.Contract h) creA tr := by
  refine ToolWitness.satisfies_contract_throughout (I := I) (τ := Ty.auth) coreRun valid_M0 aReplies authDec_enc ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 1 = some (authEnc a0) := by decide
    have hd' : d = authEnc a0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨a0, authDec_enc a0, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creA = some ⟨1, 1, 0, ΛA0, 1⟩))
      exact auth_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s5.right creA = some ⟨1, 1, 1, ΛA1, 1⟩))
      exact auth_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s11.right creA = some ⟨1, 3, 0, ΛA3, 4⟩))
      exact auth_conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s12.right creA = some ⟨1, 3, 1, ΛA4, 4⟩))
      exact auth_conforms_4

/-- **The Tool contract for the MCP adapter on the run**, on its retained history at every prefix. -/
theorem mcp_satisfies_contract_throughout : SatisfiedThroughout (fun h => WM.tool.Contract h) creM tr := by
  refine ToolWitness.satisfies_contract_throughout (I := I) (τ := Ty.mcp) coreRun valid_M0 mReplies mcpDec_enc ?_ ?_
  · intro t _ d hd
    have h2 : M0.2.lookup 2 = some (mcpEnc m0) := by decide
    have hd' : d = mcpEnc m0 := Option.some.inj (hd.symm.trans h2)
    subst hd'
    exact ⟨m0, mcpDec_enc m0, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s18.right creM = some ⟨2, 5, 0, ΛM0, 7⟩))
      exact mcp_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creM = some ⟨2, 5, 1, ΛM1, 7⟩))
      exact mcp_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s25.right creM = some ⟨2, 7, 0, ΛM3, 10⟩))
      exact mcp_conforms_3

end Entelia.SEL.Runs.CredentialFlow
