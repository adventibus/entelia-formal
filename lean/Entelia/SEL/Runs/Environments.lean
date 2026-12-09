/-
  Entelia-SEL — Realization run S5-B, Environments: a Session initialized (revision 5 draft D4.2,
  D14; Final Verification)

  The Session Provider witness (D4.2, `SessionProviderWitness`) initializing a Session `(R, U)`
  from an external `createSession`, with a configured User Provider (SEL9,
  `ConfiguredProviderWitness`) and the User executor witness (D4.3, `UserExecutorWitness`)
  accepting its environment. A concrete CEM instance with five types, all Standard Programs:
  the Session Provider, the User Provider, the User executor, the standard registry (D3.2,
  `StandardRegistryWitness`, with `Fwd = ⊥`, every resolve accepted, no migration) and an idle
  program (a witness choice, not an SEL concept) for the service behind `D_SP(tool)`.

  Choices of this run, not SEL requirements: principals `Usr := ℕ` (`1` alice, `2` bob), claims
  `Unit`, credentials `ℕ` (`1` verifies to alice, `2` to bob); `Allow(u, c, q) ⟺ u = alice`, so
  bob's valid credential is not allowed `createSession`; `D_SP = {tool ↦ e₁⁺}`; the registry's
  data carry no principal, so the Session Provider's decoder of a child's initial user reads
  alice, the only principal allowed `createSession`, for registry data in a C9 `Init` state.

  The initial configuration: the Session Provider `sp` (`0`, with the configured User Provider
  endpoint `e₀⁺` and `D_SP(tool) = e₁⁺`), the User Provider `up` (`1`, holding `e₀⁻`) and the
  tool service `t` (`2`, holding `e₁⁻`). The run (14 CEM transitions):
  1–2. `sp` takes in two external `createSession` requests, alice's (credential `1`) and bob's
     (credential `2`), and provisions `R` (`3`) for alice by D4.2 step 1 (external provisioning,
     Run E's shape): the spawn channel `e_R = (0, 0, 4)` (`sp` keeps `e_R⁺`, `R` gets `e_R⁻`), one
     access grant across `e₁⁺` (`g_T = (0, 0, 5)`, `g_T⁺` moved to `R`), and `R`'s data: table
     `tool ↦ g_T⁺`, RegistryRef `Self` (E0), initial admin ends `Mgmt₀ = {e_R⁻}`;
  3. `sp` drops bob's request: `Prov_Session` needs `Allow(bob, (), createSession)`;
  4. `sp` writes `userReq(alice, e_R⁺)` through the configured endpoint `e₀⁺` (step 2);
  5. `sp` releases its right;
  6–7. `up` reads it and provisions the User executor `U` (`4`) by configuration: spawn channel
     `e_U = (1, 0, 4)`, handover `h_U = (1, 0, 5)` (`h_U⁺` moved to `sp` with the answer
     `ok [h_U⁺]`), `U`'s data: principal alice, RegistryRef `Pending(h_U⁻)` (E3);
  8. `up` releases;
  9–10. `sp` reads the answer and finishes (steps 3–5): a dup across `e_R⁺` (`f = (2, 0, 3)`,
     `f⁺` at `sp`, `f⁻` at `R`), `f⁺` moved over `h_U⁺`, `env(f⁺)` written, `e_R⁺` moved over
     `h_U⁺`, and `h_U⁺` moved over itself (an external request);
  11. `sp` releases;
  12–13. `U` reads `env(f⁺)` through `h_U⁻` and accepts: RegistryRef `Endpoint(f⁺)` (step 6);
  14. `U` releases.

  Computed on the run: the Ready list of D4.2 (`ready`: `U` holds `e_R⁺`, whose far end `e_R⁻` is
  `R`'s and `R`'s only initial admin end; `U` holds `f⁺` with `f⁻` at `R` and RegistryRef
  `Endpoint(f⁺)`, principal alice; `R`'s table is `tool ↦ g_T⁺` with `g_T⁻` at the tool service),
  `sp_keeps_none` (the Session Provider holds none of `e_R⁺`, `f⁺`, `h_U⁺`), `bob_dropped` (the
  drop commit spawns nothing, and the run creates exactly `R` and `U`), `fwd_bot`. Applications
  of the general theorems: P-1 (`programs`), S-1 (`typed_run`), `bob_never_provisioned` (no
  provisioning commit of the witness serves bob's request: `Prov_Session` fails), contract P for
  the Session Provider and the User Provider throughout the run, the Session Provider's effect
  obligation (`provisioning_obligation`: `Prov_Session`, `TableGranted`, `AdminInitial`) and the
  User Provider's (`InitLinked`) on their provisioning commits, the User executor contract
  I0–I4 with `ResponsesAuthorized` throughout the run, the handover of the Ready list
  (`handover`, from `session_handover`) and Session readiness at the end of the run
  (`session_is_ready`, from `session_ready`: `U`'s parent is `R` through `f⁺`, and `U` holds
  `e_R⁺`).

  The other S5-B cases (a `grantAdmin` through a non-admin end, a nested registry, a private
  provider registered with a description) are in `EnvironmentsAdmin.lean`.
-/

import Entelia.SEL.Witness.StandardRegistry
import Entelia.SEL.Proofs.SessionReady
import Entelia.SEL.Witness.ConfiguredProvider

namespace Entelia.SEL.Runs.Environments

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

/-! ## Names, decisions, messages -/

abbrev E := ChannelName Nat Nat

/-- The one service name of `D_SP`. -/
inductive Nm where
  | tool
  deriving DecidableEq

instance : DecidableEq (Nm → Option Unit → Bool) := fun f g =>
  if h : f .tool none = g .tool none ∧ f .tool (some ()) = g .tool (some ()) then
    isTrue (funext fun n => funext fun o => by
      obtain ⟨h1, h2⟩ := h
      cases n <;> cases o <;> assumption)
  else isFalse (fun e => h (by subst e; exact ⟨rfl, rfl⟩))

/-- The decisions: `createSession`, `access(n)`, and the action of a User executor input. -/
inductive Dec where
  | createSession
  | access (n : Nm)
  | act
  deriving DecidableEq

deriving instance DecidableEq for Entelia.SEL.Resolution
deriving instance DecidableEq for Entelia.SEL.Call.Outcome
deriving instance DecidableEq for Entelia.SEL.StandardRegistry.Migration
deriving instance DecidableEq for Entelia.SEL.Ingress.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.UserState
deriving instance DecidableEq for Entelia.SEL.Witness.SessionStage
deriving instance DecidableEq for Entelia.SEL.Witness.SessionEntry

abbrev Out := Call.Outcome (Resolution E)

/-- The User executor's state: principal `ℕ`, decisions `Dec`, keys and inputs `ℕ`, receipts and
    results `Unit`, targets `Nm`. -/
abbrev US := UserState E Nat Dec Nat Nat Unit Nm Unit

/-- The fields of a registry state that hold no message. -/
structure RC where
  table : List (Nm × Endpoint E)
  descriptions : List (Nm × Unit)
  reserved : List (Endpoint E)
  env : Option (RegistryRef E)
  admin : List (Endpoint E)
  members : List (Endpoint E)
  registryMembers : List (Endpoint E)
  forwards : List (Nat × (Endpoint E × Nat × Nm))
  nextKey : Nat
  offered : List (E × (Endpoint E × Endpoint E))
  consented : List (E × (Endpoint E × Endpoint E))
  migrateRequests : List (Endpoint E)
  offersReceived : List (E × Endpoint E × Endpoint E)
  consentsReceived : List (E × Endpoint E × Endpoint E)
  reads : Nat
  deriving DecidableEq

/-- Messages: the states of the five types (job queues and registry requests as message
    chains), the session and User executor requests, provider answers, environment messages,
    and the registry's protocol messages. -/
inductive Msg where
  | spSt (jobs : Msg) (sessions : List (SessionEntry E Nat)) (up : Endpoint E)
  | upSt (jobs : Msg)
  | usrSt (x : US)
  | reg (c : RC) (p : Msg) (rs : Msg)
  | idle
  | jnil
  | jcons (m : Msg) (ρ : Option (Endpoint E)) (rest : Msg)
  | pnone
  | presolve (ρ : Endpoint E) (κ : Nat) (n : Nm) (k : Nat)
  | panswer (κ : Nat) (out : Out)
  | pgrant (ρ : Endpoint E)
  | pmember (p : Endpoint E)
  | pattach (e : Endpoint E)
  | pregistered (ρ : Endpoint E) (m : Msg)
  | punregister (ρ : Endpoint E) (m : Msg) (n : Nm)
  | plookup (ρ : Endpoint E) (m : Msg) (n : Nm)
  | plist (ρ : Endpoint E) (κ : Nat) (bs : List Bool)
  | pmembers (ρ : Endpoint E) (κ : Nat)
  | pleave (p : Endpoint E)
  | pcreate (ρ : Endpoint E) (m : Msg) (n : Nm) (i : Nat)
  | rnil
  | rcons (n : Nm) (m : Msg) (k : Nat) (rest : Msg)
  | create (k : Nat)
  | userReq (u : Nat) (a : Endpoint E)
  | ok (m : Msg) (N : List (Endpoint E))
  | refused (m : Msg)
  | env (d : Endpoint E)
  | call (κ : Nat) (n : Nm) (k : Nat)
  | reply (κ : Nat) (out : Out)
  | mig (m : StandardRegistry.Migration E E)
  | admin (e : Endpoint E)
  | other
  deriving DecidableEq

abbrev RW := RegistryWork Nm E Msg Nat Unit
abbrev RS := StandardRegistryState Nm E Msg Nat Unit
abbrev SPS := SessionProviderState E Msg Nat
abbrev Jobs := List (Msg × Option (Endpoint E))

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l
def sg (μ : Msg) : D := MessageMultiset.single μ

/-! ## Encodings -/

def encJ : Jobs → Msg
  | [] => .jnil
  | (m, r) :: t => .jcons m r (encJ t)

def decJ : Msg → Option Jobs
  | .jnil => some []
  | .jcons m r t => (decJ t).map ((m, r) :: ·)
  | _ => none

theorem decJ_encJ : ∀ l, decJ (encJ l) = some l
  | [] => rfl
  | (m, r) :: t => by simp [encJ, decJ, decJ_encJ t]

def encφ (φ : Nm → Option Unit → Bool) : List Bool := [φ .tool none, φ .tool (some ())]

def decφ : List Bool → Option (Nm → Option Unit → Bool)
  | [a, b] => some fun n o => match n, o with
    | .tool, none => a
    | .tool, some _ => b
  | _ => none

theorem decφ_encφ (φ : Nm → Option Unit → Bool) : decφ (encφ φ) = some φ := by
  simp only [encφ, decφ, Option.some.injEq]
  funext n o
  cases n <;> cases o <;> rfl

def encW : Option RW → Msg
  | none => .pnone
  | some (.resolve ρ κ n k) => .presolve ρ κ n k
  | some (.answer κ out) => .panswer κ out
  | some (.grant ρ) => .pgrant ρ
  | some (.member p) => .pmember p
  | some (.attach e) => .pattach e
  | some (.registered ρ m) => .pregistered ρ m
  | some (.unregister ρ m n) => .punregister ρ m n
  | some (.lookup ρ m n) => .plookup ρ m n
  | some (.list ρ κ φ) => .plist ρ κ (encφ φ)
  | some (.members ρ κ) => .pmembers ρ κ
  | some (.leave p) => .pleave p
  | some (.create ρ m n i) => .pcreate ρ m n i

def decW : Msg → Option (Option RW)
  | .pnone => some none
  | .presolve ρ κ n k => some (some (.resolve ρ κ n k))
  | .panswer κ out => some (some (.answer κ out))
  | .pgrant ρ => some (some (.grant ρ))
  | .pmember p => some (some (.member p))
  | .pattach e => some (some (.attach e))
  | .pregistered ρ m => some (some (.registered ρ m))
  | .punregister ρ m n => some (some (.unregister ρ m n))
  | .plookup ρ m n => some (some (.lookup ρ m n))
  | .plist ρ κ bs => (decφ bs).map fun φ => some (.list ρ κ φ)
  | .pmembers ρ κ => some (some (.members ρ κ))
  | .pleave p => some (some (.leave p))
  | .pcreate ρ m n i => some (some (.create ρ m n i))
  | _ => none

theorem decW_encW : ∀ w, decW (encW w) = some w
  | none => rfl
  | some (.resolve ..) => rfl
  | some (.answer ..) => rfl
  | some (.grant ..) => rfl
  | some (.member ..) => rfl
  | some (.attach ..) => rfl
  | some (.registered ..) => rfl
  | some (.unregister ..) => rfl
  | some (.lookup ..) => rfl
  | some (.list ρ κ φ) => by simp [encW, decW, decφ_encφ]
  | some (.members ..) => rfl
  | some (.leave ..) => rfl
  | some (.create ..) => rfl

def encR : List (Nm × Msg × Nat) → Msg
  | [] => .rnil
  | (n, m, k) :: r => .rcons n m k (encR r)

def decR : Msg → Option (List (Nm × Msg × Nat))
  | .rnil => some []
  | .rcons n m k r => (decR r).map ((n, m, k) :: ·)
  | _ => none

theorem decR_encR : ∀ l, decR (encR l) = some l
  | [] => rfl
  | (n, m, k) :: r => by simp [encR, decR, decR_encR r]

def core (x : RS) : RC :=
  ⟨x.table, x.descriptions, x.reserved, x.env, x.admin, x.members, x.registryMembers, x.forwards, x.nextKey,
    x.offered, x.consented, x.migrateRequests, x.offersReceived, x.consentsReceived, x.reads⟩

def build (c : RC) (p : Option RW) (r : List (Nm × Msg × Nat)) : RS :=
  ⟨c.table, c.descriptions, c.reserved, c.env, c.admin, c.members, c.registryMembers, c.forwards, c.nextKey,
    c.offered, c.consented, c.migrateRequests, c.offersReceived, c.consentsReceived, p, c.reads, r⟩

def encMsg (x : RS) : Msg := .reg (core x) (encW x.pending) (encR x.regs)

def decodeMsg : Msg → Option RS
  | .reg c p rs => match decW p, decR rs with
    | some pw, some r => some (build c pw r)
    | _, _ => none
  | _ => none

theorem decodeMsg_encMsg (x : RS) : decodeMsg (encMsg x) = some x := by
  simp only [encMsg, decodeMsg, decW_encW, decR_encR]
  rfl

instance : DecidableEq RS := fun a b =>
  if h : encMsg a = encMsg b then
    isTrue (by have := congrArg decodeMsg h; rw [decodeMsg_encMsg, decodeMsg_encMsg] at this; exact Option.some.inj this)
  else isFalse (fun e => h (e ▸ rfl))

def regEnc (x : RS) : D := sg (encMsg x)

def regDec (d : D) : Option RS :=
  match MessageMultiset.theOnly d with
  | some m => decodeMsg m
  | none => none

theorem regDec_enc (x : RS) : regDec (regEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (encMsg x)) with
    | some m => decodeMsg m
    | none => none) = _
  rw [MessageMultiset.theOnly_single]
  exact decodeMsg_encMsg x

def spEnc (x : SPS) : D := sg (.spSt (encJ x.jobs) x.sessions x.userProvider)

def spDec (d : D) : Option SPS :=
  match MessageMultiset.theOnly d with
  | some (.spSt j s u) => (decJ j).map fun js => ⟨js, s, u⟩
  | _ => none

theorem spDec_enc (x : SPS) : spDec (spEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.spSt (encJ x.jobs) x.sessions x.userProvider)) with
    | some (.spSt j s u) => (decJ j).map fun js => (⟨js, s, u⟩ : SPS)
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]
  simp [decJ_encJ]

def upEnc (x : Jobs) : D := sg (.upSt (encJ x))

def upDec (d : D) : Option Jobs :=
  match MessageMultiset.theOnly d with
  | some (.upSt j) => decJ j
  | _ => none

theorem upDec_enc (x : Jobs) : upDec (upEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.upSt (encJ x))) with
    | some (.upSt j) => decJ j
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]
  exact decJ_encJ x

def usrEnc (x : US) : D := sg (.usrSt x)

def usrDec (d : D) : Option US :=
  match MessageMultiset.theOnly d with
  | some (.usrSt x) => some x
  | _ => none

theorem usrDec_enc (x : US) : usrDec (usrEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.usrSt x)) with
    | some (.usrSt x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-! ## Types and the instance -/

inductive Ty where
  | sp
  | up
  | usr
  | reg
  | idle
  deriving DecidableEq

def St : Ty → Type
  | .sp => SPS
  | .up => Jobs
  | .usr => US
  | .reg => RS
  | .idle => Unit

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .spSt j s u => (decJ j).map fun js => ⟨.sp, (⟨js, s, u⟩ : SPS)⟩
  | .upSt j => (decJ j).map fun js => ⟨.up, js⟩
  | .usrSt x => some ⟨.usr, x⟩
  | .idle => some ⟨.idle, ()⟩
  | m => (decodeMsg m).map fun x => ⟨.reg, x⟩

/-- C9 `Init` of the standard registry witness. -/
def regInit (x : RS) : Prop :=
  x.forwards = [] ∧ x.pending = none ∧ x.migrateRequests = [] ∧ x.offersReceived = [] ∧
    x.consentsReceived = [] ∧ x.reads = 0 ∧ x.regs = []

instance (x : RS) : Decidable (x.pending = none) :=
  decidable_of_iff (x.pending.isNone = true) (by cases x.pending <;> simp)

instance (x : RS) : Decidable (regInit x) := by unfold regInit; infer_instance

def Init : (τ : Ty) → St τ → Prop
  | .sp, x => x.jobs = [] ∧ x.sessions = []
  | .up, x => x = []
  | .usr, x => x.record = []
  | .reg, x => regInit x
  | .idle, _ => True

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## Channels and the external authorization -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

/-- Credentials `1` and `2` verify to alice (`1`) and bob (`2`); only alice is allowed any
    decision. -/
def authz : ExternalAuthorization Nat Nat Unit Dec where
  auth
    | 1 => some (1, ())
    | 2 => some (2, ())
    | _ => none
  allow u _ _ := u = 1

/-- The common protocol: provider answers and environment messages; no `Stop`. -/
def π : Protocol E Msg where
  ans
    | .ok m N => some (m, .ok N)
    | .refused m => some (m, .refused)
    | _ => none
  stop _ := False
  env
    | .env d => some d
    | _ => none

/-! ## The standard registry (`Fwd = ⊥`) -/

def protocol : Call.Protocol Msg Nat (Nm × Nat) (Resolution E) where
  call
    | .call κ n k => some (κ, (n, k))
    | _ => none
  reply
    | .reply κ out => some (κ, out)
    | _ => none

/-- The standard registry: every resolve accepted, no forwarding (`Fwd = ⊥`), no migration, no
    Core service request. -/
def W : StandardRegistryWitness Nm Unit E Msg Nat (Nm × Nat) Unit where
  request _ := none
  allow _ _ _ := True
  providerRole := ⟨fun _ => False, fun _ _ _ => False, fun _ _ _ _ _ => False⟩
  descriptionOf _ := none
  protocol := protocol
  resolve q := some q
  resolveRequest n k := (n, k)
  resolveAccepts _ _ _ := True
  management _ := none
  notice _ := none
  migration
    | .mig m => some m
    | _ => none
  fwd _ _ _ := False
  migAllow _ _ := False
  callMessage κ q := .call κ q.1 q.2
  replyMessage := .reply
  adminAnswer := .admin
  offerMessage i e := .mig (.offer i e)
  consentMessage i e := .mig (.consent i e)
  movedMessage i e := .mig (.moved i e)
  okMsg _ _ := .other
  refusalMsg _ := .other
  listProtocol := ⟨fun _ => none, fun _ => none⟩
  listAccepts _ _ _ := True
  listReplyMessage _ _ := .other
  membersProtocol := ⟨fun _ => none, fun _ => none⟩
  membersReplyMessage _ _ := .other
  key n := n
  enc := regEnc
  decode := regDec

theorem messages : W.Messages where
  reply_reply _ _ := rfl
  call_call _ _ := rfl
  resolve_request _ _ := rfl
  migration_offer _ _ := rfl
  migration_consent _ _ := rfl
  migration_moved _ _ := rfl
  reply_call _ _ := rfl
  reply_admin _ := rfl
  reply_offer _ _ := rfl
  reply_consent _ _ := rfl
  reply_moved _ _ := rfl
  call_reply _ _ := rfl
  call_admin _ := rfl
  call_offer _ _ := rfl
  call_consent _ _ := rfl
  call_moved _ _ := rfl
  migration_reply _ _ := rfl
  migration_call _ _ := rfl
  migration_admin _ := rfl
  reply_ok _ _ := rfl
  reply_refusal _ := rfl
  reply_list _ _ := rfl
  reply_members _ _ := rfl
  call_ok _ _ := rfl
  call_refusal _ := rfl
  call_list _ _ := rfl
  call_members _ _ := rfl
  migration_ok _ _ := rfl
  migration_refusal _ := rfl
  migration_list _ _ := rfl
  migration_members _ _ := rfl
  key_injective _ _ h := h

/-! ## The Session Provider -/

/-- The registry data as an environment: its RegistryRef; registry data are those that decode. -/
def regρE : EnvironmentInterpretation E D :=
  ⟨fun d => (regDec d).bind (·.env), fun d => ∃ x, regDec d = some x, fun _ _ => False, fun _ _ => False⟩

/-- The child registry's initial user, claims and table: registry data in a C9 `Init` state
    decode to alice (the registry's data carry no principal) and their table. -/
def sessionInit (d : D) : Option (Nat × Unit × List (Nm × Endpoint E)) :=
  match regDec d with
  | some x => if regInit x then some (1, (), x.table) else none
  | none => none

/-- D4.2's parameters: `createSession(k)` requests, `D_SP = {tool ↦ e₁⁺}`, `Δ_SP = {tool}`. -/
def spCfg : SessionProvider E Msg Nat Nat Unit Dec Nm Unit where
  authorization := authz
  createSession := .createSession
  access := .access
  names := [(.tool, e1p)]
  sessionRequest
    | .create k => some k
    | _ => none
  sessionInit := sessionInit
  descriptions := [(.tool, ())]
  sessionDescriptions d := (regDec d).map (·.descriptions)
  sessionAdmin d := (regDec d).map (·.admin)
  ρE := regρE

def userAnswer : Msg → Option (Msg × Endpoint E)
  | .ok (.userReq u a) [g] => some (.userReq u a, g)
  | _ => none

def SPW : SessionProviderWitness E Msg Nat Nat Unit Dec Nm Unit where
  provider := spCfg
  π := π
  okMessage := .ok
  refusalMessage := .refused
  userRequest := .userReq
  userAnswer := userAnswer
  envMessage := .env
  enc := spEnc
  decode := spDec

theorem spAnswers : SPW.ProtocolAnswers := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem spStop : StopReserved SPW.π SPW.provider.role.isRequest := fun _ h => h.elim

/-! ## The User Provider (SEL9) -/

/-- The initial state of a User executor for principal `u` with RegistryRef `Pending(h)`. -/
def usr0 (u : Nat) (h : Endpoint E) : US := ⟨u, [], [], [], [], .pending h, [], []⟩

def usrρE : EnvironmentInterpretation E D :=
  ⟨fun d => (usrDec d).map (·.registryRef), fun _ => False, fun _ _ => False, fun _ _ => False⟩

/-- SEL9's parameters of the User Provider: `userReq(u, a)` asks for a User executor for `u`;
    no access grant; the child's initial state is principal `u` with RegistryRef `Pending(h)` on
    its handover end `h` (its spawn end without one). -/
def upCfg : ConfiguredProvider E Msg Unit Nat where
  request
    | .userReq u _ => some ((), u)
    | _ => none
  types _ := True
  init _ u eb _ hh := usrEnc (usr0 u (hh.getD eb))
  ok _ _ _ G := G = []
  accepts _ _ _ := True
  ρE := usrρE

def UPW : ConfiguredProviderWitness E Msg Unit Nat where
  provider := upCfg
  π := π
  okMsg := .ok
  refusalMsg := .refused
  enc := upEnc
  get := upDec

/-! ## The User executor (D4.3) -/

def UW : UserExecutorWitness E Msg Nat Nat Unit Dec Nat Nat Unit Unit Nm Unit Unit Unit where
  authorization := authz
  cred := id
  dec _ := .act
  action _ := ()
  target _ := .tool
  key := id
  delegate _ q := q
  binding _ := none
  dispatch _ := none
  response _ := none
  responseOf _ := none
  respond _ := .act
  dispatchMessage _ _ := .other
  lookupMessage _ _ := .other
  taskReply _ := none
  π := π
  enc := usrEnc
  decode := usrDec

/-! ## The idle program and the instance -/

def idP : StandardProgram I0 Ty.idle where
  X := Unit
  Control := Unit
  control _ := ()
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some .idle => some ()
    | _ => none
  enc _ := sg .idle
  Init _ := True
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x
  T _ _ _ _ := False
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .sp => (SPW.program I0 Ty.sp).Translation
  | .up => (UPW.program I0 Ty.up).Translation
  | .usr => (UW.program I0 Ty.usr).Translation
  | .reg => W.registryProgram I0 Ty.reg
  | .idle => idP.Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

theorem decM_of_decodeMsg {m : Msg} {x : RS} (h : decodeMsg m = some x) : decM m = some ⟨.reg, x⟩ := by
  cases m
  case reg c p rs => show Option.map _ (decodeMsg (.reg c p rs)) = _; rw [h]; rfl
  all_goals simp [decodeMsg] at h

theorem typeOf_reg (x : RS) : typeOf I (regEnc x) = some .reg := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encMsg x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_of_decodeMsg (decodeMsg_encMsg x)]; rfl

theorem typeOf_sp (x : SPS) : typeOf I (spEnc x) = some .sp := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (Msg.spSt (encJ x.jobs) x.sessions x.userProvider))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  simp only [decM, decJ_encJ, Option.map_some] <;> rfl

theorem typeOf_up (x : Jobs) : typeOf I (upEnc x) = some .up := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (Msg.upSt (encJ x)))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  simp only [decM, decJ_encJ] <;> rfl

theorem typeOf_usr (x : US) : typeOf I (usrEnc x) = some .usr := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (Msg.usrSt x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]; rfl

/-! ## P-1: the five are SEM types -/

/-- D4.2 `RegistryTyped`: every datum the decoder reads as a session registry's initial state is
    a standard registry in a C9 `Init` state. -/
theorem registryTyped : spCfg.RegistryTyped I .reg := by
  intro v u c T h
  change sessionInit v = _ at h
  unfold sessionInit at h
  cases hd : regDec v with
  | none => rw [hd] at h; cases h
  | some x =>
    rw [hd] at h
    by_cases hi : regInit x
    · refine ⟨x, ?_, hi⟩
      show (MessageMultiset.theOnly v).bind decM = _
      unfold regDec at hd
      cases ho : MessageMultiset.theOnly v with
      | none => rw [ho] at hd; cases hd
      | some m => rw [ho] at hd; exact decM_of_decodeMsg hd
    · simp [hi] at h

theorem spWellFormed : (SPW.program I Ty.sp).WellFormed :=
  SessionProviderWitness.wellFormed spDec_enc typeOf_sp registryTyped

/-- SEL9 `InitTyped` for the User Provider: every child it admits is a User executor with an
    empty record. -/
theorem upInitTyped : upCfg.InitTyped I (fun _ => .usr) := by
  rintro Λ τ d G - - eb fs hh
  refine ⟨usr0 d (hh.getD eb), ?_, rfl⟩
  show (MessageMultiset.theOnly (MessageMultiset.single (Msg.usrSt (usr0 d (hh.getD eb))))).bind decM = _
  rw [MessageMultiset.theOnly_single]; rfl

theorem upWellFormed : (UPW.program I Ty.up).WellFormed :=
  ConfiguredProviderWitness.wellFormed (sem := fun _ => .usr) upDec_enc typeOf_up
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ upInitTyped

theorem usrWellFormed : (UW.program I Ty.usr).WellFormed := UserExecutorWitness.wellFormed usrDec_enc typeOf_usr

theorem regWellFormed : (W.program I Ty.reg).WellFormed :=
  StandardRegistryWitness.wellFormed regDec_enc typeOf_reg
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ h => h.elim)

theorem idWellFormed : (idP.reindex I Ty.idle).WellFormed where
  dec_enc _ := rfl
  typed _ := rfl
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed _ _ _ _ _ _ _ h := h.elim
  no_read _ _ _ _ _ _ _ h := h.elim

theorem sp_program_eq : I.program .sp = (SPW.program I Ty.sp).Translation :=
  (StandardProgram.reindex_translation (P := SPW.program I0 Ty.sp) (I' := I) (τ' := Ty.sp) rfl).symm

theorem up_program_eq : I.program .up = (UPW.program I Ty.up).Translation :=
  (StandardProgram.reindex_translation (P := UPW.program I0 Ty.up) (I' := I) (τ' := Ty.up) rfl).symm

theorem usr_program_eq : I.program .usr = (UW.program I Ty.usr).Translation :=
  (StandardProgram.reindex_translation (P := UW.program I0 Ty.usr) (I' := I) (τ' := Ty.usr) rfl).symm

theorem id_program_eq : I.program .idle = (idP.reindex I Ty.idle).Translation :=
  (StandardProgram.reindex_translation (P := idP) (I' := I) (τ' := Ty.idle) rfl).symm

theorem reg_program_eq : I.program .reg = W.registryProgram I Ty.reg := by
  funext Λ w
  show ((W.program I0 Ty.reg).Translation Λ w ∧ W.Cleared w) = ((W.program I Ty.reg).Translation Λ w ∧ W.Cleared w)
  rw [← StandardProgram.reindex_translation (P := W.program I0 Ty.reg) (I' := I) (τ' := Ty.reg) rfl]
  rfl

/-- P-1 for this instance: the five types are SEM types. -/
theorem programs : I.WellFormed where
  observable
    | .sp, _, _, w, h => by rw [sp_program_eq]; exact StandardProgram.translation_agree_iff spWellFormed h w
    | .up, _, _, w, h => by rw [up_program_eq]; exact StandardProgram.translation_agree_iff upWellFormed h w
    | .usr, _, _, w, h => by rw [usr_program_eq]; exact StandardProgram.translation_agree_iff usrWellFormed h w
    | .reg, _, _, w, h => by rw [reg_program_eq]; exact StandardRegistryWitness.registryProgram_agree_iff regWellFormed h w
    | .idle, _, _, w, h => by rw [id_program_eq]; exact StandardProgram.translation_agree_iff idWellFormed h w
  legal
    | .sp, _, _, hB, hw => by rw [sp_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .up, _, _, hB, hw => by rw [up_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .usr, _, _, hB, hw => by rw [usr_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .reg, _, _, hB, hw => by rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_legal hB hw
    | .idle, _, _, hB, hw => by rw [id_program_eq] at hB; exact StandardProgram.translation_legal hB hw
  typeKept
    | .sp, _, _, _, hB, hl => by rw [sp_program_eq] at hB; exact StandardProgram.translation_keeps_type spWellFormed hB hl
    | .up, _, _, _, hB, hl => by rw [up_program_eq] at hB; exact StandardProgram.translation_keeps_type upWellFormed hB hl
    | .usr, _, _, _, hB, hl => by rw [usr_program_eq] at hB; exact StandardProgram.translation_keeps_type usrWellFormed hB hl
    | .reg, _, _, _, hB, hl => by
      rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_keeps_type regWellFormed hB hl
    | .idle, _, _, _, hB, hl => by rw [id_program_eq] at hB; exact StandardProgram.translation_keeps_type idWellFormed hB hl
  childrenTyped
    | .sp, _, _, _, _, _, hB, hs => by
      rw [sp_program_eq] at hB; exact StandardProgram.translation_spawns_typed spWellFormed hB hs
    | .up, _, _, _, _, _, hB, hs => by
      rw [up_program_eq] at hB; exact StandardProgram.translation_spawns_typed upWellFormed hB hs
    | .usr, _, _, _, _, _, hB, hs => by
      rw [usr_program_eq] at hB; exact StandardProgram.translation_spawns_typed usrWellFormed hB hs
    | .reg, _, _, _, _, _, hB, hs => by
      rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_spawns_typed regWellFormed hB hs
    | .idle, _, _, _, _, _, hB, hs => by
      rw [id_program_eq] at hB; exact StandardProgram.translation_spawns_typed idWellFormed hB hs

theorem keptFor_all : TypeKeptFor I (fun _ => True) := fun τ _ => programs.typeKept τ

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- The Session Provider: no job, no session, the User Provider configured on `e₀⁺`. -/
def sp0 : SPS := ⟨[], [], e0p⟩

def M0 : RawState4 Nat E D :=
  ((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 0 2,
    ((FinMap.single 0 (spEnc sp0)).insert 1 (upEnc [])).insert 2 (sg .idle))

def creSP : ExecutorIdentity Nat := .initial 0
def creUP : ExecutorIdentity Nat := .initial 1
/-- `R`, created by the Session Provider's record `1` at its step `4`. -/
def creR : ExecutorIdentity Nat := .allocated 0 1 4
/-- `U`, created by the User Provider's record `4` at its step `4`. -/
def creU : ExecutorIdentity Nat := .allocated 0 4 4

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

theorem executable_of {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## Names and data along the run -/

/-- `R`'s spawn channel `(0, 0, 4)` and the access grant's channel `(0, 0, 5)`. -/
def eR : E := .allocated 0 0 4
def gT : E := .allocated 0 0 5
def eRp : Endpoint E := ⟨eR, .pos⟩
def eRn : Endpoint E := ⟨eR, .neg⟩
def gTp : Endpoint E := ⟨gT, .pos⟩
def gTn : Endpoint E := ⟨gT, .neg⟩
/-- `U`'s spawn channel `(1, 0, 4)` and its handover channel `(1, 0, 5)`. -/
def eU : E := .allocated 1 0 4
def hU : E := .allocated 1 0 5
def eUp : Endpoint E := ⟨eU, .pos⟩
def eUn : Endpoint E := ⟨eU, .neg⟩
def hUp : Endpoint E := ⟨hU, .pos⟩
def hUn : Endpoint E := ⟨hU, .neg⟩
/-- The delivery channel `(2, 0, 3)`: `f⁺` for `U`, `f⁻` at `R`. -/
def fF : E := .allocated 2 0 3
def fFp : Endpoint E := ⟨fF, .pos⟩
def fFn : Endpoint E := ⟨fF, .neg⟩

def cA : Msg := .create 1
def cB : Msg := .create 2
def μr : Msg := .userReq 1 eRp
def okU : Msg := .ok μr [hUp]
def envF : Msg := .env fFp

/-- `R`'s initial state: table `tool ↦ g_T⁺` with its description, RegistryRef `Self` (E0),
    initial admin ends `{e_R⁻}`. -/
def r0 : RS := ⟨[(.tool, gTp)], [(.tool, ())], [], some .self, [eRn], [], [], [], 0, [], [], [], [], [], none, 0, []⟩
def vR : D := regEnc r0

/-- `U`'s initial state: principal alice, RegistryRef `Pending(h_U⁻)`. -/
def vU : D := usrEnc (usr0 1 hUn)
/-- `U` after accepting `env(f⁺)`. -/
def u1 : US := { usr0 1 hUn with registryRef := .endpoint fFp }

def x1 : SPS := ⟨[(cA, none)], [], e0p⟩
def x2 : SPS := ⟨[(cA, none), (cB, none)], [], e0p⟩
def x3 : SPS := ⟨[(cB, none)], [⟨eRp, 1, none, .fresh⟩], e0p⟩
def x4 : SPS := ⟨[], [⟨eRp, 1, none, .fresh⟩], e0p⟩
def x5 : SPS := ⟨[], [⟨eRp, 1, none, .requested⟩], e0p⟩
def x6 : SPS := ⟨[], [⟨eRp, 1, none, .answered hUp⟩], e0p⟩
def x7 : SPS := ⟨[], [], e0p⟩

def yU1 : Jobs := [(μr, some e0n)]

/-- The grants of `R`'s provisioning: one, across `D_SP(tool) = e₁⁺`. -/
def gs : List (Endpoint E × E × Sign) := [(e1p, gT, .pos)]

/-! ## The Session Provider's policy on the run -/

theorem allowed_tool {Λ : LocalView E D} (h : Λ.owned e1p) : ∀ n, spCfg.AllowedName 1 () Λ n
  | .tool => ⟨e1p, rfl, rfl, h⟩

theorem r0_init : regInit r0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ref_vR : regρE.registryRef vR = some .self := by
  simp only [regρE, vR, regDec_enc]; rfl

theorem sessionInit_vR : sessionInit vR = some (1, (), [(.tool, gTp)]) := by
  show (match regDec (regEnc r0) with
    | some x => if regInit x then some (1, (), x.table) else none
    | none => none) = _
  rw [regDec_enc]
  exact ite_eq_left_iff.2 (fun h => absurd r0_init h)

/-- D4.2 `Prov_Session` for alice's request: credential `1` verifies to alice, allowed
    `createSession`; the grants are `D_SP(A) = {e₁⁺}`; `R`'s data has exactly the allowed names
    with their descriptions, and RegistryRef `Self`. -/
theorem prov_alice {Λ : LocalView E D} (h : Λ.owned e1p) : spCfg.prov Λ none cA vR [e1p] := by
  refine ⟨1, 1, (), rfl, rfl, rfl, by decide, fun g => ⟨fun hg => ?_, fun ⟨n, _, hn⟩ => ?_⟩,
    ⟨[(.tool, gTp)], sessionInit_vR, by decide, fun n => ⟨fun _ => allowed_tool h n, fun _ => by cases n; simp⟩⟩,
    ⟨[(.tool, ())], ?_, fun n δ => ⟨fun _ => ⟨allowed_tool h n, by cases n; cases δ; rfl⟩, fun _ => by
      cases n; cases δ; rfl⟩⟩, ⟨r0, regDec_enc r0⟩, Or.inl ?_⟩
  · rw [List.mem_singleton] at hg; subst hg; exact ⟨.tool, allowed_tool h .tool, rfl⟩
  · cases n; cases hn; exact List.mem_singleton_self _
  · show (regDec (regEnc r0)).map _ = _; rw [regDec_enc]; rfl
  · exact ref_vR

/-- **`bob_never_provisioned`**: no provisioning by the Session Provider serves bob's request:
    `Prov_Session` requires `Allow(bob, (), createSession)`, which fails. -/
theorem bob_never_provisioned (Λ : LocalView E D) (ρ : Option (Endpoint E)) (v : D) (G : List (Endpoint E)) :
    ¬ spCfg.prov Λ ρ cB v G := by
  rintro ⟨k, u, c, hk, hu, ha, -⟩
  cases hk
  cases hu
  exact (by decide : ¬ ((2 : Nat) = 1)) ha

/-! ## 1–5. The Session Provider: `R` for alice, bob dropped, `U` requested -/

def ΛS0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creSP (some ⟨0, 0, 0, ΛS0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creSP 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creSP) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛS0_data : ΛS0.data = spEnc sp0 := by decide

def oS1 : List (LocalStep E D) := GenericProvider.externalProvisioningSteps (spEnc x2) vR eR .pos gs

def lwS1 : List (LocalStep E D) :=
  [.compute (spEnc x1), .compute (spEnc x2), .compute (spEnc x2 + vR), .spawn vR eR .pos, .duplicate e1p gT .pos,
    .transfer gTp eRp, .compute (spEnc x3)]
def ΛS1 : LocalView E D := lrun ΛS0 lwS1
def tS1 : List (GlobalStep Nat E D) :=
  [.compute 0 (spEnc x1), .compute 0 (spEnc x2), .compute 0 (spEnc x2 + vR), .spawn 0 3 vR eR .pos,
    .duplicate 0 2 e1p gT .pos, .transfer gTp eRp 3, .compute 0 (spEnc x3)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tS1, k0.J ++ [⟨k0.η, creSP, tS1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creSP (some ⟨0, 0, 1, ΛS1, 0⟩) }

theorem committable_S1 : LocalExecutionAtCount ℓ 0 ΛS0 lwS1 (some ΛS1) := by
  refine ⟨⟨by simp [lwS1], trivial, trivial, trivial, ⟨⟨spEnc x2, rfl⟩, ?_⟩,
    ⟨Or.inl (by decide : ownerOf k0.M e1p = some 0), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inr rfl))⟩, trivial, rfl⟩,
    fun h => by simp [lwS1] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛS0, observe] at h <;> revert h <;> decide

/-- The Session Provider's first commit is a step of its witness: both external requests taken
    in and queued, then alice's provisioned by the external fragment with `R`'s data and the
    grant across `e₁⁺`. -/
theorem sp_conforms_1 : (SPW.program I Ty.sp).Translation ΛS0 lwS1 := by
  refine ⟨sp0, by rw [ΛS0_data]; exact spDec_enc sp0, Or.inr ⟨lwS1.take 2, lrun ΛS0 (lwS1.take 2), x2,
    [.external cA, .external cB], oS1, x3, [.compute (spEnc x3)], ?_,
    Or.inr (Or.inr (Or.inl ⟨cA, [(cB, none)], rfl, Or.inr ⟨vR, eR, .pos, gs, 1, 1, (), ?_,
      prov_alice (by decide : ownerOf k0.M e1p = some 0), Or.inr (Or.inl ⟨?_, r0, regDec_enc r0⟩), ?_, ?_,
      rfl, rfl, rfl, rfl⟩⟩)),
    Or.inl ⟨rfl, by simp [oS1, GenericProvider.externalProvisioningSteps, grantSteps, gs]⟩, rfl, _, committable_S1.1⟩⟩
  · exact StandardProgram.Intake.external (P := SPW.program I Ty.sp) (x1 := x1) (.inr ⟨cA, rfl, ⟨1, rfl⟩⟩)
      (.inr ⟨cA, rfl, rfl⟩)
      (StandardProgram.Intake.external (P := SPW.program I Ty.sp) (x1 := x2) (.inr ⟨cB, rfl, ⟨2, rfl⟩⟩)
        (.inr ⟨cB, rfl, rfl⟩) (.nil _ _))
  · intro g hg
    simp only [gs, List.mem_singleton] at hg
    subst hg
    exact (by decide : ownerOf k0.M e1p = some 0)
  · exact ref_vR
  · intro u c T h n f hm
    rw [show SPW.provider.sessionInit vR = some (1, (), [(.tool, gTp)]) from sessionInit_vR] at h
    cases h
    rw [List.mem_singleton] at hm
    cases hm
    exact ⟨(e1p, gT, .pos), List.mem_singleton_self _, rfl, rfl⟩
  · show (regDec (regEnc r0)).map _ = _; rw [regDec_enc]; rfl

theorem realized_S1 : Execution ℓ k0.M 0 tS1 (applyPath k0.M tS1) :=
  ⟨by simp [tS1], ⟨⟨spEnc sp0, by decide, trivial⟩, rfl,
    ⟨spEnc x1, by decide, trivial⟩, rfl,
    ⟨spEnc x2, by decide, trivial⟩, rfl,
    ⟨spEnc x2, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨spEnc x2 + vR, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creSP 0 0 0 lwS1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tS1) (r := some ΛS1) rfl (by decide) committable_S1
    ⟨⟨rfl, rfl, rfl, 3, eR, rfl, 2, gT, rfl, 3, rfl, rfl,
      by rw [setAt_id_self, setAt_id_self]; rfl⟩, realized_S1⟩
    ⟨creSP, realized_S1, by decide, rfl, rfl⟩ ⟨ΛS1, updR_id _, rfl⟩
    (by simp [tS1, PrescribedNames, allocatedName, eR, gT])

theorem ΛS1_data : ΛS1.data = spEnc x3 := rfl

def lwS2 : List (LocalStep E D) := [.compute (spEnc x4)]
def ΛS2 : LocalView E D := lrun ΛS1 lwS2
def tS2 : List (GlobalStep Nat E D) := [.compute 0 (spEnc x4)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tS2, k1.J ++ [⟨k1.η, creSP, tS2, none⟩], k1.η⟩
def s3 : S := { s2 with k := k2, right := setAt s2.right creSP (some ⟨0, 0, 2, ΛS2, 0⟩) }

theorem committable_S2 : LocalExecutionAtCount ℓ 1 ΛS1 lwS2 (some ΛS2) :=
  ⟨⟨by simp [lwS2], trivial, rfl⟩, fun h => by simp [lwS2] at h⟩

/-- The second commit drops bob's request (the external drop transition). -/
theorem sp_conforms_2 : (SPW.program I Ty.sp).Translation ΛS1 lwS2 :=
  ⟨x3, by rw [ΛS1_data]; exact spDec_enc x3, Or.inr ⟨[], ΛS1, x3, [], [], x4, [.compute (spEnc x4)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨cB, [], rfl, Or.inl ⟨rfl, rfl⟩⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_S2.1⟩⟩

theorem realized_S2 : Execution ℓ k1.M 0 tS2 (applyPath k1.M tS2) :=
  ⟨by simp [tS2], ⟨⟨spEnc x3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step3 : CEMStep ℓ M0 s2 (.commit creSP 0 0 1 lwS2) s3 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tS2) (r := some ΛS2) rfl (by decide) committable_S2
    ⟨⟨rfl, rfl⟩, realized_S2⟩ ⟨creSP, realized_S2, by decide, rfl, rfl⟩ ⟨ΛS2, updR_id _, rfl⟩
    (by simp [tS2, PrescribedNames, allocatedName])

theorem ΛS2_data : ΛS2.data = spEnc x4 := rfl

def lwS3 : List (LocalStep E D) :=
  [.compute (spEnc x5 + sg μr), .write e0p (spEnc x5) (sg μr), .compute (spEnc x5)]
def ΛS3 : LocalView E D := lrun ΛS2 lwS3
def tS3 : List (GlobalStep Nat E D) :=
  [.compute 0 (spEnc x5 + sg μr), .write e0p (spEnc x5) (sg μr), .compute 0 (spEnc x5)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tS3, k2.J ++ [⟨k2.η, creSP, tS3, none⟩], k2.η⟩
def s4 : S := { s3 with k := k3, right := setAt s3.right creSP (some ⟨0, 0, 3, ΛS3, 0⟩) }

theorem S1_owned_e0p : ΛS1.owned e0p :=
  ⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k0.M e0p = some 0))), Or.inl (by decide)⟩

theorem committable_S3 : LocalExecutionAtCount ℓ 2 ΛS2 lwS3 (some ΛS3) :=
  ⟨⟨by simp [lwS3], trivial, ⟨S1_owned_e0p, by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwS3] at h⟩

/-- The third commit requests a User executor for alice, tagged with `e_R⁺` (D4.2 step 2). -/
theorem sp_conforms_3 : (SPW.program I Ty.sp).Translation ΛS2 lwS3 :=
  ⟨x4, by rw [ΛS2_data]; exact spDec_enc x4, Or.inr ⟨[], ΛS2, x4, [], _, x5, [.compute (spEnc x5)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨[], ⟨eRp, 1, none, .fresh⟩, [], rfl, rfl, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [SessionProviderWitness.requestSteps]⟩, rfl, _, committable_S3.1⟩⟩

theorem realized_S3 : Execution ℓ k2.M 0 tS3 (applyPath k2.M tS3) :=
  ⟨by simp [tS3], ⟨⟨spEnc x4, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨spEnc x5, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step4 : CEMStep ℓ M0 s3 (.commit creSP 0 0 2 lwS3) s4 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tS3) (r := some ΛS3) rfl (by decide) committable_S3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_S3⟩ ⟨creSP, realized_S3, by decide, rfl, rfl⟩ ⟨ΛS3, updR_id _, rfl⟩
    (by simp [tS3, PrescribedNames, allocatedName])

def s5 : S := { s4 with right := setAt s4.right creSP none }

theorem step5 : CEMStep ℓ M0 s4 (.release creSP 0 0) s5 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 6–8. The User Provider provisions `U` by configuration -/

def ΛP0 : LocalView E D := observe k3 1
def s6 : S :=
  { s5 with right := setAt s5.right creUP (some ⟨1, 1, 0, ΛP0, 3⟩), issued := fun y => s5.issued y ∨ y = 1 }

theorem step6 : CEMStep ℓ M0 s5 (.acquire creUP 1 1) s6 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creUP) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛP0_data : ΛP0.data = upEnc [] := by decide

def oP1 : List (LocalStep E D) := UPW.base.provisioningSteps (upEnc yU1) (upEnc []) vU eU .pos [] hU .pos e0n μr

def lwP1 : List (LocalStep E D) :=
  [.read e0n 0 (sg μr), .compute (upEnc yU1), .compute (upEnc yU1 + vU), .spawn vU eU .pos,
    .duplicate eUp hU .pos, .transfer hUp e0n, .compute (upEnc [] + sg okU), .write e0n (upEnc []) (sg okU),
    .compute (upEnc [])]
def ΛP1 : LocalView E D := lrun ΛP0 lwP1
def tP1 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg μr), .compute 1 (upEnc yU1), .compute 1 (upEnc yU1 + vU), .spawn 1 4 vU eU .pos,
    .duplicate 1 4 eUp hU .pos, .transfer hUp e0n 0, .compute 1 (upEnc [] + sg okU),
    .write e0n (upEnc []) (sg okU), .compute 1 (upEnc [])]
def k4 : EMState Nat E D := ⟨applyPath k3.M tP1, k3.J ++ [⟨k3.η, creUP, tP1, none⟩], k3.η⟩
def s7 : S := { s6 with k := k4, right := setAt s6.right creUP (some ⟨1, 1, 1, ΛP1, 3⟩) }

theorem committable_P1 : LocalExecutionAtCount ℓ 0 ΛP0 lwP1 (some ΛP1) := by
  refine ⟨⟨by simp [lwP1], ⟨(by decide : ownerOf k3.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨⟨upEnc yU1, rfl⟩, ?_⟩,
    ⟨Or.inr rfl, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inl (by decide : ownerOf k3.M e0n = some 1)))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k3.M e0n = some 1))), Or.inl (by decide)⟩, rfl⟩,
    trivial, rfl⟩,
    fun h => by simp [lwP1] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

/-- The User Provider's commit is a step of the configured provider witness: `userReq(alice,
    e_R⁺)` read through `e₀⁻`, `U` provisioned with `init(N) = (alice, Pending(h_U⁻))` on its
    actual handover end, no access grant, the handover of `h_U⁺` and the answer `ok [h_U⁺]`. -/
theorem up_conforms : (UPW.program I Ty.up).Translation ΛP0 lwP1 := by
  refine ⟨[], by rw [ΛP0_data]; exact upDec_enc [], Or.inr ⟨lwP1.take 2, lrun ΛP0 (lwP1.take 2), yU1,
    [.channel e0n (sg μr)], oP1, [], [.compute (upEnc [])], ?_,
    Or.inr (Or.inl ⟨μr, e0n, rfl, Or.inr (Or.inr ⟨vU, eU, .pos, [], hU, .pos,
      (by decide : ownerOf k3.M e0n = some 1), fun _ h => by simp at h,
      ⟨(), 1, rfl, trivial, rfl, eUn, [], some hUn, rfl⟩,
      Or.inr (Or.inr (Or.inr ⟨hUn, rfl, by decide⟩)),
      fun ty d hr => by cases hr; rfl, rfl⟩)⟩),
    Or.inl ⟨rfl, by simp [oP1, GenericProvider.provisioningSteps, GenericProvider.handoverSteps, grantSteps]⟩, rfl,
    _, committable_P1.1⟩⟩
  exact StandardProgram.Intake.channel (P := UPW.program I Ty.up) (x1 := yU1) (.inl ⟨e0n, μr, rfl⟩)
    (.inl ⟨e0n, μr, rfl, Or.inr ⟨⟨((), 1), rfl⟩, trivial, rfl⟩⟩) (.nil _ _)

theorem realized_P1 : Execution ℓ k3.M 1 tP1 (applyPath k3.M tP1) :=
  ⟨by simp [tP1], ⟨⟨by decide, by decide, upEnc [], by decide⟩, by decide,
    ⟨upEnc [] + sg μr, by decide, trivial⟩, rfl,
    ⟨upEnc yU1, by decide, trivial⟩, rfl,
    ⟨upEnc yU1, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨upEnc yU1 + vU, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨upEnc [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step7 : CEMStep ℓ M0 s6 (.commit creUP 1 1 0 lwP1) s7 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tP1) (r := some ΛP1) rfl (by decide) committable_P1
    ⟨⟨rfl, rfl, rfl, 4, eU, rfl, 4, hU, rfl, 0, rfl, rfl, rfl, rfl,
      by rw [setAt_id_self, setAt_id_self]; rfl⟩, realized_P1⟩
    ⟨creUP, realized_P1, by decide, rfl, rfl⟩ ⟨ΛP1, updR_id _, rfl⟩
    (by simp [tP1, PrescribedNames, allocatedName, eU, hU])

def s8 : S := { s7 with right := setAt s7.right creUP none }

theorem step8 : CEMStep ℓ M0 s7 (.release creUP 1 1) s8 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 9–11. The Session Provider finishes: delivery, admin end, leave -/

def ΛT0 : LocalView E D := observe k4 0
def s9 : S :=
  { s8 with right := setAt s8.right creSP (some ⟨0, 2, 0, ΛT0, 4⟩), issued := fun y => s8.issued y ∨ y = 2 }

theorem step9 : CEMStep ℓ M0 s8 (.acquire creSP 0 2) s9 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creSP) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT0_data : ΛT0.data = spEnc x5 := by decide

def oT1 : List (LocalStep E D) := SPW.finishSteps (spEnc x7) eRp hUp fF .pos none

def lwT1 : List (LocalStep E D) :=
  [.read e0p 0 (sg okU), .compute (spEnc x6), .duplicate eRp fF .pos, .transfer fFp hUp,
    .compute (spEnc x7 + sg envF), .write hUp (spEnc x7) (sg envF), .transfer eRp hUp, .transfer hUp hUp,
    .compute (spEnc x7)]
def ΛT1 : LocalView E D := lrun ΛT0 lwT1
def tT1 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg okU), .compute 0 (spEnc x6), .duplicate 0 3 eRp fF .pos, .transfer fFp hUp 4,
    .compute 0 (spEnc x7 + sg envF), .write hUp (spEnc x7) (sg envF), .transfer eRp hUp 4, .transfer hUp hUp 4,
    .compute 0 (spEnc x7)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tT1, k4.J ++ [⟨k4.η, creSP, tT1, none⟩], k4.η⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right creSP (some ⟨0, 2, 1, ΛT1, 4⟩) }

theorem T0_owned_hUp : ΛT0.owned hUp := (by decide : ownerOf k4.M hUp = some 0)
theorem T0_owned_eRp : ΛT0.owned eRp := (by decide : ownerOf k4.M eRp = some 0)

theorem committable_T1 : LocalExecutionAtCount ℓ 0 ΛT0 lwT1 (some ΛT1) := by
  refine ⟨⟨by simp [lwT1], ⟨(by decide : ownerOf k4.M e0p = some 0), by decide⟩, trivial,
    ⟨T0_owned_eRp, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl T0_owned_hUp)⟩, trivial,
    ⟨⟨Or.inl (Or.inl T0_owned_hUp), Or.inl (by decide)⟩, rfl⟩,
    ⟨⟨Or.inl (Or.inl T0_owned_eRp), Or.inl (by decide)⟩, ⟨Or.inl (Or.inl T0_owned_hUp), Or.inl (by decide)⟩⟩,
    ⟨⟨⟨Or.inl (Or.inl T0_owned_hUp), Or.inl (by decide)⟩, Or.inl (by decide)⟩,
      ⟨⟨Or.inl (Or.inl T0_owned_hUp), Or.inl (by decide)⟩, Or.inl (by decide)⟩⟩,
    trivial, rfl⟩, fun h => by simp [lwT1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛT0, observe] at h <;> revert h <;> decide

/-- The Session Provider's finishing commit is a step of its witness: the User Provider's answer
    read through the configured endpoint for the recorded request, then the finishing fragment
    (D4.2 steps 3–5) for an external request. -/
theorem sp_conforms_4 : (SPW.program I Ty.sp).Translation ΛT0 lwT1 := by
  refine ⟨x5, by rw [ΛT0_data]; exact spDec_enc x5, Or.inr ⟨lwT1.take 2, lrun ΛT0 (lwT1.take 2), x6,
    [.channel e0p (sg okU)], oT1, x7, [.compute (spEnc x7)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨[], ⟨eRp, 1, none, .answered hUp⟩, [], hUp, fF, .pos, rfl, rfl, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [oT1, SessionProviderWitness.finishSteps]⟩, rfl, _, committable_T1.1⟩⟩
  exact StandardProgram.Intake.channel (P := SPW.program I Ty.sp) (x1 := x6) (.inl ⟨e0p, okU, rfl⟩)
    (.inl ⟨e0p, okU, rfl, Or.inr (Or.inr ⟨hUp, [], ⟨eRp, 1, none, .requested⟩, [], rfl, rfl, rfl, rfl, rfl⟩)⟩)
    (.nil _ _)

theorem realized_T1 : Execution ℓ k4.M 0 tT1 (applyPath k4.M tT1) :=
  ⟨by simp [tT1], ⟨⟨by decide, by decide, spEnc x5, by decide⟩, by decide,
    ⟨spEnc x5 + sg okU, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨spEnc x6, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨spEnc x7, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CEMStep ℓ M0 s9 (.commit creSP 0 2 0 lwT1) s10 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tT1) (r := some ΛT1) rfl (by decide) committable_T1
    ⟨⟨rfl, rfl, 3, fF, rfl, 4, rfl, rfl, rfl, 4, rfl, 4, rfl, rfl, (setAt_id_self fF).symm⟩, realized_T1⟩
    ⟨creSP, realized_T1, by decide, rfl, rfl⟩ ⟨ΛT1, updR_id _, rfl⟩
    (by simp [tT1, PrescribedNames, allocatedName, fF])

def s11 : S := { s10 with right := setAt s10.right creSP none }

theorem step11 : CEMStep ℓ M0 s10 (.release creSP 0 2) s11 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 12–14. `U` accepts its environment -/

def ΛV0 : LocalView E D := observe k5 4
def s12 : S :=
  { s11 with right := setAt s11.right creU (some ⟨4, 3, 0, ΛV0, 5⟩), issued := fun y => s11.issued y ∨ y = 3 }

theorem step12 : CEMStep ℓ M0 s11 (.acquire creU 4 3) s12 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide) (executable_of (cre := creU) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛV0_data : ΛV0.data = vU := by decide

def lwV1 : List (LocalStep E D) := [.read hUn 0 (sg envF), .compute (usrEnc u1), .compute (usrEnc u1)]
def ΛV1 : LocalView E D := lrun ΛV0 lwV1
def tV1 : List (GlobalStep Nat E D) := [.read hUp 0 (sg envF), .compute 4 (usrEnc u1), .compute 4 (usrEnc u1)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tV1, k5.J ++ [⟨k5.η, creU, tV1, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creU (some ⟨4, 3, 1, ΛV1, 5⟩) }

theorem committable_V1 : LocalExecutionAtCount ℓ 0 ΛV0 lwV1 (some ΛV1) :=
  ⟨⟨by simp [lwV1], ⟨(by decide : ownerOf k5.M hUn = some 4), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwV1] at h⟩

/-- `U`'s commit is a step of the User executor witness: from `Pending(h_U⁻)`, `env(f⁺)` read
    through `h_U⁻` with `f⁺` owned is accepted (Core C6.1); no transition. -/
theorem usr_conforms : (UW.program I Ty.usr).Translation ΛV0 lwV1 := by
  refine ⟨usr0 1 hUn, by rw [ΛV0_data]; exact usrDec_enc _, Or.inr ⟨lwV1.take 2, lrun ΛV0 (lwV1.take 2), u1,
    [.channel hUn (sg envF)], [], u1, [.compute (usrEnc u1)], ?_, Or.inl ⟨rfl, rfl, by simp⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_V1.1⟩⟩
  exact StandardProgram.Intake.channel (P := UW.program I Ty.usr) (x1 := u1) (.inl ⟨hUn, envF, rfl⟩)
    (.inl ⟨hUn, envF, rfl, Or.inr (Or.inr (Or.inl ⟨fFp, rfl, rfl, (by decide : ownerOf k5.M fFp = some 4), rfl⟩))⟩)
    (.nil _ _)

theorem realized_V1 : Execution ℓ k5.M 4 tV1 (applyPath k5.M tV1) :=
  ⟨by simp [tV1], ⟨⟨by decide, by decide, vU, by decide⟩, by decide,
    ⟨vU + sg envF, by decide, trivial⟩, rfl, ⟨usrEnc u1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creU 4 3 0 lwV1) s13 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tV1) (r := some ΛV1) rfl (by decide) committable_V1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_V1⟩ ⟨creU, realized_V1, by decide, rfl, rfl⟩ ⟨ΛV1, updR_id _, rfl⟩
    (by simp [tV1, PrescribedNames, allocatedName])

def s14 : S := { s13 with right := setAt s13.right creU none }

theorem step14 : CEMStep ℓ M0 s13 (.release creU 4 3) s14 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## The run conforms: a typed CEM run (S-1) -/

def Conforming (c : ExecutorIdentity Nat) : Prop :=
  c = creSP ∨ c = creUP ∨ c = .initial 2 ∨ c = creR ∨ c = creU

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (spEnc sp0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.sp, sp0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (upEnc []) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.up, [], rfl, trivial, rfl⟩
  · have h2 : M0.2.lookup 2 = some (sg .idle) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.idle, (), rfl, trivial, trivial⟩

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

theorem sp_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (SPW.program I Ty.sp).Translation Λ lw) :
    I.program .sp Λ lw := by rw [sp_program_eq]; exact h
theorem up_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (UPW.program I Ty.up).Translation Λ lw) :
    I.program .up Λ lw := by rw [up_program_eq]; exact h
theorem usr_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (UW.program I Ty.usr).Translation Λ lw) :
    I.program .usr Λ lw := by rw [usr_program_eq]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s14 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .sp) (st := sp0) (by rw [ΛS0_data]; rfl) (sp_prog sp_conforms_1)) <|
  .step (conformingStep_of_commit step3 rfl (τ := .sp) (st := x3) (by rw [ΛS1_data]; rfl) (sp_prog sp_conforms_2)) <|
  .step (conformingStep_of_commit step4 rfl (τ := .sp) (st := x4) (by rw [ΛS2_data]; rfl) (sp_prog sp_conforms_3)) <|
  .step (conformingStep_of_not_commit step5 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step7 rfl (τ := .up) (st := ([] : Jobs)) (by rw [ΛP0_data]; rfl) (up_prog up_conforms)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step10 rfl (τ := .sp) (st := x5) (by rw [ΛT0_data]; rfl) (sp_prog sp_conforms_4)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step13 rfl (τ := .usr) (st := usr0 1 hUn) (by rw [ΛV0_data]; rfl) (usr_prog usr_conforms)) <|
  .single (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h))

/-- S-1 on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k6.J).executor b = some c → Conforming c → k6.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k6.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creSP 0 0, s1⟩,
   ⟨s1, .commit creSP 0 0 0 lwS1, s2⟩,
   ⟨s2, .commit creSP 0 0 1 lwS2, s3⟩,
   ⟨s3, .commit creSP 0 0 2 lwS3, s4⟩,
   ⟨s4, .release creSP 0 0, s5⟩,
   ⟨s5, .acquire creUP 1 1, s6⟩,
   ⟨s6, .commit creUP 1 1 0 lwP1, s7⟩,
   ⟨s7, .release creUP 1 1, s8⟩,
   ⟨s8, .acquire creSP 0 2, s9⟩,
   ⟨s9, .commit creSP 0 2 0 lwT1, s10⟩,
   ⟨s10, .release creSP 0 2, s11⟩,
   ⟨s11, .acquire creU 4 3, s12⟩,
   ⟨s12, .commit creU 4 3 0 lwV1, s13⟩,
   ⟨s13, .release creU 4 3, s14⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9,
    rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-- No restore in the run: every transition only extends the journal. -/
theorem journal_extends : ∀ st ∈ tr, st.pre.k.J <+: st.post.k.J := by
  intro st hst
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact List.prefix_refl _ | exact List.prefix_append _ _

theorem creData_constant {c : ExecutorIdentity Nat} {d d' : D} (hf : creationData M0 k6.J c = some d') {t : Nat}
    (ht : t ≤ tr.length) (hd : creationData M0 (stateAt M0 tr t).k.J c = some d) : d = d' := by
  have hp := stateFrom_journal_prefix (ℓ := ℓ) (distributedInit M0) tr coreRun journal_extends t tr.length ht
  have h' := creData_prefix hp hd
  have he : (stateFrom (distributedInit M0) tr tr.length).k.J = k6.J := rfl
  rw [he, hf] at h'
  exact Option.some.inj h'.symm

/-! ## Computed on the run -/

/-- Computed: D4.2's Ready list at the end of the run. `U` (`4`) holds `e_R⁺`, whose far end
    `e_R⁻` is `R`'s (`3`), and `R`'s initial admin ends are exactly `{e_R⁻}`; `U` holds `f⁺` with
    `f⁻` at `R`, and its data is RegistryRef `Endpoint(f⁺)` with principal alice; `U` holds both
    ends of `h_U` (moved over itself); `R`'s table is `tool ↦ g_T⁺`, with `g_T⁻` at the tool
    service; `R` and `U` are the executors created by the two provisionings. -/
theorem ready :
    ownerOf k6.M eRp = some 4 ∧ ownerOf k6.M eRn = some 3 ∧ r0.admin = [eRn] ∧
      ownerOf k6.M fFp = some 4 ∧ ownerOf k6.M fFn = some 3 ∧
      k6.M.2.lookup 4 = some (usrEnc u1) ∧ u1.registryRef = .endpoint fFp ∧ u1.principal = 1 ∧
      ownerOf k6.M hUp = some 4 ∧ ownerOf k6.M hUn = some 4 ∧
      k6.M.2.lookup 3 = some vR ∧ r0.table = [(.tool, gTp)] ∧ r0.env = some .self ∧
      ownerOf k6.M gTp = some 3 ∧ ownerOf k6.M gTn = some 2 ∧
      (identities M0 k6.J).executor 3 = some creR ∧ (identities M0 k6.J).executor 4 = some creU := by
  decide

/-- Computed: the Session Provider keeps nothing of the session: it holds none of `e_R⁺`, `f⁺`,
    `h_U⁺` (nor any other end of the session's channels), and its data records no session. -/
theorem sp_keeps_none :
    (∀ p ∈ [eRp, eRn, fFp, fFn, hUp, hUn, eUp, eUn, gTp, gTn], ownerOf k6.M p ≠ some 0) ∧
      k6.M.2.lookup 0 = some (spEnc x7) ∧ x7.sessions = [] := by
  decide

/-- Computed: bob's request (valid credential `2`, no `Allow(bob, (), createSession)`) is taken in
    and dropped: the drop commit has no step but the final Compute, so it spawns nothing; after it
    the Session Provider has no job and one session, alice's. -/
theorem bob_dropped :
    lwS2 = [.compute (spEnc x4)] ∧ (∀ v e σ, LocalStep.spawn v e σ ∉ lwS2) ∧
      x3.jobs = [(cB, none)] ∧ x4.jobs = [] ∧ x4.sessions = [⟨eRp, 1, none, .fresh⟩] ∧
      authz.auth 2 = some (2, ()) := by
  refine ⟨rfl, fun v e σ h => ?_, rfl, rfl, rfl, rfl⟩
  simp [lwS2] at h

/-- `R`'s forwarding policy is `Fwd = ⊥`: the initialization used neither `Fwd` nor `T`. -/
theorem fwd_bot : ∀ Λ ρ n, ¬ W.fwd Λ ρ n := fun _ _ _ h => h

/-! ## Applications of the general theorems -/

/-- **D4.2's effect obligation on the run**: the spawn of `R` is the spawn of a commit with the
    Session Provider's `ProvisioningEffect` (C4.2's effect with `Prov_Session`, `TableGranted`
    and `AdminInitial`, `Mgmt₀ = {e_R⁻}`) for some session request (`provisioning_obligation`). -/
theorem session_effect :
    ∃ m ρ N S i acc hand, spCfg.ProvisioningEffect m ρ N ΛS0 lwS1 S i ⟨eR, .pos⟩ vR acc hand :=
  SessionProviderWitness.provisioning_obligation (W := SPW) sp_conforms_1 (by simp [lwS1])

/-- **SEL9's effect obligation on the run**: the spawn of `U` is the spawn of a commit with the
    User Provider's `ProvisioningEffect` (`Prov_cfg` and `InitLinked`: `U`'s data is
    `init(N)` for its actual initial ends). -/
theorem user_provider_effect :
    ∃ m ρ N S i acc hand, upCfg.ProvisioningEffect m ρ N ΛP0 lwP1 S i ⟨eU, .pos⟩ vU acc hand :=
  ConfiguredProviderWitness.provisioning_obligation (W := UPW) up_conforms (by simp [lwP1])

/-- **Contract P for the Session Provider throughout the run** (D4.2 with Core C4.2:
    `SessionProviderWitness.satisfies_contract_throughout`). -/
theorem sp_satisfies_contract_throughout :
    SatisfiedThroughout (Provider.Contract π regρE spCfg.role) creSP tr := by
  refine SessionProviderWitness.satisfies_contract_throughout (W := SPW) (I := I) (τ := Ty.sp) coreRun valid_M0
    spAnswers spStop spDec_enc ?_ ?_
  · intro t ht d hd
    rw [creData_constant (d' := spEnc sp0) (by decide) ht hd]
    exact ⟨sp0, spDec_enc sp0, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s1.right creSP = some ⟨0, 0, 0, ΛS0, 0⟩))
      exact sp_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s2.right creSP = some ⟨0, 0, 1, ΛS1, 0⟩))
      exact sp_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s3.right creSP = some ⟨0, 0, 2, ΛS2, 0⟩))
      exact sp_conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creSP = some ⟨0, 2, 0, ΛT0, 4⟩))
      exact sp_conforms_4

/-- **Contract P for the User Provider throughout the run** (SEL9:
    `ConfiguredProviderWitness.satisfies_contract_throughout`). -/
theorem up_satisfies_contract_throughout :
    SatisfiedThroughout (Provider.Contract π usrρE upCfg.role) creUP tr := by
  refine ConfiguredProviderWitness.satisfies_contract_throughout (W := UPW) (I := I) (τ := Ty.up) coreRun valid_M0
    ⟨fun _ _ => rfl, fun _ => rfl⟩ (fun _ h => h.elim) upDec_enc ?_ ?_
  · intro t ht d hd
    rw [creData_constant (d' := upEnc []) (by decide) ht hd]
    exact upDec_enc []
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s6.right creUP = some ⟨1, 1, 0, ΛP0, 3⟩))
      exact up_conforms

/-- **D4.3 on the run**: the User executor `U` satisfies I0–I4 and `ResponsesAuthorized` on its
    retained history at every prefix of the run, its acceptance of `env(f⁺)` included
    (`UserExecutorWitness.satisfies_contract_throughout`). -/
theorem usr_satisfies_contract_throughout :
    SatisfiedThroughout (fun h => UW.executor.Contract h ∧
      UW.executor.ResponsesAuthorized UW.response UW.responseOf UW.respond h) creU tr := by
  refine UserExecutorWitness.satisfies_contract_throughout (W := UW) (I := I) (τ := Ty.usr) coreRun valid_M0
    usrDec_enc ?_ ?_
  · intro t ht d hd
    rw [creData_constant (d' := vU) (by decide) ht hd]
    exact ⟨_, usrDec_enc _⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s12.right creU = some ⟨4, 3, 0, ΛV0, 5⟩))
      exact usr_conforms

/-- Canonical names for the Session Provider's commits (K3.2): each allocation is named
    `(rid, n, i)` by its right, commit count and step. -/
theorem canonical_sp : CanonicalNamesFor creSP tr := by
  intro st hst w x n lw hl r hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s1.right creSP = some ⟨0, 0, 0, ΛS0, 0⟩))
    simp [CanonicalNames, lwS1, localAllocatedName, eR, gT]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s2.right creSP = some ⟨0, 0, 1, ΛS1, 0⟩))
    simp [CanonicalNames, lwS2, localAllocatedName]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s3.right creSP = some ⟨0, 0, 2, ΛS2, 0⟩))
    simp [CanonicalNames, lwS3, localAllocatedName]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creSP = some ⟨0, 2, 0, ΛT0, 4⟩))
    simp [CanonicalNames, lwT1, localAllocatedName, fF]

theorem finish_transfers : ∀ sl ∈ lwT1, ∀ p q, sl = LocalStep.transfer p q →
    (p = fFp ∧ q = hUp) ∨ (p = eRp ∧ q = hUp) ∨ (p = hUp ∧ q = hUp) := by
  intro sl hsl p q h
  subst h
  simp only [lwT1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, or_false,
    LocalStep.transfer.injEq] at hsl
  rcases hsl with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- From `j₀ + 1` to `j` (here `10` to `14`): a property at each of the states `11`–`14`. -/
theorem steps_10_14 (P : Nat → Prop) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) :
    ∀ j', 9 + 1 ≤ j' → j' < 14 → P j' → P (j' + 1) := by
  intro j' h1 h2 _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  match k, h2 with
  | 0, _ => exact h11
  | 1, _ => exact h12
  | 2, _ => exact h13
  | 3, _ => exact h14
  | k + 4, h => exact absurd h (Nat.not_lt.2 (Nat.add_le_add_right (Nat.le_add_right 10 k) 4))

/-- **Session handover on the run** (D4.2 steps 3–5, `session_handover`): right after the
    Session Provider's finishing commit (transition 10), `R` owns `f⁻`, and `U` owns `f⁺` and
    `e_R⁺`. Hypotheses checked on the run: canonical names, the commit's steps, `R` owning `e_R⁻`
    and `U` owning `h_U⁻` at the commit, `R ≠ U`. -/
theorem handover :
    OwnerIs M0 (stateAt M0 tr 10) creR fFn ∧ OwnerIs M0 (stateAt M0 tr 10) creU fFp ∧
      OwnerIs M0 (stateAt M0 tr 10) creU eRp :=
  session_handover runHypotheses canonical_sp (j := 9) ⟨_, 0, 2, 0, _, rfl, rfl, rfl, rfl⟩
    (by simp [lwT1]) (by simp [lwT1, fFp]) (by simp [lwT1]) finish_transfers
    (by intro sl hsl e he; subst he; simp [lwT1] at hsl) (by decide)
    ⟨3, by decide, by decide⟩ ⟨4, by decide, by decide⟩ (by decide)

/-- **Session ready on the run** (D4.2 "Ready", `session_ready`): at the end of the run
    `parent(U) = R` through `f⁺` (D3.1 `ParentAt`) and `U` owns `e_R⁺`. Hypotheses checked on
    the run: those of `handover`, the retention of `f⁻` by `R` and of `f⁺`, `e_R⁺` by `U` over
    transitions 11–14, and `U`'s RegistryRef `Endpoint(f⁺)` (its acceptance, transition 13). -/
theorem session_is_ready :
    ParentAt M0 usrρE tr 14 creU creR fFp ∧ OwnerIs M0 (stateAt M0 tr 14) creU eRp :=
  session_ready runHypotheses canonical_sp (j₀ := 9) ⟨_, 0, 2, 0, _, rfl, rfl, rfl, rfl⟩
    (by simp [lwT1]) (by simp [lwT1, fFp]) (by simp [lwT1]) finish_transfers
    (by intro sl hsl e he; subst he; simp [lwT1] at hsl) (by decide)
    ⟨3, by decide, by decide⟩ ⟨4, by decide, by decide⟩ (by decide) (j := 14) (by decide)
    (steps_10_14 (fun j => OwnerIs M0 (stateAt M0 tr j) creR fFn) ⟨3, by decide, by decide⟩
      ⟨3, by decide, by decide⟩ ⟨3, by decide, by decide⟩ ⟨3, by decide, by decide⟩)
    (steps_10_14 (fun j => OwnerIs M0 (stateAt M0 tr j) creU fFp) ⟨4, by decide, by decide⟩
      ⟨4, by decide, by decide⟩ ⟨4, by decide, by decide⟩ ⟨4, by decide, by decide⟩)
    (steps_10_14 (fun j => OwnerIs M0 (stateAt M0 tr j) creU eRp) ⟨4, by decide, by decide⟩
      ⟨4, by decide, by decide⟩ ⟨4, by decide, by decide⟩ ⟨4, by decide, by decide⟩)
    ⟨usrEnc u1, ⟨4, by decide, by decide⟩, rfl⟩

end Entelia.SEL.Runs.Environments
