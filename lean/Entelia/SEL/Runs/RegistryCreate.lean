/-
  Entelia-SEL — Realization run S5-B, Registry Create (revision 5, D3.2–D3.3; release scope)

  Core's Create (C5.1) by the standard registry witness (`StandardRegistryWitness`,
  `CreateTransition`). A concrete CEM instance with two types, both Standard Programs: the
  standard registry, with Core's Create requests decoded (`create(n)` with a description),
  `Allow = ⊤`, a provider part whose `Prov` admits exactly the initial data of an idle client,
  no forwarding use and no migration; and a scripted executor (a witness choice, not an SEL
  concept) that writes the messages of its script through given endpoints.

  The initial configuration: the client `c` (`0`) and a registry `R` (`1`) with RegistryRef
  `Self`, an empty table and the admin end `e_a⁻` (`Mgmt_R = {e_a⁻}`). Channel: `e_a` (`c` holds
  `e_a⁺`, `R` holds `e_a⁻`). The run (7 CEM transitions):
  1–3. `c` writes `create(svc, model)` twice through `e_a⁺`;
  4–5. `R` reads the first through its admin end and creates: the child `K` (`2`) spawned with
     the admitted initial data across the canonical spawn channel `(1, 0, 4)`, the entry
     `svc ↦ e_K⁺` with the description `model` and its registration record, `ok` through `e_a⁻`;
  6. `R` reads the second: `svc ∈ dom D`, so it is refused (no spawn, table unchanged);
  7. `R` releases its right.

  Computed on the run: `created`, `duplicate_refused`. Applications of the general theorems:
  P-1 (`programs`), S-1 (`typed_run`, the created child included), and both contracts of the
  standard registry witness on `R`'s retained histories at every prefix of the run, Core's
  contract R (whose addition assignment carries the Create's spawn) and the standard registry
  contract (`registry_joint_contract_throughout`, from
  `StandardRegistryWitness.joint_contract_throughout`).
-/

import Entelia.SEL.Witness.StandardRegistryCore

namespace Entelia.SEL.Runs.RegistryCreate

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

/-! ## Names, descriptions, messages and types -/

abbrev E := ChannelName Nat Nat

/-- The created service's name. -/
inductive Nm where
  | svc
  deriving DecidableEq

/-- The description registered with it. -/
inductive Desc where
  | model
  deriving DecidableEq

instance : DecidableEq (Nm → Option Desc → Bool) := fun f g =>
  if h : f .svc none = g .svc none ∧ f .svc (some .model) = g .svc (some .model) then
    isTrue (funext fun n => funext fun o => by
      obtain ⟨h1, h2⟩ := h
      cases n
      rcases o with _ | ⟨⟨⟩⟩ <;> assumption)
  else isFalse (fun e => h (by subst e; exact ⟨rfl, rfl⟩))

deriving instance DecidableEq for Entelia.SEL.Resolution
deriving instance DecidableEq for Entelia.SEL.Call.Outcome
deriving instance DecidableEq for Entelia.SEL.StandardRegistry.Migration

abbrev Out := Call.Outcome (Resolution E)

/-- The client's state: its script, its phase and the replies it read. -/
structure ClState where
  role : Nat
  k : Nat
  got : List (Nat × Out)
  deriving DecidableEq

/-- The fields of a registry state that hold no message. -/
structure RC where
  table : List (Nm × Endpoint E)
  descriptions : List (Nm × Desc)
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

/-- Messages: the client's state; a registry state (its message-free fields, its pending
    request and its registration records as message chains); a Create request with its
    description; Core's answers; resolve calls and replies; the other registry messages. -/
inductive Msg where
  | cl (x : ClState)
  | reg (c : RC) (p : Msg) (rs : Msg)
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
  | crReq (n : Nm) (δ : Desc)
  | ok (m : Msg) (N : List (Endpoint E))
  | refused (m : Msg)
  | call (κ : Nat) (n : Nm) (k : Nat)
  | reply (κ : Nat) (out : Out)
  | mig (m : StandardRegistry.Migration E E)
  | admin (e : Endpoint E)
  | other
  deriving DecidableEq

instance : Inhabited Msg := ⟨.other⟩

abbrev RW := RegistryWork Nm E Msg Nat Desc
abbrev RS := StandardRegistryState Nm E Msg Nat Desc

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l
def sg (μ : Msg) : D := MessageMultiset.single μ

/-! ## The registry state as a message -/

def encφ (φ : Nm → Option Desc → Bool) : List Bool := [φ .svc none, φ .svc (some .model)]

def decφ : List Bool → Option (Nm → Option Desc → Bool)
  | [a, b] => some fun n o => match n, o with
    | .svc, none => a
    | .svc, some _ => b
  | _ => none

theorem decφ_encφ (φ : Nm → Option Desc → Bool) : decφ (encφ φ) = some φ := by
  simp only [encφ, decφ, Option.some.injEq]
  funext n o
  cases n
  rcases o with _ | ⟨⟨⟩⟩ <;> rfl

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

/-! ## Types and the instance -/

inductive Ty where
  | cl
  | reg
  deriving DecidableEq

def St : Ty → Type
  | .cl => ClState
  | .reg => RS

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .cl x => some ⟨.cl, x⟩
  | m => (decodeMsg m).map fun x => ⟨.reg, x⟩

def regInit (x : RS) : Prop :=
  x.forwards = [] ∧ x.pending = none ∧ x.migrateRequests = [] ∧ x.offersReceived = [] ∧
    x.consentsReceived = [] ∧ x.reads = 0 ∧ x.regs = []

def Init : (τ : Ty) → St τ → Prop
  | .cl, x => x.k = 0 ∧ x.got = []
  | .reg, x => regInit x

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## Channels, the registry and the client -/

def ea : E := .initial 0
def eap : Endpoint E := ⟨ea, .pos⟩
def ean : Endpoint E := ⟨ea, .neg⟩

def clEnc (x : ClState) : D := sg (.cl x)

/-- The created child's initial state: an idle client (role `1`, an empty script). -/
def p0 : ClState := ⟨1, 0, []⟩
def vP : D := clEnc p0

/-- The resolve protocol: `call(κ, resolve(n, k))` and `reply(κ, out)`. -/
def protocol : Call.Protocol Msg Nat (Nm × Nat) (Resolution E) where
  call
    | .call κ n k => some (κ, (n, k))
    | _ => none
  reply
    | .reply κ out => some (κ, out)
    | _ => none

/-- The standard registry: Core's Create requests with their descriptions, `Allow = ⊤`, a
    provider part whose `Prov` admits, for a Create request, exactly the idle client's initial
    data with no grant; every resolve accepted, `Fwd = ⊤`, no migration, forward keys
    `κ'ᵢ = i`. -/
def W : StandardRegistryWitness Nm Unit E Msg Nat (Nm × Nat) Desc where
  request
    | .crReq n _ => some (.create n ())
    | _ => none
  allow _ _ _ := True
  providerRole := ⟨fun _ => False, fun _ _ _ => False, fun _ _ m v ks => (∃ n δ, m = .crReq n δ) ∧ v = vP ∧ ks = []⟩
  descriptionOf
    | .crReq _ δ => some δ
    | _ => none
  protocol := protocol
  resolve q := some q
  resolveRequest n k := (n, k)
  resolveAccepts _ _ _ := True
  management _ := none
  notice _ := none
  migration
    | .mig m => some m
    | _ => none
  fwd _ _ _ := True
  migAllow _ _ := False
  callMessage κ q := .call κ q.1 q.2
  replyMessage := .reply
  adminAnswer := .admin
  offerMessage i e := .mig (.offer i e)
  consentMessage i e := .mig (.consent i e)
  movedMessage i e := .mig (.moved i e)
  okMsg := .ok
  refusalMsg := .refused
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

/-- Core's interaction protocol for this run: `ok` and `refused` are Core's answers, nothing is
    a `Stop` or an environment message. -/
def π : Protocol E Msg where
  ans
    | .ok m N => some (m, .ok N)
    | .refused m => some (m, .refused)
    | _ => none
  stop _ := False
  env _ := none

theorem coreAnswers : W.CoreAnswers π where
  ok _ _ := rfl
  refused _ := rfl
  reply _ _ := rfl
  call _ _ := rfl
  admin _ := rfl
  offer _ _ := rfl
  consent _ _ := rfl
  moved _ _ := rfl
  list _ _ := rfl
  members _ _ := rfl

/-- The sum of single messages. -/
def total : List (Endpoint E × Msg) → D
  | [] => 0
  | (_, μ) :: r => sg μ + total r

/-- Write each message through its endpoint, one write each, leaving `d`. -/
def writeEach (d : D) : List (Endpoint E × Msg) → List (LocalStep E D)
  | [] => []
  | (p, μ) :: r => .write p (d + total r) (sg μ) :: writeEach d r

def writes (d : D) (μs : List (Endpoint E × Msg)) : List (LocalStep E D) := .compute (d + total μs) :: writeEach d μs

def cr : Msg := .crReq .svc .model

/-- The scripts. Role `0` (the client): two `create(svc, model)` through `e_a⁺`. Role `1` (the
    created child): none. -/
def script : Nat → Nat → List (Endpoint E × Msg)
  | 0, 0 => [(eap, cr), (eap, cr)]
  | _, _ => []

/-- The client records every reply it reads. -/
def ClState.record (x : ClState) : Msg → ClState
  | .reply κ out => ⟨x.role, x.k, (κ, out) :: x.got⟩
  | _ => x

/-- The client: its intake reads single messages and records replies; a transition writes the
    next messages of its script. -/
def clP : StandardProgram I0 Ty.cl where
  X := ClState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cl x) => some x
    | _ => none
  enc := clEnc
  Init x := x.k = 0 ∧ x.got = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x.record μ
  T _ x o x' := script x.role x.k ≠ [] ∧ x' = ⟨x.role, x.k + 1, x.got⟩ ∧ o = writes (clEnc x) (script x.role x.k)
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .cl => clP.Translation
  | .reg => W.registryProgram I0 Ty.reg

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

theorem typeOf_cl (x : ClState) : typeOf I (clEnc x) = some .cl := rfl

theorem decM_of_decodeMsg {m : Msg} {x : RS} (h : decodeMsg m = some x) : decM m = some ⟨.reg, x⟩ := by
  cases m
  case reg c p rs => show Option.map _ (decodeMsg (.reg c p rs)) = _; rw [h]; rfl
  all_goals simp [decodeMsg] at h

theorem typeOf_reg (x : RS) : typeOf I (regEnc x) = some .reg := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encMsg x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_of_decodeMsg (decodeMsg_encMsg x)]; rfl

/-- The data `Prov` admits are typed initial data: the idle client's. -/
theorem prov_typed : ∀ Λ r m v ks, W.providerRole.prov Λ r m v ks → TypedInitialData I v := by
  rintro _ _ _ _ _ ⟨-, rfl, -⟩
  exact ⟨.cl, p0, rfl, rfl, rfl⟩

theorem clWellFormed : (clP.reindex I Ty.cl).WellFormed where
  dec_enc _ := rfl
  typed := typeOf_cl
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ ⟨_, _, rfl⟩ hs
    have : ∀ d (μs : List (Endpoint E × Msg)), LocalStep.spawn v e σ ∉ writeEach d μs := by
      intro d μs; induction μs with
      | nil => simp [writeEach]
      | cons μ r ih => obtain ⟨p, μ⟩ := μ; simp [writeEach, ih]
    simp [writes] at hs
    exact (this _ _ hs).elim
  no_read := by
    rintro _ x o _ p u v ⟨_, _, rfl⟩ hs
    have : ∀ d (μs : List (Endpoint E × Msg)), LocalStep.read p u v ∉ writeEach d μs := by
      intro d μs; induction μs with
      | nil => simp [writeEach]
      | cons μ r ih => obtain ⟨p, μ⟩ := μ; simp [writeEach, ih]
    simp [writes] at hs
    exact this _ _ hs

theorem regWellFormed : (W.program I Ty.reg).WellFormed :=
  StandardRegistryWitness.wellFormed regDec_enc typeOf_reg
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ prov_typed

theorem reg_program_eq : I.program .reg = W.registryProgram I Ty.reg := by
  funext Λ w
  show ((W.program I0 Ty.reg).Translation Λ w ∧ W.Cleared w) = ((W.program I Ty.reg).Translation Λ w ∧ W.Cleared w)
  rw [← StandardProgram.reindex_translation (P := W.program I0 Ty.reg) (I' := I) (τ' := Ty.reg) rfl]
  rfl

theorem cl_program_eq : I.program .cl = (clP.reindex I Ty.cl).Translation :=
  (StandardProgram.reindex_translation (P := clP) (I' := I) (τ' := Ty.cl) rfl).symm

/-- P-1 for this instance: the client and the standard registry are SEM types. -/
theorem programs : I.WellFormed where
  observable
    | .cl, _, _, w, h => by rw [cl_program_eq]; exact StandardProgram.translation_agree_iff clWellFormed h w
    | .reg, _, _, w, h => by rw [reg_program_eq]; exact StandardRegistryWitness.registryProgram_agree_iff regWellFormed h w
  legal
    | .cl, _, _, hB, hw => by rw [cl_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .reg, _, _, hB, hw => by rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_legal hB hw
  typeKept
    | .cl, _, _, _, hB, hl => by rw [cl_program_eq] at hB; exact StandardProgram.translation_keeps_type clWellFormed hB hl
    | .reg, _, _, _, hB, hl => by
      rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_keeps_type regWellFormed hB hl
  childrenTyped
    | .cl, _, _, _, _, _, hB, hs => by
      rw [cl_program_eq] at hB; exact StandardProgram.translation_spawns_typed clWellFormed hB hs
    | .reg, _, _, _, _, _, hB, hs => by
      rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_spawns_typed regWellFormed hB hs

theorem keptFor_all : TypeKeptFor I (fun _ => True) := fun τ _ => programs.typeKept τ

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def emptyRS : RS := ⟨[], [], [], none, [], [], [], [], 0, [], [], [], [], [], none, 0, []⟩

def c0 : ClState := ⟨0, 0, []⟩
def c1 : ClState := ⟨0, 1, []⟩
/-- `R`: RegistryRef `Self`, an empty table, the admin end `e_a⁻`. -/
def a0 : RS := { emptyRS with env := some .self, admin := [ean] }

def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos ea 0 1, (FinMap.single 0 (clEnc c0)).insert 1 (regEnc a0))

def creC : ExecutorIdentity Nat := .initial 0
def creR : ExecutorIdentity Nat := .initial 1
/-- `K`, created by `R`'s record (record `2`) at its step `4`. -/
def creK : ExecutorIdentity Nat := .allocated 0 2 4

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = ea := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  subst hc
  cases s <;> simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = ea
  · subst hc; cases sg <;> rfl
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

theorem cleared_of {w : List (LocalStep E D)} {x : RS} (h : w.getLast? = some (.compute (regEnc x)))
    (hx : x.pending = none ∧ x.reads = 0) : W.Cleared w := by
  intro d hd y hy
  rw [h] at hd; cases hd
  change regDec (regEnc x) = some y at hy
  rw [regDec_enc] at hy; cases hy; exact hx

def withP (x : RS) (w : RW) : RS := { x with pending := some w, reads := x.reads + 1 }

/-! ## Messages and states along the run -/

/-- The spawn channel: `R`'s right `1`, commit `0`, step `4`. -/
def eK : E := .allocated 1 0 4
def eKp : Endpoint E := ⟨eK, .pos⟩
def eKn : Endpoint E := ⟨eK, .neg⟩

def okC : Msg := .ok cr []
def rfC : Msg := .refused cr

def x1 : RS := withP a0 (.create ean cr .svc 0)
def a1 : RS := { a0 with table := [(.svc, eKp)], descriptions := [(.svc, .model)], regs := [(.svc, cr, 0)] }
def x2 : RS := withP a1 (.create ean cr .svc 0)

/-! ## 1–3. The client writes two Create requests through the admin end -/

def ΛC0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, ΛC0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC0_data : ΛC0.data = clEnc c0 := by decide

def lwC1 : List (LocalStep E D) :=
  [.compute (clEnc c0 + total [(eap, cr), (eap, cr)]), .write eap (clEnc c0 + total [(eap, cr)]) (sg cr),
    .write eap (clEnc c0 + total []) (sg cr), .compute (clEnc c1)]
def ΛC1 : LocalView E D := lrun ΛC0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c0 + total [(eap, cr), (eap, cr)]), .write eap (clEnc c0 + total [(eap, cr)]) (sg cr),
    .write eap (clEnc c0 + total []) (sg cr), .compute 0 (clEnc c1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, ΛC1, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 ΛC0 lwC1 (some ΛC1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M eap = some 0), by decide⟩,
    ⟨(by decide : ownerOf k0.M eap = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC1] at h⟩

theorem client_conforms_1 : clP.Translation ΛC0 lwC1 :=
  ⟨c0, by rw [ΛC0_data]; rfl, Or.inr ⟨[], ΛC0, c0, [], _, c1, [.compute (clEnc c1)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, c0]⟩, rfl, _, committable_C1.1⟩⟩

theorem realized_C1 : Execution ℓ k0.M 0 tC1 (applyPath k0.M tC1) :=
  ⟨by simp [tC1], ⟨⟨clEnc c0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide⟩, by decide, ⟨clEnc c0 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creC 0 0 0 lwC1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC1) (r := some ΛC1) rfl (by decide) committable_C1
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, realized_C1⟩ ⟨creC, realized_C1, by decide, rfl, rfl⟩ ⟨ΛC1, updR_id _, rfl⟩
    (by simp [tC1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creC none }

theorem step3 : CEMStep ℓ M0 s2 (.release creC 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 4–5. `R` creates `svc` -/

def ΛR0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creR (some ⟨1, 1, 0, ΛR0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creR 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR0_data : ΛR0.data = regEnc a0 := by decide

def lwR1 : List (LocalStep E D) :=
  [.read ean (sg cr) (sg cr), .compute (regEnc x1), .compute (regEnc x1 + vP), .spawn vP eK .pos,
    .compute (regEnc a1 + sg okC), .write ean (regEnc a1) (sg okC), .compute (regEnc a1)]
def ΛR1 : LocalView E D := lrun ΛR0 lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read eap (sg cr) (sg cr), .compute 1 (regEnc x1), .compute 1 (regEnc x1 + vP), .spawn 1 2 vP eK .pos,
    .compute 1 (regEnc a1 + sg okC), .write ean (regEnc a1) (sg okC), .compute 1 (regEnc a1)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) := by
  refine ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M ean = some 1), by decide⟩, trivial, trivial,
    ⟨⟨regEnc x1, rfl⟩, ?_⟩, trivial,
    ⟨Or.inl (by decide : ownerOf k1.M ean = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR0, observe] at h <;> revert h <;> decide

/-- `R`'s first commit: the Create read through the admin end `e_a⁻` is taken in (pending, with
    its read index), then `CreateTransition`: `svc ∉ dom D`, the spawn end `e_K⁺` not reserved,
    `Prov` admits the idle client's data with no grant, E0 (the child's data name no
    RegistryRef), the entry `svc ↦ e_K⁺` with its description and record, `ok` through
    `e_a⁻`. -/
theorem registry_conforms_1 : W.registryProgram I Ty.reg ΛR0 lwR1 := by
  refine ⟨⟨a0, by rw [ΛR0_data]; exact regDec_enc a0, Or.inr ⟨lwR1.take 2, lrun ΛR0 (lwR1.take 2), x1,
    [.channel ean (sg cr)], _, a1, [.compute (regEnc a1)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ean, cr, .svc, 0, (), vP, eK, .pos, .model, rfl, rfl, rfl, by decide, by decide,
        ⟨⟨_, _, rfl⟩, rfl, rfl⟩, Or.inl rfl, rfl, rfl⟩))))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := x1) ⟨ean, cr, rfl⟩
    ⟨ean, cr, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.svc, (), 0, rfl, by decide, trivial, rfl⟩)))))))))), rfl⟩))⟩
    (.nil _ _)

theorem realized_R1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc a0, by decide⟩, by decide,
    ⟨regEnc a0 + sg cr, by decide, trivial⟩, rfl,
    ⟨regEnc x1, by decide, trivial⟩, rfl,
    ⟨regEnc x1, by decide, by decide, by decide⟩, rfl,
    ⟨regEnc x1 + vP, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc a1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creR 1 1 0 lwR1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, 2, eK, rfl, rfl, rfl, rfl, by rw [setAt_id_self]; rfl⟩, realized_R1⟩
    ⟨creR, realized_R1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName, eK])

theorem ΛR1_data : ΛR1.data = regEnc a1 := rfl

/-! ## 6–7. `R` refuses the second Create of `svc`, then releases -/

def lwR2 : List (LocalStep E D) :=
  [.read ean 0 (sg cr), .compute (regEnc x2), .compute (regEnc a1 + sg rfC), .write ean (regEnc a1) (sg rfC),
    .compute (regEnc a1)]
def ΛR2 : LocalView E D := lrun ΛR1 lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.read eap 0 (sg cr), .compute 1 (regEnc x2), .compute 1 (regEnc a1 + sg rfC), .write ean (regEnc a1) (sg rfC),
    .compute 1 (regEnc a1)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR2, k2.J ++ [⟨k2.η, creR, tR2, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creR (some ⟨1, 1, 2, ΛR2, 1⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 1 ΛR1 lwR2 (some ΛR2) :=
  ⟨⟨by simp [lwR2], ⟨Or.inl (by decide : ownerOf k1.M ean = some 1), by decide⟩, trivial, trivial,
    ⟨Or.inl (by decide : ownerOf k1.M ean = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR2] at h⟩

/-- `R`'s second commit: the second Create is taken in, and refused (`svc ∈ dom D` now, so no
    Create transition applies; the refusal is Core's `refused`). -/
theorem registry_conforms_2 : W.registryProgram I Ty.reg ΛR1 lwR2 := by
  refine ⟨⟨a1, by rw [ΛR1_data]; exact regDec_enc a1, Or.inr ⟨lwR2.take 2, lrun ΛR1 (lwR2.take 2), x2,
    [.channel ean (sg cr)], _, a1, [.compute (regEnc a1)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ean, cr, ⟨.svc, Or.inr (Or.inr ⟨0, rfl⟩)⟩, rfl, rfl⟩))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := x2) ⟨ean, cr, rfl⟩
    ⟨ean, cr, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.svc, (), 0, rfl, by decide, trivial, rfl⟩)))))))))), rfl⟩))⟩
    (.nil _ _)

theorem realized_R2 : Execution ℓ k2.M 1 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, regEnc a1, by decide⟩, by decide,
    ⟨regEnc a1 + sg cr, by decide, trivial⟩, rfl, ⟨regEnc x2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc a1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creR 1 1 1 lwR2) s6 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) committable_R2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R2⟩ ⟨creR, realized_R2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName])

def s7 : S := { s6 with right := setAt s6.right creR none }

theorem step7 : CEMStep ℓ M0 s6 (.release creR 1 1) s7 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## Computed on the run -/

/-- Computed: the Create of `svc`: `R`'s table maps `svc` to the spawn end `e_K⁺`, which `R`
    holds, with the description `model` and the registration record of the request; the child
    `K` (executor `2`, identity `creK`) holds `e_K⁻` and the admitted initial data; the client
    got `ok`. -/
theorem created : a1.table = [(.svc, eKp)] ∧ a1.descriptions = [(.svc, .model)] ∧ a1.regs = [(.svc, cr, 0)] ∧
    ownerOf k2.M eKp = some 1 ∧ ownerOf k2.M eKn = some 2 ∧ k2.M.2.lookup 2 = some vP ∧
    (identities M0 k2.J).executor 2 = some creK ∧ (observe k2 0).incoming eap = sg okC :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Computed: the second Create of `svc` is refused: `R`'s second commit spawns nothing, its
    table is unchanged, and the client got `refused` after `ok`. -/
theorem duplicate_refused : (∀ s ∈ tR2, ∀ a b v e σ, s ≠ .spawn a b v e σ) ∧ k3.M.2.lookup 1 = some (regEnc a1) ∧
    (observe k3 0).incoming eap = sg okC + sg rfC := by
  refine ⟨?_, by decide, by decide⟩
  intro s hs
  simp only [tR2, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> intros <;> nofun

/-! ## The run conforms: a typed CEM run (S-1) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creR ∨ c = creK

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc c0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, c0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (regEnc a0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.reg, a0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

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
theorem reg_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : W.registryProgram I Ty.reg Λ lw) :
    I.program .reg Λ lw := by rw [reg_program_eq]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s7 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := c0) (by rw [ΛC0_data]; rfl) (cl_prog client_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .reg) (st := a0) (by rw [ΛR0_data]; rfl) (reg_prog registry_conforms_1)) <|
  .step (conformingStep_of_commit step6 rfl (τ := .reg) (st := a1) (by rw [ΛR1_data]; rfl) (reg_prog registry_conforms_2)) <|
  .single (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h))

/-- S-1 on the run: every executor holds data of the type of its initial state, the created
    child `K` included. -/
theorem typed_run : ∀ b c d, (identities M0 k3.J).executor b = some c → Conforming c → k3.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k3.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lwC1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creR 1 1, s4⟩,
   ⟨s4, .commit creR 1 1 0 lwR1, s5⟩,
   ⟨s5, .commit creR 1 1 1 lwR2, s6⟩,
   ⟨s6, .release creR 1 1, s7⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## Both contracts on the run (applications of the general theorem) -/

/-- **Core's contract R and the standard registry contract on the run for `R`** (D17.8, joint
    realizability): consistency, the addition assignment (the Create's spawn assigned to its
    request), grounded ok-answers (the Create answer is Core's Create effect) and X2, together
    with D3.2–D3.5, on `R`'s retained history at every prefix of the run
    (`StandardRegistryWitness.joint_contract_throughout`). -/
theorem registry_joint_contract_throughout :
    SatisfiedThroughout (fun h => Registry.Contract W.registry.core π W.registry.ρE ℓ h ∧ W.registry.Contract h)
      creR tr := by
  refine StandardRegistryWitness.joint_contract_throughout (I := I) (τ := Ty.reg) coreRun valid_M0 regDec_enc
    messages coreAnswers (fun _ h => h.elim) ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 1 = some (regEnc a0) := by decide
    have hd' : d = regEnc a0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨a0, regDec_enc a0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creR = some ⟨1, 1, 0, ΛR0, 1⟩))
      exact registry_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s5.right creR = some ⟨1, 1, 1, ΛR1, 1⟩))
      exact registry_conforms_2

end Entelia.SEL.Runs.RegistryCreate
