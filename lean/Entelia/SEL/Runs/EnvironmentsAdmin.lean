/-
  Entelia-SEL — Realization run S5-B, Environments: administration, a nested registry and a
  private provider (revision 5 draft D3.2–D3.3, D14; Final Verification)

  The remaining S5-B cases, on the standard registry witness (D3.2–D3.3,
  `StandardRegistryWitness`). A concrete CEM instance with two types, both Standard Programs:
  the standard registry, with Core's register requests decoded (`register(n, f)` with a
  description), `Allow = ⊤`, management `grantAdmin`, `Fwd = ⊤` (it applies only to a registry
  with an endpoint environment), every resolve accepted and no migration; and a scripted
  executor (a witness choice, not an SEL concept) that writes the messages of its script
  through given endpoints and records the replies it reads.

  The initial configuration (a configuration provisioning reaches; run S5-A shows provisioning
  by configuration, and `Environments.lean` the Session initialization): the client `c` (`0`),
  a registry `R` (`1`) with RegistryRef `Self`, an empty table and the admin end `e_a⁻`
  (`Mgmt_R = {e_a⁻}`), a nested registry `R₂` (`2`) with an empty table and RegistryRef
  `Endpoint(e_n⁺)` (its parent is `R`), and a provider `P` (`3`, a client that never runs).
  Channels: `e_a` (`c` holds `e_a⁺`, `R` holds `e_a⁻`, an admin end), `e_b` (`c` holds `e_b⁺`,
  `R` holds `e_b⁻`, not an admin end), `e_c` (`c` holds `e_c⁺`, `R₂` holds `e_c⁻`), `e_n` (`R₂`
  holds `e_n⁺`, `R` holds `e_n⁻`), `e_p` (`R` holds `e_p⁺`, unregistered, `P` holds `e_p⁻`). The
  run (22 CEM transitions):
  1–3. `c` writes `grantAdmin` through `e_b⁺` and `register(prov, e_p⁺, inference)` through
     `e_a⁺`;
  4–7. `R` reads `grantAdmin` through `e_b⁻`, not an admin end, and drops it (no dup, no admin
     answer, `Mgmt_R` unchanged); then reads the register through its admin end, records
     `prov ↦ e_p⁺` with the description `inference` and answers `ok`;
  8–10. `c` writes `call(1, resolve(prov, 1))` to `R₂`;
  11–13. `R₂` has no entry for `prov` and forwards the resolve to its parent `R` with the
     fresh key `0`;
  14–16. `R` answers with a fresh binding: a dup across `e_p⁺` (`g = (4, 0, 3)`), `g⁺` moved over
     `e_n⁻`;
  17–19. `R₂` passes the binding on to `c`;
  20–22. `c` reads it.

  Computed on the run: `grant_refused`, `registered`, `nested_resolution` (the private provider,
  registered only in `R`, is reached from the nested registry: `c` holds `g⁺`, whose far end is
  `P`'s). Applications of the general theorems: P-1 (`programs`), S-1 (`typed_run`), and the
  standard registry contract (admin authority provenance among its clauses) for `R` and `R₂` on
  their retained histories at every prefix of the run.
-/

import Entelia.SEL.Witness.StandardRegistry

namespace Entelia.SEL.Runs.EnvironmentsAdmin

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

/-! ## Names, descriptions, messages and types -/

abbrev E := ChannelName Nat Nat

/-- The private provider's name. -/
inductive Nm where
  | prov
  deriving DecidableEq

/-- The description registered with it. -/
inductive Desc where
  | inference
  deriving DecidableEq

instance : DecidableEq (Nm → Option Desc → Bool) := fun f g =>
  if h : f .prov none = g .prov none ∧ f .prov (some .inference) = g .prov (some .inference) then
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
    request and its register records as message chains); `grantAdmin`; a register request with
    its description; Core's answers; resolve calls and replies; the other registry messages. -/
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
  | grant
  | regReq (n : Nm) (f : Endpoint E) (δ : Desc)
  | ok (m : Msg) (N : List (Endpoint E))
  | refused (m : Msg)
  | call (κ : Nat) (n : Nm) (k : Nat)
  | reply (κ : Nat) (out : Out)
  | mig (m : StandardRegistry.Migration E E)
  | admin (e : Endpoint E)
  | other
  deriving DecidableEq

abbrev RW := RegistryWork Nm E Msg Nat Desc
abbrev RS := StandardRegistryState Nm E Msg Nat Desc

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l
def sg (μ : Msg) : D := MessageMultiset.single μ

/-! ## The registry state as a message -/

def encφ (φ : Nm → Option Desc → Bool) : List Bool := [φ .prov none, φ .prov (some .inference)]

def decφ : List Bool → Option (Nm → Option Desc → Bool)
  | [a, b] => some fun n o => match n, o with
    | .prov, none => a
    | .prov, some _ => b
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
def eb : E := .initial 1
def ec : E := .initial 2
def en : E := .initial 3
def ep : E := .initial 4
def eap : Endpoint E := ⟨ea, .pos⟩
def ean : Endpoint E := ⟨ea, .neg⟩
def ebp : Endpoint E := ⟨eb, .pos⟩
def ebn : Endpoint E := ⟨eb, .neg⟩
def ecp : Endpoint E := ⟨ec, .pos⟩
def ecn : Endpoint E := ⟨ec, .neg⟩
def enp : Endpoint E := ⟨en, .pos⟩
def enn : Endpoint E := ⟨en, .neg⟩
def epp : Endpoint E := ⟨ep, .pos⟩
def epn : Endpoint E := ⟨ep, .neg⟩

/-- The resolve protocol: `call(κ, resolve(n, k))` and `reply(κ, out)`. -/
def protocol : Call.Protocol Msg Nat (Nm × Nat) (Resolution E) where
  call
    | .call κ n k => some (κ, (n, k))
    | _ => none
  reply
    | .reply κ out => some (κ, out)
    | _ => none

/-- The standard registry: Core's register requests with their descriptions, `Allow = ⊤`,
    `grantAdmin`, every resolve accepted, `Fwd = ⊤`, no migration, forward keys `κ'ᵢ = i`. -/
def W : StandardRegistryWitness Nm Unit E Msg Nat (Nm × Nat) Desc where
  request
    | .regReq n f _ => some (.register n f)
    | _ => none
  allow _ _ _ := True
  providerRole := ⟨fun _ => False, fun _ _ _ => False, fun _ _ _ _ _ => False⟩
  descriptionOf
    | .regReq _ _ δ => some δ
    | _ => none
  protocol := protocol
  resolve q := some q
  resolveRequest n k := (n, k)
  resolveAccepts _ _ _ := True
  management
    | .grant => some .grantAdmin
    | _ => none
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

def clEnc (x : ClState) : D := sg (.cl x)

/-- The sum of single messages. -/
def total : List (Endpoint E × Msg) → D
  | [] => 0
  | (_, μ) :: r => sg μ + total r

/-- Write each message through its endpoint, one write each, leaving `d`. -/
def writeEach (d : D) : List (Endpoint E × Msg) → List (LocalStep E D)
  | [] => []
  | (p, μ) :: r => .write p (d + total r) (sg μ) :: writeEach d r

def writes (d : D) (μs : List (Endpoint E × Msg)) : List (LocalStep E D) := .compute (d + total μs) :: writeEach d μs

/-- The scripts. Role `0` (the client): `grantAdmin` through `e_b⁺` and the register through
    `e_a⁺`, then `call(1, resolve(prov, 1))` through `e_c⁺`. Role `1` (the provider): none. -/
def script : Nat → Nat → List (Endpoint E × Msg)
  | 0, 0 => [(ebp, .grant), (eap, .regReq .prov epp .inference)]
  | 0, 1 => [(ecp, .call 1 .prov 1)]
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
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ h => h.elim)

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
def p0 : ClState := ⟨1, 0, []⟩
/-- `R`: RegistryRef `Self`, an empty table, the admin end `e_a⁻`. -/
def a0 : RS := { emptyRS with env := some .self, admin := [ean] }
/-- `R₂`: an empty table, RegistryRef `Endpoint(e_n⁺)`. -/
def b0 : RS := { emptyRS with env := some (.endpoint enp) }

def M0 : RawState4 Nat E D :=
  (((((g0.addChannelOrient .pos ea 0 1).addChannelOrient .pos eb 0 1).addChannelOrient .pos ec 0 2).addChannelOrient
      .pos en 2 1).addChannelOrient .pos ep 1 3,
    (((FinMap.single 0 (clEnc c0)).insert 1 (regEnc a0)).insert 2 (regEnc b0)).insert 3 (clEnc p0))

def creC : ExecutorIdentity Nat := .initial 0
def creR : ExecutorIdentity Nat := .initial 1
def creR2 : ExecutorIdentity Nat := .initial 2

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = ep ∨ c = en ∨ c = ec ∨ c = eb ∨ c = ea := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = ep ∨ c = en ∨ c = ec ∨ c = eb ∨ c = ea
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> cases sg <;> rfl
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

def gr : Msg := .grant
def rq : Msg := .regReq .prov epp .inference
def okR : Msg := .ok rq []
def q1 : Msg := .call 1 .prov 1
def f0 : Msg := .call 0 .prov 0

/-- The binding: `R`'s dup across `e_p⁺` under right `4`, canonical name `(4, 0, 3)`. -/
def gB : E := .allocated 4 0 3
def gBp : Endpoint E := ⟨gB, .pos⟩
def gBn : Endpoint E := ⟨gB, .neg⟩

def rep0 : Msg := .reply 0 (.ok (.bound gBp))
def o1 : Msg := .reply 1 (.ok (.bound gBp))

def a0r : RS := { a0 with reads := 1 }
def a1p : RS :=
  { a0 with table := [(.prov, epp)], descriptions := [(.prov, .inference)], regs := [(.prov, rq, 0)], reads := 1,
            pending := some (.registered ean rq) }
def a1 : RS := { a1p with pending := none, reads := 0 }
def xa2 : RS := withP a1 (.resolve enn 0 .prov 0)
def xb1 : RS := withP b0 (.resolve ecn 1 .prov 1)
def b1 : RS := { b0 with forwards := [(0, (ecn, 1, .prov))], nextKey := 1 }
def xb2 : RS := withP b1 (.answer 0 (.ok (.bound gBp)))
def b2 : RS := { b0 with nextKey := 1 }

def c1 : ClState := ⟨0, 1, []⟩
def c2 : ClState := ⟨0, 2, []⟩
def c3 : ClState := ⟨0, 2, [(1, .ok (.bound gBp))]⟩

/-! ## 1–3. The client writes `grantAdmin` (non-admin end) and the register (admin end) -/

def ΛC0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, ΛC0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC0_data : ΛC0.data = clEnc c0 := by decide

def lwC1 : List (LocalStep E D) :=
  [.compute (clEnc c0 + total [(ebp, gr), (eap, rq)]), .write ebp (clEnc c0 + total [(eap, rq)]) (sg gr),
    .write eap (clEnc c0 + total []) (sg rq), .compute (clEnc c1)]
def ΛC1 : LocalView E D := lrun ΛC0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c0 + total [(ebp, gr), (eap, rq)]), .write ebp (clEnc c0 + total [(eap, rq)]) (sg gr),
    .write eap (clEnc c0 + total []) (sg rq), .compute 0 (clEnc c1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, ΛC1, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 ΛC0 lwC1 (some ΛC1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M ebp = some 0), by decide⟩,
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

/-! ## 4–7. `R` drops `grantAdmin` through a non-admin end, then registers `prov` -/

def ΛR0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creR (some ⟨1, 1, 0, ΛR0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creR 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR0_data : ΛR0.data = regEnc a0 := by decide

def lwR1 : List (LocalStep E D) := [.read ebn 0 (sg gr), .compute (regEnc a0r), .compute (regEnc a0)]
def ΛR1 : LocalView E D := lrun ΛR0 lwR1
def tR1 : List (GlobalStep Nat E D) := [.read ebp 0 (sg gr), .compute 1 (regEnc a0r), .compute 1 (regEnc a0)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) :=
  ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M ebn = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwR1] at h⟩

/-- `R`'s first commit: `grantAdmin` read through `e_b⁻` cannot be taken in (`grantAdmin` is a
    request to act on only through an admin end, D3.2), so it is ignored, and the commit ends
    with the drop transition: no dup, no admin answer. -/
theorem registry_conforms_1 : W.registryProgram I Ty.reg ΛR0 lwR1 := by
  refine ⟨⟨a0, by rw [ΛR0_data]; exact regDec_enc a0, Or.inr ⟨lwR1.take 2, lrun ΛR0 (lwR1.take 2), a0r,
    [.channel ebn (sg gr)], [], a0, [.compute (regEnc a0)], ?_,
    Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := a0r) ⟨ebn, gr, rfl⟩
    ⟨ebn, gr, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_R1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc a0, by decide⟩, by decide,
    ⟨regEnc a0 + sg gr, by decide, trivial⟩, rfl, ⟨regEnc a0r, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creR 1 1 0 lwR1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_R1⟩ ⟨creR, realized_R1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName])

theorem ΛR1_data : ΛR1.data = regEnc a0 := rfl

def lwR2 : List (LocalStep E D) :=
  [.read ean 0 (sg rq), .compute (regEnc a1p), .compute (regEnc a1 + sg okR), .write ean (regEnc a1) (sg okR),
    .compute (regEnc a1)]
def ΛR2 : LocalView E D := lrun ΛR1 lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.read eap 0 (sg rq), .compute 1 (regEnc a1p), .compute 1 (regEnc a1 + sg okR), .write ean (regEnc a1) (sg okR),
    .compute 1 (regEnc a1)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR2, k2.J ++ [⟨k2.η, creR, tR2, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creR (some ⟨1, 1, 2, ΛR2, 1⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 1 ΛR1 lwR2 (some ΛR2) :=
  ⟨⟨by simp [lwR2], ⟨(by decide : ownerOf k1.M ean = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k1.M ean = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR2] at h⟩

/-- `R`'s second commit: the register read through the admin end `e_a⁻` is taken in at intake
    (`prov ↦ e_p⁺`, owned and not reserved, with the description `inference`), then answered
    `ok` through `e_a⁻`. -/
theorem registry_conforms_2 : W.registryProgram I Ty.reg ΛR1 lwR2 := by
  refine ⟨⟨a0, by rw [ΛR1_data]; exact regDec_enc a0, Or.inr ⟨lwR2.take 2, lrun ΛR1 (lwR2.take 2), a1p,
    [.channel ean (sg rq)], _, a1, [.compute (regEnc a1)], ?_,
    Or.inr (Or.inr (Or.inl ⟨ean, rq, .prov, epp, rfl, rfl, rfl, (by decide : ownerOf k1.M epp = some 1),
      by decide, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := a1p) ⟨ean, rq, rfl⟩
    ⟨ean, rq, rfl, Or.inr (Or.inl ⟨.prov, epp, .inference, rfl, rfl, by decide, rfl,
      (by decide : ownerOf k1.M epp = some 1), by decide, trivial, _, Or.inr ⟨rfl, rfl⟩, rfl⟩)⟩ (.nil _ _)

theorem realized_R2 : Execution ℓ k2.M 1 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, regEnc a0, by decide⟩, by decide,
    ⟨regEnc a0 + sg rq, by decide, trivial⟩, rfl, ⟨regEnc a1p, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc a1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creR 1 1 1 lwR2) s6 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) committable_R2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R2⟩ ⟨creR, realized_R2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName])

def s7 : S := { s6 with right := setAt s6.right creR none }

theorem step7 : CEMStep ℓ M0 s6 (.release creR 1 1) s7 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: `grantAdmin` through the non-admin end `e_b⁻` is refused: `R`'s commit has no dup
    and writes nothing, `Mgmt_R` is still `{e_a⁻}`, and no admin answer reaches the client. -/
theorem grant_refused : (∀ s ∈ tR1, ∀ a b e f σ, s ≠ .duplicate a b e f σ) ∧ (∀ s ∈ tR1, ∀ p u v, s ≠ .write p u v) ∧
    a1.admin = [ean] ∧ (observe k3 0).incoming ebp = 0 ∧ (observe k3 0).incoming eap = sg okR := by
  refine ⟨?_, ?_, rfl, by decide, by decide⟩ <;> intro s hs <;> simp only [tR1, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
    rcases hs with rfl | rfl | rfl <;> intros <;> nofun

/-- Computed: the private provider is registered in `R` only, with its description: `R`'s table
    maps `prov` to `e_p⁺`, which `R` holds and whose far end `P` holds, with the description
    `inference`; the client got `ok`. -/
theorem registered : a1.table = [(.prov, epp)] ∧ a1.descriptions = [(.prov, .inference)] ∧
    ownerOf k3.M epp = some 1 ∧ ownerOf k3.M epn = some 3 ∧ b0.table = [] := ⟨rfl, rfl, by decide, by decide, rfl⟩

/-! ## 8–10. The client writes `call(1, resolve(prov, 1))` to `R₂` -/

def ΛC2 : LocalView E D := observe k3 0
def s8 : S :=
  { s7 with right := setAt s7.right creC (some ⟨0, 2, 0, ΛC2, 3⟩), issued := fun y => s7.issued y ∨ y = 2 }

theorem step8 : CEMStep ℓ M0 s7 (.acquire creC 0 2) s8 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC2_data : ΛC2.data = clEnc c1 := by decide

def lwC2 : List (LocalStep E D) :=
  [.compute (clEnc c1 + total [(ecp, q1)]), .write ecp (clEnc c1 + total []) (sg q1), .compute (clEnc c2)]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c1 + total [(ecp, q1)]), .write ecp (clEnc c1 + total []) (sg q1), .compute 0 (clEnc c2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tC2, k3.J ++ [⟨k3.η, creC, tC2, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creC (some ⟨0, 2, 1, ΛC3, 3⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], trivial, ⟨(by decide : ownerOf k3.M ecp = some 0), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwC2] at h⟩

theorem client_conforms_2 : clP.Translation ΛC2 lwC2 :=
  ⟨c1, by rw [ΛC2_data]; rfl, Or.inr ⟨[], ΛC2, c1, [], _, c2, [.compute (clEnc c2)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, c1]⟩, rfl, _, committable_C2.1⟩⟩

theorem realized_C2 : Execution ℓ k3.M 0 tC2 (applyPath k3.M tC2) :=
  ⟨by simp [tC2], ⟨⟨clEnc c1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c1 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creC 0 2 0 lwC2) s9 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩ ⟨ΛC3, updR_id _, rfl⟩
    (by simp [tC2, PrescribedNames, allocatedName])

def s10 : S := { s9 with right := setAt s9.right creC none }

theorem step10 : CEMStep ℓ M0 s9 (.release creC 0 2) s10 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 11–13. `R₂` has no entry for `prov` and forwards the resolve to its parent `R` -/

def ΛB0 : LocalView E D := observe k4 2
def s11 : S :=
  { s10 with right := setAt s10.right creR2 (some ⟨2, 3, 0, ΛB0, 4⟩), issued := fun y => s10.issued y ∨ y = 3 }

theorem step11 : CEMStep ℓ M0 s10 (.acquire creR2 2 3) s11 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creR2) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛB0_data : ΛB0.data = regEnc b0 := by decide

def lwB1 : List (LocalStep E D) :=
  [.read ecn 0 (sg q1), .compute (regEnc xb1), .compute (regEnc b1 + sg f0), .write enp (regEnc b1) (sg f0),
    .compute (regEnc b1)]
def ΛB1 : LocalView E D := lrun ΛB0 lwB1
def tB1 : List (GlobalStep Nat E D) :=
  [.read ecp 0 (sg q1), .compute 2 (regEnc xb1), .compute 2 (regEnc b1 + sg f0), .write enp (regEnc b1) (sg f0),
    .compute 2 (regEnc b1)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tB1, k4.J ++ [⟨k4.η, creR2, tB1, none⟩], k4.η⟩
def s12 : S := { s11 with k := k5, right := setAt s11.right creR2 (some ⟨2, 3, 1, ΛB1, 4⟩) }

theorem committable_B1 : LocalExecutionAtCount ℓ 0 ΛB0 lwB1 (some ΛB1) :=
  ⟨⟨by simp [lwB1], ⟨(by decide : ownerOf k4.M ecn = some 2), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k4.M enp = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwB1] at h⟩

/-- `R₂`'s commit: the resolve of `prov`, for which its table has no entry, is forwarded
    through its environment end `e_n⁺` with the fresh key `0` and one hop less. -/
theorem nested_conforms_1 : W.registryProgram I Ty.reg ΛB0 lwB1 := by
  refine ⟨⟨b0, by rw [ΛB0_data]; exact regDec_enc b0, Or.inr ⟨lwB1.take 2, lrun ΛB0 (lwB1.take 2), xb1,
    [.channel ecn (sg q1)], _, b1, [.compute (regEnc b1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ecn, 1, .prov, 0, enp, rfl, rfl, rfl,
      (by decide : ownerOf k4.M enp = some 2), trivial, rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_B1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xb1) ⟨ecn, q1, rfl⟩
    ⟨ecn, q1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨1, (.prov, 1), .prov, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_B1 : Execution ℓ k4.M 2 tB1 (applyPath k4.M tB1) :=
  ⟨by simp [tB1], ⟨⟨by decide, by decide, regEnc b0, by decide⟩, by decide,
    ⟨regEnc b0 + sg q1, by decide, trivial⟩, rfl, ⟨regEnc xb1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc b1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step12 : CEMStep ℓ M0 s11 (.commit creR2 2 3 0 lwB1) s12 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tB1) (r := some ΛB1) rfl (by decide) committable_B1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_B1⟩ ⟨creR2, realized_B1, by decide, rfl, rfl⟩ ⟨ΛB1, updR_id _, rfl⟩
    (by simp [tB1, PrescribedNames, allocatedName])

def s13 : S := { s12 with right := setAt s12.right creR2 none }

theorem step13 : CEMStep ℓ M0 s12 (.release creR2 2 3) s13 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 14–16. `R` answers the forward with a fresh binding across `e_p⁺` -/

def ΛR3 : LocalView E D := observe k5 1
def s14 : S :=
  { s13 with right := setAt s13.right creR (some ⟨1, 4, 0, ΛR3, 5⟩), issued := fun y => s13.issued y ∨ y = 4 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creR 1 4) s14 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR3_data : ΛR3.data = regEnc a1 := by decide

theorem fresh_a1 : ∀ n', entryOf n' a1.table ≠ some gBp := by
  intro n'; cases n'; decide

def lwR3 : List (LocalStep E D) :=
  [.read enn 0 (sg f0), .compute (regEnc xa2), .duplicate epp gB .pos, .transfer gBp enn,
    .compute (regEnc a1 + sg rep0), .write enn (regEnc a1) (sg rep0), .compute (regEnc a1)]
def ΛR4 : LocalView E D := lrun ΛR3 lwR3
def tR3 : List (GlobalStep Nat E D) :=
  [.read enp 0 (sg f0), .compute 1 (regEnc xa2), .duplicate 1 3 epp gB .pos, .transfer gBp enn 2,
    .compute 1 (regEnc a1 + sg rep0), .write enn (regEnc a1) (sg rep0), .compute 1 (regEnc a1)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tR3, k5.J ++ [⟨k5.η, creR, tR3, none⟩], k5.η⟩
def s15 : S := { s14 with k := k6, right := setAt s14.right creR (some ⟨1, 4, 1, ΛR4, 5⟩) }

theorem committable_R3 : LocalExecutionAtCount ℓ 0 ΛR3 lwR3 (some ΛR4) := by
  refine ⟨⟨by simp [lwR3], ⟨(by decide : ownerOf k5.M enn = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k5.M epp = some 1), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k5.M enn = some 1))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k5.M enn = some 1)), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR3] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR3, observe] at h <;> revert h <;> decide

/-- `R`'s answer to the forward: `prov` has an entry, so a fresh binding: a dup across `e_p⁺`,
    the new end moved over `e_n⁻` to `R₂`, and `reply(0, bound g⁺)`. -/
theorem registry_conforms_3 : W.registryProgram I Ty.reg ΛR3 lwR3 := by
  refine ⟨⟨a1, by rw [ΛR3_data]; exact regDec_enc a1, Or.inr ⟨lwR3.take 2, lrun ΛR3 (lwR3.take 2), xa2,
    [.channel enn (sg f0)], _, a1, [.compute (regEnc a1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inl ⟨enn, 0, .prov, 0, epp, gB, .pos, rfl, rfl, by decide,
      fresh_a1, by decide, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R3.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa2) ⟨enn, f0, rfl⟩
    ⟨enn, f0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨0, (.prov, 0), .prov, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R3 : Execution ℓ k5.M 1 tR3 (applyPath k5.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, regEnc a1, by decide⟩, by decide,
    ⟨regEnc a1 + sg f0, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xa2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc a1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creR 1 4 0 lwR3) s15 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR4) rfl (by decide) committable_R3
    ⟨⟨rfl, rfl, 3, gB, rfl, 2, rfl, rfl, rfl, rfl, (setAt_id_self gB).symm⟩, realized_R3⟩
    ⟨creR, realized_R3, by decide, rfl, rfl⟩ ⟨ΛR4, updR_id _, rfl⟩
    (by simp [tR3, PrescribedNames, allocatedName, gB])

def s16 : S := { s15 with right := setAt s15.right creR none }

theorem step16 : CEMStep ℓ M0 s15 (.release creR 1 4) s16 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 17–19. `R₂` passes the binding on to the client -/

def ΛB2 : LocalView E D := observe k6 2
def s17 : S :=
  { s16 with right := setAt s16.right creR2 (some ⟨2, 5, 0, ΛB2, 6⟩), issued := fun y => s16.issued y ∨ y = 5 }

theorem step17 : CEMStep ℓ M0 s16 (.acquire creR2 2 5) s17 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creR2) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛB2_data : ΛB2.data = regEnc b1 := by decide

theorem fresh_xb2 : ∀ n', entryOf n' xb2.table ≠ some gBp := by
  intro n'; cases n'; decide

def lwB2 : List (LocalStep E D) :=
  [.read enp 0 (sg rep0), .compute (regEnc xb2), .transfer gBp ecn,
    .compute (regEnc b2 + sg o1), .write ecn (regEnc b2) (sg o1), .compute (regEnc b2)]
def ΛB3 : LocalView E D := lrun ΛB2 lwB2
def tB2 : List (GlobalStep Nat E D) :=
  [.read enn 0 (sg rep0), .compute 2 (regEnc xb2), .transfer gBp ecn 0,
    .compute 2 (regEnc b2 + sg o1), .write ecn (regEnc b2) (sg o1), .compute 2 (regEnc b2)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tB2, k6.J ++ [⟨k6.η, creR2, tB2, none⟩], k6.η⟩
def s18 : S := { s17 with k := k7, right := setAt s17.right creR2 (some ⟨2, 5, 1, ΛB3, 6⟩) }

theorem committable_B2 : LocalExecutionAtCount ℓ 0 ΛB2 lwB2 (some ΛB3) :=
  ⟨⟨by simp [lwB2], ⟨(by decide : ownerOf k6.M enp = some 2), by decide⟩, trivial,
    ⟨(by decide : ownerOf k6.M gBp = some 2), (by decide : ownerOf k6.M ecn = some 2)⟩, trivial,
    ⟨⟨(by decide : ownerOf k6.M ecn = some 2), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwB2] at h⟩

/-- `R₂`'s commit: the upstream answer with key `0` is the binding `g⁺`; it is passed on to the
    requester recorded with that key, `reply(1, bound g⁺)` through `e_c⁻`. -/
theorem nested_conforms_2 : W.registryProgram I Ty.reg ΛB2 lwB2 := by
  refine ⟨⟨b1, by rw [ΛB2_data]; exact regDec_enc b1, Or.inr ⟨lwB2.take 2, lrun ΛB2 (lwB2.take 2), xb2,
    [.channel enp (sg rep0)], _, b2, [.compute (regEnc b2)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, gBp, ecn, 1, .prov, rfl, rfl,
      by decide, fresh_xb2, by decide, rfl, rfl⟩))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_B2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xb2) ⟨enp, rep0, rfl⟩
    ⟨enp, rep0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inl ⟨0, _, (ecn, 1, .prov), rfl, rfl, rfl, rfl⟩), rfl⟩))⟩
    (.nil _ _)

theorem realized_B2 : Execution ℓ k6.M 2 tB2 (applyPath k6.M tB2) :=
  ⟨by simp [tB2], ⟨⟨by decide, by decide, regEnc b1, by decide⟩, by decide,
    ⟨regEnc b1 + sg rep0, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xb2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc b2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creR2 2 5 0 lwB2) s18 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tB2) (r := some ΛB3) rfl (by decide) committable_B2
    ⟨⟨rfl, rfl, 0, rfl, rfl, rfl, rfl, rfl⟩, realized_B2⟩
    ⟨creR2, realized_B2, by decide, rfl, rfl⟩ ⟨ΛB3, updR_id _, rfl⟩
    (by simp [tB2, PrescribedNames, allocatedName])

def s19 : S := { s18 with right := setAt s18.right creR2 none }

theorem step19 : CEMStep ℓ M0 s18 (.release creR2 2 5) s19 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 20–22. The client reads the binding -/

def ΛC4 : LocalView E D := observe k7 0
def s20 : S :=
  { s19 with right := setAt s19.right creC (some ⟨0, 6, 0, ΛC4, 7⟩), issued := fun y => s19.issued y ∨ y = 6 }

theorem step20 : CEMStep ℓ M0 s19 (.acquire creC 0 6) s20 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC4_data : ΛC4.data = clEnc c2 := by decide

def lwC3 : List (LocalStep E D) := [.read ecp 0 (sg o1), .compute (clEnc c3), .compute (clEnc c3)]
def ΛC5 : LocalView E D := lrun ΛC4 lwC3
def tC3 : List (GlobalStep Nat E D) := [.read ecn 0 (sg o1), .compute 0 (clEnc c3), .compute 0 (clEnc c3)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tC3, k7.J ++ [⟨k7.η, creC, tC3, none⟩], k7.η⟩
def s21 : S := { s20 with k := k8, right := setAt s20.right creC (some ⟨0, 6, 1, ΛC5, 7⟩) }

theorem committable_C3 : LocalExecutionAtCount ℓ 0 ΛC4 lwC3 (some ΛC5) :=
  ⟨⟨by simp [lwC3], ⟨(by decide : ownerOf k7.M ecp = some 0), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwC3] at h⟩

theorem client_conforms_3 : clP.Translation ΛC4 lwC3 :=
  ⟨c2, by rw [ΛC4_data]; rfl, Or.inr ⟨lwC3.take 2, lrun ΛC4 (lwC3.take 2), c3, [.channel ecp (sg o1)], [], c3,
    [.compute (clEnc c3)],
    StandardProgram.Intake.channel (P := clP) (x1 := c3) ⟨ecp, o1, rfl⟩ ⟨ecp, o1, rfl, rfl⟩ (.nil _ _),
    Or.inl ⟨rfl, rfl, by simp⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C3.1⟩⟩

theorem realized_C3 : Execution ℓ k7.M 0 tC3 (applyPath k7.M tC3) :=
  ⟨by simp [tC3], ⟨⟨by decide, by decide, clEnc c2, by decide⟩, by decide,
    ⟨clEnc c2 + sg o1, by decide, trivial⟩, rfl, ⟨clEnc c3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step21 : CEMStep ℓ M0 s20 (.commit creC 0 6 0 lwC3) s21 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC3) (r := some ΛC5) rfl (by decide) committable_C3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C3⟩ ⟨creC, realized_C3, by decide, rfl, rfl⟩ ⟨ΛC5, updR_id _, rfl⟩
    (by simp [tC3, PrescribedNames, allocatedName])

def s22 : S := { s21 with right := setAt s21.right creC none }

theorem step22 : CEMStep ℓ M0 s21 (.release creC 0 6) s22 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: the private provider, registered only in `R`, is reached from the nested
    registry `R₂`: the client recorded `reply(1, bound g⁺)`, holds `g⁺`, and `P` holds `g⁻`
    and `e_p⁻`; `R₂` has no outstanding forward and still no entry. -/
theorem nested_resolution : c3.got = [(1, .ok (.bound gBp))] ∧ ownerOf k8.M gBp = some 0 ∧
    ownerOf k8.M gBn = some 3 ∧ ownerOf k8.M epn = some 3 ∧ b2.forwards = [] ∧ b2.table = [] :=
  ⟨rfl, by decide, by decide, by decide, rfl, rfl⟩

/-! ## The run conforms: a typed CEM run (S-1) -/

def creP : ExecutorIdentity Nat := .initial 3

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creR ∨ c = creR2 ∨ c = creP

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc c0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, c0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (regEnc a0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.reg, a0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (regEnc b0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.reg, b0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have h3 : M0.2.lookup 3 = some (clEnc p0) := by decide
    rw [h3] at hd; cases hd
    exact ⟨.cl, p0, rfl, trivial, ⟨rfl, rfl⟩⟩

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

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s22 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := c0) (by rw [ΛC0_data]; rfl) (cl_prog client_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .reg) (st := a0) (by rw [ΛR0_data]; rfl) (reg_prog registry_conforms_1)) <|
  .step (conformingStep_of_commit step6 rfl (τ := .reg) (st := a0) (by rw [ΛR1_data]; rfl) (reg_prog registry_conforms_2)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step9 rfl (τ := .cl) (st := c1) (by rw [ΛC2_data]; rfl) (cl_prog client_conforms_2)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step12 rfl (τ := .reg) (st := b0) (by rw [ΛB0_data]; rfl) (reg_prog nested_conforms_1)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step15 rfl (τ := .reg) (st := a1) (by rw [ΛR3_data]; rfl) (reg_prog registry_conforms_3)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step18 rfl (τ := .reg) (st := b1) (by rw [ΛB2_data]; rfl) (reg_prog nested_conforms_2)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step20 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step21 rfl (τ := .cl) (st := c2) (by rw [ΛC4_data]; rfl) (cl_prog client_conforms_3)) <|
  .single (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h))

/-- S-1 on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k8.J).executor b = some c → Conforming c → k8.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k8.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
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
   ⟨s6, .release creR 1 1, s7⟩,
   ⟨s7, .acquire creC 0 2, s8⟩,
   ⟨s8, .commit creC 0 2 0 lwC2, s9⟩,
   ⟨s9, .release creC 0 2, s10⟩,
   ⟨s10, .acquire creR2 2 3, s11⟩,
   ⟨s11, .commit creR2 2 3 0 lwB1, s12⟩,
   ⟨s12, .release creR2 2 3, s13⟩,
   ⟨s13, .acquire creR 1 4, s14⟩,
   ⟨s14, .commit creR 1 4 0 lwR3, s15⟩,
   ⟨s15, .release creR 1 4, s16⟩,
   ⟨s16, .acquire creR2 2 5, s17⟩,
   ⟨s17, .commit creR2 2 5 0 lwB2, s18⟩,
   ⟨s18, .release creR2 2 5, s19⟩,
   ⟨s19, .acquire creC 0 6, s20⟩,
   ⟨s20, .commit creC 0 6 0 lwC3, s21⟩,
   ⟨s21, .release creC 0 6, s22⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9,
    rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17,
    rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The standard registry contract on the run (applications of the general theorem) -/

/-- **D3.2–D3.5 on the run for `R`**: admin authority provenance (the dropped `grantAdmin`
    leaves no admin end), the register with its description, grounded resolve answers, the
    member record and the migration rules hold on `R`'s retained history at every prefix of
    the run (`StandardRegistryWitness.satisfies_contract_throughout`). -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (fun h => W.registry.Contract h) creR tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := Ty.reg) coreRun valid_M0 regDec_enc
    messages ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 1 = some (regEnc a0) := by decide
    have hd' : d = regEnc a0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨a0, regDec_enc a0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creR = some ⟨1, 1, 0, ΛR0, 1⟩))
      exact registry_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s5.right creR = some ⟨1, 1, 1, ΛR1, 1⟩))
      exact registry_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creR = some ⟨1, 4, 0, ΛR3, 5⟩))
      exact registry_conforms_3

/-- The same for the nested registry `R₂`: the forward with a fresh key recorded in `F`, and the
    binding passed on to the requester recorded with that key. -/
theorem nested_satisfies_contract_throughout : SatisfiedThroughout (fun h => W.registry.Contract h) creR2 tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := Ty.reg) coreRun valid_M0 regDec_enc
    messages ?_ ?_
  · intro t _ d hd
    have h2 : M0.2.lookup 2 = some (regEnc b0) := by decide
    have hd' : d = regEnc b0 := Option.some.inj (hd.symm.trans h2)
    subst hd'
    exact ⟨b0, regDec_enc b0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s11.right creR2 = some ⟨2, 3, 0, ΛB0, 4⟩))
      exact nested_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s17.right creR2 = some ⟨2, 5, 0, ΛB2, 6⟩))
      exact nested_conforms_2

end Entelia.SEL.Runs.EnvironmentsAdmin
