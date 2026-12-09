/-
  Entelia-SEL — Realization run S5-E, Member migration (revision 5 draft D3.4–D3.5, D14; Final
  Verification)

  The standard registry witness (`StandardRegistryWitness`) moving a member from `R₁` to `R₂`.
  A concrete CEM instance with two types, both Standard Programs: the standard registry, with
  every resolve accepted, no forwarding (`Fwd = ⊥`) and `MigAllow(Λ, q) ⟺ q ∈ {e₂⁺, e₂⁻}`, and a
  scripted executor (a witness choice, not an SEL concept) that writes the messages of its
  script; it plays the member `a` and an admin `adm`.

  The initial configuration (a configuration provisioning reaches; run S5-A shows provisioning
  by configuration): `a` (`0`), `R₁` (`1`) with the entry `model ↦ e₄⁺` and the admin end `e₁⁻`,
  `R₂` (`2`) empty, `adm` (`3`). Channels: `e₀` (`a` holds `d_a = e₀⁺`, `R₁` holds `ē = e₀⁻`), `e₁`
  (`adm` `e₁⁺`, `R₁` `e₁⁻`), `e₂` (`R₁` `q = e₂⁺`, `R₂` `q̄ = e₂⁻`, the migration channel), `e₃`
  (`adm` `e₃⁺`, `R₂` `e₃⁻`, outside `MigAllow`), `e₄` (`R₁` `e₄⁺`, `adm` `e₄⁻`: the service named
  `model`). The run (31 CEM transitions):
  1–3. `a` writes a `member` notice and `call(1, resolve(model, 0))` through `d_a`;
  4–6. `adm` writes `migrateOut(ē)` through `e₁⁺`;
  7–11. `R₁` records `ē` as a member (the notice read through `ē`); answers the resolve with a
     fresh binding `g⁺` (an already-read request answered before the transfer); reads the admin
     `migrateOut(ē)` and writes `offer(μ, ē)` through `q`, with the id `μ` allocated by a dup
     across `q` in that commit;
  12–14. `R₂` reads the offer through `q̄` and writes `consent(μ, ē)`, recording the consent;
  15–17. `adm` writes `offer(bad, ē)` and `moved(bad, ē)` through `e₃⁺`;
  18–20. `a` writes `call(2, resolve(other, 0))` through `d_a`, which `R₁` never reads;
  21–23. `R₁` reads the consent through `q`: Detach + Transfer (no alias or record of `ē` is
     kept, `moved(μ, ē)` written through `q`, `ē` transferred over `q`);
  24–28. `R₂` reads the offer and the `moved` for `bad` through `e₃⁻` and acts on neither (no
     consent through an end outside `MigAllow`, no Attach without a consent); then reads
     `moved(μ, ē)` through `q̄` and attaches `ē`; then reads the unread request through `ē` and
     answers it (`notFound`);
  29–31. `a` writes through its binding `g⁺`, which still reaches the service.

  Computed on the run: `member_recorded`, `answered_before_transfer`, `offer_written`,
  `consent_written`, `migrated`, `unread_kept`, `bad_not_acted`, `attached`,
  `unread_answered`, `binding_usable`. Applications of the general theorems: P-1 (`programs`),
  S-1 (`typed_run`), and the standard registry contract for both registries on their retained
  histories at every prefix of the run (`source_satisfies_contract_throughout`,
  `target_satisfies_contract_throughout`).
-/

import Entelia.SEL.Witness.StandardRegistry

namespace Entelia.SEL.Runs.Migration

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

/-! ## Names, messages and types -/

abbrev E := ChannelName Nat Nat

/-- The names: a service's name and a name with no entry (`denied` is unused in this run). -/
inductive Nm where
  | model
  | denied
  | other
  deriving DecidableEq

/-- Listing filters have decidable equality: `Nm × Option Unit` is finite. -/
instance : DecidableEq (Nm → Option Unit → Bool) := fun f g =>
  if h : f .model none = g .model none ∧ f .model (some ()) = g .model (some ()) ∧ f .denied none = g .denied none ∧
     f .denied (some ()) = g .denied (some ()) ∧ f .other none = g .other none ∧ f .other (some ()) = g .other (some ()) then
    isTrue (funext fun n => funext fun o => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      cases n <;> cases o <;> assumption)
  else isFalse (fun e => h (by subst e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))

deriving instance DecidableEq for Entelia.SEL.Resolution
deriving instance DecidableEq for Entelia.SEL.Call.Outcome
deriving instance DecidableEq for Entelia.SEL.StandardRegistry.Migration
deriving instance DecidableEq for Entelia.SEL.StandardRegistry.Notice
deriving instance DecidableEq for Entelia.SEL.StandardRegistry.Management

abbrev Out := Call.Outcome (Resolution E)

/-- A scripted executor's state: which script it follows (`0` the member, `1` the admin) and
    its phase. -/
structure ClState where
  who : Nat
  k : Nat
  deriving DecidableEq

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

/-- Messages: the client's state; a registry state (its message-free fields, its pending
    request and its register records as message chains); resolve calls and replies; the other
    messages of the registry's protocols. -/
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
  | call (κ : Nat) (n : Nm) (k : Nat)
  | reply (κ : Nat) (out : Out)
  | mig (m : StandardRegistry.Migration E E)
  | admin (e : Endpoint E)
  | note (n : StandardRegistry.Notice)
  | mgmt (m : StandardRegistry.Management E)
  | ping
  | other
  deriving DecidableEq

abbrev RW := RegistryWork Nm E Msg Nat Unit
abbrev RS := StandardRegistryState Nm E Msg Nat Unit

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l
def sg (μ : Msg) : D := MessageMultiset.single μ

/-! ## The registry state as a message -/

def encφ (φ : Nm → Option Unit → Bool) : List Bool :=
  [φ .model none, φ .model (some ()), φ .denied none, φ .denied (some ()), φ .other none, φ .other (some ())]

def decφ : List Bool → Option (Nm → Option Unit → Bool)
  | [a, b, c, d, e, f] => some fun n o => match n, o with
    | .model, none => a
    | .model, some _ => b
    | .denied, none => c
    | .denied, some _ => d
    | .other, none => e
    | .other, some _ => f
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

/-- Registry states have decidable equality, through their encoding. -/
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
  | .cl, x => x.k = 0
  | .reg, x => regInit x

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The registry and the client -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e2 : E := .initial 2
def e3 : E := .initial 3
def e4 : E := .initial 4
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩
def e3p : Endpoint E := ⟨e3, .pos⟩
def e3n : Endpoint E := ⟨e3, .neg⟩
def e4p : Endpoint E := ⟨e4, .pos⟩
def e4n : Endpoint E := ⟨e4, .neg⟩

/-- The resolve protocol: `call(κ, resolve(n, k))` and `reply(κ, out)`. -/
def protocol : Call.Protocol Msg Nat (Nm × Nat) (Resolution E) where
  call
    | .call κ n k => some (κ, (n, k))
    | _ => none
  reply
    | .reply κ out => some (κ, out)
    | _ => none

/-- The standard registry: every resolve accepted, no forwarding (`Fwd = ⊥`), migration
    messages only over `e₂` (`MigAllow(Λ, q) ⟺ q ∈ {e₂⁺, e₂⁻}`), management and member notices
    decoded, no Core service request (register, unregister, lookup). -/
def W : StandardRegistryWitness Nm Unit E Msg Nat (Nm × Nat) Unit where
  request _ := none
  allow _ _ _ := True
  providerRole := ⟨fun _ => False, fun _ _ _ => False, fun _ _ _ _ _ => False⟩
  descriptionOf _ := none
  protocol := protocol
  resolve q := some q
  resolveRequest n k := (n, k)
  resolveAccepts _ _ _ := True
  management
    | .mgmt m => some m
    | _ => none
  notice
    | .note n => some n
    | _ => none
  migration
    | .mig m => some m
    | _ => none
  fwd _ _ _ := False
  migAllow _ q := q = e2p ∨ q = e2n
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

/-- The migration id: the canonical name `(2, 2, 3)` of `R₁`'s dup across `e₂⁺` under right `2`. -/
def mu : E := .allocated 2 2 3
/-- The binding the member obtained before the migration: canonical name `(2, 1, 3)`. -/
def g : E := .allocated 2 1 3
def gp : Endpoint E := ⟨g, .pos⟩
def gn : Endpoint E := ⟨g, .neg⟩
/-- An id for which no consent exists. -/
def bad : E := .initial 9

/-- The scripts: the member (`0`) writes a `member` notice and a resolve of `model`, then a
    resolve of `other` (left unread until the move), then a message through the binding it got;
    the admin (`1`) writes `migrateOut(e₀⁻)`, then an offer and a `moved` for the id `bad`
    through `e₃⁺`, an end outside `MigAllow`. -/
def script : Nat → Nat → List (Endpoint E × Msg)
  | 0, 0 => [(e0p, .note .member), (e0p, .call 1 .model 0)]
  | 0, 1 => [(e0p, .call 2 .other 0)]
  | 0, 2 => [(gp, .ping)]
  | 1, 0 => [(e1p, .mgmt (.migrateOut e0n))]
  | 1, 1 => [(e3p, .mig (.offer bad e0n)), (e3p, .mig (.moved bad e0n))]
  | _, _ => []

/-- A scripted executor: its intake ignores what it reads; a transition writes the next messages
    of its script. -/
def clP : StandardProgram I0 Ty.cl where
  X := ClState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cl x) => some x
    | _ => none
  enc := clEnc
  Init x := x.k = 0
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x
  T _ x o x' := script x.who x.k ≠ [] ∧ x' = ⟨x.who, x.k + 1⟩ ∧ o = writes (clEnc x) (script x.who x.k)
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .cl => clP.Translation
  | .reg => W.registryProgram I0 Ty.reg

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

theorem typeOf_cl (x : ClState) : typeOf I (clEnc x) = some .cl := rfl

theorem typeOf_reg (x : RS) : typeOf I (regEnc x) = some .reg := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encMsg x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show ((decodeMsg (encMsg x)).map fun x => (⟨.reg, x⟩ : Σ τ : Ty, St τ)).map Sigma.fst = _
  rw [decodeMsg_encMsg]; rfl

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
      | cons μ r ih => obtain ⟨_, _⟩ := μ; simp [writeEach, ih]
    simp [writes] at hs
    exact (this _ _ hs).elim
  no_read := by
    rintro _ x o _ p u v ⟨_, _, rfl⟩ hs
    have : ∀ d (μs : List (Endpoint E × Msg)), LocalStep.read p u v ∉ writeEach d μs := by
      intro d μs; induction μs with
      | nil => simp [writeEach]
      | cons μ r ih => obtain ⟨_, _⟩ := μ; simp [writeEach, ih]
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

def ca0 : ClState := ⟨0, 0⟩
def cd0 : ClState := ⟨1, 0⟩
/-- `R₁`: the entry `model ↦ e₄⁺`, the admin end `e₁⁻`. -/
def r0 : RS := { emptyRS with table := [(.model, e4p)], descriptions := [(.model, ())], admin := [e1n] }

def M0 : RawState4 Nat E D :=
  (((((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 3 1).addChannelOrient .pos e2 1 2).addChannelOrient
      .pos e3 3 2).addChannelOrient .pos e4 1 3,
    (((FinMap.single 0 (clEnc ca0)).insert 1 (regEnc r0)).insert 2 (regEnc emptyRS)).insert 3 (clEnc cd0))

def creA : ExecutorIdentity Nat := .initial 0
def creR1 : ExecutorIdentity Nat := .initial 1
def creR2 : ExecutorIdentity Nat := .initial 2
def creAd : ExecutorIdentity Nat := .initial 3

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e4 ∨ c = e3 ∨ c = e2 ∨ c = e1 ∨ c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e4 ∨ c = e3 ∨ c = e2 ∨ c = e1 ∨ c = e0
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

def nt : Msg := .note .member
def q1 : Msg := .call 1 .model 0
def q2 : Msg := .call 2 .other 0
def mo : Msg := .mgmt (.migrateOut e0n)
def rep1 : Msg := .reply 1 (.ok (.bound gp))
def rep2 : Msg := .reply 2 (.ok .notFound)
def off : Msg := .mig (.offer mu e0n)
def cons : Msg := .mig (.consent mu e0n)
def mv : Msg := .mig (.moved mu e0n)
def pg : Msg := .ping
def offBad : Msg := .mig (.offer bad e0n)
def mvBad : Msg := .mig (.moved bad e0n)

def ca1 : ClState := ⟨0, 1⟩
def ca2 : ClState := ⟨0, 2⟩
def ca3 : ClState := ⟨0, 3⟩
def cd1 : ClState := ⟨1, 1⟩
def cd2 : ClState := ⟨1, 2⟩

/-- `R₁` after recording the member `ē`. -/
def r1 : RS := { r0 with members := [e0n] }
/-- `R₁` after the offer. -/
def r2 : RS := { r1 with migrateRequests := [e0n], offered := [(mu, (e0n, e2p))] }
/-- `R₁` after the Detach + Transfer. -/
def r3 : RS := { r2 with consentsReceived := [(mu, e0n, e2p)], members := [] }
/-- `R₂` after the consent. -/
def t1 : RS := { emptyRS with offersReceived := [(mu, e0n, e2n)], consented := [(mu, (e0n, e2n))] }
/-- `R₂` after the Attach. -/
def t2 : RS := { t1 with members := [e0n] }

theorem migAllow_e2p : W.migAllow (fun _ => True) e2p := Or.inl rfl
theorem migAllow_e2n : W.migAllow (fun _ => True) e2n := Or.inr rfl

/-! ## 1–3. The member writes a `member` notice and a resolve -/

def ΛA0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creA (some ⟨0, 0, 0, ΛA0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creA 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA0_data : ΛA0.data = clEnc ca0 := by decide

def lwA1 : List (LocalStep E D) :=
  [.compute (clEnc ca0 + total [(e0p, nt), (e0p, q1)]), .write e0p (clEnc ca0 + total [(e0p, q1)]) (sg nt),
    .write e0p (clEnc ca0 + total []) (sg q1), .compute (clEnc ca1)]
def ΛA1 : LocalView E D := lrun ΛA0 lwA1
def tA1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc ca0 + total [(e0p, nt), (e0p, q1)]), .write e0p (clEnc ca0 + total [(e0p, q1)]) (sg nt),
    .write e0p (clEnc ca0 + total []) (sg q1), .compute 0 (clEnc ca1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tA1, k0.J ++ [⟨k0.η, creA, tA1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creA (some ⟨0, 0, 1, ΛA1, 0⟩) }

theorem committable_A1 : LocalExecutionAtCount ℓ 0 ΛA0 lwA1 (some ΛA1) :=
  ⟨⟨by simp [lwA1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), by decide⟩,
    ⟨(by decide : ownerOf k0.M e0p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwA1] at h⟩

theorem member_conforms_1 : clP.Translation ΛA0 lwA1 :=
  ⟨ca0, by rw [ΛA0_data]; rfl, Or.inr ⟨[], ΛA0, ca0, [], _, ca1, [.compute (clEnc ca1)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, ca0]⟩, rfl, _, committable_A1.1⟩⟩

theorem realized_A1 : Execution ℓ k0.M 0 tA1 (applyPath k0.M tA1) :=
  ⟨by simp [tA1], ⟨⟨clEnc ca0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide⟩, by decide, ⟨clEnc ca0 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creA 0 0 0 lwA1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA1) (r := some ΛA1) rfl (by decide) committable_A1
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, realized_A1⟩ ⟨creA, realized_A1, by decide, rfl, rfl⟩ ⟨ΛA1, updR_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creA none }

theorem step3 : CEMStep ℓ M0 s2 (.release creA 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 4–6. The admin writes `migrateOut(ē)` -/

def ΛD0 : LocalView E D := observe k1 3
def s4 : S :=
  { s3 with right := setAt s3.right creAd (some ⟨3, 1, 0, ΛD0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creAd 3 1) s4 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide) (executable_of (cre := creAd) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛD0_data : ΛD0.data = clEnc cd0 := by decide

def lwD1 : List (LocalStep E D) :=
  [.compute (clEnc cd0 + total [(e1p, mo)]), .write e1p (clEnc cd0 + total []) (sg mo), .compute (clEnc cd1)]
def ΛD1 : LocalView E D := lrun ΛD0 lwD1
def tD1 : List (GlobalStep Nat E D) :=
  [.compute 3 (clEnc cd0 + total [(e1p, mo)]), .write e1p (clEnc cd0 + total []) (sg mo), .compute 3 (clEnc cd1)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tD1, k1.J ++ [⟨k1.η, creAd, tD1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creAd (some ⟨3, 1, 1, ΛD1, 1⟩) }

theorem committable_D1 : LocalExecutionAtCount ℓ 0 ΛD0 lwD1 (some ΛD1) :=
  ⟨⟨by simp [lwD1], trivial, ⟨(by decide : ownerOf k1.M e1p = some 3), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwD1] at h⟩

theorem admin_conforms_1 : clP.Translation ΛD0 lwD1 :=
  ⟨cd0, by rw [ΛD0_data]; rfl, Or.inr ⟨[], ΛD0, cd0, [], _, cd1, [.compute (clEnc cd1)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, cd0]⟩, rfl, _, committable_D1.1⟩⟩

theorem realized_D1 : Execution ℓ k1.M 3 tD1 (applyPath k1.M tD1) :=
  ⟨by simp [tD1], ⟨⟨clEnc cd0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc cd0 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creAd 3 1 0 lwD1) s5 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tD1) (r := some ΛD1) rfl (by decide) committable_D1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_D1⟩ ⟨creAd, realized_D1, by decide, rfl, rfl⟩ ⟨ΛD1, updR_id _, rfl⟩
    (by simp [tD1, PrescribedNames, allocatedName])

def s6 : S := { s5 with right := setAt s5.right creAd none }

theorem step6 : CEMStep ℓ M0 s5 (.release creAd 3 1) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 7–11. `R₁`: the member record, the answer, the offer -/

def ΛR0 : LocalView E D := observe k2 1
def s7 : S :=
  { s6 with right := setAt s6.right creR1 (some ⟨1, 2, 0, ΛR0, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creR1 1 2) s7 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR1) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR0_data : ΛR0.data = regEnc r0 := by decide

def xr1 : RS := withP r0 (.member e0n)
def lwR1 : List (LocalStep E D) := [.read e0n (sg q1 + 0) (sg nt), .compute (regEnc xr1), .compute (regEnc r1)]
def ΛR1 : LocalView E D := lrun ΛR0 lwR1
def tR1 : List (GlobalStep Nat E D) := [.read e0p (sg q1 + 0) (sg nt), .compute 1 (regEnc xr1), .compute 1 (regEnc r1)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR1, k2.J ++ [⟨k2.η, creR1, tR1, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creR1 (some ⟨1, 2, 1, ΛR1, 2⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) :=
  ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k2.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwR1] at h⟩

theorem source_conforms_1 : W.registryProgram I Ty.reg ΛR0 lwR1 := by
  refine ⟨⟨r0, by rw [ΛR0_data]; exact regDec_enc r0, Or.inr ⟨lwR1.take 2, lrun ΛR0 (lwR1.take 2), xr1,
    [.channel e0n (sg nt)], [], r1, [.compute (regEnc r1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨e0n, rfl, rfl, rfl⟩))))))))))),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xr1) ⟨e0n, nt, rfl⟩
    ⟨e0n, nt, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩))⟩
    (.nil _ _)

theorem realized_R1 : Execution ℓ k2.M 1 tR1 (applyPath k2.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc r0, by decide⟩, by decide,
    ⟨regEnc r0 + sg nt, by decide, trivial⟩, rfl, ⟨regEnc xr1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creR1 1 2 0 lwR1) s8 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_R1⟩ ⟨creR1, realized_R1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName])

theorem ΛR1_data : ΛR1.data = regEnc r1 := rfl

theorem fresh_r1 : ∀ n', entryOf n' r1.table ≠ some gp := by
  intro n'; cases n' <;> decide

def xr2 : RS := withP r1 (.resolve e0n 1 .model 0)
def lwR2 : List (LocalStep E D) :=
  [.read e0n 0 (sg q1), .compute (regEnc xr2), .duplicate e4p g .pos, .transfer gp e0n,
    .compute (regEnc r1 + sg rep1), .write e0n (regEnc r1) (sg rep1), .compute (regEnc r1)]
def ΛR2 : LocalView E D := lrun ΛR1 lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg q1), .compute 1 (regEnc xr2), .duplicate 1 3 e4p g .pos, .transfer gp e0n 0,
    .compute 1 (regEnc r1 + sg rep1), .write e0n (regEnc r1) (sg rep1), .compute 1 (regEnc r1)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tR2, k3.J ++ [⟨k3.η, creR1, tR2, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creR1 (some ⟨1, 2, 2, ΛR2, 2⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 1 ΛR1 lwR2 (some ΛR2) := by
  refine ⟨⟨by simp [lwR2], ⟨(by decide : ownerOf k2.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k2.M e4p = some 1), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k2.M e0n = some 1))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k2.M e0n = some 1)), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR2] at h⟩
  rintro ⟨s, h⟩
  change ownerOf k2.M ⟨g, s⟩ = some 1 at h
  cases s <;> revert h <;> decide

theorem source_conforms_2 : W.registryProgram I Ty.reg ΛR1 lwR2 := by
  refine ⟨⟨r1, by rw [ΛR1_data]; exact regDec_enc r1, Or.inr ⟨lwR2.take 2, lrun ΛR1 (lwR2.take 2), xr2,
    [.channel e0n (sg q1)], _, r1, [.compute (regEnc r1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inl ⟨e0n, 1, .model, 0, e4p, g, .pos, rfl, rfl, by decide,
      fresh_r1, by decide, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xr2) ⟨e0n, q1, rfl⟩
    ⟨e0n, q1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨1, (.model, 0), .model, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R2 : Execution ℓ k3.M 1 tR2 (applyPath k3.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, regEnc r1, by decide⟩, by decide,
    ⟨regEnc r1 + sg q1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xr2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc r1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creR1 1 2 1 lwR2) s9 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) committable_R2
    ⟨⟨rfl, rfl, 3, g, rfl, 0, rfl, rfl, rfl, rfl, (setAt_id_self g).symm⟩, realized_R2⟩
    ⟨creR1, realized_R2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName, g])

/-- Computed: `R₁` recorded `ē` as a member, and answered the resolve it read with the binding
    `g⁺`, now held by `a` and connected to the service end `g⁻` held by `adm`. -/
theorem answered_before_transfer : (observe k4 0).incoming e0p = sg rep1 ∧ ownerOf k4.M gp = some 0 ∧
    ownerOf k4.M gn = some 3 := ⟨by decide, by decide, by decide⟩

theorem ΛR2_data : ΛR2.data = regEnc r1 := rfl

theorem R2_owned (r : Endpoint E) (h : ownerOf k2.M r = some 1) (hr : r ≠ gp) : ΛR2.owned r :=
  ⟨Or.inl (Or.inl h), Or.inl hr⟩

theorem R2_unknown_mu : ∀ s, ¬ ΛR2.owned ⟨mu, s⟩ := by
  rintro s ⟨(h | h) | ⟨h, -⟩, -⟩
  · change ownerOf k2.M ⟨mu, s⟩ = some 1 at h
    cases s <;> revert h <;> decide
  all_goals cases s <;> revert h <;> decide

def xr3 : RS := { r1 with migrateRequests := [e0n], reads := 1 }
def lwR3 : List (LocalStep E D) :=
  [.read e1n 0 (sg mo), .compute (regEnc xr3), .duplicate e2p mu .pos,
    .compute (regEnc r2 + sg off), .write e2p (regEnc r2) (sg off), .compute (regEnc r2)]
def ΛR3 : LocalView E D := lrun ΛR2 lwR3
def tR3 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg mo), .compute 1 (regEnc xr3), .duplicate 1 2 e2p mu .pos,
    .compute 1 (regEnc r2 + sg off), .write e2p (regEnc r2) (sg off), .compute 1 (regEnc r2)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tR3, k4.J ++ [⟨k4.η, creR1, tR3, none⟩], k4.η⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right creR1 (some ⟨1, 2, 3, ΛR3, 2⟩) }

theorem committable_R3 : LocalExecutionAtCount ℓ 2 ΛR2 lwR3 (some ΛR3) := by
  refine ⟨⟨by simp [lwR3], ⟨R2_owned e1n (by decide) (by decide), by decide⟩, trivial,
    ⟨R2_owned e2p (by decide) (by decide), ?_⟩, trivial,
    ⟨Or.inl (Or.inl (R2_owned e2p (by decide) (by decide))), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR3] at h⟩
  rintro ⟨s, h⟩
  exact R2_unknown_mu s h

theorem source_conforms_3 : W.registryProgram I Ty.reg ΛR2 lwR3 := by
  refine ⟨⟨r1, by rw [ΛR2_data]; exact regDec_enc r1, Or.inr ⟨lwR3.take 2, lrun ΛR2 (lwR3.take 2), xr3,
    [.channel e1n (sg mo)], _, r2, [.compute (regEnc r2)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨e0n, e2p, mu, .pos, rfl, by decide, by decide, by decide, migAllow_e2p, rfl, rfl, rfl⟩))))))))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R3.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xr3) ⟨e1n, mo, rfl⟩
    ⟨e1n, mo, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, rfl, by decide, rfl⟩)))⟩
    (.nil _ _)

theorem realized_R3 : Execution ℓ k4.M 1 tR3 (applyPath k4.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, regEnc r1, by decide⟩, by decide,
    ⟨regEnc r1 + sg mo, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨regEnc xr3, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc r2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CEMStep ℓ M0 s9 (.commit creR1 1 2 2 lwR3) s10 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR3) rfl (by decide) committable_R3
    ⟨⟨rfl, rfl, 2, mu, rfl, rfl, rfl, rfl, (setAt_id_self mu).symm⟩, realized_R3⟩
    ⟨creR1, realized_R3, by decide, rfl, rfl⟩ ⟨ΛR3, updR_id _, rfl⟩
    (by simp [tR3, PrescribedNames, allocatedName, mu])

def s11 : S := { s10 with right := setAt s10.right creR1 none }

theorem step11 : CEMStep ℓ M0 s10 (.release creR1 1 2) s11 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: `R₁` recorded `ē` as a member, and wrote `offer(μ, ē)` through `q` with the id `μ`
    allocated in that commit (`R₂` holds `μ`'s other end). -/
theorem member_recorded : k3.M.2.lookup 1 = some (regEnc r1) ∧ r1.members = [e0n] := ⟨by decide, rfl⟩

theorem offer_written : (observe k5 2).incoming e2n = sg off ∧ ownerOf k5.M ⟨mu, .neg⟩ = some 2 ∧
    k5.M.2.lookup 1 = some (regEnc r2) := ⟨by decide, by decide, by decide⟩

/-! ## 12–14. `R₂` consents -/

def ΛT0 : LocalView E D := observe k5 2
def s12 : S :=
  { s11 with right := setAt s11.right creR2 (some ⟨2, 3, 0, ΛT0, 5⟩), issued := fun y => s11.issued y ∨ y = 3 }

theorem step12 : CEMStep ℓ M0 s11 (.acquire creR2 2 3) s12 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creR2) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT0_data : ΛT0.data = regEnc emptyRS := by decide

def xt1 : RS := { emptyRS with offersReceived := [(mu, e0n, e2n)], reads := 1 }
def lwT1 : List (LocalStep E D) :=
  [.read e2n 0 (sg off), .compute (regEnc xt1), .compute (regEnc t1 + sg cons), .write e2n (regEnc t1) (sg cons),
    .compute (regEnc t1)]
def ΛT1 : LocalView E D := lrun ΛT0 lwT1
def tT1 : List (GlobalStep Nat E D) :=
  [.read e2p 0 (sg off), .compute 2 (regEnc xt1), .compute 2 (regEnc t1 + sg cons), .write e2n (regEnc t1) (sg cons),
    .compute 2 (regEnc t1)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tT1, k5.J ++ [⟨k5.η, creR2, tT1, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creR2 (some ⟨2, 3, 1, ΛT1, 5⟩) }

theorem committable_T1 : LocalExecutionAtCount ℓ 0 ΛT0 lwT1 (some ΛT1) :=
  ⟨⟨by simp [lwT1], ⟨(by decide : ownerOf k5.M e2n = some 2), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k5.M e2n = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwT1] at h⟩

theorem target_conforms_1 : W.registryProgram I Ty.reg ΛT0 lwT1 := by
  refine ⟨⟨emptyRS, by rw [ΛT0_data]; exact regDec_enc emptyRS, Or.inr ⟨lwT1.take 2, lrun ΛT0 (lwT1.take 2), xt1,
    [.channel e2n (sg off)], _, t1, [.compute (regEnc t1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨mu, e0n, e2n, rfl, by decide, migAllow_e2n, rfl, rfl⟩)))))))))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_T1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xt1) ⟨e2n, off, rfl⟩
    ⟨e2n, off, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mu, e0n, rfl, rfl⟩))))⟩ (.nil _ _)

theorem realized_T1 : Execution ℓ k5.M 2 tT1 (applyPath k5.M tT1) :=
  ⟨by simp [tT1], ⟨⟨by decide, by decide, regEnc emptyRS, by decide⟩, by decide,
    ⟨regEnc emptyRS + sg off, by decide, trivial⟩, rfl, ⟨regEnc xt1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc t1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creR2 2 3 0 lwT1) s13 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tT1) (r := some ΛT1) rfl (by decide) committable_T1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_T1⟩ ⟨creR2, realized_T1, by decide, rfl, rfl⟩ ⟨ΛT1, updR_id _, rfl⟩
    (by simp [tT1, PrescribedNames, allocatedName])

def s14 : S := { s13 with right := setAt s13.right creR2 none }

theorem step14 : CEMStep ℓ M0 s13 (.release creR2 2 3) s14 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: `R₂` wrote `consent(μ, ē)` through `q̄` and recorded the consent. -/
theorem consent_written : (observe k6 1).incoming e2p = sg cons ∧ k6.M.2.lookup 2 = some (regEnc t1) ∧
    t1.consented = [(mu, (e0n, e2n))] := ⟨by decide, by decide, rfl⟩

/-! ## 15–17. The admin writes an offer and a `moved` for `bad` through `e₃⁺` -/

def ΛD2 : LocalView E D := observe k6 3
def s15 : S :=
  { s14 with right := setAt s14.right creAd (some ⟨3, 4, 0, ΛD2, 6⟩), issued := fun y => s14.issued y ∨ y = 4 }

theorem step15 : CEMStep ℓ M0 s14 (.acquire creAd 3 4) s15 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide) (executable_of (cre := creAd) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛD2_data : ΛD2.data = clEnc cd1 := by decide

def lwD2 : List (LocalStep E D) :=
  [.compute (clEnc cd1 + total [(e3p, offBad), (e3p, mvBad)]), .write e3p (clEnc cd1 + total [(e3p, mvBad)]) (sg offBad), .write e3p (clEnc cd1 + total []) (sg mvBad), .compute (clEnc cd2)]
def ΛD2c : LocalView E D := lrun ΛD2 lwD2
def tD2 : List (GlobalStep Nat E D) :=
  [.compute 3 (clEnc cd1 + total [(e3p, offBad), (e3p, mvBad)]), .write e3p (clEnc cd1 + total [(e3p, mvBad)]) (sg offBad), .write e3p (clEnc cd1 + total []) (sg mvBad), .compute 3 (clEnc cd2)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tD2, k6.J ++ [⟨k6.η, creAd, tD2, none⟩], k6.η⟩
def s16 : S := { s15 with k := k7, right := setAt s15.right creAd (some ⟨3, 4, 1, ΛD2c, 6⟩) }

theorem committable_lwD2 : LocalExecutionAtCount ℓ 0 ΛD2 lwD2 (some ΛD2c) :=
  ⟨⟨by simp [lwD2], trivial, ⟨(by decide : ownerOf k6.M e3p = some 3), by decide⟩, ⟨(by decide : ownerOf k6.M e3p = some 3), by decide⟩, trivial, rfl⟩, fun h => by simp [lwD2] at h⟩

theorem admin_conforms_2 : clP.Translation ΛD2 lwD2 :=
  ⟨cd1, by rw [ΛD2_data]; rfl, Or.inr ⟨[], ΛD2, cd1, [], _, cd2, [.compute (clEnc cd2)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, cd1]⟩, rfl, _, committable_lwD2.1⟩⟩

theorem realized_lwD2 : Execution ℓ k6.M 3 tD2 (applyPath k6.M tD2) :=
  ⟨by simp [tD2], ⟨⟨clEnc cd1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩, by decide, ⟨clEnc cd1 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step16 : CEMStep ℓ M0 s15 (.commit creAd 3 4 0 lwD2) s16 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tD2) (r := some ΛD2c) rfl (by decide) committable_lwD2
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, realized_lwD2⟩ ⟨creAd, realized_lwD2, by decide, rfl, rfl⟩ ⟨ΛD2c, updR_id _, rfl⟩
    (by simp [tD2, PrescribedNames, allocatedName])

def s17 : S := { s16 with right := setAt s16.right creAd none }

theorem step17 : CEMStep ℓ M0 s16 (.release creAd 3 4) s17 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 18–20. The member writes a resolve `R₁` never reads -/

def ΛA2 : LocalView E D := observe k7 0
def s18 : S :=
  { s17 with right := setAt s17.right creA (some ⟨0, 5, 0, ΛA2, 7⟩), issued := fun y => s17.issued y ∨ y = 5 }

theorem step18 : CEMStep ℓ M0 s17 (.acquire creA 0 5) s18 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA2_data : ΛA2.data = clEnc ca1 := by decide

def lwA2 : List (LocalStep E D) :=
  [.compute (clEnc ca1 + total [(e0p, q2)]), .write e0p (clEnc ca1 + total []) (sg q2), .compute (clEnc ca2)]
def ΛA2c : LocalView E D := lrun ΛA2 lwA2
def tA2 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc ca1 + total [(e0p, q2)]), .write e0p (clEnc ca1 + total []) (sg q2), .compute 0 (clEnc ca2)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tA2, k7.J ++ [⟨k7.η, creA, tA2, none⟩], k7.η⟩
def s19 : S := { s18 with k := k8, right := setAt s18.right creA (some ⟨0, 5, 1, ΛA2c, 7⟩) }

theorem committable_lwA2 : LocalExecutionAtCount ℓ 0 ΛA2 lwA2 (some ΛA2c) :=
  ⟨⟨by simp [lwA2], trivial, ⟨(by decide : ownerOf k7.M e0p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwA2] at h⟩

theorem member_conforms_2 : clP.Translation ΛA2 lwA2 :=
  ⟨ca1, by rw [ΛA2_data]; rfl, Or.inr ⟨[], ΛA2, ca1, [], _, ca2, [.compute (clEnc ca2)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, ca1]⟩, rfl, _, committable_lwA2.1⟩⟩

theorem realized_lwA2 : Execution ℓ k7.M 0 tA2 (applyPath k7.M tA2) :=
  ⟨by simp [tA2], ⟨⟨clEnc ca1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨clEnc ca1 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step19 : CEMStep ℓ M0 s18 (.commit creA 0 5 0 lwA2) s19 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA2) (r := some ΛA2c) rfl (by decide) committable_lwA2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_lwA2⟩ ⟨creA, realized_lwA2, by decide, rfl, rfl⟩ ⟨ΛA2c, updR_id _, rfl⟩
    (by simp [tA2, PrescribedNames, allocatedName])

def s20 : S := { s19 with right := setAt s19.right creA none }

theorem step20 : CEMStep ℓ M0 s19 (.release creA 0 5) s20 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 21–23. `R₁`: Detach + Transfer -/

def ΛR4 : LocalView E D := observe k8 1
def s21 : S :=
  { s20 with right := setAt s20.right creR1 (some ⟨1, 6, 0, ΛR4, 8⟩), issued := fun y => s20.issued y ∨ y = 6 }

theorem step21 : CEMStep ℓ M0 s20 (.acquire creR1 1 6) s21 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR1) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR4_data : ΛR4.data = regEnc r2 := by decide

def xr4 : RS := { r2 with consentsReceived := [(mu, e0n, e2p)], reads := 1 }
def lwR4 : List (LocalStep E D) :=
  [.read e2p 0 (sg cons), .compute (regEnc xr4), .compute (regEnc r3 + sg mv), .write e2p (regEnc r3) (sg mv),
    .transfer e0n e2p, .compute (regEnc r3)]
def ΛR5 : LocalView E D := lrun ΛR4 lwR4
def tR4 : List (GlobalStep Nat E D) :=
  [.read e2n 0 (sg cons), .compute 1 (regEnc xr4), .compute 1 (regEnc r3 + sg mv), .write e2p (regEnc r3) (sg mv),
    .transfer e0n e2p 2, .compute 1 (regEnc r3)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tR4, k8.J ++ [⟨k8.η, creR1, tR4, none⟩], k8.η⟩
def s22 : S := { s21 with k := k9, right := setAt s21.right creR1 (some ⟨1, 6, 1, ΛR5, 8⟩) }

theorem committable_R4 : LocalExecutionAtCount ℓ 0 ΛR4 lwR4 (some ΛR5) :=
  ⟨⟨by simp [lwR4], ⟨(by decide : ownerOf k8.M e2p = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k8.M e2p = some 1), rfl⟩,
    ⟨(by decide : ownerOf k8.M e0n = some 1), (by decide : ownerOf k8.M e2p = some 1)⟩, trivial, rfl⟩,
    fun h => by simp [lwR4] at h⟩

theorem source_conforms_4 : W.registryProgram I Ty.reg ΛR4 lwR4 := by
  refine ⟨⟨r2, by rw [ΛR4_data]; exact regDec_enc r2, Or.inr ⟨lwR4.take 2, lrun ΛR4 (lwR4.take 2), xr4,
    [.channel e2p (sg cons)], _, r3, [.compute (regEnc r3)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mu, e0n, e2p, rfl, by decide, rfl, by decide, by decide, (fun _ h => by cases h), by decide, rfl, rfl⟩))))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R4.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xr4) ⟨e2p, cons, rfl⟩
    ⟨e2p, cons, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨mu, e0n, rfl, rfl⟩)))))⟩ (.nil _ _)

theorem realized_R4 : Execution ℓ k8.M 1 tR4 (applyPath k8.M tR4) :=
  ⟨by simp [tR4], ⟨⟨by decide, by decide, regEnc r2, by decide⟩, by decide,
    ⟨regEnc r2 + sg cons, by decide, trivial⟩, rfl, ⟨regEnc xr4, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc r3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step22 : CEMStep ℓ M0 s21 (.commit creR1 1 6 0 lwR4) s22 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR4) (r := some ΛR5) rfl (by decide) committable_R4
    ⟨⟨rfl, rfl, rfl, rfl, 2, rfl, rfl, rfl⟩, realized_R4⟩ ⟨creR1, realized_R4, by decide, rfl, rfl⟩
    ⟨ΛR5, updR_id _, rfl⟩ (by simp [tR4, PrescribedNames, allocatedName])

def s23 : S := { s22 with right := setAt s22.right creR1 none }

theorem step23 : CEMStep ℓ M0 s22 (.release creR1 1 6) s23 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: after the Detach + Transfer, `ē` is held by `R₂` and `d_a` is still held by `a`;
    `R₁` keeps no member record of `ē` (its table, descriptions and admin ends never had it), and
    `moved(μ, ē)` is on `q`. -/
theorem migrated : ownerOf k9.M e0n = some 2 ∧ ownerOf k9.M e0p = some 0 ∧ k9.M.2.lookup 1 = some (regEnc r3) ∧
    r3.members = [] ∧ r3.forwards = [] ∧ (observe k9 2).incoming e2n = sg mv :=
  ⟨by decide, by decide, by decide, rfl, rfl, by decide⟩

/-- Computed: the request `R₁` never read stays in `ē`'s channel and is now in `R₂`'s view. -/
theorem unread_kept : (observe k9 2).incoming e0n = sg q2 := by decide

/-! ## 24–28. `R₂` ignores the offer and the `moved` for `bad`, attaches `ē`, and answers the
    unread request -/

def ΛT2 : LocalView E D := observe k9 2
def s24 : S :=
  { s23 with right := setAt s23.right creR2 (some ⟨2, 7, 0, ΛT2, 9⟩), issued := fun y => s23.issued y ∨ y = 7 }

theorem step24 : CEMStep ℓ M0 s23 (.acquire creR2 2 7) s24 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creR2) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT2_data : ΛT2.data = regEnc t1 := by decide

def xt2 : RS := { t1 with reads := 1 }
def xt3 : RS := { t1 with reads := 2 }
def lwT2 : List (LocalStep E D) :=
  [.read e3n (sg mvBad) (sg offBad), .compute (regEnc xt2), .read e3n 0 (sg mvBad), .compute (regEnc xt3),
    .compute (regEnc t1)]
def ΛT3 : LocalView E D := lrun ΛT2 lwT2
def tT2 : List (GlobalStep Nat E D) :=
  [.read e3p (sg mvBad) (sg offBad), .compute 2 (regEnc xt2), .read e3p 0 (sg mvBad), .compute 2 (regEnc xt3),
    .compute 2 (regEnc t1)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tT2, k9.J ++ [⟨k9.η, creR2, tT2, none⟩], k9.η⟩
def s25 : S := { s24 with k := k10, right := setAt s24.right creR2 (some ⟨2, 7, 1, ΛT3, 9⟩) }

theorem committable_T2 : LocalExecutionAtCount ℓ 0 ΛT2 lwT2 (some ΛT3) :=
  ⟨⟨by simp [lwT2], ⟨(by decide : ownerOf k9.M e3n = some 2), by decide⟩, trivial,
    ⟨(by decide : ownerOf k9.M e3n = some 2), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwT2] at h⟩

theorem target_conforms_2 : W.registryProgram I Ty.reg ΛT2 lwT2 := by
  refine ⟨⟨t1, by rw [ΛT2_data]; exact regDec_enc t1, Or.inr ⟨lwT2.take 4, lrun ΛT2 (lwT2.take 4), xt3,
    [.channel e3n (sg offBad), .channel e3n (sg mvBad)], [], t1, [.compute (regEnc t1)], ?_,
    Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_T2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xt2) ⟨e3n, offBad, rfl⟩
    ⟨e3n, offBad, rfl, Or.inl rfl⟩
    (StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xt3) ⟨e3n, mvBad, rfl⟩
      ⟨e3n, mvBad, rfl, Or.inl rfl⟩ (.nil _ _))

theorem realized_T2 : Execution ℓ k9.M 2 tT2 (applyPath k9.M tT2) :=
  ⟨by simp [tT2], ⟨⟨by decide, by decide, regEnc t1, by decide⟩, by decide,
    ⟨regEnc t1 + sg offBad, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, regEnc xt2, by decide⟩, by decide,
    ⟨regEnc xt2 + sg mvBad, by decide, trivial⟩, rfl,
    ⟨regEnc xt3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step25 : CEMStep ℓ M0 s24 (.commit creR2 2 7 0 lwT2) s25 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tT2) (r := some ΛT3) rfl (by decide) committable_T2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_T2⟩ ⟨creR2, realized_T2, by decide, rfl, rfl⟩ ⟨ΛT3, updR_id _, rfl⟩
    (by simp [tT2, PrescribedNames, allocatedName])

/-- Computed: the offer through `e₃⁻` cannot be consented to (`e₃⁻` is outside `MigAllow`), and the
    `moved` for `bad` matches no recorded consent, so neither is acted on: `R₂`'s state is
    unchanged. -/
theorem bad_not_acted : ¬ W.migAllow (fun _ => True) e3n ∧ findKey bad t1.consented = none ∧
    k10.M.2.lookup 2 = some (regEnc t1) :=
  ⟨fun h => absurd h (by decide : ¬ (e3n = e2p ∨ e3n = e2n)), rfl, by decide⟩

theorem ΛT3_data : ΛT3.data = regEnc t1 := rfl

def xt4 : RS := withP t1 (.attach e0n)
def lwT3 : List (LocalStep E D) := [.read e2n 0 (sg mv), .compute (regEnc xt4), .compute (regEnc t2)]
def ΛT4 : LocalView E D := lrun ΛT3 lwT3
def tT3 : List (GlobalStep Nat E D) := [.read e2p 0 (sg mv), .compute 2 (regEnc xt4), .compute 2 (regEnc t2)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tT3, k10.J ++ [⟨k10.η, creR2, tT3, none⟩], k10.η⟩
def s26 : S := { s25 with k := k11, right := setAt s25.right creR2 (some ⟨2, 7, 2, ΛT4, 9⟩) }

theorem committable_T3 : LocalExecutionAtCount ℓ 1 ΛT3 lwT3 (some ΛT4) :=
  ⟨⟨by simp [lwT3], ⟨(by decide : ownerOf k9.M e2n = some 2), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwT3] at h⟩

theorem target_conforms_3 : W.registryProgram I Ty.reg ΛT3 lwT3 := by
  refine ⟨⟨t1, by rw [ΛT3_data]; exact regDec_enc t1, Or.inr ⟨lwT3.take 2, lrun ΛT3 (lwT3.take 2), xt4,
    [.channel e2n (sg mv)], [], t2, [.compute (regEnc t2)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, rfl, rfl, rfl⟩)))))))))))),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_T3.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xt4) ⟨e2n, mv, rfl⟩
    ⟨e2n, mv, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mu, e0n, rfl, rfl, (by decide : ownerOf k9.M e0n = some 2), rfl⟩)))), rfl⟩))⟩
    (.nil _ _)

theorem realized_T3 : Execution ℓ k10.M 2 tT3 (applyPath k10.M tT3) :=
  ⟨by simp [tT3], ⟨⟨by decide, by decide, regEnc t1, by decide⟩, by decide,
    ⟨regEnc t1 + sg mv, by decide, trivial⟩, rfl, ⟨regEnc xt4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step26 : CEMStep ℓ M0 s25 (.commit creR2 2 7 1 lwT3) s26 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tT3) (r := some ΛT4) rfl (by decide) committable_T3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_T3⟩ ⟨creR2, realized_T3, by decide, rfl, rfl⟩ ⟨ΛT4, updR_id _, rfl⟩
    (by simp [tT3, PrescribedNames, allocatedName])

/-- Computed: `R₂` attached `ē` on reading `moved(μ, ē)` for its recorded consent. -/
theorem attached : k11.M.2.lookup 2 = some (regEnc t2) ∧ t2.members = [e0n] := ⟨by decide, rfl⟩

theorem ΛT4_data : ΛT4.data = regEnc t2 := rfl

def xt5 : RS := withP t2 (.resolve e0n 2 .other 0)
def lwT4 : List (LocalStep E D) :=
  [.read e0n 0 (sg q2), .compute (regEnc xt5), .compute (regEnc t2 + sg rep2), .write e0n (regEnc t2) (sg rep2),
    .compute (regEnc t2)]
def ΛT5 : LocalView E D := lrun ΛT4 lwT4
def tT4 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg q2), .compute 2 (regEnc xt5), .compute 2 (regEnc t2 + sg rep2), .write e0n (regEnc t2) (sg rep2),
    .compute 2 (regEnc t2)]
def k12 : EMState Nat E D := ⟨applyPath k11.M tT4, k11.J ++ [⟨k11.η, creR2, tT4, none⟩], k11.η⟩
def s27 : S := { s26 with k := k12, right := setAt s26.right creR2 (some ⟨2, 7, 3, ΛT5, 9⟩) }

theorem committable_T4 : LocalExecutionAtCount ℓ 2 ΛT4 lwT4 (some ΛT5) :=
  ⟨⟨by simp [lwT4], ⟨(by decide : ownerOf k9.M e0n = some 2), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k9.M e0n = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwT4] at h⟩

theorem target_conforms_4 : W.registryProgram I Ty.reg ΛT4 lwT4 := by
  refine ⟨⟨t2, by rw [ΛT4_data]; exact regDec_enc t2, Or.inr ⟨lwT4.take 2, lrun ΛT4 (lwT4.take 2), xt5,
    [.channel e0n (sg q2)], _, t2, [.compute (regEnc t2)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨e0n, 2, .other, 0, rfl, rfl, rfl, rfl⟩)))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_T4.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xt5) ⟨e0n, q2, rfl⟩
    ⟨e0n, q2, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨2, (.other, 0), .other, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_T4 : Execution ℓ k11.M 2 tT4 (applyPath k11.M tT4) :=
  ⟨by simp [tT4], ⟨⟨by decide, by decide, regEnc t2, by decide⟩, by decide,
    ⟨regEnc t2 + sg q2, by decide, trivial⟩, rfl, ⟨regEnc xt5, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc t2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step27 : CEMStep ℓ M0 s26 (.commit creR2 2 7 2 lwT4) s27 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tT4) (r := some ΛT5) rfl (by decide) committable_T4
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_T4⟩ ⟨creR2, realized_T4, by decide, rfl, rfl⟩ ⟨ΛT5, updR_id _, rfl⟩
    (by simp [tT4, PrescribedNames, allocatedName])

def s28 : S := { s27 with right := setAt s27.right creR2 none }

theorem step28 : CEMStep ℓ M0 s27 (.release creR2 2 7) s28 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: the request sent before the move was read by `R₂` through `ē` and answered; `a`
    holds both answers on `d_a`. -/
theorem unread_answered : (observe k12 0).incoming e0p = sg rep1 + sg rep2 := by decide

/-! ## 29–31. The member uses the binding it got before the migration -/

def ΛA4 : LocalView E D := observe k12 0
def s29 : S :=
  { s28 with right := setAt s28.right creA (some ⟨0, 8, 0, ΛA4, 12⟩), issued := fun y => s28.issued y ∨ y = 8 }

theorem step29 : CEMStep ℓ M0 s28 (.acquire creA 0 8) s29 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA4_data : ΛA4.data = clEnc ca2 := by decide

def lwA3 : List (LocalStep E D) :=
  [.compute (clEnc ca2 + total [(gp, pg)]), .write gp (clEnc ca2 + total []) (sg pg), .compute (clEnc ca3)]
def ΛA4c : LocalView E D := lrun ΛA4 lwA3
def tA3 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc ca2 + total [(gp, pg)]), .write gp (clEnc ca2 + total []) (sg pg), .compute 0 (clEnc ca3)]
def k13 : EMState Nat E D := ⟨applyPath k12.M tA3, k12.J ++ [⟨k12.η, creA, tA3, none⟩], k12.η⟩
def s30 : S := { s29 with k := k13, right := setAt s29.right creA (some ⟨0, 8, 1, ΛA4c, 12⟩) }

theorem committable_lwA3 : LocalExecutionAtCount ℓ 0 ΛA4 lwA3 (some ΛA4c) :=
  ⟨⟨by simp [lwA3], trivial, ⟨(by decide : ownerOf k12.M gp = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwA3] at h⟩

theorem member_conforms_3 : clP.Translation ΛA4 lwA3 :=
  ⟨ca2, by rw [ΛA4_data]; rfl, Or.inr ⟨[], ΛA4, ca2, [], _, ca3, [.compute (clEnc ca3)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, ca2]⟩, rfl, _, committable_lwA3.1⟩⟩

theorem realized_lwA3 : Execution ℓ k12.M 0 tA3 (applyPath k12.M tA3) :=
  ⟨by simp [tA3], ⟨⟨clEnc ca2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨clEnc ca2 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step30 : CEMStep ℓ M0 s29 (.commit creA 0 8 0 lwA3) s30 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA3) (r := some ΛA4c) rfl (by decide) committable_lwA3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_lwA3⟩ ⟨creA, realized_lwA3, by decide, rfl, rfl⟩ ⟨ΛA4c, updR_id _, rfl⟩
    (by simp [tA3, PrescribedNames, allocatedName])

def s31 : S := { s30 with right := setAt s30.right creA none }

theorem step31 : CEMStep ℓ M0 s30 (.release creA 0 8) s31 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: the binding `g⁺` obtained from `R₁` before the migration still reaches the service
    end `g⁻` held by `adm`. -/
theorem binding_usable : (observe k13 3).incoming gn = sg pg ∧ ownerOf k13.M gp = some 0 := ⟨by decide, by decide⟩

/-! ## The run conforms: a typed CEM run (S-1) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creA ∨ c = creR1 ∨ c = creR2 ∨ c = creAd

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc ca0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, ca0, rfl, trivial, rfl⟩
  · have h1 : M0.2.lookup 1 = some (regEnc r0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.reg, r0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (regEnc emptyRS) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.reg, emptyRS, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have h3 : M0.2.lookup 3 = some (clEnc cd0) := by decide
    rw [h3] at hd; cases hd
    exact ⟨.cl, cd0, rfl, trivial, rfl⟩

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

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s31 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := ca0) (by rw [ΛA0_data]; rfl) (cl_prog member_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .cl) (st := cd0) (by rw [ΛD0_data]; rfl) (cl_prog admin_conforms_1)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step8 rfl (τ := .reg) (st := r0) (by rw [ΛR0_data]; rfl) (reg_prog source_conforms_1)) <|
  .step (conformingStep_of_commit step9 rfl (τ := .reg) (st := r1) (by rw [ΛR1_data]; rfl) (reg_prog source_conforms_2)) <|
  .step (conformingStep_of_commit step10 rfl (τ := .reg) (st := r1) (by rw [ΛR2_data]; rfl) (reg_prog source_conforms_3)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step13 rfl (τ := .reg) (st := emptyRS) (by rw [ΛT0_data]; rfl) (reg_prog target_conforms_1)) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step15 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step16 rfl (τ := .cl) (st := cd1) (by rw [ΛD2_data]; rfl) (cl_prog admin_conforms_2)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step18 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step19 rfl (τ := .cl) (st := ca1) (by rw [ΛA2_data]; rfl) (cl_prog member_conforms_2)) <|
  .step (conformingStep_of_not_commit step20 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step21 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step22 rfl (τ := .reg) (st := r2) (by rw [ΛR4_data]; rfl) (reg_prog source_conforms_4)) <|
  .step (conformingStep_of_not_commit step23 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step25 rfl (τ := .reg) (st := t1) (by rw [ΛT2_data]; rfl) (reg_prog target_conforms_2)) <|
  .step (conformingStep_of_commit step26 rfl (τ := .reg) (st := t1) (by rw [ΛT3_data]; rfl) (reg_prog target_conforms_3)) <|
  .step (conformingStep_of_commit step27 rfl (τ := .reg) (st := t2) (by rw [ΛT4_data]; rfl) (reg_prog target_conforms_4)) <|
  .step (conformingStep_of_not_commit step28 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step29 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step30 rfl (τ := .cl) (st := ca2) (by rw [ΛA4_data]; rfl) (cl_prog member_conforms_3)) <|
  .single (conformingStep_of_not_commit step31 (fun _ _ _ _ _ h => by cases h))

/-- S-1 on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k13.J).executor b = some c → Conforming c → k13.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k13.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creA 0 0, s1⟩,
   ⟨s1, .commit creA 0 0 0 lwA1, s2⟩,
   ⟨s2, .release creA 0 0, s3⟩,
   ⟨s3, .acquire creAd 3 1, s4⟩,
   ⟨s4, .commit creAd 3 1 0 lwD1, s5⟩,
   ⟨s5, .release creAd 3 1, s6⟩,
   ⟨s6, .acquire creR1 1 2, s7⟩,
   ⟨s7, .commit creR1 1 2 0 lwR1, s8⟩,
   ⟨s8, .commit creR1 1 2 1 lwR2, s9⟩,
   ⟨s9, .commit creR1 1 2 2 lwR3, s10⟩,
   ⟨s10, .release creR1 1 2, s11⟩,
   ⟨s11, .acquire creR2 2 3, s12⟩,
   ⟨s12, .commit creR2 2 3 0 lwT1, s13⟩,
   ⟨s13, .release creR2 2 3, s14⟩,
   ⟨s14, .acquire creAd 3 4, s15⟩,
   ⟨s15, .commit creAd 3 4 0 lwD2, s16⟩,
   ⟨s16, .release creAd 3 4, s17⟩,
   ⟨s17, .acquire creA 0 5, s18⟩,
   ⟨s18, .commit creA 0 5 0 lwA2, s19⟩,
   ⟨s19, .release creA 0 5, s20⟩,
   ⟨s20, .acquire creR1 1 6, s21⟩,
   ⟨s21, .commit creR1 1 6 0 lwR4, s22⟩,
   ⟨s22, .release creR1 1 6, s23⟩,
   ⟨s23, .acquire creR2 2 7, s24⟩,
   ⟨s24, .commit creR2 2 7 0 lwT2, s25⟩,
   ⟨s25, .commit creR2 2 7 1 lwT3, s26⟩,
   ⟨s26, .commit creR2 2 7 2 lwT4, s27⟩,
   ⟨s27, .release creR2 2 7, s28⟩,
   ⟨s28, .acquire creA 0 8, s29⟩,
   ⟨s29, .commit creA 0 8 0 lwA3, s30⟩,
   ⟨s30, .release creA 0 8, s31⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22, rfl, step23, rfl, step24, rfl, step25, rfl, step26, rfl, step27, rfl, step28, rfl, step29, rfl, step30, rfl, step31, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The standard registry contract on the run (applications of the general theorem) -/

/-- **D3.2–D3.5 on the run for the source `R₁`**: the member record, the offer, Detach + Transfer
    and `moved` rules (and the other clauses) hold on `R₁`'s retained history at every prefix of
    the run (`StandardRegistryWitness.satisfies_contract_throughout`). -/
theorem source_satisfies_contract_throughout : SatisfiedThroughout (fun h => W.registry.Contract h) creR1 tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := Ty.reg) coreRun valid_M0 regDec_enc
    messages ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 1 = some (regEnc r0) := by decide
    have hd' : d = regEnc r0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨r0, regDec_enc r0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s7.right creR1 = some ⟨1, 2, 0, ΛR0, 2⟩))
      exact source_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s8.right creR1 = some ⟨1, 2, 1, ΛR1, 2⟩))
      exact source_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creR1 = some ⟨1, 2, 2, ΛR2, 2⟩))
      exact source_conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s21.right creR1 = some ⟨1, 6, 0, ΛR4, 8⟩))
      exact source_conforms_4

/-- **D3.2–D3.5 on the run for the target `R₂`**: the consent rule and the member record with the
    Attach (and the other clauses), at every prefix of the run. -/
theorem target_satisfies_contract_throughout : SatisfiedThroughout (fun h => W.registry.Contract h) creR2 tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := Ty.reg) coreRun valid_M0 regDec_enc
    messages ?_ ?_
  · intro t _ d hd
    have h2 : M0.2.lookup 2 = some (regEnc emptyRS) := by decide
    have hd' : d = regEnc emptyRS := Option.some.inj (hd.symm.trans h2)
    subst hd'
    exact ⟨emptyRS, regDec_enc emptyRS, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s12.right creR2 = some ⟨2, 3, 0, ΛT0, 5⟩))
      exact target_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s24.right creR2 = some ⟨2, 7, 0, ΛT2, 9⟩))
      exact target_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s25.right creR2 = some ⟨2, 7, 1, ΛT3, 9⟩))
      exact target_conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s26.right creR2 = some ⟨2, 7, 2, ΛT4, 9⟩))
      exact target_conforms_4

end Entelia.SEL.Runs.Migration
