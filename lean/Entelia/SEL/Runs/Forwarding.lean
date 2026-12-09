/-
  Entelia-SEL — Realization run S5-C, Resolution limits (revision 5 draft D14; Final Verification)

  The remaining S5-C cases, in two runs over one CEM instance with three types, all Standard
  Programs: the standard registry (D3.2–D3.3, `StandardRegistryWitness`) with
  `Fwd(Λ, ρ, n) ⟺ n ≠ denied`, the standard registry with `Fwd = ⊥` (the same witness with
  another forwarding policy, a type of its own), and a scripted client (a witness choice, not
  an SEL concept) that writes the messages of its script through given endpoints and records
  the replies it reads. Registry states are messages tagged with their type.

  * `Cycle`: a cyclic parent graph, `Rₐ` and `R_b` each the other's parent over one channel;
    a resolve with budget `3` is forwarded three times (`Rₐ`, `R_b`, `Rₐ`) and then answered
    locally, and the answer travels back along the three forwards; a registry `R_c` with
    `Fwd = ⊥` answers a resolve locally although it has budget and a parent.
  * `Delayed`: a registry `R₁` whose upstream is the scripted client; the upstream answers a
    forward twice; the second, delayed answer arrives after the first was passed on and is
    ignored; a later forward uses a new key.

  Run S5-C part 1 (`Resolution.lean`) has the upstream binding, the two outstanding forwards
  answered in either order, the locally denied name and budget `0`.
-/

import Entelia.SEL.Witness.StandardRegistry

namespace Entelia.SEL.Runs.Forwarding

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

/-! ## Names, messages and types -/

abbrev E := ChannelName Nat Nat

/-- The names: the Model Provider's name, a locally denied name, and a name with no entry. -/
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

abbrev Out := Call.Outcome (Resolution E)

/-- The client's state: its phase and the replies it read. -/
structure ClState where
  role : Nat
  k : Nat
  got : List (Nat × Out)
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
  | reg (iso : Bool) (c : RC) (p : Msg) (rs : Msg)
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

/-- A registry state as a message, tagged with its type (`iso`: the registry with `Fwd = ⊥`). -/
def encMsg (b : Bool) (x : RS) : Msg := .reg b (core x) (encW x.pending) (encR x.regs)

def decodeMsg (b : Bool) : Msg → Option RS
  | .reg b' c p rs => if b' = b then (match decW p, decR rs with
    | some pw, some r => some (build c pw r)
    | _, _ => none) else none
  | _ => none

theorem decodeMsg_encMsg (b : Bool) (x : RS) : decodeMsg b (encMsg b x) = some x := by
  simp only [encMsg, decodeMsg, decW_encW, decR_encR, if_true]
  rfl

/-- Registry states have decidable equality, through their encoding. -/
def regEnc (b : Bool) (x : RS) : D := sg (encMsg b x)

def regDec (b : Bool) (d : D) : Option RS :=
  match MessageMultiset.theOnly d with
  | some m => decodeMsg b m
  | none => none

theorem regDec_enc (b : Bool) (x : RS) : regDec b (regEnc b x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (encMsg b x)) with
    | some m => decodeMsg b m
    | none => none) = _
  rw [MessageMultiset.theOnly_single]
  exact decodeMsg_encMsg b x

/-! ## Types and the instance -/

inductive Ty where
  | cl
  | reg
  | iso
  deriving DecidableEq

def St : Ty → Type
  | .cl => ClState
  | .reg => RS
  | .iso => RS

/-- The type of a registry state is its tag. -/
def tyOf : Bool → Ty
  | false => .reg
  | true => .iso

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .cl x => some ⟨.cl, x⟩
  | .reg false c p rs => (decodeMsg false (.reg false c p rs)).map fun x => ⟨.reg, x⟩
  | .reg true c p rs => (decodeMsg true (.reg true c p rs)).map fun x => ⟨.iso, x⟩
  | _ => none

def regInit (x : RS) : Prop :=
  x.forwards = [] ∧ x.pending = none ∧ x.migrateRequests = [] ∧ x.offersReceived = [] ∧
    x.consentsReceived = [] ∧ x.reads = 0 ∧ x.regs = []

def Init : (τ : Ty) → St τ → Prop
  | .cl, x => x.k = 0 ∧ x.got = []
  | .reg, x => regInit x
  | .iso, x => regInit x

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The registry and the client -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e2 : E := .initial 2
def e3 : E := .initial 3
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩
def e3p : Endpoint E := ⟨e3, .pos⟩
def e3n : Endpoint E := ⟨e3, .neg⟩

/-- The resolve protocol: `call(κ, resolve(n, k))` and `reply(κ, out)`. -/
def protocol : Call.Protocol Msg Nat (Nm × Nat) (Resolution E) where
  call
    | .call κ n k => some (κ, (n, k))
    | _ => none
  reply
    | .reply κ out => some (κ, out)
    | _ => none

/-- The standard registry of tag `b`: every resolve accepted, `Fwd(Λ, ρ, n) ⟺ ¬b ∧ n ≠ denied`
    (so `Fwd = ⊥` for the tag `true`), no migration, no Core service request, forward keys
    `κ'ᵢ = i`. -/
def W (b : Bool) : StandardRegistryWitness Nm Unit E Msg Nat (Nm × Nat) Unit where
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
  fwd _ _ n := b = false ∧ n ≠ .denied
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
  enc := regEnc b
  decode := regDec b

theorem messages (b : Bool) : (W b).Messages where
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

/-- The scripts. Role `0` (the cycle run): `call(1, resolve(other, 3))` to `Rₐ` and
    `call(2, resolve(other, 2))` to `R_c`. Role `1` (the delayed-answer run, where the client is
    also `R₁`'s upstream): `call(1, resolve(other, 1))`, the answer `reply(0, notFound)` to
    `R₁`'s forward, the same answer again (delayed), and `call(2, resolve(other, 1))`. -/
def script : Nat → Nat → List (Endpoint E × Msg)
  | 0, 0 => [(e0p, .call 1 .other 3), (e2p, .call 2 .other 2)]
  | 1, 0 => [(e0p, .call 1 .other 1)]
  | 1, 1 => [(e1p, .reply 0 (.ok .notFound))]
  | 1, 2 => [(e1p, .reply 0 (.ok .notFound))]
  | 1, 3 => [(e0p, .call 2 .other 1)]
  | _, _ => []

/-- The client records every reply it reads. -/
def ClState.record (x : ClState) : Msg → ClState
  | .reply κ out => ⟨x.role, x.k, (κ, out) :: x.got⟩
  | _ => x

/-- The client: its intake reads single messages and records replies; a transition writes the
    next calls of its script through `e₀⁺`. -/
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
  | .reg => (W false).registryProgram I0 Ty.reg
  | .iso => (W true).registryProgram I0 Ty.iso

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

theorem typeOf_cl (x : ClState) : typeOf I (clEnc x) = some .cl := rfl

theorem typeOf_reg (b : Bool) (x : RS) : typeOf I (regEnc b x) = some (tyOf b) := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encMsg b x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  cases b
  · show ((decodeMsg false (encMsg false x)).map fun x => (⟨.reg, x⟩ : Σ τ : Ty, St τ)).map Sigma.fst = _
    rw [decodeMsg_encMsg]; rfl
  · show ((decodeMsg true (encMsg true x)).map fun x => (⟨.iso, x⟩ : Σ τ : Ty, St τ)).map Sigma.fst = _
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

theorem regWellFormed (b : Bool) : ((W b).program I (tyOf b)).WellFormed :=
  StandardRegistryWitness.wellFormed (regDec_enc b) (typeOf_reg b)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ h => h.elim)

theorem reg_program_eq (b : Bool) : I.program (tyOf b) = (W b).registryProgram I (tyOf b) := by
  funext Λ w
  cases b
  · show (((W false).program I0 Ty.reg).Translation Λ w ∧ (W false).Cleared w) =
      (((W false).program I Ty.reg).Translation Λ w ∧ (W false).Cleared w)
    rw [← StandardProgram.reindex_translation (P := (W false).program I0 Ty.reg) (I' := I) (τ' := Ty.reg) rfl]
    rfl
  · show (((W true).program I0 Ty.iso).Translation Λ w ∧ (W true).Cleared w) =
      (((W true).program I Ty.iso).Translation Λ w ∧ (W true).Cleared w)
    rw [← StandardProgram.reindex_translation (P := (W true).program I0 Ty.iso) (I' := I) (τ' := Ty.iso) rfl]
    rfl

theorem cl_program_eq : I.program .cl = (clP.reindex I Ty.cl).Translation :=
  (StandardProgram.reindex_translation (P := clP) (I' := I) (τ' := Ty.cl) rfl).symm

theorem reg_observable (b : Bool) (Λ1 Λ2 : LocalView E D) (w : List (LocalStep E D)) (h : Λ1.Agree Λ2) :
    I.program (tyOf b) Λ1 w ↔ I.program (tyOf b) Λ2 w := by
  rw [reg_program_eq]; exact StandardRegistryWitness.registryProgram_agree_iff (regWellFormed b) h w

theorem reg_legal (b : Bool) (Λ : LocalView E D) (w : List (LocalStep E D)) (hB : I.program (tyOf b) Λ w)
    (hw : w ≠ []) : ∃ r, LocalExecution I.ℓ Λ w r := by
  rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_legal hB hw

theorem reg_typeKept (b : Bool) (Λ Λ' : LocalView E D) (w : List (LocalStep E D)) (hB : I.program (tyOf b) Λ w)
    (hl : LocalExecution I.ℓ Λ w (some Λ')) : typeOf I Λ'.data = some (tyOf b) := by
  rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_keeps_type (regWellFormed b) hB hl

theorem reg_children (b : Bool) (Λ : LocalView E D) (w : List (LocalStep E D)) (v : D) (e : E) (σ : Sign)
    (hB : I.program (tyOf b) Λ w) (hs : LocalStep.spawn v e σ ∈ w) : TypedInitialData I v := by
  rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_spawns_typed (regWellFormed b) hB hs

/-- P-1 for this instance: the client and both registry types are SEM types. -/
theorem programs : I.WellFormed where
  observable
    | .cl, _, _, w, h => by rw [cl_program_eq]; exact StandardProgram.translation_agree_iff clWellFormed h w
    | .reg, _, _, w, h => reg_observable false _ _ w h
    | .iso, _, _, w, h => reg_observable true _ _ w h
  legal
    | .cl, _, _, hB, hw => by rw [cl_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .reg, _, _, hB, hw => reg_legal false _ _ hB hw
    | .iso, _, _, hB, hw => reg_legal true _ _ hB hw
  typeKept
    | .cl, _, _, _, hB, hl => by rw [cl_program_eq] at hB; exact StandardProgram.translation_keeps_type clWellFormed hB hl
    | .reg, _, _, _, hB, hl => reg_typeKept false _ _ _ hB hl
    | .iso, _, _, _, hB, hl => reg_typeKept true _ _ _ hB hl
  childrenTyped
    | .cl, _, _, _, _, _, hB, hs => by
      rw [cl_program_eq] at hB; exact StandardProgram.translation_spawns_typed clWellFormed hB hs
    | .reg, _, _, _, _, _, hB, hs => reg_children false _ _ _ _ _ hB hs
    | .iso, _, _, _, _, _, hB, hs => reg_children true _ _ _ _ _ hB hs

theorem keptFor_all : TypeKeptFor I (fun _ => True) := fun τ _ => programs.typeKept τ


/-! ## Shared definitions -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def emptyRS : RS := ⟨[], [], [], none, [], [], [], [], 0, [], [], [], [], [], none, 0, []⟩

theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

theorem cleared_of {b : Bool} {w : List (LocalStep E D)} {x : RS} (h : w.getLast? = some (.compute (regEnc b x)))
    (hx : x.pending = none ∧ x.reads = 0) : (W b).Cleared w := by
  intro d hd y hy
  rw [h] at hd; cases hd
  change regDec b (regEnc b x) = some y at hy
  rw [regDec_enc] at hy; cases hy; exact hx

def withP (x : RS) (w : RW) : RS := { x with pending := some w, reads := x.reads + 1 }

theorem cl_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : clP.Translation Λ lw) : I.program .cl Λ lw := h
theorem reg_prog {b : Bool} {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (W b).registryProgram I (tyOf b) Λ lw) :
    I.program (tyOf b) Λ lw := by rw [reg_program_eq]; exact h

/-- With `Fwd = ⊥`, the standard registry contract excludes every forward: no commit of a
    history satisfying it writes a forward (D3.3, `ForwardRuleIn` requires `Fwd`). -/
theorem no_forward_of_contract {h : List (CommittedExecution E D)} (hc : (W true).registry.Contract h) :
    ∀ cm ∈ h, ∀ d mo κ' n k', ¬ (W true).registry.ForwardWrite cm d mo κ' n k' := by
  intro cm hcm d mo κ' n k' hw
  obtain ⟨src, hsrc, -⟩ := (hc.forward.1 cm hcm).1
  obtain ⟨ρ, κ, -, -, hf, -⟩ := hsrc d mo κ' n k' hw
  exact Bool.noConfusion hf.1

/-! ## Run `Cycle`: a cyclic parent graph, and `Fwd = ⊥` -/

namespace Cycle

/-- `Rₐ` (`1`) and `R_b` (`2`) are each the other's parent over `e₁`; `R_c` (`3`, `Fwd = ⊥`) has
    the parent `R_b` over `e₃`; the client `c` (`0`) reaches `Rₐ` over `e₀` and `R_c` over `e₂`. -/
def x0 : ClState := ⟨0, 0, []⟩
def x1 : ClState := ⟨0, 1, []⟩
def A0 : RS := { emptyRS with env := some (.endpoint e1p) }
def B0 : RS := { emptyRS with env := some (.endpoint e1n) }
def C0 : RS := { emptyRS with env := some (.endpoint e3p) }

def M0 : RawState4 Nat E D :=
  ((((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 1 2).addChannelOrient .pos e2 0 3).addChannelOrient
      .pos e3 3 2,
    ((((FinMap.single 0 (clEnc x0)).insert 1 (regEnc false A0)).insert 2 (regEnc false B0)).insert 3
      (regEnc true C0)))

def creC : ExecutorIdentity Nat := .initial 0
def creA : ExecutorIdentity Nat := .initial 1
def creB : ExecutorIdentity Nat := .initial 2
def creK : ExecutorIdentity Nat := .initial 3

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e3 ∨ c = e2 ∨ c = e1 ∨ c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e3 ∨ c = e2 ∨ c = e1 ∨ c = e0
  · rcases hc with rfl | rfl | rfl | rfl <;> cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

theorem executable_of {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

def q1 : Msg := .call 1 .other 3
def q2 : Msg := .call 2 .other 2
def fa0 : Msg := .call 0 .other 2
def fb0 : Msg := .call 0 .other 1
def fa1 : Msg := .call 1 .other 0
def nf0 : Msg := .reply 0 (.ok .notFound)
def nf1 : Msg := .reply 1 (.ok .notFound)
def nf2 : Msg := .reply 2 (.ok .notFound)

def A1 : RS := { A0 with forwards := [(0, (e0n, 1, .other))], nextKey := 1 }
def A2 : RS := { A0 with forwards := [(1, (e1p, 0, .other)), (0, (e0n, 1, .other))], nextKey := 2 }
def A3 : RS := { A0 with forwards := [(0, (e0n, 1, .other))], nextKey := 2 }
def A4 : RS := { A0 with nextKey := 2 }
def B1 : RS := { B0 with forwards := [(0, (e1n, 0, .other))], nextKey := 1 }
def B2 : RS := { B0 with nextKey := 1 }

/-! ### 1–3. The client writes both resolves -/

def Λc0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, Λc0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem Λc0_data : Λc0.data = clEnc x0 := by decide

def lwC1 : List (LocalStep E D) :=
  [.compute (clEnc x0 + total [(e0p, q1), (e2p, q2)]), .write e0p (clEnc x0 + total [(e2p, q2)]) (sg q1), .write e2p (clEnc x0 + total []) (sg q2), .compute (clEnc x1)]
def Λc1 : LocalView E D := lrun Λc0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc x0 + total [(e0p, q1), (e2p, q2)]), .write e0p (clEnc x0 + total [(e2p, q2)]) (sg q1), .write e2p (clEnc x0 + total []) (sg q2), .compute 0 (clEnc x1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, Λc1, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 Λc0 lwC1 (some Λc1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), by decide⟩, ⟨(by decide : ownerOf k0.M e2p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC1] at h⟩

theorem client_conforms : clP.Translation Λc0 lwC1 :=
  ⟨x0, by rw [Λc0_data]; rfl, Or.inr ⟨[], Λc0, x0, [], _, x1, [.compute (clEnc x1)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, x0]⟩, rfl, _, committable_C1.1⟩⟩

theorem realized_C1 : Execution ℓ k0.M 0 tC1 (applyPath k0.M tC1) :=
  ⟨by simp [tC1], ⟨⟨clEnc x0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩, by decide, ⟨clEnc x0 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creC 0 0 0 lwC1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC1) (r := some Λc1) rfl (by decide) committable_C1
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, realized_C1⟩ ⟨creC, realized_C1, by decide, rfl, rfl⟩ ⟨Λc1, updR_id _, rfl⟩
    (by simp [tC1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creC none }

theorem step3 : CEMStep ℓ M0 s2 (.release creC 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 4–6. `Rₐ` forwards with key `0`, budget `2` -/

def Λ0a : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creA (some ⟨1, 1, 0, Λ0a, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creA 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ0a_data : Λ0a.data = regEnc false A0 := by decide

def xR1 : RS := withP A0 ((.resolve e0n 1 .other 3))
def lwR1 : List (LocalStep E D) :=
  [.read e0n 0 (sg q1), .compute (regEnc false xR1), .compute (regEnc false A1 + sg fa0), .write e1p (regEnc false A1) (sg fa0),
    .compute (regEnc false A1)]
def Λ0b : LocalView E D := lrun Λ0a lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg q1), .compute 1 (regEnc false xR1), .compute 1 (regEnc false A1 + sg fa0), .write e1p (regEnc false A1) (sg fa0),
    .compute 1 (regEnc false A1)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creA, tR1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creA (some ⟨1, 1, 1, Λ0b, 1⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 Λ0a lwR1 (some Λ0b) :=
  ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k1.M e1p = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR1] at h⟩

theorem conforms_1 : (W false).registryProgram I Ty.reg Λ0a lwR1 := by
  refine ⟨⟨A0, by rw [Λ0a_data]; exact regDec_enc false A0, Or.inr ⟨lwR1.take 2, lrun Λ0a (lwR1.take 2), xR1,
    [.channel e0n (sg q1)], _, A1, [.compute (regEnc false A1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, .other, 2, e1p, rfl, rfl, rfl, (by decide : ownerOf k1.M e1p = some 1), ⟨rfl, (by decide : Nm.other ≠ Nm.denied)⟩, rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR1) ⟨e0n, q1, rfl⟩
    ⟨e0n, q1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨1, (.other, 3), .other, 3, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩ (.nil _ _)

theorem realized_R1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc false A0, by decide⟩, by decide,
    ⟨regEnc false A0 + sg q1, by decide, trivial⟩, rfl, ⟨regEnc false xR1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false A1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creA 1 1 0 lwR1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some Λ0b) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R1⟩ ⟨creA, realized_R1, by decide, rfl, rfl⟩ ⟨Λ0b, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName])

def s6 : S := { s5 with right := setAt s5.right creA none }

theorem step6 : CEMStep ℓ M0 s5 (.release creA 1 1) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 7–9. `R_b` forwards back with key `0`, budget `1` -/

def Λ1a : LocalView E D := observe k2 2
def s7 : S :=
  { s6 with right := setAt s6.right creB (some ⟨2, 2, 0, Λ1a, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creB 2 2) s7 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creB) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ1a_data : Λ1a.data = regEnc false B0 := by decide

def xR2 : RS := withP B0 ((.resolve e1n 0 .other 2))
def lwR2 : List (LocalStep E D) :=
  [.read e1n 0 (sg fa0), .compute (regEnc false xR2), .compute (regEnc false B1 + sg fb0), .write e1n (regEnc false B1) (sg fb0),
    .compute (regEnc false B1)]
def Λ1b : LocalView E D := lrun Λ1a lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg fa0), .compute 2 (regEnc false xR2), .compute 2 (regEnc false B1 + sg fb0), .write e1n (regEnc false B1) (sg fb0),
    .compute 2 (regEnc false B1)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR2, k2.J ++ [⟨k2.η, creB, tR2, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creB (some ⟨2, 2, 1, Λ1b, 2⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 0 Λ1a lwR2 (some Λ1b) :=
  ⟨⟨by simp [lwR2], ⟨(by decide : ownerOf k2.M e1n = some 2), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k2.M e1n = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR2] at h⟩

theorem conforms_2 : (W false).registryProgram I Ty.reg Λ1a lwR2 := by
  refine ⟨⟨B0, by rw [Λ1a_data]; exact regDec_enc false B0, Or.inr ⟨lwR2.take 2, lrun Λ1a (lwR2.take 2), xR2,
    [.channel e1n (sg fa0)], _, B1, [.compute (regEnc false B1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e1n, 0, .other, 1, e1n, rfl, rfl, rfl, (by decide : ownerOf k2.M e1n = some 2), ⟨rfl, (by decide : Nm.other ≠ Nm.denied)⟩, rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR2) ⟨e1n, fa0, rfl⟩
    ⟨e1n, fa0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨0, (.other, 2), .other, 2, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩ (.nil _ _)

theorem realized_R2 : Execution ℓ k2.M 2 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, regEnc false B0, by decide⟩, by decide,
    ⟨regEnc false B0 + sg fa0, by decide, trivial⟩, rfl, ⟨regEnc false xR2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false B1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creB 2 2 0 lwR2) s8 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tR2) (r := some Λ1b) rfl (by decide) committable_R2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R2⟩ ⟨creB, realized_R2, by decide, rfl, rfl⟩ ⟨Λ1b, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName])

def s9 : S := { s8 with right := setAt s8.right creB none }

theorem step9 : CEMStep ℓ M0 s8 (.release creB 2 2) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 10–12. `Rₐ` forwards again with key `1`, budget `0` -/

def Λ2a : LocalView E D := observe k3 1
def s10 : S :=
  { s9 with right := setAt s9.right creA (some ⟨1, 3, 0, Λ2a, 3⟩), issued := fun y => s9.issued y ∨ y = 3 }

theorem step10 : CEMStep ℓ M0 s9 (.acquire creA 1 3) s10 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ2a_data : Λ2a.data = regEnc false A1 := by decide

def xR3 : RS := withP A1 ((.resolve e1p 0 .other 1))
def lwR3 : List (LocalStep E D) :=
  [.read e1p 0 (sg fb0), .compute (regEnc false xR3), .compute (regEnc false A2 + sg fa1), .write e1p (regEnc false A2) (sg fa1),
    .compute (regEnc false A2)]
def Λ2b : LocalView E D := lrun Λ2a lwR3
def tR3 : List (GlobalStep Nat E D) :=
  [.read e1n 0 (sg fb0), .compute 1 (regEnc false xR3), .compute 1 (regEnc false A2 + sg fa1), .write e1p (regEnc false A2) (sg fa1),
    .compute 1 (regEnc false A2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tR3, k3.J ++ [⟨k3.η, creA, tR3, none⟩], k3.η⟩
def s11 : S := { s10 with k := k4, right := setAt s10.right creA (some ⟨1, 3, 1, Λ2b, 3⟩) }

theorem committable_R3 : LocalExecutionAtCount ℓ 0 Λ2a lwR3 (some Λ2b) :=
  ⟨⟨by simp [lwR3], ⟨(by decide : ownerOf k3.M e1p = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k3.M e1p = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR3] at h⟩

theorem conforms_3 : (W false).registryProgram I Ty.reg Λ2a lwR3 := by
  refine ⟨⟨A1, by rw [Λ2a_data]; exact regDec_enc false A1, Or.inr ⟨lwR3.take 2, lrun Λ2a (lwR3.take 2), xR3,
    [.channel e1p (sg fb0)], _, A2, [.compute (regEnc false A2)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e1p, 0, .other, 0, e1p, rfl, rfl, rfl, (by decide : ownerOf k3.M e1p = some 1), ⟨rfl, (by decide : Nm.other ≠ Nm.denied)⟩, rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R3.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR3) ⟨e1p, fb0, rfl⟩
    ⟨e1p, fb0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨0, (.other, 1), .other, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩ (.nil _ _)

theorem realized_R3 : Execution ℓ k3.M 1 tR3 (applyPath k3.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, regEnc false A1, by decide⟩, by decide,
    ⟨regEnc false A1 + sg fb0, by decide, trivial⟩, rfl, ⟨regEnc false xR3, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false A2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creA 1 3 0 lwR3) s11 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some Λ2b) rfl (by decide) committable_R3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R3⟩ ⟨creA, realized_R3, by decide, rfl, rfl⟩ ⟨Λ2b, updR_id _, rfl⟩
    (by simp [tR3, PrescribedNames, allocatedName])

def s12 : S := { s11 with right := setAt s11.right creA none }

theorem step12 : CEMStep ℓ M0 s11 (.release creA 1 3) s12 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 13–15. `R_b` answers locally: budget `0` -/

def Λ3a : LocalView E D := observe k4 2
def s13 : S :=
  { s12 with right := setAt s12.right creB (some ⟨2, 4, 0, Λ3a, 4⟩), issued := fun y => s12.issued y ∨ y = 4 }

theorem step13 : CEMStep ℓ M0 s12 (.acquire creB 2 4) s13 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creB) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ3a_data : Λ3a.data = regEnc false B1 := by decide

def xR4 : RS := withP B1 ((.resolve e1n 1 .other 0))
def lwR4 : List (LocalStep E D) :=
  [.read e1n 0 (sg fa1), .compute (regEnc false xR4), .compute (regEnc false B1 + sg nf1), .write e1n (regEnc false B1) (sg nf1),
    .compute (regEnc false B1)]
def Λ3b : LocalView E D := lrun Λ3a lwR4
def tR4 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg fa1), .compute 2 (regEnc false xR4), .compute 2 (regEnc false B1 + sg nf1), .write e1n (regEnc false B1) (sg nf1),
    .compute 2 (regEnc false B1)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tR4, k4.J ++ [⟨k4.η, creB, tR4, none⟩], k4.η⟩
def s14 : S := { s13 with k := k5, right := setAt s13.right creB (some ⟨2, 4, 1, Λ3b, 4⟩) }

theorem committable_R4 : LocalExecutionAtCount ℓ 0 Λ3a lwR4 (some Λ3b) :=
  ⟨⟨by simp [lwR4], ⟨(by decide : ownerOf k4.M e1n = some 2), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k4.M e1n = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR4] at h⟩

theorem conforms_4 : (W false).registryProgram I Ty.reg Λ3a lwR4 := by
  refine ⟨⟨B1, by rw [Λ3a_data]; exact regDec_enc false B1, Or.inr ⟨lwR4.take 2, lrun Λ3a (lwR4.take 2), xR4,
    [.channel e1n (sg fa1)], _, B1, [.compute (regEnc false B1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨e1n, 1, .other, 0, rfl, rfl, rfl, rfl⟩)))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R4.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR4) ⟨e1n, fa1, rfl⟩
    ⟨e1n, fa1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨1, (.other, 0), .other, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩ (.nil _ _)

theorem realized_R4 : Execution ℓ k4.M 2 tR4 (applyPath k4.M tR4) :=
  ⟨by simp [tR4], ⟨⟨by decide, by decide, regEnc false B1, by decide⟩, by decide,
    ⟨regEnc false B1 + sg fa1, by decide, trivial⟩, rfl, ⟨regEnc false xR4, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false B1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step14 : CEMStep ℓ M0 s13 (.commit creB 2 4 0 lwR4) s14 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tR4) (r := some Λ3b) rfl (by decide) committable_R4
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R4⟩ ⟨creB, realized_R4, by decide, rfl, rfl⟩ ⟨Λ3b, updR_id _, rfl⟩
    (by simp [tR4, PrescribedNames, allocatedName])

def s15 : S := { s14 with right := setAt s14.right creB none }

theorem step15 : CEMStep ℓ M0 s14 (.release creB 2 4) s15 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 16–18. `Rₐ` passes the answer to `R_b` -/

def Λ4a : LocalView E D := observe k5 1
def s16 : S :=
  { s15 with right := setAt s15.right creA (some ⟨1, 5, 0, Λ4a, 5⟩), issued := fun y => s15.issued y ∨ y = 5 }

theorem step16 : CEMStep ℓ M0 s15 (.acquire creA 1 5) s16 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ4a_data : Λ4a.data = regEnc false A2 := by decide

def xR5 : RS := withP A2 ((.answer 1 (.ok .notFound)))
def lwR5 : List (LocalStep E D) :=
  [.read e1p 0 (sg nf1), .compute (regEnc false xR5), .compute (regEnc false A3 + sg nf0), .write e1p (regEnc false A3) (sg nf0),
    .compute (regEnc false A3)]
def Λ4b : LocalView E D := lrun Λ4a lwR5
def tR5 : List (GlobalStep Nat E D) :=
  [.read e1n 0 (sg nf1), .compute 1 (regEnc false xR5), .compute 1 (regEnc false A3 + sg nf0), .write e1p (regEnc false A3) (sg nf0),
    .compute 1 (regEnc false A3)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tR5, k5.J ++ [⟨k5.η, creA, tR5, none⟩], k5.η⟩
def s17 : S := { s16 with k := k6, right := setAt s16.right creA (some ⟨1, 5, 1, Λ4b, 5⟩) }

theorem committable_R5 : LocalExecutionAtCount ℓ 0 Λ4a lwR5 (some Λ4b) :=
  ⟨⟨by simp [lwR5], ⟨(by decide : ownerOf k5.M e1p = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k5.M e1p = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR5] at h⟩

theorem conforms_5 : (W false).registryProgram I Ty.reg Λ4a lwR5 := by
  refine ⟨⟨A2, by rw [Λ4a_data]; exact regDec_enc false A2, Or.inr ⟨lwR5.take 2, lrun Λ4a (lwR5.take 2), xR5,
    [.channel e1p (sg nf1)], _, A3, [.compute (regEnc false A3)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, e1p, 0, .other, rfl, rfl, rfl, rfl, rfl⟩)))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R5.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR5) ⟨e1p, nf1, rfl⟩
    ⟨e1p, nf1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inl ⟨1, _, (e1p, 0, .other), rfl, rfl, rfl, rfl⟩), rfl⟩))⟩ (.nil _ _)

theorem realized_R5 : Execution ℓ k5.M 1 tR5 (applyPath k5.M tR5) :=
  ⟨by simp [tR5], ⟨⟨by decide, by decide, regEnc false A2, by decide⟩, by decide,
    ⟨regEnc false A2 + sg nf1, by decide, trivial⟩, rfl, ⟨regEnc false xR5, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false A3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step17 : CEMStep ℓ M0 s16 (.commit creA 1 5 0 lwR5) s17 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR5) (r := some Λ4b) rfl (by decide) committable_R5
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R5⟩ ⟨creA, realized_R5, by decide, rfl, rfl⟩ ⟨Λ4b, updR_id _, rfl⟩
    (by simp [tR5, PrescribedNames, allocatedName])

def s18 : S := { s17 with right := setAt s17.right creA none }

theorem step18 : CEMStep ℓ M0 s17 (.release creA 1 5) s18 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 19–21. `R_b` passes the answer to `Rₐ` -/

def Λ5a : LocalView E D := observe k6 2
def s19 : S :=
  { s18 with right := setAt s18.right creB (some ⟨2, 6, 0, Λ5a, 6⟩), issued := fun y => s18.issued y ∨ y = 6 }

theorem step19 : CEMStep ℓ M0 s18 (.acquire creB 2 6) s19 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creB) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ5a_data : Λ5a.data = regEnc false B1 := by decide

def xR6 : RS := withP B1 ((.answer 0 (.ok .notFound)))
def lwR6 : List (LocalStep E D) :=
  [.read e1n 0 (sg nf0), .compute (regEnc false xR6), .compute (regEnc false B2 + sg nf0), .write e1n (regEnc false B2) (sg nf0),
    .compute (regEnc false B2)]
def Λ5b : LocalView E D := lrun Λ5a lwR6
def tR6 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg nf0), .compute 2 (regEnc false xR6), .compute 2 (regEnc false B2 + sg nf0), .write e1n (regEnc false B2) (sg nf0),
    .compute 2 (regEnc false B2)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tR6, k6.J ++ [⟨k6.η, creB, tR6, none⟩], k6.η⟩
def s20 : S := { s19 with k := k7, right := setAt s19.right creB (some ⟨2, 6, 1, Λ5b, 6⟩) }

theorem committable_R6 : LocalExecutionAtCount ℓ 0 Λ5a lwR6 (some Λ5b) :=
  ⟨⟨by simp [lwR6], ⟨(by decide : ownerOf k6.M e1n = some 2), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k6.M e1n = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR6] at h⟩

theorem conforms_6 : (W false).registryProgram I Ty.reg Λ5a lwR6 := by
  refine ⟨⟨B1, by rw [Λ5a_data]; exact regDec_enc false B1, Or.inr ⟨lwR6.take 2, lrun Λ5a (lwR6.take 2), xR6,
    [.channel e1n (sg nf0)], _, B2, [.compute (regEnc false B2)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, e1n, 0, .other, rfl, rfl, rfl, rfl, rfl⟩)))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R6.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR6) ⟨e1n, nf0, rfl⟩
    ⟨e1n, nf0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inl ⟨0, _, (e1n, 0, .other), rfl, rfl, rfl, rfl⟩), rfl⟩))⟩ (.nil _ _)

theorem realized_R6 : Execution ℓ k6.M 2 tR6 (applyPath k6.M tR6) :=
  ⟨by simp [tR6], ⟨⟨by decide, by decide, regEnc false B1, by decide⟩, by decide,
    ⟨regEnc false B1 + sg nf0, by decide, trivial⟩, rfl, ⟨regEnc false xR6, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false B2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creB 2 6 0 lwR6) s20 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tR6) (r := some Λ5b) rfl (by decide) committable_R6
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R6⟩ ⟨creB, realized_R6, by decide, rfl, rfl⟩ ⟨Λ5b, updR_id _, rfl⟩
    (by simp [tR6, PrescribedNames, allocatedName])

def s21 : S := { s20 with right := setAt s20.right creB none }

theorem step21 : CEMStep ℓ M0 s20 (.release creB 2 6) s21 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 22–24. `Rₐ` passes the answer to the client -/

def Λ6a : LocalView E D := observe k7 1
def s22 : S :=
  { s21 with right := setAt s21.right creA (some ⟨1, 7, 0, Λ6a, 7⟩), issued := fun y => s21.issued y ∨ y = 7 }

theorem step22 : CEMStep ℓ M0 s21 (.acquire creA 1 7) s22 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ6a_data : Λ6a.data = regEnc false A3 := by decide

def xR7 : RS := withP A3 ((.answer 0 (.ok .notFound)))
def lwR7 : List (LocalStep E D) :=
  [.read e1p 0 (sg nf0), .compute (regEnc false xR7), .compute (regEnc false A4 + sg nf1), .write e0n (regEnc false A4) (sg nf1),
    .compute (regEnc false A4)]
def Λ6b : LocalView E D := lrun Λ6a lwR7
def tR7 : List (GlobalStep Nat E D) :=
  [.read e1n 0 (sg nf0), .compute 1 (regEnc false xR7), .compute 1 (regEnc false A4 + sg nf1), .write e0n (regEnc false A4) (sg nf1),
    .compute 1 (regEnc false A4)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tR7, k7.J ++ [⟨k7.η, creA, tR7, none⟩], k7.η⟩
def s23 : S := { s22 with k := k8, right := setAt s22.right creA (some ⟨1, 7, 1, Λ6b, 7⟩) }

theorem committable_R7 : LocalExecutionAtCount ℓ 0 Λ6a lwR7 (some Λ6b) :=
  ⟨⟨by simp [lwR7], ⟨(by decide : ownerOf k7.M e1p = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k7.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR7] at h⟩

theorem conforms_7 : (W false).registryProgram I Ty.reg Λ6a lwR7 := by
  refine ⟨⟨A3, by rw [Λ6a_data]; exact regDec_enc false A3, Or.inr ⟨lwR7.take 2, lrun Λ6a (lwR7.take 2), xR7,
    [.channel e1p (sg nf0)], _, A4, [.compute (regEnc false A4)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, e0n, 1, .other, rfl, rfl, rfl, rfl, rfl⟩)))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R7.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR7) ⟨e1p, nf0, rfl⟩
    ⟨e1p, nf0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inl ⟨0, _, (e0n, 1, .other), rfl, rfl, rfl, rfl⟩), rfl⟩))⟩ (.nil _ _)

theorem realized_R7 : Execution ℓ k7.M 1 tR7 (applyPath k7.M tR7) :=
  ⟨by simp [tR7], ⟨⟨by decide, by decide, regEnc false A3, by decide⟩, by decide,
    ⟨regEnc false A3 + sg nf0, by decide, trivial⟩, rfl, ⟨regEnc false xR7, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false A4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step23 : CEMStep ℓ M0 s22 (.commit creA 1 7 0 lwR7) s23 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR7) (r := some Λ6b) rfl (by decide) committable_R7
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R7⟩ ⟨creA, realized_R7, by decide, rfl, rfl⟩ ⟨Λ6b, updR_id _, rfl⟩
    (by simp [tR7, PrescribedNames, allocatedName])

def s24 : S := { s23 with right := setAt s23.right creA none }

theorem step24 : CEMStep ℓ M0 s23 (.release creA 1 7) s24 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 25–27. `R_c` (`Fwd = ⊥`) answers locally although it has budget and a parent -/

def Λ7a : LocalView E D := observe k8 3
def s25 : S :=
  { s24 with right := setAt s24.right creK (some ⟨3, 8, 0, Λ7a, 8⟩), issued := fun y => s24.issued y ∨ y = 8 }

theorem step25 : CEMStep ℓ M0 s24 (.acquire creK 3 8) s25 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide) (executable_of (cre := creK) (by decide) (by decide) rfl)
    (by rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ7a_data : Λ7a.data = regEnc true C0 := by decide

def xR8 : RS := withP C0 ((.resolve e2n 2 .other 2))
def lwR8 : List (LocalStep E D) :=
  [.read e2n 0 (sg q2), .compute (regEnc true xR8), .compute (regEnc true C0 + sg nf2), .write e2n (regEnc true C0) (sg nf2),
    .compute (regEnc true C0)]
def Λ7b : LocalView E D := lrun Λ7a lwR8
def tR8 : List (GlobalStep Nat E D) :=
  [.read e2p 0 (sg q2), .compute 3 (regEnc true xR8), .compute 3 (regEnc true C0 + sg nf2), .write e2n (regEnc true C0) (sg nf2),
    .compute 3 (regEnc true C0)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tR8, k8.J ++ [⟨k8.η, creK, tR8, none⟩], k8.η⟩
def s26 : S := { s25 with k := k9, right := setAt s25.right creK (some ⟨3, 8, 1, Λ7b, 8⟩) }

theorem committable_R8 : LocalExecutionAtCount ℓ 0 Λ7a lwR8 (some Λ7b) :=
  ⟨⟨by simp [lwR8], ⟨(by decide : ownerOf k8.M e2n = some 3), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k8.M e2n = some 3), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR8] at h⟩

theorem conforms_8 : (W true).registryProgram I Ty.iso Λ7a lwR8 := by
  refine ⟨⟨C0, by rw [Λ7a_data]; exact regDec_enc true C0, Or.inr ⟨lwR8.take 2, lrun Λ7a (lwR8.take 2), xR8,
    [.channel e2n (sg q2)], _, C0, [.compute (regEnc true C0)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨e2n, 2, .other, 2, rfl, rfl, rfl, rfl⟩)))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R8.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W true).program I Ty.iso) (x1 := xR8) ⟨e2n, q2, rfl⟩
    ⟨e2n, q2, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨2, (.other, 2), .other, 2, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩ (.nil _ _)

theorem realized_R8 : Execution ℓ k8.M 3 tR8 (applyPath k8.M tR8) :=
  ⟨by simp [tR8], ⟨⟨by decide, by decide, regEnc true C0, by decide⟩, by decide,
    ⟨regEnc true C0 + sg q2, by decide, trivial⟩, rfl, ⟨regEnc true xR8, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc true C0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step26 : CEMStep ℓ M0 s25 (.commit creK 3 8 0 lwR8) s26 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tR8) (r := some Λ7b) rfl (by decide) committable_R8
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R8⟩ ⟨creK, realized_R8, by decide, rfl, rfl⟩ ⟨Λ7b, updR_id _, rfl⟩
    (by simp [tR8, PrescribedNames, allocatedName])

def s27 : S := { s26 with right := setAt s26.right creK none }

theorem step27 : CEMStep ℓ M0 s26 (.release creK 3 8) s27 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### The run conforms: a typed CEM run (S-1) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creA ∨ c = creB ∨ c = creK

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc x0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, x0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (regEnc false A0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.reg, A0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (regEnc false B0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.reg, B0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have h3 : M0.2.lookup 3 = some (regEnc true C0) := by decide
    rw [h3] at hd; cases hd
    exact ⟨.iso, C0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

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

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s27 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := x0) (by rw [Λc0_data]; rfl) (cl_prog client_conforms)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .reg) (st := A0) (by rw [Λ0a_data]; rfl) (reg_prog (b := false) conforms_1)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step8 rfl (τ := .reg) (st := B0) (by rw [Λ1a_data]; rfl) (reg_prog (b := false) conforms_2)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step11 rfl (τ := .reg) (st := A1) (by rw [Λ2a_data]; rfl) (reg_prog (b := false) conforms_3)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step14 rfl (τ := .reg) (st := B1) (by rw [Λ3a_data]; rfl) (reg_prog (b := false) conforms_4)) <|
  .step (conformingStep_of_not_commit step15 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step17 rfl (τ := .reg) (st := A2) (by rw [Λ4a_data]; rfl) (reg_prog (b := false) conforms_5)) <|
  .step (conformingStep_of_not_commit step18 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step20 rfl (τ := .reg) (st := B1) (by rw [Λ5a_data]; rfl) (reg_prog (b := false) conforms_6)) <|
  .step (conformingStep_of_not_commit step21 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step23 rfl (τ := .reg) (st := A3) (by rw [Λ6a_data]; rfl) (reg_prog (b := false) conforms_7)) <|
  .step (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step25 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step26 rfl (τ := .iso) (st := C0) (by rw [Λ7a_data]; rfl) (reg_prog (b := true) conforms_8)) <|
  .single (conformingStep_of_not_commit step27 (fun _ _ _ _ _ h => by cases h))

/-- S-1 on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k9.J).executor b = some c → Conforming c → k9.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k9.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ### The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lwC1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creA 1 1, s4⟩,
   ⟨s4, .commit creA 1 1 0 lwR1, s5⟩,
   ⟨s5, .release creA 1 1, s6⟩,
   ⟨s6, .acquire creB 2 2, s7⟩,
   ⟨s7, .commit creB 2 2 0 lwR2, s8⟩,
   ⟨s8, .release creB 2 2, s9⟩,
   ⟨s9, .acquire creA 1 3, s10⟩,
   ⟨s10, .commit creA 1 3 0 lwR3, s11⟩,
   ⟨s11, .release creA 1 3, s12⟩,
   ⟨s12, .acquire creB 2 4, s13⟩,
   ⟨s13, .commit creB 2 4 0 lwR4, s14⟩,
   ⟨s14, .release creB 2 4, s15⟩,
   ⟨s15, .acquire creA 1 5, s16⟩,
   ⟨s16, .commit creA 1 5 0 lwR5, s17⟩,
   ⟨s17, .release creA 1 5, s18⟩,
   ⟨s18, .acquire creB 2 6, s19⟩,
   ⟨s19, .commit creB 2 6 0 lwR6, s20⟩,
   ⟨s20, .release creB 2 6, s21⟩,
   ⟨s21, .acquire creA 1 7, s22⟩,
   ⟨s22, .commit creA 1 7 0 lwR7, s23⟩,
   ⟨s23, .release creA 1 7, s24⟩,
   ⟨s24, .acquire creK 3 8, s25⟩,
   ⟨s25, .commit creK 3 8 0 lwR8, s26⟩,
   ⟨s26, .release creK 3 8, s27⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22, rfl, step23, rfl, step24, rfl, step25, rfl, step26, rfl, step27, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-- D3.2–D3.5 on the run for `Rₐ` (`StandardRegistryWitness.satisfies_contract_throughout`). -/
theorem registryA_satisfies_contract_throughout : SatisfiedThroughout (fun h => (W false).registry.Contract h) creA tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := tyOf false) coreRun valid_M0 (regDec_enc false)
    (messages false) ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 1 = some (regEnc false A0) := by decide
    have hd' : d = regEnc false A0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨A0, regDec_enc false A0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creA = some ⟨1, 1, 0, Λ0a, 1⟩))
      exact conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s10.right creA = some ⟨1, 3, 0, Λ2a, 3⟩))
      exact conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s16.right creA = some ⟨1, 5, 0, Λ4a, 5⟩))
      exact conforms_5
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s22.right creA = some ⟨1, 7, 0, Λ6a, 7⟩))
      exact conforms_7

/-- The same for `R_b`. -/
theorem registryB_satisfies_contract_throughout : SatisfiedThroughout (fun h => (W false).registry.Contract h) creB tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := tyOf false) coreRun valid_M0 (regDec_enc false)
    (messages false) ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 2 = some (regEnc false B0) := by decide
    have hd' : d = regEnc false B0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨B0, regDec_enc false B0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s7.right creB = some ⟨2, 2, 0, Λ1a, 2⟩))
      exact conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s13.right creB = some ⟨2, 4, 0, Λ3a, 4⟩))
      exact conforms_4
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creB = some ⟨2, 6, 0, Λ5a, 6⟩))
      exact conforms_6

/-- The same for `R_c`, with `Fwd = ⊥`. -/
theorem registryC_satisfies_contract_throughout : SatisfiedThroughout (fun h => (W true).registry.Contract h) creK tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := tyOf true) coreRun valid_M0 (regDec_enc true)
    (messages true) ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 3 = some (regEnc true C0) := by decide
    have hd' : d = regEnc true C0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨C0, regDec_enc true C0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s25.right creK = some ⟨3, 8, 0, Λ7a, 8⟩))
      exact conforms_8

/-! ### Computed on the run, and the consequence of `Fwd = ⊥` -/

/-- Computed: the resolve with budget `3` is forwarded exactly three times around the cycle
    (`Rₐ` with key `0`, `R_b` with key `0`, `Rₐ` with key `1`), each with the budget one less,
    and then answered locally by `R_b`; the answer travels back along the three forwards and
    reaches the client with its own key `1`; at the end no forward is outstanding and nothing
    is in transit on the cycle. -/
theorem cycle_stops : (observe k2 2).incoming e1n = sg fa0 ∧ (observe k3 1).incoming e1p = sg fb0 ∧
    (observe k4 2).incoming e1n = sg fa1 ∧ (observe k5 1).incoming e1p = sg nf1 ∧
    (observe k8 0).incoming e0p = sg nf1 ∧ (observe k8 1).incoming e1p = 0 ∧ (observe k8 2).incoming e1n = 0 ∧
    A4.forwards = [] ∧ B2.forwards = [] := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl⟩

/-- Computed: `R_c`, with `Fwd = ⊥`, answers `notFound` locally although the request has budget
    `2` and `R_c` has the parent `R_b`: nothing is written to its parent end `e₃⁺`. -/
theorem fwd_bot_local : (observe k9 0).incoming e2p = sg nf2 ∧ (observe k9 2).incoming e3n = 0 :=
  ⟨by decide, by decide⟩

/-- `Fwd = ⊥` blocks upstream resolution: at every prefix of the run, no commit of `R_c`'s
    retained history writes a forward (the contract on the run and `no_forward_of_contract`). -/
theorem fwd_bot_never_forwards (t : Nat) (ht : t ≤ tr.length) :
    ∀ cm ∈ retainedHistory creK (tr.take t), ∀ d mo κ' n k', ¬ (W true).registry.ForwardWrite cm d mo κ' n k' :=
  no_forward_of_contract (registryC_satisfies_contract_throughout t ht)

end Cycle

/-! ## Run `Delayed`: an answer to a forward already passed on -/

namespace Delayed

/-- `R₁` (`1`) reaches its upstream, the scripted client `c` (`0`, role `1`), over `e₁` (`R₁`
    holds `e₁⁻`, its RegistryRef); `c` sends requests over `e₀`. -/
def y0 : ClState := ⟨1, 0, []⟩
def y1 : ClState := ⟨1, 1, []⟩
def y2 : ClState := ⟨1, 2, []⟩
def y3 : ClState := ⟨1, 3, []⟩
def y4 : ClState := ⟨1, 4, []⟩
def D0 : RS := { emptyRS with env := some (.endpoint e1n) }
def D1 : RS := { D0 with forwards := [(0, (e0n, 1, .other))], nextKey := 1 }
def D2 : RS := { D0 with nextKey := 1 }
def D3 : RS := { D0 with forwards := [(1, (e0n, 2, .other))], nextKey := 2 }

def M0 : RawState4 Nat E D :=
  ((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 0 1,
    (FinMap.single 0 (clEnc y0)).insert 1 (regEnc false D0))

def creC : ExecutorIdentity Nat := .initial 0
def creR : ExecutorIdentity Nat := .initial 1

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

def dq1 : Msg := .call 1 .other 1
def dq2 : Msg := .call 2 .other 1
def df0 : Msg := .call 0 .other 0
def df1 : Msg := .call 1 .other 0
def nf0 : Msg := .reply 0 (.ok .notFound)
def nf1 : Msg := .reply 1 (.ok .notFound)

/-! ### 1–3. The client writes `call(1, resolve(other, 1))` -/

def Λ0a : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, Λ0a, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ0a_data : Λ0a.data = clEnc y0 := by decide

def lwC1 : List (LocalStep E D) :=
  [.compute (clEnc y0 + total [(e0p, dq1)]), .write e0p (clEnc y0 + total []) (sg dq1), .compute (clEnc y1)]
def Λ0b : LocalView E D := lrun Λ0a lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc y0 + total [(e0p, dq1)]), .write e0p (clEnc y0 + total []) (sg dq1), .compute 0 (clEnc y1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, Λ0b, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 Λ0a lwC1 (some Λ0b) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC1] at h⟩

theorem client_conforms_1 : clP.Translation Λ0a lwC1 :=
  ⟨y0, by rw [Λ0a_data]; rfl, Or.inr ⟨[], Λ0a, y0, [], _, y1, [.compute (clEnc y1)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, y0]⟩, rfl, _, committable_C1.1⟩⟩

theorem realized_C1 : Execution ℓ k0.M 0 tC1 (applyPath k0.M tC1) :=
  ⟨by simp [tC1], ⟨⟨clEnc y0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨clEnc y0 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creC 0 0 0 lwC1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC1) (r := some Λ0b) rfl (by decide) committable_C1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C1⟩ ⟨creC, realized_C1, by decide, rfl, rfl⟩ ⟨Λ0b, updR_id _, rfl⟩
    (by simp [tC1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creC none }

theorem step3 : CEMStep ℓ M0 s2 (.release creC 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 4–6. `R₁` forwards it to its upstream with key `0` -/

def Λ1a : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creR (some ⟨1, 1, 0, Λ1a, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creR 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ1a_data : Λ1a.data = regEnc false D0 := by decide

def xR1 : RS := withP D0 ((.resolve e0n 1 .other 1))
def lwR1 : List (LocalStep E D) :=
  [.read e0n 0 (sg dq1), .compute (regEnc false xR1), .compute (regEnc false D1 + sg df0), .write e1n (regEnc false D1) (sg df0),
    .compute (regEnc false D1)]
def Λ1b : LocalView E D := lrun Λ1a lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg dq1), .compute 1 (regEnc false xR1), .compute 1 (regEnc false D1 + sg df0), .write e1n (regEnc false D1) (sg df0),
    .compute 1 (regEnc false D1)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creR (some ⟨1, 1, 1, Λ1b, 1⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 Λ1a lwR1 (some Λ1b) :=
  ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k1.M e1n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR1] at h⟩

theorem conforms_1 : (W false).registryProgram I Ty.reg Λ1a lwR1 := by
  refine ⟨⟨D0, by rw [Λ1a_data]; exact regDec_enc false D0, Or.inr ⟨lwR1.take 2, lrun Λ1a (lwR1.take 2), xR1,
    [.channel e0n (sg dq1)], _, D1, [.compute (regEnc false D1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, .other, 0, e1n, rfl, rfl, rfl, (by decide : ownerOf k1.M e1n = some 1), ⟨rfl, (by decide : Nm.other ≠ Nm.denied)⟩, rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR1) ⟨e0n, dq1, rfl⟩
    ⟨e0n, dq1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨1, (.other, 1), .other, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩ (.nil _ _)

theorem realized_R1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc false D0, by decide⟩, by decide,
    ⟨regEnc false D0 + sg dq1, by decide, trivial⟩, rfl, ⟨regEnc false xR1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false D1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creR 1 1 0 lwR1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some Λ1b) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R1⟩ ⟨creR, realized_R1, by decide, rfl, rfl⟩ ⟨Λ1b, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName])

def s6 : S := { s5 with right := setAt s5.right creR none }

theorem step6 : CEMStep ℓ M0 s5 (.release creR 1 1) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 7–9. The upstream answers `reply(0, notFound)` -/

def Λ2a : LocalView E D := observe k2 0
def s7 : S :=
  { s6 with right := setAt s6.right creC (some ⟨0, 2, 0, Λ2a, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creC 0 2) s7 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ2a_data : Λ2a.data = clEnc y1 := by decide

def lwC2 : List (LocalStep E D) :=
  [.compute (clEnc y1 + total [(e1p, nf0)]), .write e1p (clEnc y1 + total []) (sg nf0), .compute (clEnc y2)]
def Λ2b : LocalView E D := lrun Λ2a lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc y1 + total [(e1p, nf0)]), .write e1p (clEnc y1 + total []) (sg nf0), .compute 0 (clEnc y2)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tC2, k2.J ++ [⟨k2.η, creC, tC2, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creC (some ⟨0, 2, 1, Λ2b, 2⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 Λ2a lwC2 (some Λ2b) :=
  ⟨⟨by simp [lwC2], trivial, ⟨(by decide : ownerOf k2.M e1p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC2] at h⟩

theorem client_conforms_2 : clP.Translation Λ2a lwC2 :=
  ⟨y1, by rw [Λ2a_data]; rfl, Or.inr ⟨[], Λ2a, y1, [], _, y2, [.compute (clEnc y2)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, y1]⟩, rfl, _, committable_C2.1⟩⟩

theorem realized_C2 : Execution ℓ k2.M 0 tC2 (applyPath k2.M tC2) :=
  ⟨by simp [tC2], ⟨⟨clEnc y1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨clEnc y1 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creC 0 2 0 lwC2) s8 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC2) (r := some Λ2b) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩ ⟨Λ2b, updR_id _, rfl⟩
    (by simp [tC2, PrescribedNames, allocatedName])

def s9 : S := { s8 with right := setAt s8.right creC none }

theorem step9 : CEMStep ℓ M0 s8 (.release creC 0 2) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 10–12. `R₁` passes the answer on to the request with key `1` -/

def Λ3a : LocalView E D := observe k3 1
def s10 : S :=
  { s9 with right := setAt s9.right creR (some ⟨1, 3, 0, Λ3a, 3⟩), issued := fun y => s9.issued y ∨ y = 3 }

theorem step10 : CEMStep ℓ M0 s9 (.acquire creR 1 3) s10 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ3a_data : Λ3a.data = regEnc false D1 := by decide

def xR2 : RS := withP D1 ((.answer 0 (.ok .notFound)))
def lwR2 : List (LocalStep E D) :=
  [.read e1n 0 (sg nf0), .compute (regEnc false xR2), .compute (regEnc false D2 + sg nf1), .write e0n (regEnc false D2) (sg nf1),
    .compute (regEnc false D2)]
def Λ3b : LocalView E D := lrun Λ3a lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg nf0), .compute 1 (regEnc false xR2), .compute 1 (regEnc false D2 + sg nf1), .write e0n (regEnc false D2) (sg nf1),
    .compute 1 (regEnc false D2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tR2, k3.J ++ [⟨k3.η, creR, tR2, none⟩], k3.η⟩
def s11 : S := { s10 with k := k4, right := setAt s10.right creR (some ⟨1, 3, 1, Λ3b, 3⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 0 Λ3a lwR2 (some Λ3b) :=
  ⟨⟨by simp [lwR2], ⟨(by decide : ownerOf k3.M e1n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k3.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR2] at h⟩

theorem conforms_2 : (W false).registryProgram I Ty.reg Λ3a lwR2 := by
  refine ⟨⟨D1, by rw [Λ3a_data]; exact regDec_enc false D1, Or.inr ⟨lwR2.take 2, lrun Λ3a (lwR2.take 2), xR2,
    [.channel e1n (sg nf0)], _, D2, [.compute (regEnc false D2)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, e0n, 1, .other, rfl, rfl, rfl, rfl, rfl⟩)))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR2) ⟨e1n, nf0, rfl⟩
    ⟨e1n, nf0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inl ⟨0, _, (e0n, 1, .other), rfl, rfl, rfl, rfl⟩), rfl⟩))⟩ (.nil _ _)

theorem realized_R2 : Execution ℓ k3.M 1 tR2 (applyPath k3.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, regEnc false D1, by decide⟩, by decide,
    ⟨regEnc false D1 + sg nf0, by decide, trivial⟩, rfl, ⟨regEnc false xR2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false D2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creR 1 3 0 lwR2) s11 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some Λ3b) rfl (by decide) committable_R2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R2⟩ ⟨creR, realized_R2, by decide, rfl, rfl⟩ ⟨Λ3b, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName])

def s12 : S := { s11 with right := setAt s11.right creR none }

theorem step12 : CEMStep ℓ M0 s11 (.release creR 1 3) s12 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 13–15. The upstream answers key `0` again (a delayed answer) -/

def Λ4a : LocalView E D := observe k4 0
def s13 : S :=
  { s12 with right := setAt s12.right creC (some ⟨0, 4, 0, Λ4a, 4⟩), issued := fun y => s12.issued y ∨ y = 4 }

theorem step13 : CEMStep ℓ M0 s12 (.acquire creC 0 4) s13 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ4a_data : Λ4a.data = clEnc y2 := by decide

def lwC3 : List (LocalStep E D) :=
  [.compute (clEnc y2 + total [(e1p, nf0)]), .write e1p (clEnc y2 + total []) (sg nf0), .compute (clEnc y3)]
def Λ4b : LocalView E D := lrun Λ4a lwC3
def tC3 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc y2 + total [(e1p, nf0)]), .write e1p (clEnc y2 + total []) (sg nf0), .compute 0 (clEnc y3)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tC3, k4.J ++ [⟨k4.η, creC, tC3, none⟩], k4.η⟩
def s14 : S := { s13 with k := k5, right := setAt s13.right creC (some ⟨0, 4, 1, Λ4b, 4⟩) }

theorem committable_C3 : LocalExecutionAtCount ℓ 0 Λ4a lwC3 (some Λ4b) :=
  ⟨⟨by simp [lwC3], trivial, ⟨(by decide : ownerOf k4.M e1p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC3] at h⟩

theorem client_conforms_3 : clP.Translation Λ4a lwC3 :=
  ⟨y2, by rw [Λ4a_data]; rfl, Or.inr ⟨[], Λ4a, y2, [], _, y3, [.compute (clEnc y3)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, y2]⟩, rfl, _, committable_C3.1⟩⟩

theorem realized_C3 : Execution ℓ k4.M 0 tC3 (applyPath k4.M tC3) :=
  ⟨by simp [tC3], ⟨⟨clEnc y2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨clEnc y2 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step14 : CEMStep ℓ M0 s13 (.commit creC 0 4 0 lwC3) s14 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC3) (r := some Λ4b) rfl (by decide) committable_C3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C3⟩ ⟨creC, realized_C3, by decide, rfl, rfl⟩ ⟨Λ4b, updR_id _, rfl⟩
    (by simp [tC3, PrescribedNames, allocatedName])

def s15 : S := { s14 with right := setAt s14.right creC none }

theorem step15 : CEMStep ℓ M0 s14 (.release creC 0 4) s15 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 16–18. `R₁` reads the delayed answer and ignores it: key `0` has no forward -/

def Λ5a : LocalView E D := observe k5 1
def s16 : S :=
  { s15 with right := setAt s15.right creR (some ⟨1, 5, 0, Λ5a, 5⟩), issued := fun y => s15.issued y ∨ y = 5 }

theorem step16 : CEMStep ℓ M0 s15 (.acquire creR 1 5) s16 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ5a_data : Λ5a.data = regEnc false D2 := by decide

def xR3 : RS := { D2 with reads := D2.reads + 1 }
def lwR3 : List (LocalStep E D) := [.read e1n 0 (sg nf0), .compute (regEnc false xR3), .compute (regEnc false D2)]
def Λ5b : LocalView E D := lrun Λ5a lwR3
def tR3 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg nf0), .compute 1 (regEnc false xR3), .compute 1 (regEnc false D2)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tR3, k5.J ++ [⟨k5.η, creR, tR3, none⟩], k5.η⟩
def s17 : S := { s16 with k := k6, right := setAt s16.right creR (some ⟨1, 5, 1, Λ5b, 5⟩) }

theorem committable_R3 : LocalExecutionAtCount ℓ 0 Λ5a lwR3 (some Λ5b) :=
  ⟨⟨by simp [lwR3], ⟨(by decide : ownerOf k5.M e1n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwR3] at h⟩

theorem conforms_3 : (W false).registryProgram I Ty.reg Λ5a lwR3 := by
  refine ⟨⟨D2, by rw [Λ5a_data]; exact regDec_enc false D2, Or.inr ⟨lwR3.take 2, lrun Λ5a (lwR3.take 2), xR3,
    [.channel e1n (sg nf0)], [], D2, [.compute (regEnc false D2)], ?_,
    Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R3.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR3) ⟨e1n, nf0, rfl⟩
    ⟨e1n, nf0, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_R3 : Execution ℓ k5.M 1 tR3 (applyPath k5.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, regEnc false D2, by decide⟩, by decide,
    ⟨regEnc false D2 + sg nf0, by decide, trivial⟩, rfl, ⟨regEnc false xR3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step17 : CEMStep ℓ M0 s16 (.commit creR 1 5 0 lwR3) s17 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some Λ5b) rfl (by decide) committable_R3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_R3⟩ ⟨creR, realized_R3, by decide, rfl, rfl⟩ ⟨Λ5b, updR_id _, rfl⟩
    (by simp [tR3, PrescribedNames, allocatedName])

def s18 : S := { s17 with right := setAt s17.right creR none }

theorem step18 : CEMStep ℓ M0 s17 (.release creR 1 5) s18 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 19–21. The client writes `call(2, resolve(other, 1))` -/

def Λ6a : LocalView E D := observe k6 0
def s19 : S :=
  { s18 with right := setAt s18.right creC (some ⟨0, 6, 0, Λ6a, 6⟩), issued := fun y => s18.issued y ∨ y = 6 }

theorem step19 : CEMStep ℓ M0 s18 (.acquire creC 0 6) s19 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ6a_data : Λ6a.data = clEnc y3 := by decide

def lwC4 : List (LocalStep E D) :=
  [.compute (clEnc y3 + total [(e0p, dq2)]), .write e0p (clEnc y3 + total []) (sg dq2), .compute (clEnc y4)]
def Λ6b : LocalView E D := lrun Λ6a lwC4
def tC4 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc y3 + total [(e0p, dq2)]), .write e0p (clEnc y3 + total []) (sg dq2), .compute 0 (clEnc y4)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tC4, k6.J ++ [⟨k6.η, creC, tC4, none⟩], k6.η⟩
def s20 : S := { s19 with k := k7, right := setAt s19.right creC (some ⟨0, 6, 1, Λ6b, 6⟩) }

theorem committable_C4 : LocalExecutionAtCount ℓ 0 Λ6a lwC4 (some Λ6b) :=
  ⟨⟨by simp [lwC4], trivial, ⟨(by decide : ownerOf k6.M e0p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC4] at h⟩

theorem client_conforms_4 : clP.Translation Λ6a lwC4 :=
  ⟨y3, by rw [Λ6a_data]; rfl, Or.inr ⟨[], Λ6a, y3, [], _, y4, [.compute (clEnc y4)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, y3]⟩, rfl, _, committable_C4.1⟩⟩

theorem realized_C4 : Execution ℓ k6.M 0 tC4 (applyPath k6.M tC4) :=
  ⟨by simp [tC4], ⟨⟨clEnc y3, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨clEnc y3 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creC 0 6 0 lwC4) s20 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC4) (r := some Λ6b) rfl (by decide) committable_C4
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C4⟩ ⟨creC, realized_C4, by decide, rfl, rfl⟩ ⟨Λ6b, updR_id _, rfl⟩
    (by simp [tC4, PrescribedNames, allocatedName])

def s21 : S := { s20 with right := setAt s20.right creC none }

theorem step21 : CEMStep ℓ M0 s20 (.release creC 0 6) s21 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 22–24. `R₁` forwards it with the new key `1` -/

def Λ7a : LocalView E D := observe k7 1
def s22 : S :=
  { s21 with right := setAt s21.right creR (some ⟨1, 7, 0, Λ7a, 7⟩), issued := fun y => s21.issued y ∨ y = 7 }

theorem step22 : CEMStep ℓ M0 s21 (.acquire creR 1 7) s22 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ7a_data : Λ7a.data = regEnc false D2 := by decide

def xR4 : RS := withP D2 ((.resolve e0n 2 .other 1))
def lwR4 : List (LocalStep E D) :=
  [.read e0n 0 (sg dq2), .compute (regEnc false xR4), .compute (regEnc false D3 + sg df1), .write e1n (regEnc false D3) (sg df1),
    .compute (regEnc false D3)]
def Λ7b : LocalView E D := lrun Λ7a lwR4
def tR4 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg dq2), .compute 1 (regEnc false xR4), .compute 1 (regEnc false D3 + sg df1), .write e1n (regEnc false D3) (sg df1),
    .compute 1 (regEnc false D3)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tR4, k7.J ++ [⟨k7.η, creR, tR4, none⟩], k7.η⟩
def s23 : S := { s22 with k := k8, right := setAt s22.right creR (some ⟨1, 7, 1, Λ7b, 7⟩) }

theorem committable_R4 : LocalExecutionAtCount ℓ 0 Λ7a lwR4 (some Λ7b) :=
  ⟨⟨by simp [lwR4], ⟨(by decide : ownerOf k7.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k7.M e1n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR4] at h⟩

theorem conforms_4 : (W false).registryProgram I Ty.reg Λ7a lwR4 := by
  refine ⟨⟨D2, by rw [Λ7a_data]; exact regDec_enc false D2, Or.inr ⟨lwR4.take 2, lrun Λ7a (lwR4.take 2), xR4,
    [.channel e0n (sg dq2)], _, D3, [.compute (regEnc false D3)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 2, .other, 0, e1n, rfl, rfl, rfl, (by decide : ownerOf k7.M e1n = some 1), ⟨rfl, (by decide : Nm.other ≠ Nm.denied)⟩, rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R4.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := (W false).program I Ty.reg) (x1 := xR4) ⟨e0n, dq2, rfl⟩
    ⟨e0n, dq2, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨2, (.other, 1), .other, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩ (.nil _ _)

theorem realized_R4 : Execution ℓ k7.M 1 tR4 (applyPath k7.M tR4) :=
  ⟨by simp [tR4], ⟨⟨by decide, by decide, regEnc false D2, by decide⟩, by decide,
    ⟨regEnc false D2 + sg dq2, by decide, trivial⟩, rfl, ⟨regEnc false xR4, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc false D3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step23 : CEMStep ℓ M0 s22 (.commit creR 1 7 0 lwR4) s23 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR4) (r := some Λ7b) rfl (by decide) committable_R4
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R4⟩ ⟨creR, realized_R4, by decide, rfl, rfl⟩ ⟨Λ7b, updR_id _, rfl⟩
    (by simp [tR4, PrescribedNames, allocatedName])

def s24 : S := { s23 with right := setAt s23.right creR none }

theorem step24 : CEMStep ℓ M0 s23 (.release creR 1 7) s24 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### The run conforms: a typed CEM run (S-1) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creR

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc y0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, y0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (regEnc false D0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.reg, D0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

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

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s24 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := y0) (by rw [Λ0a_data]; rfl) (cl_prog client_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .reg) (st := D0) (by rw [Λ1a_data]; rfl) (reg_prog (b := false) conforms_1)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step8 rfl (τ := .cl) (st := y1) (by rw [Λ2a_data]; rfl) (cl_prog client_conforms_2)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step11 rfl (τ := .reg) (st := D1) (by rw [Λ3a_data]; rfl) (reg_prog (b := false) conforms_2)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step14 rfl (τ := .cl) (st := y2) (by rw [Λ4a_data]; rfl) (cl_prog client_conforms_3)) <|
  .step (conformingStep_of_not_commit step15 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step17 rfl (τ := .reg) (st := D2) (by rw [Λ5a_data]; rfl) (reg_prog (b := false) conforms_3)) <|
  .step (conformingStep_of_not_commit step18 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step20 rfl (τ := .cl) (st := y3) (by rw [Λ6a_data]; rfl) (cl_prog client_conforms_4)) <|
  .step (conformingStep_of_not_commit step21 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step23 rfl (τ := .reg) (st := D2) (by rw [Λ7a_data]; rfl) (reg_prog (b := false) conforms_4)) <|
  .single (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h))

/-- S-1 on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k8.J).executor b = some c → Conforming c → k8.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k8.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ### The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lwC1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creR 1 1, s4⟩,
   ⟨s4, .commit creR 1 1 0 lwR1, s5⟩,
   ⟨s5, .release creR 1 1, s6⟩,
   ⟨s6, .acquire creC 0 2, s7⟩,
   ⟨s7, .commit creC 0 2 0 lwC2, s8⟩,
   ⟨s8, .release creC 0 2, s9⟩,
   ⟨s9, .acquire creR 1 3, s10⟩,
   ⟨s10, .commit creR 1 3 0 lwR2, s11⟩,
   ⟨s11, .release creR 1 3, s12⟩,
   ⟨s12, .acquire creC 0 4, s13⟩,
   ⟨s13, .commit creC 0 4 0 lwC3, s14⟩,
   ⟨s14, .release creC 0 4, s15⟩,
   ⟨s15, .acquire creR 1 5, s16⟩,
   ⟨s16, .commit creR 1 5 0 lwR3, s17⟩,
   ⟨s17, .release creR 1 5, s18⟩,
   ⟨s18, .acquire creC 0 6, s19⟩,
   ⟨s19, .commit creC 0 6 0 lwC4, s20⟩,
   ⟨s20, .release creC 0 6, s21⟩,
   ⟨s21, .acquire creR 1 7, s22⟩,
   ⟨s22, .commit creR 1 7 0 lwR4, s23⟩,
   ⟨s23, .release creR 1 7, s24⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22, rfl, step23, rfl, step24, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-- D3.2–D3.5 on the run for `R₁` (`StandardRegistryWitness.satisfies_contract_throughout`): in particular the forward rule with fresh keys and the record `F` across the delayed answer. -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (fun h => (W false).registry.Contract h) creR tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := tyOf false) coreRun valid_M0 (regDec_enc false)
    (messages false) ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 1 = some (regEnc false D0) := by decide
    have hd' : d = regEnc false D0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨D0, regDec_enc false D0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creR = some ⟨1, 1, 0, Λ1a, 1⟩))
      exact conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s10.right creR = some ⟨1, 3, 0, Λ3a, 3⟩))
      exact conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s16.right creR = some ⟨1, 5, 0, Λ5a, 5⟩))
      exact conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s22.right creR = some ⟨1, 7, 0, Λ7a, 7⟩))
      exact conforms_4

/-! ### Computed on the run -/

/-- Computed: the delayed answer to key `0`, which arrives after the first answer was passed
    on, is ignored: `R₁`'s state is unchanged and the client has received exactly one reply. -/
theorem delayed_ignored : k5.M.2.lookup 1 = some (regEnc false D2) ∧ k6.M.2.lookup 1 = some (regEnc false D2) ∧
    (observe k6 0).incoming e0p = sg nf1 := ⟨by decide, by decide, by decide⟩

/-- Computed: the later forward uses the new key `1`; the upstream has received the forwards
    with keys `0` and `1`, and `F` records only the outstanding one. -/
theorem later_forward_new_key : (observe k8 0).incoming e1p = sg df0 + sg df1 ∧ D3.forwards = [(1, (e0n, 2, .other))] :=
  ⟨by decide, rfl⟩

end Delayed

end Entelia.SEL.Runs.Forwarding
