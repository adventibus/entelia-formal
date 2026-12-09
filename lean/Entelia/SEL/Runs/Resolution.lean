/-
  Entelia-SEL — Realization run S5-C, Resolution (revision 5 draft D14; Final Verification)

  The standard registry witness (D3.2–D3.3, `StandardRegistryWitness`) resolving names over a
  parent registry. A concrete CEM instance with two types, both Standard Programs: the
  standard registry, with forwarding policy `Fwd(Λ, ρ, n) ⟺ n ≠ denied`, every resolve
  accepted and no migration (`MigAllow = ⊥`), and a scripted client (a witness choice, not an
  SEL concept) that writes resolve calls and records the replies it reads.

  The initial configuration (a configuration a provisioning reaches; run S5-A shows
  provisioning by configuration): the client `c` (`0`), a registry `R₁` (`1`) with an empty
  table and RegistryRef `Endpoint(e₁⁺)`, a parent registry `R₀` (`2`) with the entry
  `model ↦ e₂⁺` and no environment, and the Model Provider `m` (`3`, a client that never
  runs). Channels: `e₀` (`c` holds `e₀⁺`, `R₁` holds `e₀⁻`), `e₁` (`R₁` holds `e₁⁺`, `R₀`
  holds `e₁⁻`), `e₂` (`R₀` holds `e₂⁺`, `m` holds `e₂⁻`). The run (29 CEM transitions):
  1–3. `c` writes `call(1, resolve(model, 1))` and `call(2, resolve(model, 1))`;
  4–7. `R₁` reads each, finds no entry, and forwards it through `e₁⁺`, with the fresh keys
     `0` and `1` (two outstanding forwards, recorded in `F`);
  8–11. `R₀` reads the forward with key `1` first and answers it with a fresh binding (a dup
     across `e₂⁺`, the new end moved over `e₁⁻`), then the forward with key `0`;
  12–15. `R₁` reads the answer for key `1` first and passes the binding on to the request
     with key `2`, then the answer for key `0` to the request with key `1`: the answers
     arrive in the order opposite to the forwards, and each request gets its own binding;
  16–18. `c` reads both replies and writes `call(3, resolve(denied, 1))`,
     `call(4, resolve(model, 0))` and `call(5, resolve(other, 1))`;
  19–23. `R₁` refuses `denied` (not forwarded, `Fwd` denies it), answers `model` with budget
     `0` locally (`notFound`, no forward), and forwards `other` with the new key `2`;
  24–26. `R₀` answers `notFound` for `other`;
  27–29. `R₁` passes `notFound` on to the request with key `5`.

  Computed on the run: `outstanding_forwards`, `own_bindings`, `bindings_connect_model`,
  `denied_refused`, `budget_zero_local`, `later_forward_new_key`, `other_not_found`.
  Applications of the general theorems: P-1 (`programs`), S-1 (`typed_run`), and the standard
  registry contract for both registries on their retained histories at every prefix of the
  run (`registry_satisfies_contract_throughout`, `parent_satisfies_contract_throughout`).

  The other S5-C cases (a cyclic parent graph, `Fwd = ⊥`, a delayed answer) are in
  `Forwarding.lean`.
-/

import Entelia.SEL.Witness.StandardRegistry

namespace Entelia.SEL.Runs.Resolution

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
  | .cl, x => x.k = 0 ∧ x.got = []
  | .reg, x => regInit x

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The registry and the client -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e2 : E := .initial 2
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩

/-- The resolve protocol: `call(κ, resolve(n, k))` and `reply(κ, out)`. -/
def protocol : Call.Protocol Msg Nat (Nm × Nat) (Resolution E) where
  call
    | .call κ n k => some (κ, (n, k))
    | _ => none
  reply
    | .reply κ out => some (κ, out)
    | _ => none

/-- The standard registry: every resolve accepted, `Fwd(Λ, ρ, n) ⟺ n ≠ denied`, no
    migration, no Core service request (register, unregister, lookup), forward keys `κ'ᵢ = i`. -/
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
  fwd _ _ n := n ≠ .denied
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

def clEnc (x : ClState) : D := sg (.cl x)

/-- The sum of single messages. -/
def total : List Msg → D
  | [] => 0
  | μ :: r => sg μ + total r

/-- Write the messages `μs` through `e₀⁺`, one write each, leaving `d`. -/
def writeEach (d : D) : List Msg → List (LocalStep E D)
  | [] => []
  | μ :: r => .write e0p (d + total r) (sg μ) :: writeEach d r

def writes (d : D) (μs : List Msg) : List (LocalStep E D) := .compute (d + total μs) :: writeEach d μs

/-- The client's script: two resolves of `model`, then `denied`, `model` with budget `0`, and
    `other`. -/
def script : Nat → List Msg
  | 0 => [.call 1 .model 1, .call 2 .model 1]
  | 1 => [.call 3 .denied 1, .call 4 .model 0, .call 5 .other 1]
  | _ => []

/-- The client records every reply it reads. -/
def ClState.record (x : ClState) : Msg → ClState
  | .reply κ out => ⟨x.k, (κ, out) :: x.got⟩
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
  T _ x o x' := script x.k ≠ [] ∧ x' = ⟨x.k + 1, x.got⟩ ∧ o = writes (clEnc x) (script x.k)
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
    have : ∀ d (μs : List Msg), LocalStep.spawn v e σ ∉ writeEach d μs := by
      intro d μs; induction μs with
      | nil => simp [writeEach]
      | cons μ r ih => simp [writeEach, ih]
    simp [writes] at hs
    exact (this _ _ hs).elim
  no_read := by
    rintro _ x o _ p u v ⟨_, _, rfl⟩ hs
    have : ∀ d (μs : List Msg), LocalStep.read p u v ∉ writeEach d μs := by
      intro d μs; induction μs with
      | nil => simp [writeEach]
      | cons μ r ih => simp [writeEach, ih]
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

def c0 : ClState := ⟨0, []⟩
/-- `R₁`: an empty table, RegistryRef `Endpoint(e₁⁺)`. -/
def a0 : RS := { emptyRS with env := some (.endpoint e1p) }
/-- `R₀`: the entry `model ↦ e₂⁺`. -/
def b0 : RS := { emptyRS with table := [(.model, e2p)], descriptions := [(.model, ())] }

def M0 : RawState4 Nat E D :=
  (((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 1 2).addChannelOrient .pos e2 2 3,
    (((FinMap.single 0 (clEnc c0)).insert 1 (regEnc a0)).insert 2 (regEnc b0)).insert 3 (clEnc c0))

def creC : ExecutorIdentity Nat := .initial 0
def creR1 : ExecutorIdentity Nat := .initial 1
def creR0 : ExecutorIdentity Nat := .initial 2

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e2 ∨ c = e1 ∨ c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl | rfl <;> cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e2 ∨ c = e1 ∨ c = e0
  · rcases hc with rfl | rfl | rfl <;> cases sg <;> rfl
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

def q1 : Msg := .call 1 .model 1
def q2 : Msg := .call 2 .model 1
def q3 : Msg := .call 3 .denied 1
def q4 : Msg := .call 4 .model 0
def q5 : Msg := .call 5 .other 1
def f0 : Msg := .call 0 .model 0
def f1 : Msg := .call 1 .model 0
def f2 : Msg := .call 2 .other 0

/-- The bindings: canonical names `(2, 0, 3)` and `(2, 1, 3)` of `R₀`'s dups under right `2`. -/
def g1 : E := .allocated 2 0 3
def g2 : E := .allocated 2 1 3
def g1p : Endpoint E := ⟨g1, .pos⟩
def g2p : Endpoint E := ⟨g2, .pos⟩

def rep1 : Msg := .reply 1 (.ok (.bound g1p))
def rep0 : Msg := .reply 0 (.ok (.bound g2p))
def o2 : Msg := .reply 2 (.ok (.bound g1p))
def o1 : Msg := .reply 1 (.ok (.bound g2p))
def o3 : Msg := .reply 3 (.ok .refused)
def o4 : Msg := .reply 4 (.ok .notFound)
def rep2 : Msg := .reply 2 (.ok .notFound)
def o5 : Msg := .reply 5 (.ok .notFound)

def a1 : RS := { a0 with forwards := [(0, (e0n, 1, .model))], nextKey := 1 }
def a2 : RS := { a0 with forwards := [(1, (e0n, 2, .model)), (0, (e0n, 1, .model))], nextKey := 2 }
def a3 : RS := { a0 with forwards := [(0, (e0n, 1, .model))], nextKey := 2 }
def a4 : RS := { a0 with nextKey := 2 }
def a5 : RS := { a0 with forwards := [(2, (e0n, 5, .other))], nextKey := 3 }
def a6 : RS := { a0 with nextKey := 3 }

def c1 : ClState := ⟨1, []⟩
def c1a : ClState := ⟨1, [(2, .ok (.bound g1p))]⟩
def c1b : ClState := ⟨1, [(1, .ok (.bound g2p)), (2, .ok (.bound g1p))]⟩
def c2 : ClState := ⟨2, [(1, .ok (.bound g2p)), (2, .ok (.bound g1p))]⟩

/-! ## 1–3. The client writes two resolves of `model` -/

def ΛC0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, ΛC0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC0_data : ΛC0.data = clEnc c0 := by decide

def lwC1 : List (LocalStep E D) :=
  [.compute (clEnc c0 + total [q1, q2]), .write e0p (clEnc c0 + total [q2]) (sg q1),
    .write e0p (clEnc c0 + total []) (sg q2), .compute (clEnc c1)]
def ΛC1 : LocalView E D := lrun ΛC0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c0 + total [q1, q2]), .write e0p (clEnc c0 + total [q2]) (sg q1),
    .write e0p (clEnc c0 + total []) (sg q2), .compute 0 (clEnc c1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, ΛC1, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 ΛC0 lwC1 (some ΛC1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), by decide⟩,
    ⟨(by decide : ownerOf k0.M e0p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC1] at h⟩

theorem client_conforms_1 : clP.Translation ΛC0 lwC1 :=
  ⟨c0, by rw [ΛC0_data]; rfl, Or.inr ⟨[], ΛC0, c0, [], _, c1, [.compute (clEnc c1)], .nil _ _,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, c0, c1b]⟩, rfl, _, committable_C1.1⟩⟩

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

/-! ## 4–7. `R₁` forwards both, with fresh keys `0` and `1` -/

def ΛR0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creR1 (some ⟨1, 1, 0, ΛR0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creR1 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR1) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR0_data : ΛR0.data = regEnc a0 := by decide

def xa1 : RS := withP a0 (.resolve e0n 1 .model 1)
def lwR1 : List (LocalStep E D) :=
  [.read e0n (sg q2) (sg q1), .compute (regEnc xa1), .compute (regEnc a1 + sg f0), .write e1p (regEnc a1) (sg f0),
    .compute (regEnc a1)]
def ΛR1 : LocalView E D := lrun ΛR0 lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read e0p (sg q2) (sg q1), .compute 1 (regEnc xa1), .compute 1 (regEnc a1 + sg f0), .write e1p (regEnc a1) (sg f0),
    .compute 1 (regEnc a1)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR1, tR1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creR1 (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) :=
  ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k1.M e1p = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR1] at h⟩

theorem registry_conforms_1 : W.registryProgram I Ty.reg ΛR0 lwR1 := by
  refine ⟨⟨a0, by rw [ΛR0_data]; exact regDec_enc a0, Or.inr ⟨lwR1.take 2, lrun ΛR0 (lwR1.take 2), xa1,
    [.channel e0n (sg q1)], _, a1, [.compute (regEnc a1)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, .model, 0, e1p, rfl, rfl, rfl,
      (by decide : ownerOf k1.M e1p = some 1), (by decide : Nm.model ≠ Nm.denied), rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa1) ⟨e0n, q1, rfl⟩
    ⟨e0n, q1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨1, (.model, 1), .model, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc a0, by decide⟩, by decide,
    ⟨regEnc a0 + sg q1, by decide, trivial⟩, rfl, ⟨regEnc xa1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc a1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creR1 1 1 0 lwR1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R1⟩ ⟨creR1, realized_R1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName])

def xa2 : RS := withP a1 (.resolve e0n 2 .model 1)
def lwR2 : List (LocalStep E D) :=
  [.read e0n 0 (sg q2), .compute (regEnc xa2), .compute (regEnc a2 + sg f1), .write e1p (regEnc a2) (sg f1),
    .compute (regEnc a2)]
def ΛR2 : LocalView E D := lrun ΛR1 lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg q2), .compute 1 (regEnc xa2), .compute 1 (regEnc a2 + sg f1), .write e1p (regEnc a2) (sg f1),
    .compute 1 (regEnc a2)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR2, k2.J ++ [⟨k2.η, creR1, tR2, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creR1 (some ⟨1, 1, 2, ΛR2, 1⟩) }

theorem ΛR1_data : ΛR1.data = regEnc a1 := rfl

theorem committable_R2 : LocalExecutionAtCount ℓ 1 ΛR1 lwR2 (some ΛR2) :=
  ⟨⟨by simp [lwR2], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k1.M e1p = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR2] at h⟩

theorem registry_conforms_2 : W.registryProgram I Ty.reg ΛR1 lwR2 := by
  refine ⟨⟨a1, by rw [ΛR1_data]; exact regDec_enc a1, Or.inr ⟨lwR2.take 2, lrun ΛR1 (lwR2.take 2), xa2,
    [.channel e0n (sg q2)], _, a2, [.compute (regEnc a2)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 2, .model, 0, e1p, rfl, rfl, rfl,
      (by decide : ownerOf k1.M e1p = some 1), (by decide : Nm.model ≠ Nm.denied), rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa2) ⟨e0n, q2, rfl⟩
    ⟨e0n, q2, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨2, (.model, 1), .model, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R2 : Execution ℓ k2.M 1 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, regEnc a1, by decide⟩, by decide,
    ⟨regEnc a1 + sg q2, by decide, trivial⟩, rfl, ⟨regEnc xa2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc a2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creR1 1 1 1 lwR2) s6 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) committable_R2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R2⟩ ⟨creR1, realized_R2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName])

def s7 : S := { s6 with right := setAt s6.right creR1 none }

theorem step7 : CEMStep ℓ M0 s6 (.release creR1 1 1) s7 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: two forwards are outstanding, with distinct keys, each recorded in `F` with its
    requester's key. -/
theorem outstanding_forwards : k3.M.2.lookup 1 = some (regEnc a2) ∧
    a2.forwards = [(1, (e0n, 2, .model)), (0, (e0n, 1, .model))] ∧ (observe k3 2).incoming e1n = sg f0 + sg f1 :=
  ⟨by decide, rfl, by decide⟩

/-! ## 8–11. `R₀` answers the forward with key `1`, then the one with key `0` -/

def ΛP0 : LocalView E D := observe k3 2
def s8 : S :=
  { s7 with right := setAt s7.right creR0 (some ⟨2, 2, 0, ΛP0, 3⟩), issued := fun y => s7.issued y ∨ y = 2 }

theorem step8 : CEMStep ℓ M0 s7 (.acquire creR0 2 2) s8 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creR0) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛP0_data : ΛP0.data = regEnc b0 := by decide

theorem fresh_entry (g : Endpoint E) (hg : g ≠ e2p) : ∀ n', entryOf n' b0.table ≠ some g := by
  intro n'; cases n' <;> simp [b0, emptyRS, entryOf] <;> exact fun h => hg h.symm

def xb1 : RS := withP b0 (.resolve e1n 1 .model 0)
def lwP1 : List (LocalStep E D) :=
  [.read e1n (sg f0) (sg f1), .compute (regEnc xb1), .duplicate e2p g1 .pos, .transfer g1p e1n,
    .compute (regEnc b0 + sg rep1), .write e1n (regEnc b0) (sg rep1), .compute (regEnc b0)]
def ΛP1 : LocalView E D := lrun ΛP0 lwP1
def tP1 : List (GlobalStep Nat E D) :=
  [.read e1p (sg f0) (sg f1), .compute 2 (regEnc xb1), .duplicate 2 3 e2p g1 .pos, .transfer g1p e1n 1,
    .compute 2 (regEnc b0 + sg rep1), .write e1n (regEnc b0) (sg rep1), .compute 2 (regEnc b0)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tP1, k3.J ++ [⟨k3.η, creR0, tP1, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creR0 (some ⟨2, 2, 1, ΛP1, 3⟩) }

theorem committable_P1 : LocalExecutionAtCount ℓ 0 ΛP0 lwP1 (some ΛP1) := by
  refine ⟨⟨by simp [lwP1], ⟨(by decide : ownerOf k3.M e1n = some 2), by decide⟩, trivial,
    ⟨(by decide : ownerOf k3.M e2p = some 2), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k3.M e1n = some 2))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k3.M e1n = some 2)), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwP1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

theorem parent_conforms_1 : W.registryProgram I Ty.reg ΛP0 lwP1 := by
  refine ⟨⟨b0, by rw [ΛP0_data]; exact regDec_enc b0, Or.inr ⟨lwP1.take 2, lrun ΛP0 (lwP1.take 2), xb1,
    [.channel e1n (sg f1)], _, b0, [.compute (regEnc b0)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inl ⟨e1n, 1, .model, 0, e2p, g1, .pos, rfl, rfl, by decide,
      fresh_entry g1p (by decide), by decide, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_P1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xb1) ⟨e1n, f1, rfl⟩
    ⟨e1n, f1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨1, (.model, 0), .model, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_P1 : Execution ℓ k3.M 2 tP1 (applyPath k3.M tP1) :=
  ⟨by simp [tP1], ⟨⟨by decide, by decide, regEnc b0, by decide⟩, by decide,
    ⟨regEnc b0 + sg f1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xb1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc b0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creR0 2 2 0 lwP1) s9 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP1) (r := some ΛP1) rfl (by decide) committable_P1
    ⟨⟨rfl, rfl, 3, g1, rfl, 1, rfl, rfl, rfl, rfl, (setAt_id_self g1).symm⟩, realized_P1⟩
    ⟨creR0, realized_P1, by decide, rfl, rfl⟩ ⟨ΛP1, updR_id _, rfl⟩
    (by simp [tP1, PrescribedNames, allocatedName, g1])

theorem ΛP1_data : ΛP1.data = regEnc b0 := rfl

def xb2 : RS := withP b0 (.resolve e1n 0 .model 0)
def lwP2 : List (LocalStep E D) :=
  [.read e1n 0 (sg f0), .compute (regEnc xb2), .duplicate e2p g2 .pos, .transfer g2p e1n,
    .compute (regEnc b0 + sg rep0), .write e1n (regEnc b0) (sg rep0), .compute (regEnc b0)]
def ΛP2 : LocalView E D := lrun ΛP1 lwP2
def tP2 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg f0), .compute 2 (regEnc xb2), .duplicate 2 3 e2p g2 .pos, .transfer g2p e1n 1,
    .compute 2 (regEnc b0 + sg rep0), .write e1n (regEnc b0) (sg rep0), .compute 2 (regEnc b0)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tP2, k4.J ++ [⟨k4.η, creR0, tP2, none⟩], k4.η⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right creR0 (some ⟨2, 2, 2, ΛP2, 3⟩) }

theorem P1_owned_e1n : ΛP1.owned e1n := ⟨Or.inl (Or.inl (by decide : ownerOf k3.M e1n = some 2)), Or.inl (by decide)⟩
theorem P1_owned_e2p : ΛP1.owned e2p := ⟨Or.inl (Or.inl (by decide : ownerOf k3.M e2p = some 2)), Or.inl (by decide)⟩

theorem P1_unknown_g2 : ∀ s, ¬ ΛP1.owned ⟨g2, s⟩ := by
  rintro s ⟨(h | h) | ⟨h, -⟩, -⟩
  · change ownerOf k3.M ⟨g2, s⟩ = some 2 at h
    cases s <;> revert h <;> decide
  all_goals cases s <;> revert h <;> decide

theorem committable_P2 : LocalExecutionAtCount ℓ 1 ΛP1 lwP2 (some ΛP2) := by
  refine ⟨⟨by simp [lwP2], ⟨P1_owned_e1n, by decide⟩, trivial,
    ⟨P1_owned_e2p, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl P1_owned_e1n)⟩, trivial,
    ⟨⟨Or.inl (Or.inl P1_owned_e1n), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩, fun h => by simp [lwP2] at h⟩
  rintro ⟨s, h⟩
  exact P1_unknown_g2 s h

theorem parent_conforms_2 : W.registryProgram I Ty.reg ΛP1 lwP2 := by
  refine ⟨⟨b0, by rw [ΛP1_data]; exact regDec_enc b0, Or.inr ⟨lwP2.take 2, lrun ΛP1 (lwP2.take 2), xb2,
    [.channel e1n (sg f0)], _, b0, [.compute (regEnc b0)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inl ⟨e1n, 0, .model, 0, e2p, g2, .pos, rfl, rfl, by decide,
      fresh_entry g2p (by decide), by decide, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_P2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xb2) ⟨e1n, f0, rfl⟩
    ⟨e1n, f0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨0, (.model, 0), .model, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_P2 : Execution ℓ k4.M 2 tP2 (applyPath k4.M tP2) :=
  ⟨by simp [tP2], ⟨⟨by decide, by decide, regEnc b0, by decide⟩, by decide,
    ⟨regEnc b0 + sg f0, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xb2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc b0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CEMStep ℓ M0 s9 (.commit creR0 2 2 1 lwP2) s10 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP2) (r := some ΛP2) rfl (by decide) committable_P2
    ⟨⟨rfl, rfl, 3, g2, rfl, 1, rfl, rfl, rfl, rfl, (setAt_id_self g2).symm⟩, realized_P2⟩
    ⟨creR0, realized_P2, by decide, rfl, rfl⟩ ⟨ΛP2, updR_id _, rfl⟩
    (by simp [tP2, PrescribedNames, allocatedName, g2])

def s11 : S := { s10 with right := setAt s10.right creR0 none }

theorem step11 : CEMStep ℓ M0 s10 (.release creR0 2 2) s11 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 12–15. `R₁` passes the bindings on, in the order the answers arrived -/

def ΛR3 : LocalView E D := observe k5 1
def s12 : S :=
  { s11 with right := setAt s11.right creR1 (some ⟨1, 3, 0, ΛR3, 5⟩), issued := fun y => s11.issued y ∨ y = 3 }

theorem step12 : CEMStep ℓ M0 s11 (.acquire creR1 1 3) s12 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR1) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR3_data : ΛR3.data = regEnc a2 := by decide

theorem fresh_a (x : RS) (hx : x.table = []) (g : Endpoint E) : ∀ n', entryOf n' x.table ≠ some g := by
  intro n'; rw [hx]; simp [entryOf]

def xa3 : RS := withP a2 (.answer 1 (.ok (.bound g1p)))
def lwR3 : List (LocalStep E D) :=
  [.read e1p (sg rep0) (sg rep1), .compute (regEnc xa3), .transfer g1p e0n,
    .compute (regEnc a3 + sg o2), .write e0n (regEnc a3) (sg o2), .compute (regEnc a3)]
def ΛR4 : LocalView E D := lrun ΛR3 lwR3
def tR3 : List (GlobalStep Nat E D) :=
  [.read e1n (sg rep0) (sg rep1), .compute 1 (regEnc xa3), .transfer g1p e0n 0,
    .compute 1 (regEnc a3 + sg o2), .write e0n (regEnc a3) (sg o2), .compute 1 (regEnc a3)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tR3, k5.J ++ [⟨k5.η, creR1, tR3, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creR1 (some ⟨1, 3, 1, ΛR4, 5⟩) }

theorem committable_R3 : LocalExecutionAtCount ℓ 0 ΛR3 lwR3 (some ΛR4) :=
  ⟨⟨by simp [lwR3], ⟨(by decide : ownerOf k5.M e1p = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k5.M g1p = some 1), (by decide : ownerOf k5.M e0n = some 1)⟩, trivial,
    ⟨⟨(by decide : ownerOf k5.M e0n = some 1), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR3] at h⟩

theorem registry_conforms_3 : W.registryProgram I Ty.reg ΛR3 lwR3 := by
  refine ⟨⟨a2, by rw [ΛR3_data]; exact regDec_enc a2, Or.inr ⟨lwR3.take 2, lrun ΛR3 (lwR3.take 2), xa3,
    [.channel e1p (sg rep1)], _, a3, [.compute (regEnc a3)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, g1p, e0n, 2, .model, rfl, rfl,
      by decide, fresh_a xa3 rfl g1p, by decide, rfl, rfl⟩))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R3.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa3) ⟨e1p, rep1, rfl⟩
    ⟨e1p, rep1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inl ⟨1, _, (e0n, 2, .model), rfl, rfl, rfl, rfl⟩), rfl⟩))⟩
    (.nil _ _)

theorem realized_R3 : Execution ℓ k5.M 1 tR3 (applyPath k5.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, regEnc a2, by decide⟩, by decide,
    ⟨regEnc a2 + sg rep1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xa3, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc a3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creR1 1 3 0 lwR3) s13 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR4) rfl (by decide) committable_R3
    ⟨⟨rfl, rfl, 0, rfl, rfl, rfl, rfl, rfl⟩, realized_R3⟩
    ⟨creR1, realized_R3, by decide, rfl, rfl⟩ ⟨ΛR4, updR_id _, rfl⟩
    (by simp [tR3, PrescribedNames, allocatedName])

theorem ΛR4_data : ΛR4.data = regEnc a3 := rfl

theorem R4_owned (r : Endpoint E) (h : ownerOf k5.M r = some 1) (hr : r ≠ g1p) : ΛR4.owned r := ⟨h, Or.inl hr⟩

def xa4 : RS := withP a3 (.answer 0 (.ok (.bound g2p)))
def lwR4 : List (LocalStep E D) :=
  [.read e1p 0 (sg rep0), .compute (regEnc xa4), .transfer g2p e0n,
    .compute (regEnc a4 + sg o1), .write e0n (regEnc a4) (sg o1), .compute (regEnc a4)]
def ΛR5 : LocalView E D := lrun ΛR4 lwR4
def tR4 : List (GlobalStep Nat E D) :=
  [.read e1n 0 (sg rep0), .compute 1 (regEnc xa4), .transfer g2p e0n 0,
    .compute 1 (regEnc a4 + sg o1), .write e0n (regEnc a4) (sg o1), .compute 1 (regEnc a4)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tR4, k6.J ++ [⟨k6.η, creR1, tR4, none⟩], k6.η⟩
def s14 : S := { s13 with k := k7, right := setAt s13.right creR1 (some ⟨1, 3, 2, ΛR5, 5⟩) }

theorem committable_R4 : LocalExecutionAtCount ℓ 1 ΛR4 lwR4 (some ΛR5) :=
  ⟨⟨by simp [lwR4], ⟨R4_owned e1p (by decide) (by decide), by decide⟩, trivial,
    ⟨R4_owned g2p (by decide) (by decide), R4_owned e0n (by decide) (by decide)⟩, trivial,
    ⟨⟨R4_owned e0n (by decide) (by decide), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR4] at h⟩

theorem registry_conforms_4 : W.registryProgram I Ty.reg ΛR4 lwR4 := by
  refine ⟨⟨a3, by rw [ΛR4_data]; exact regDec_enc a3, Or.inr ⟨lwR4.take 2, lrun ΛR4 (lwR4.take 2), xa4,
    [.channel e1p (sg rep0)], _, a4, [.compute (regEnc a4)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, g2p, e0n, 1, .model, rfl, rfl,
      by decide, fresh_a xa4 rfl g2p, by decide, rfl, rfl⟩))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R4.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa4) ⟨e1p, rep0, rfl⟩
    ⟨e1p, rep0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inl ⟨0, _, (e0n, 1, .model), rfl, rfl, rfl, rfl⟩), rfl⟩))⟩
    (.nil _ _)

theorem realized_R4 : Execution ℓ k6.M 1 tR4 (applyPath k6.M tR4) :=
  ⟨by simp [tR4], ⟨⟨by decide, by decide, regEnc a3, by decide⟩, by decide,
    ⟨regEnc a3 + sg rep0, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xa4, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc a4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step14 : CEMStep ℓ M0 s13 (.commit creR1 1 3 1 lwR4) s14 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR4) (r := some ΛR5) rfl (by decide) committable_R4
    ⟨⟨rfl, rfl, 0, rfl, rfl, rfl, rfl, rfl⟩, realized_R4⟩
    ⟨creR1, realized_R4, by decide, rfl, rfl⟩ ⟨ΛR5, updR_id _, rfl⟩
    (by simp [tR4, PrescribedNames, allocatedName])

def s15 : S := { s14 with right := setAt s14.right creR1 none }

theorem step15 : CEMStep ℓ M0 s14 (.release creR1 1 3) s15 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: each request got its own binding, through distinct channels: the request with
    key `2` (answered first) `g₁⁺`, the request with key `1` `g₂⁺`; both are now held by the
    client, and `R₁` has no outstanding forward. -/
theorem own_bindings : (observe k7 0).incoming e0p = sg o2 + sg o1 ∧ g1 ≠ g2 ∧
    ownerOf k7.M g1p = some 0 ∧ ownerOf k7.M g2p = some 0 ∧ a4.forwards = [] :=
  ⟨by decide, by decide, by decide, by decide, rfl⟩

/-- Computed: both bindings connect the client to the Model Provider `m`, which holds their
    other ends. -/
theorem bindings_connect_model : ownerOf k7.M ⟨g1, .neg⟩ = some 3 ∧ ownerOf k7.M ⟨g2, .neg⟩ = some 3 :=
  ⟨by decide, by decide⟩

/-! ## 16–18. The client reads both bindings and writes three more resolves -/

def ΛC2 : LocalView E D := observe k7 0
def s16 : S :=
  { s15 with right := setAt s15.right creC (some ⟨0, 4, 0, ΛC2, 7⟩), issued := fun y => s15.issued y ∨ y = 4 }

theorem step16 : CEMStep ℓ M0 s15 (.acquire creC 0 4) s16 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC2_data : ΛC2.data = clEnc c1 := by decide

def lwC2 : List (LocalStep E D) :=
  [.read e0p (sg o1) (sg o2), .compute (clEnc c1a), .read e0p 0 (sg o1), .compute (clEnc c1b),
    .compute (clEnc c1b + total [q3, q4, q5]), .write e0p (clEnc c1b + total [q4, q5]) (sg q3),
    .write e0p (clEnc c1b + total [q5]) (sg q4), .write e0p (clEnc c1b + total []) (sg q5), .compute (clEnc c2)]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.read e0n (sg o1) (sg o2), .compute 0 (clEnc c1a), .read e0n 0 (sg o1), .compute 0 (clEnc c1b),
    .compute 0 (clEnc c1b + total [q3, q4, q5]), .write e0p (clEnc c1b + total [q4, q5]) (sg q3),
    .write e0p (clEnc c1b + total [q5]) (sg q4), .write e0p (clEnc c1b + total []) (sg q5), .compute 0 (clEnc c2)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tC2, k7.J ++ [⟨k7.η, creC, tC2, none⟩], k7.η⟩
def s17 : S := { s16 with k := k8, right := setAt s16.right creC (some ⟨0, 4, 1, ΛC3, 7⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], ⟨(by decide : ownerOf k7.M e0p = some 0), by decide⟩, trivial,
    ⟨(by decide : ownerOf k7.M e0p = some 0), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k7.M e0p = some 0), by decide⟩, ⟨(by decide : ownerOf k7.M e0p = some 0), by decide⟩,
    ⟨(by decide : ownerOf k7.M e0p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC2] at h⟩

theorem client_conforms_2 : clP.Translation ΛC2 lwC2 := by
  refine ⟨c1, by rw [ΛC2_data]; rfl, Or.inr ⟨lwC2.take 4, lrun ΛC2 (lwC2.take 4), c1b,
    [.channel e0p (sg o2), .channel e0p (sg o1)], _, c2, [.compute (clEnc c2)], ?_,
    Or.inr ⟨by decide, rfl, rfl⟩, Or.inl ⟨rfl, by simp [writes, writeEach, script, c1b]⟩, rfl, _,
    committable_C2.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := c1a) ⟨e0p, o2, rfl⟩ ⟨e0p, o2, rfl, rfl⟩
    (StandardProgram.Intake.channel (P := clP) (x1 := c1b) ⟨e0p, o1, rfl⟩ ⟨e0p, o1, rfl, rfl⟩ (.nil _ _))

theorem realized_C2 : Execution ℓ k7.M 0 tC2 (applyPath k7.M tC2) :=
  ⟨by simp [tC2], ⟨⟨by decide, by decide, clEnc c1, by decide⟩, by decide,
    ⟨clEnc c1 + sg o2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, clEnc c1a, by decide⟩, by decide,
    ⟨clEnc c1a + sg o1, by decide, trivial⟩, rfl,
    ⟨clEnc c1b, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c1b + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step17 : CEMStep ℓ M0 s16 (.commit creC 0 4 0 lwC2) s17 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩
    ⟨ΛC3, updR_id _, rfl⟩ (by simp [tC2, PrescribedNames, allocatedName])

def s18 : S := { s17 with right := setAt s17.right creC none }

theorem step18 : CEMStep ℓ M0 s17 (.release creC 0 4) s18 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 19–23. `R₁`: `denied` refused, `model` with budget `0` answered locally, `other`
    forwarded with the new key `2` -/

def ΛR6 : LocalView E D := observe k8 1
def s19 : S :=
  { s18 with right := setAt s18.right creR1 (some ⟨1, 5, 0, ΛR6, 8⟩), issued := fun y => s18.issued y ∨ y = 5 }

theorem step19 : CEMStep ℓ M0 s18 (.acquire creR1 1 5) s19 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR1) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR6_data : ΛR6.data = regEnc a4 := by decide

def xa5 : RS := withP a4 (.resolve e0n 3 .denied 1)
def lwR5 : List (LocalStep E D) :=
  [.read e0n (sg q4 + (sg q5 + 0)) (sg q3), .compute (regEnc xa5), .compute (regEnc a4 + sg o3),
    .write e0n (regEnc a4) (sg o3), .compute (regEnc a4)]
def ΛR7 : LocalView E D := lrun ΛR6 lwR5
def tR5 : List (GlobalStep Nat E D) :=
  [.read e0p (sg q4 + (sg q5 + 0)) (sg q3), .compute 1 (regEnc xa5), .compute 1 (regEnc a4 + sg o3),
    .write e0n (regEnc a4) (sg o3), .compute 1 (regEnc a4)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tR5, k8.J ++ [⟨k8.η, creR1, tR5, none⟩], k8.η⟩
def s20 : S := { s19 with k := k9, right := setAt s19.right creR1 (some ⟨1, 5, 1, ΛR7, 8⟩) }

theorem committable_R5 : LocalExecutionAtCount ℓ 0 ΛR6 lwR5 (some ΛR7) :=
  ⟨⟨by simp [lwR5], ⟨(by decide : ownerOf k8.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k8.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR5] at h⟩

theorem registry_conforms_5 : W.registryProgram I Ty.reg ΛR6 lwR5 := by
  refine ⟨⟨a4, by rw [ΛR6_data]; exact regDec_enc a4, Or.inr ⟨lwR5.take 2, lrun ΛR6 (lwR5.take 2), xa5,
    [.channel e0n (sg q3)], _, a4, [.compute (regEnc a4)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 3, .denied, 1, rfl, rfl, rfl⟩))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R5.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa5) ⟨e0n, q3, rfl⟩
    ⟨e0n, q3, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨3, (.denied, 1), .denied, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R5 : Execution ℓ k8.M 1 tR5 (applyPath k8.M tR5) :=
  ⟨by simp [tR5], ⟨⟨by decide, by decide, regEnc a4, by decide⟩, by decide,
    ⟨regEnc a4 + sg q3, by decide, trivial⟩, rfl, ⟨regEnc xa5, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc a4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creR1 1 5 0 lwR5) s20 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR5) (r := some ΛR7) rfl (by decide) committable_R5
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R5⟩ ⟨creR1, realized_R5, by decide, rfl, rfl⟩ ⟨ΛR7, updR_id _, rfl⟩
    (by simp [tR5, PrescribedNames, allocatedName])

theorem ΛR7_data : ΛR7.data = regEnc a4 := rfl

def xa6 : RS := withP a4 (.resolve e0n 4 .model 0)
def lwR6 : List (LocalStep E D) :=
  [.read e0n (sg q5 + 0) (sg q4), .compute (regEnc xa6), .compute (regEnc a4 + sg o4),
    .write e0n (regEnc a4) (sg o4), .compute (regEnc a4)]
def ΛR8 : LocalView E D := lrun ΛR7 lwR6
def tR6 : List (GlobalStep Nat E D) :=
  [.read e0p (sg q5 + 0) (sg q4), .compute 1 (regEnc xa6), .compute 1 (regEnc a4 + sg o4),
    .write e0n (regEnc a4) (sg o4), .compute 1 (regEnc a4)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tR6, k9.J ++ [⟨k9.η, creR1, tR6, none⟩], k9.η⟩
def s21 : S := { s20 with k := k10, right := setAt s20.right creR1 (some ⟨1, 5, 2, ΛR8, 8⟩) }

theorem committable_R6 : LocalExecutionAtCount ℓ 1 ΛR7 lwR6 (some ΛR8) :=
  ⟨⟨by simp [lwR6], ⟨(by decide : ownerOf k8.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k8.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR6] at h⟩

theorem registry_conforms_6 : W.registryProgram I Ty.reg ΛR7 lwR6 := by
  refine ⟨⟨a4, by rw [ΛR7_data]; exact regDec_enc a4, Or.inr ⟨lwR6.take 2, lrun ΛR7 (lwR6.take 2), xa6,
    [.channel e0n (sg q4)], _, a4, [.compute (regEnc a4)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨e0n, 4, .model, 0, rfl, rfl, rfl, rfl⟩)))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R6.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa6) ⟨e0n, q4, rfl⟩
    ⟨e0n, q4, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨4, (.model, 0), .model, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R6 : Execution ℓ k9.M 1 tR6 (applyPath k9.M tR6) :=
  ⟨by simp [tR6], ⟨⟨by decide, by decide, regEnc a4, by decide⟩, by decide,
    ⟨regEnc a4 + sg q4, by decide, trivial⟩, rfl, ⟨regEnc xa6, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc a4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step21 : CEMStep ℓ M0 s20 (.commit creR1 1 5 1 lwR6) s21 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR6) (r := some ΛR8) rfl (by decide) committable_R6
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R6⟩ ⟨creR1, realized_R6, by decide, rfl, rfl⟩ ⟨ΛR8, updR_id _, rfl⟩
    (by simp [tR6, PrescribedNames, allocatedName])

theorem ΛR8_data : ΛR8.data = regEnc a4 := rfl

def xa7 : RS := withP a4 (.resolve e0n 5 .other 1)
def lwR7 : List (LocalStep E D) :=
  [.read e0n 0 (sg q5), .compute (regEnc xa7), .compute (regEnc a5 + sg f2), .write e1p (regEnc a5) (sg f2),
    .compute (regEnc a5)]
def ΛR9 : LocalView E D := lrun ΛR8 lwR7
def tR7 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg q5), .compute 1 (regEnc xa7), .compute 1 (regEnc a5 + sg f2), .write e1p (regEnc a5) (sg f2),
    .compute 1 (regEnc a5)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tR7, k10.J ++ [⟨k10.η, creR1, tR7, none⟩], k10.η⟩
def s22 : S := { s21 with k := k11, right := setAt s21.right creR1 (some ⟨1, 5, 3, ΛR9, 8⟩) }

theorem committable_R7 : LocalExecutionAtCount ℓ 2 ΛR8 lwR7 (some ΛR9) :=
  ⟨⟨by simp [lwR7], ⟨(by decide : ownerOf k8.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k8.M e1p = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR7] at h⟩

theorem registry_conforms_7 : W.registryProgram I Ty.reg ΛR8 lwR7 := by
  refine ⟨⟨a4, by rw [ΛR8_data]; exact regDec_enc a4, Or.inr ⟨lwR7.take 2, lrun ΛR8 (lwR7.take 2), xa7,
    [.channel e0n (sg q5)], _, a5, [.compute (regEnc a5)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 5, .other, 0, e1p, rfl, rfl, rfl,
      (by decide : ownerOf k8.M e1p = some 1), (by decide : Nm.other ≠ Nm.denied), rfl, rfl⟩)))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R7.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa7) ⟨e0n, q5, rfl⟩
    ⟨e0n, q5, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨5, (.other, 1), .other, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R7 : Execution ℓ k10.M 1 tR7 (applyPath k10.M tR7) :=
  ⟨by simp [tR7], ⟨⟨by decide, by decide, regEnc a4, by decide⟩, by decide,
    ⟨regEnc a4 + sg q5, by decide, trivial⟩, rfl, ⟨regEnc xa7, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc a5, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step22 : CEMStep ℓ M0 s21 (.commit creR1 1 5 2 lwR7) s22 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR7) (r := some ΛR9) rfl (by decide) committable_R7
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R7⟩ ⟨creR1, realized_R7, by decide, rfl, rfl⟩ ⟨ΛR9, updR_id _, rfl⟩
    (by simp [tR7, PrescribedNames, allocatedName])

def s23 : S := { s22 with right := setAt s22.right creR1 none }

theorem step23 : CEMStep ℓ M0 s22 (.release creR1 1 5) s23 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: the locally denied name is refused and nothing is forwarded for it
    (`Fwd(Λ, ρ, denied)` is false); the request with budget `0` is answered locally
    (`notFound`) with no forward; `other` is forwarded with the key `2`, distinct from the keys
    `0` and `1` of the forwards already passed on. -/
theorem denied_refused : (observe k9 0).incoming e0p = sg o3 ∧ ¬ W.fwd (fun _ => True) e0n .denied ∧
    (observe k9 2).incoming e1n = 0 := ⟨by decide, fun h => h rfl, by decide⟩

theorem budget_zero_local : (observe k10 0).incoming e0p = sg o3 + sg o4 ∧ (observe k10 2).incoming e1n = 0 :=
  ⟨by decide, by decide⟩

theorem later_forward_new_key : (observe k11 2).incoming e1n = sg f2 ∧ a5.forwards = [(2, (e0n, 5, .other))] :=
  ⟨by decide, rfl⟩

/-! ## 24–26. `R₀` answers `notFound` for `other` -/

def ΛP3 : LocalView E D := observe k11 2
def s24 : S :=
  { s23 with right := setAt s23.right creR0 (some ⟨2, 6, 0, ΛP3, 11⟩), issued := fun y => s23.issued y ∨ y = 6 }

theorem step24 : CEMStep ℓ M0 s23 (.acquire creR0 2 6) s24 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creR0) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛP3_data : ΛP3.data = regEnc b0 := by decide

def xb3 : RS := withP b0 (.resolve e1n 2 .other 0)
def lwP3 : List (LocalStep E D) :=
  [.read e1n 0 (sg f2), .compute (regEnc xb3), .compute (regEnc b0 + sg rep2), .write e1n (regEnc b0) (sg rep2),
    .compute (regEnc b0)]
def ΛP4 : LocalView E D := lrun ΛP3 lwP3
def tP3 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg f2), .compute 2 (regEnc xb3), .compute 2 (regEnc b0 + sg rep2), .write e1n (regEnc b0) (sg rep2),
    .compute 2 (regEnc b0)]
def k12 : EMState Nat E D := ⟨applyPath k11.M tP3, k11.J ++ [⟨k11.η, creR0, tP3, none⟩], k11.η⟩
def s25 : S := { s24 with k := k12, right := setAt s24.right creR0 (some ⟨2, 6, 1, ΛP4, 11⟩) }

theorem committable_P3 : LocalExecutionAtCount ℓ 0 ΛP3 lwP3 (some ΛP4) :=
  ⟨⟨by simp [lwP3], ⟨(by decide : ownerOf k11.M e1n = some 2), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k11.M e1n = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwP3] at h⟩

theorem parent_conforms_3 : W.registryProgram I Ty.reg ΛP3 lwP3 := by
  refine ⟨⟨b0, by rw [ΛP3_data]; exact regDec_enc b0, Or.inr ⟨lwP3.take 2, lrun ΛP3 (lwP3.take 2), xb3,
    [.channel e1n (sg f2)], _, b0, [.compute (regEnc b0)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨e1n, 2, .other, 0, rfl, rfl, rfl, rfl⟩)))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_P3.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xb3) ⟨e1n, f2, rfl⟩
    ⟨e1n, f2, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨2, (.other, 0), .other, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_P3 : Execution ℓ k11.M 2 tP3 (applyPath k11.M tP3) :=
  ⟨by simp [tP3], ⟨⟨by decide, by decide, regEnc b0, by decide⟩, by decide,
    ⟨regEnc b0 + sg f2, by decide, trivial⟩, rfl, ⟨regEnc xb3, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc b0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step25 : CEMStep ℓ M0 s24 (.commit creR0 2 6 0 lwP3) s25 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP3) (r := some ΛP4) rfl (by decide) committable_P3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_P3⟩ ⟨creR0, realized_P3, by decide, rfl, rfl⟩ ⟨ΛP4, updR_id _, rfl⟩
    (by simp [tP3, PrescribedNames, allocatedName])

def s26 : S := { s25 with right := setAt s25.right creR0 none }

theorem step26 : CEMStep ℓ M0 s25 (.release creR0 2 6) s26 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 27–29. `R₁` passes `notFound` on -/

def ΛR10 : LocalView E D := observe k12 1
def s27 : S :=
  { s26 with right := setAt s26.right creR1 (some ⟨1, 7, 0, ΛR10, 12⟩), issued := fun y => s26.issued y ∨ y = 7 }

theorem step27 : CEMStep ℓ M0 s26 (.acquire creR1 1 7) s27 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creR1) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR10_data : ΛR10.data = regEnc a5 := by decide

def xa8 : RS := withP a5 (.answer 2 (.ok .notFound))
def lwR8 : List (LocalStep E D) :=
  [.read e1p 0 (sg rep2), .compute (regEnc xa8), .compute (regEnc a6 + sg o5), .write e0n (regEnc a6) (sg o5),
    .compute (regEnc a6)]
def ΛR11 : LocalView E D := lrun ΛR10 lwR8
def tR8 : List (GlobalStep Nat E D) :=
  [.read e1n 0 (sg rep2), .compute 1 (regEnc xa8), .compute 1 (regEnc a6 + sg o5), .write e0n (regEnc a6) (sg o5),
    .compute 1 (regEnc a6)]
def k13 : EMState Nat E D := ⟨applyPath k12.M tR8, k12.J ++ [⟨k12.η, creR1, tR8, none⟩], k12.η⟩
def s28 : S := { s27 with k := k13, right := setAt s27.right creR1 (some ⟨1, 7, 1, ΛR11, 12⟩) }

theorem committable_R8 : LocalExecutionAtCount ℓ 0 ΛR10 lwR8 (some ΛR11) :=
  ⟨⟨by simp [lwR8], ⟨(by decide : ownerOf k12.M e1p = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k12.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwR8] at h⟩

theorem registry_conforms_8 : W.registryProgram I Ty.reg ΛR10 lwR8 := by
  refine ⟨⟨a5, by rw [ΛR10_data]; exact regDec_enc a5, Or.inr ⟨lwR8.take 2, lrun ΛR10 (lwR8.take 2), xa8,
    [.channel e1p (sg rep2)], _, a6, [.compute (regEnc a6)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, e0n, 5, .other, rfl, rfl,
      rfl, rfl, rfl⟩)))))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R8.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xa8) ⟨e1p, rep2, rfl⟩
    ⟨e1p, rep2, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inr (Or.inl ⟨2, _, (e0n, 5, .other), rfl, rfl, rfl, rfl⟩), rfl⟩))⟩
    (.nil _ _)

theorem realized_R8 : Execution ℓ k12.M 1 tR8 (applyPath k12.M tR8) :=
  ⟨by simp [tR8], ⟨⟨by decide, by decide, regEnc a5, by decide⟩, by decide,
    ⟨regEnc a5 + sg rep2, by decide, trivial⟩, rfl, ⟨regEnc xa8, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨regEnc a6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step28 : CEMStep ℓ M0 s27 (.commit creR1 1 7 0 lwR8) s28 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR8) (r := some ΛR11) rfl (by decide) committable_R8
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R8⟩ ⟨creR1, realized_R8, by decide, rfl, rfl⟩ ⟨ΛR11, updR_id _, rfl⟩
    (by simp [tR8, PrescribedNames, allocatedName])

def s29 : S := { s28 with right := setAt s28.right creR1 none }

theorem step29 : CEMStep ℓ M0 s28 (.release creR1 1 7) s29 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: the client receives `notFound` for `other` with its own key `5`, and `R₁`'s
    forward record is empty again. -/
theorem other_not_found : (observe k13 0).incoming e0p = sg o3 + sg o4 + sg o5 ∧ a6.forwards = [] :=
  ⟨by decide, rfl⟩

/-! ## The run conforms: a typed CEM run (S-1) -/

def creM : ExecutorIdentity Nat := .initial 3

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creR1 ∨ c = creR0 ∨ c = creM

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
  · have h3 : M0.2.lookup 3 = some (clEnc c0) := by decide
    rw [h3] at hd; cases hd
    exact ⟨.cl, c0, rfl, trivial, ⟨rfl, rfl⟩⟩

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

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s29 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := c0) (by rw [ΛC0_data]; rfl) (cl_prog client_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .reg) (st := a0) (by rw [ΛR0_data]; rfl) (reg_prog registry_conforms_1)) <|
  .step (conformingStep_of_commit step6 rfl (τ := .reg) (st := a1) (by rw [ΛR1_data]; rfl) (reg_prog registry_conforms_2)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step9 rfl (τ := .reg) (st := b0) (by rw [ΛP0_data]; rfl) (reg_prog parent_conforms_1)) <|
  .step (conformingStep_of_commit step10 rfl (τ := .reg) (st := b0) (by rw [ΛP1_data]; rfl) (reg_prog parent_conforms_2)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step13 rfl (τ := .reg) (st := a2) (by rw [ΛR3_data]; rfl) (reg_prog registry_conforms_3)) <|
  .step (conformingStep_of_commit step14 rfl (τ := .reg) (st := a3) (by rw [ΛR4_data]; rfl) (reg_prog registry_conforms_4)) <|
  .step (conformingStep_of_not_commit step15 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step17 rfl (τ := .cl) (st := c1) (by rw [ΛC2_data]; rfl) (cl_prog client_conforms_2)) <|
  .step (conformingStep_of_not_commit step18 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step20 rfl (τ := .reg) (st := a4) (by rw [ΛR6_data]; rfl) (reg_prog registry_conforms_5)) <|
  .step (conformingStep_of_commit step21 rfl (τ := .reg) (st := a4) (by rw [ΛR7_data]; rfl) (reg_prog registry_conforms_6)) <|
  .step (conformingStep_of_commit step22 rfl (τ := .reg) (st := a4) (by rw [ΛR8_data]; rfl) (reg_prog registry_conforms_7)) <|
  .step (conformingStep_of_not_commit step23 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step25 rfl (τ := .reg) (st := b0) (by rw [ΛP3_data]; rfl) (reg_prog parent_conforms_3)) <|
  .step (conformingStep_of_not_commit step26 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step27 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step28 rfl (τ := .reg) (st := a5) (by rw [ΛR10_data]; rfl) (reg_prog registry_conforms_8)) <|
  .single (conformingStep_of_not_commit step29 (fun _ _ _ _ _ h => by cases h))

/-- S-1 on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k13.J).executor b = some c → Conforming c → k13.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k13.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lwC1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creR1 1 1, s4⟩,
   ⟨s4, .commit creR1 1 1 0 lwR1, s5⟩,
   ⟨s5, .commit creR1 1 1 1 lwR2, s6⟩,
   ⟨s6, .release creR1 1 1, s7⟩,
   ⟨s7, .acquire creR0 2 2, s8⟩,
   ⟨s8, .commit creR0 2 2 0 lwP1, s9⟩,
   ⟨s9, .commit creR0 2 2 1 lwP2, s10⟩,
   ⟨s10, .release creR0 2 2, s11⟩,
   ⟨s11, .acquire creR1 1 3, s12⟩,
   ⟨s12, .commit creR1 1 3 0 lwR3, s13⟩,
   ⟨s13, .commit creR1 1 3 1 lwR4, s14⟩,
   ⟨s14, .release creR1 1 3, s15⟩,
   ⟨s15, .acquire creC 0 4, s16⟩,
   ⟨s16, .commit creC 0 4 0 lwC2, s17⟩,
   ⟨s17, .release creC 0 4, s18⟩,
   ⟨s18, .acquire creR1 1 5, s19⟩,
   ⟨s19, .commit creR1 1 5 0 lwR5, s20⟩,
   ⟨s20, .commit creR1 1 5 1 lwR6, s21⟩,
   ⟨s21, .commit creR1 1 5 2 lwR7, s22⟩,
   ⟨s22, .release creR1 1 5, s23⟩,
   ⟨s23, .acquire creR0 2 6, s24⟩,
   ⟨s24, .commit creR0 2 6 0 lwP3, s25⟩,
   ⟨s25, .release creR0 2 6, s26⟩,
   ⟨s26, .acquire creR1 1 7, s27⟩,
   ⟨s27, .commit creR1 1 7 0 lwR8, s28⟩,
   ⟨s28, .release creR1 1 7, s29⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22, rfl, step23, rfl, step24, rfl, step25, rfl, step26, rfl, step27, rfl, step28, rfl, step29, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The standard registry contract on the run (applications of the general theorem) -/

/-- **D3.2–D3.5 on the run for `R₁`**: admin authority provenance, grounded resolve answers,
    the forward rule with fresh keys and the record `F`, the member record and the migration
    rules hold on `R₁`'s retained history at every prefix of the run
    (`StandardRegistryWitness.satisfies_contract_throughout`). -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (fun h => W.registry.Contract h) creR1 tr := by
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
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creR1 = some ⟨1, 1, 0, ΛR0, 1⟩))
      exact registry_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s5.right creR1 = some ⟨1, 1, 1, ΛR1, 1⟩))
      exact registry_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s12.right creR1 = some ⟨1, 3, 0, ΛR3, 5⟩))
      exact registry_conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s13.right creR1 = some ⟨1, 3, 1, ΛR4, 5⟩))
      exact registry_conforms_4
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creR1 = some ⟨1, 5, 0, ΛR6, 8⟩))
      exact registry_conforms_5
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s20.right creR1 = some ⟨1, 5, 1, ΛR7, 8⟩))
      exact registry_conforms_6
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s21.right creR1 = some ⟨1, 5, 2, ΛR8, 8⟩))
      exact registry_conforms_7
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s27.right creR1 = some ⟨1, 7, 0, ΛR10, 12⟩))
      exact registry_conforms_8

/-- The same for the parent `R₀`. -/
theorem parent_satisfies_contract_throughout : SatisfiedThroughout (fun h => W.registry.Contract h) creR0 tr := by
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
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s8.right creR0 = some ⟨2, 2, 0, ΛP0, 3⟩))
      exact parent_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creR0 = some ⟨2, 2, 1, ΛP1, 3⟩))
      exact parent_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s24.right creR0 = some ⟨2, 6, 0, ΛP3, 11⟩))
      exact parent_conforms_3

end Entelia.SEL.Runs.Resolution
