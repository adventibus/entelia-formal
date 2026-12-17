/-
  Entelia-SEL — Realization run the routing run (`spec/sel.md`
  the acceptance runs)

  The User executor witness (the User Executor contract, `UserExecutorWitness`) routing authorized tasks
  through a standard registry (the standard registry to hierarchical resolution, `StandardRegistryWitness`).
  A Concrete Execution Model instance with three types, all Standard Programs: the standard registry (every
  resolve accepted, Core's register taken in only through an admin end, no migration), the User executor
  (principal alice, no delegation; external inputs with a credential, key, target and action; `Allow` admits
  every verified user, so the principal binding `BoundAuthorized` is what refuses another principal),
  and scripted executors (a witness choice, not an SEL concept) that perform a fixed script of
  writes and transfers and count what they read.

  The initial configuration: a client `c` (`0`), the registry `R` (`1`) with the entry
  `target ↦ e₂⁺` and no admin end, the User executor `U` (`2`) with RegistryRef
  `Endpoint(e₁⁺)`, the target service `T` (`3`) and a second service `T₂` (`4`). Channels: `e₀`
  (`c` holds `e₀⁺`, `R` holds `e₀⁻`), `e₁` (`U` holds `e₁⁺`, `R` holds `e₁⁻`), `e₂` (`R` holds
  `e₂⁺`, `T` holds `e₂⁻`), `e₃` (`T` holds `e₃⁺`, `T₂` holds `e₃⁻`). The run (39 Concrete Execution Model
  transitions, 13 commits, one commit per right):
  1–3. `U` admits alice's `m₁` (key `1`, target `target`) and `m₃` (key `3`, target `other`),
     ignores bob's input (bob's valid credential, no delegation), and calls `R` for `target`;
  4–6. `U` ignores a retry of `m₁` (still accepted; nothing dispatched) and calls `R` for `other`;
  7–9. `c` writes a register `rq(other, e₀⁺)` through `e₀⁺`, which is not an admin end of `R`;
  10–12. `R` answers the resolve of `target` with a fresh binding: a dup across `e₂⁺`, the new
     end `g⁺` moved to `U`, its peer `g⁻` with `T`;
  13–15. `R` answers `notFound` for `other`;
  16–18. `R` reads the register through `e₀⁻` and drops it: its table is unchanged;
  19–21. `U` takes in the binding (a route for `target`), ignores `notFound`, settles the route;
  22–24. `U` dispatches `m₁` through `g⁺` (`task(1, 5)`, receipt `100`): a deferred dispatch;
  25–27. `T` reads the task through `g⁻` and replies `done(1, 50)`;
  28–30. `T` moves `g⁻` over `e₃⁺` to `T₂`;
  31–33. `U` records the result of `m₁` from the reply read through `g⁺`, ignores another retry
     of `m₁` (the record keeps the receipt), admits alice's `m₂` and dispatches it through `g⁺`;
  34–36. `T₂`, now holding `g⁻`, reads `task(2, 6)` and replies `done(2, 60)`;
  37–39. `U` records the result of `m₂`.

  Computed on the run: `deferred_dispatch`, `retry_while_accepted`,
  `retry_after_dispatch_receipt`, `receipt_visible`, `other_principal_refused`,
  `wrong_target_not_dispatched`, `register_without_admin_dropped`, `delivery_to_mover`.
  Applications of the general theorems: program refinement (`programs`), type stability (`typed_run`), the
  standard registry contract for `R` (`registry_satisfies_contract_throughout`), the User executor
  contract the User Executor contract with the delegated responses (`user_satisfies_contract_throughout`)
  and its grounded task results (`user_results_grounded_throughout`), on retained histories at every
  prefix of the run.

  Not exercised here: an action the target refuses (the scripted target has no acceptance
  policy; a wrong target is shown instead, as an unregistered name with no route), and conditional delivery
  applied as a theorem (its retention hypothesis is shown false for `T` by computation).
-/

import Entelia.SEL.Witness.StandardRegistry
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.Routing

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

/-! ## Names, inputs, messages and types -/

abbrev E := ChannelName Nat Nat

/-- The names: the target service's name, and a name with no entry. -/
inductive Nm where
  | target
  | other
  deriving DecidableEq

/-- Listing filters have decidable equality: `Nm × Option Unit` is finite. -/
instance : DecidableEq (Nm → Option Unit → Bool) := fun f g =>
  if h : f .target none = g .target none ∧ f .target (some ()) = g .target (some ()) ∧ f .other none = g .other none ∧
     f .other (some ()) = g .other (some ()) then
    isTrue (funext fun n => funext fun o => by
      obtain ⟨h1, h2, h3, h4⟩ := h
      cases n <;> cases o <;> assumption)
  else isFalse (fun e => h (by subst e; exact ⟨rfl, rfl, rfl, rfl⟩))

deriving instance DecidableEq for Entelia.SEL.Resolution
deriving instance DecidableEq for Entelia.SEL.Call.Outcome
deriving instance DecidableEq for Entelia.SEL.StandardRegistry.Migration
deriving instance DecidableEq for Entelia.SEL.Ingress.Entry

/-- An external input to the User executor: a credential, the input's key, its target and its
    action. -/
structure ExtInput where
  cred : Nat
  key : Nat
  target : Nm
  action : Nat
  deriving DecidableEq

deriving instance DecidableEq for Entelia.SEL.Witness.UserState

abbrev US := UserState E Nat Nat Nat ExtInput Nat Nm Nat

abbrev Out := Call.Outcome (Resolution E)

/-- A scripted executor's state: its role, how far in its script, and how many messages it read. -/
structure ClState where
  role : Nat
  k : Nat
  got : Nat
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

/-- Messages: the states (a scripted executor's, the User executor's, a registry's as message
    chains); resolve calls and replies; Core's register request; a dispatched task and its
    reply; the other messages of the registry's protocols. -/
inductive Msg where
  | cl (x : ClState)
  | ue (x : US)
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
  | rq (n : Nm) (f : Endpoint E)
  | task (κ a : Nat)
  | done (κ r : Nat)
  | mig (m : StandardRegistry.Migration E E)
  | admin (e : Endpoint E)
  | other
  deriving DecidableEq

abbrev RW := RegistryWork Nm E Msg Nat Unit
abbrev RS := StandardRegistryState Nm E Msg Nat Unit

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def sg (μ : Msg) : D := MessageMultiset.single μ

/-! ## The registry state as a message -/

def encφ (φ : Nm → Option Unit → Bool) : List Bool :=
  [φ .target none, φ .target (some ()), φ .other none, φ .other (some ())]

def decφ : List Bool → Option (Nm → Option Unit → Bool)
  | [a, b, c, d] => some fun n o => match n, o with
    | .target, none => a
    | .target, some _ => b
    | .other, none => c
    | .other, some _ => d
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

def ueEnc (x : US) : D := sg (.ue x)

def ueDec (d : D) : Option US :=
  match MessageMultiset.theOnly d with
  | some (.ue x) => some x
  | _ => none

theorem ueDec_enc (x : US) : ueDec (ueEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.ue x)) with
    | some (.ue x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-! ## Types and the instance -/

inductive Ty where
  | cl
  | reg
  | ue
  deriving DecidableEq

def St : Ty → Type
  | .cl => ClState
  | .reg => RS
  | .ue => US

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .cl x => some ⟨.cl, x⟩
  | .ue x => some ⟨.ue, x⟩
  | m => (decodeMsg m).map fun x => ⟨.reg, x⟩

def regInit (x : RS) : Prop :=
  x.forwards = [] ∧ x.pending = none ∧ x.migrateRequests = [] ∧ x.offersReceived = [] ∧
    x.consentsReceived = [] ∧ x.reads = 0 ∧ x.regs = []

def Init : (τ : Ty) → St τ → Prop
  | .cl, x => x.k = 0 ∧ x.got = 0
  | .reg, x => regInit x
  | .ue, x => x.record = []

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## Channels -/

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

/-- The binding: the canonical name `(3, 0, 3)` of `R`'s dup under right `3`. -/
def g : E := .allocated 3 0 3
def gp : Endpoint E := ⟨g, .pos⟩
def gn : Endpoint E := ⟨g, .neg⟩

/-! ## The registry -/

/-- The resolve protocol: `call(κ, resolve(n, k))` and `reply(κ, out)`. -/
def protocol : Call.Protocol Msg Nat (Nm × Nat) (Resolution E) where
  call
    | .call κ n k => some (κ, (n, k))
    | _ => none
  reply
    | .reply κ out => some (κ, out)
    | _ => none

/-- The standard registry: every resolve accepted, Core's register `rq(n, f)` (taken in only
    through an admin end), no forwarding needed (no environment), no migration. -/
def W : StandardRegistryWitness Nm Unit E Msg Nat (Nm × Nat) Unit where
  request
    | .rq n f => some (.register n f)
    | _ => none
  allow _ _ _ := True
  providerRole := ⟨fun _ => False, fun _ _ _ => False, fun _ _ _ _ _ => False⟩
  descriptionOf
    | .rq _ _ => some ()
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

/-! ## The User executor -/

/-- Credentials `1` and `2` verify to alice (`1`) and bob (`2`); every verified user is allowed
    every decision (`Allow`), so what tells them apart is the principal binding. -/
def auth : Nat → Option (Nat × Unit)
  | 1 => some (1, ())
  | 2 => some (2, ())
  | _ => none

/-- The User executor: an input's decision is its action, its target a name; binding calls are
    resolves `call(κ, resolve(t, 0))` through the RegistryRef, binding answers
    `reply(κ, ok(bound g))`; a dispatch is `task(κ, a)`, a task reply `done(κ, r)`; no User
    Interaction responses; no environment messages. -/
def WU : UserExecutorWitness E Msg Nat Nat Unit Nat Nat ExtInput Nat Nat Nm Unit Unit Nat where
  authorization := ⟨auth, fun _ _ _ => True⟩
  cred m := m.cred
  dec m := m.action
  action m := m.action
  target m := m.target
  key m := m.key
  delegate _ q := q
  binding
    | .reply κ (.ok (.bound g)) => some (κ, g)
    | _ => none
  dispatch
    | .task κ a => some (κ, a)
    | _ => none
  response _ := none
  responseOf _ := none
  respond _ := 0
  dispatchMessage κ m := .task κ m.action
  lookupMessage κ t := .call κ t 0
  taskReply
    | .done κ r => some (κ, r)
    | _ => none
  π := ⟨fun _ => none, fun _ => False, fun _ => none⟩
  enc := ueEnc
  decode := ueDec

/-! ## The scripted executors -/

/-- What a scripted executor does in a transition: write a message, or transfer an endpoint. -/
inductive Act where
  | w (p : Endpoint E) (μ : Msg)
  | t (e q : Endpoint E)

def clEnc (x : ClState) : D := sg (.cl x)

/-- The sum of the messages written. -/
def total : List Act → D
  | [] => 0
  | .w _ μ :: r => sg μ + total r
  | .t _ _ :: r => total r

/-- The steps of the actions, leaving `d`. -/
def actSteps (d : D) : List Act → List (LocalStep E D)
  | [] => []
  | .w p μ :: r => .write p (d + total r) (sg μ) :: actSteps d r
  | .t e q :: r => .transfer e q :: actSteps d r

def outSteps (d : D) (as : List Act) : List (LocalStep E D) := .compute (d + total as) :: actSteps d as

/-- The scripts. Role `0` (the client `c`): `rq(other, e₀⁺)` through `e₀⁺`, a register through
    an end that is not an admin end. Role `1` (the target `T`): the reply `done(1, 50)` through
    the far end `g⁻` of the binding, then the transfer of `g⁻` over `e₃⁺` to `T₂`. Role `2`
    (`T₂`): the reply `done(2, 60)` through `g⁻`. -/
def script : Nat → Nat → List Act
  | 0, 0 => [.w e0p (.rq .other e0p)]
  | 1, 0 => [.w gn (.done 1 50)]
  | 1, 1 => [.t gn e3p]
  | 2, 0 => [.w gn (.done 2 60)]
  | _, _ => []

/-- A scripted executor: its intake reads single messages and counts them; a transition performs
    the next actions of its script. -/
def clP : StandardProgram I0 Ty.cl where
  X := ClState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cl x) => some x
    | _ => none
  enc := clEnc
  Init x := x.k = 0 ∧ x.got = 0
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = ⟨x.role, x.k, x.got + 1⟩
  T _ x o x' := script x.role x.k ≠ [] ∧ x' = ⟨x.role, x.k + 1, x.got⟩ ∧ o = outSteps (clEnc x) (script x.role x.k)
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .cl => clP.Translation
  | .reg => W.registryProgram I0 Ty.reg
  | .ue => (WU.program I0 Ty.ue).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

theorem typeOf_cl (x : ClState) : typeOf I (clEnc x) = some .cl := rfl
theorem typeOf_ue (x : US) : typeOf I (ueEnc x) = some .ue := rfl

theorem typeOf_reg (x : RS) : typeOf I (regEnc x) = some .reg := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encMsg x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show ((decodeMsg (encMsg x)).map fun x => (⟨.reg, x⟩ : Σ τ : Ty, St τ)).map Sigma.fst = _
  rw [decodeMsg_encMsg]; rfl

theorem actSteps_no_spawn (d : D) (as : List Act) (v : D) (e : E) (σ : Sign) : LocalStep.spawn v e σ ∉ actSteps d as := by
  induction as with
  | nil => simp [actSteps]
  | cons a r ih => cases a <;> simp [actSteps, ih]

theorem actSteps_no_read (d : D) (as : List Act) (p : Endpoint E) (u v : D) : LocalStep.read p u v ∉ actSteps d as := by
  induction as with
  | nil => simp [actSteps]
  | cons a r ih => cases a <;> simp [actSteps, ih]

theorem clWellFormed : (clP.reindex I Ty.cl).WellFormed where
  dec_enc _ := rfl
  typed := typeOf_cl
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ ⟨_, _, rfl⟩ hs
    simp [outSteps] at hs
    exact (actSteps_no_spawn _ _ _ _ _ hs).elim
  no_read := by
    rintro _ x o _ p u v ⟨_, _, rfl⟩ hs
    simp [outSteps] at hs
    exact actSteps_no_read _ _ _ _ _ hs

theorem regWellFormed : (W.program I Ty.reg).WellFormed :=
  StandardRegistryWitness.wellFormed regDec_enc typeOf_reg
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ h => h.elim)

theorem ueWellFormed : (WU.program I Ty.ue).WellFormed :=
  UserExecutorWitness.wellFormed ueDec_enc typeOf_ue

theorem reg_program_eq : I.program .reg = W.registryProgram I Ty.reg := by
  funext Λ w
  show ((W.program I0 Ty.reg).Translation Λ w ∧ W.Cleared w) = ((W.program I Ty.reg).Translation Λ w ∧ W.Cleared w)
  rw [← StandardProgram.reindex_translation (P := W.program I0 Ty.reg) (I' := I) (τ' := Ty.reg) rfl]
  rfl

theorem cl_program_eq : I.program .cl = (clP.reindex I Ty.cl).Translation :=
  (StandardProgram.reindex_translation (P := clP) (I' := I) (τ' := Ty.cl) rfl).symm

theorem ue_program_eq : I.program .ue = (WU.program I Ty.ue).Translation :=
  (StandardProgram.reindex_translation (P := WU.program I0 Ty.ue) (I' := I) (τ' := Ty.ue) rfl).symm

/-- Program refinement for this instance: the scripted executors, the standard registry and the User executor
    are Typed Program Model types. -/
theorem programs : I.WellFormed where
  observable
    | .cl, _, _, w, h => by rw [cl_program_eq]; exact StandardProgram.translation_agree_iff clWellFormed h w
    | .reg, _, _, w, h => by rw [reg_program_eq]; exact StandardRegistryWitness.registryProgram_agree_iff regWellFormed h w
    | .ue, _, _, w, h => by rw [ue_program_eq]; exact StandardProgram.translation_agree_iff ueWellFormed h w
  legal
    | .cl, _, _, hB, hw => by rw [cl_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .reg, _, _, hB, hw => by rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_legal hB hw
    | .ue, _, _, hB, hw => by rw [ue_program_eq] at hB; exact StandardProgram.translation_legal hB hw
  typeKept
    | .cl, _, _, _, hB, hl => by rw [cl_program_eq] at hB; exact StandardProgram.translation_keeps_type clWellFormed hB hl
    | .reg, _, _, _, hB, hl => by
      rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_keeps_type regWellFormed hB hl
    | .ue, _, _, _, hB, hl => by rw [ue_program_eq] at hB; exact StandardProgram.translation_keeps_type ueWellFormed hB hl
  childrenTyped
    | .cl, _, _, _, _, _, hB, hs => by
      rw [cl_program_eq] at hB; exact StandardProgram.translation_spawns_typed clWellFormed hB hs
    | .reg, _, _, _, _, _, hB, hs => by
      rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_spawns_typed regWellFormed hB hs
    | .ue, _, _, _, _, _, hB, hs => by
      rw [ue_program_eq] at hB; exact StandardProgram.translation_spawns_typed ueWellFormed hB hs

theorem keptFor_all : TypeKeptFor I (fun _ => True) := fun τ _ => programs.typeKept τ

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def emptyRS : RS := ⟨[], [], [], none, [], [], [], [], 0, [], [], [], [], [], none, 0, []⟩

/-- `c` (role `0`), `T` (role `1`), `T₂` (role `2`). -/
def c0 : ClState := ⟨0, 0, 0⟩
def t0 : ClState := ⟨1, 0, 0⟩
def w0 : ClState := ⟨2, 0, 0⟩
/-- `R`: the entry `target ↦ e₂⁺`, no admin end, no environment. -/
def r0 : RS := { emptyRS with table := [(.target, e2p)], descriptions := [(.target, ())] }
/-- `U`: principal alice, no delegation, RegistryRef `Endpoint(e₁⁺)`. -/
def u0 : US := ⟨1, [], [], [], [], .endpoint e1p, [], []⟩

def M0 : RawState4 Nat E D :=
  ((((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 2 1).addChannelOrient .pos e2 1 3).addChannelOrient
      .pos e3 3 4,
    ((((FinMap.single 0 (clEnc c0)).insert 1 (regEnc r0)).insert 2 (ueEnc u0)).insert 3 (clEnc t0)).insert 4 (clEnc w0))

def creC : ExecutorIdentity Nat := .initial 0
def creR : ExecutorIdentity Nat := .initial 1
def creU : ExecutorIdentity Nat := .initial 2
def creT : ExecutorIdentity Nat := .initial 3
def creT2 : ExecutorIdentity Nat := .initial 4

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

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

theorem cleared_of {w : List (LocalStep E D)} {x : RS} (h : w.getLast? = some (.compute (regEnc x)))
    (hx : x.pending = none ∧ x.reads = 0) : W.Cleared w := by
  intro d hd y hy
  rw [h] at hd; cases hd
  change regDec (regEnc x) = some y at hy
  rw [regDec_enc] at hy; cases hy; exact hx

def withP (x : RS) (w : RW) : RS := { x with pending := some w, reads := x.reads + 1 }

theorem fresh_entry (g : Endpoint E) (hg : g ≠ e2p) : ∀ n', entryOf n' r0.table ≠ some g := by
  intro n'; cases n' <;> simp [r0, emptyRS, entryOf] <;> exact fun h => hg h.symm

/-! ## Inputs, messages and states along the run -/

/-- alice's task `m₁` (key `1`, target `target`, action `5`); bob's input (bob's valid credential,
    key `7`); alice's input `m₃` for the unregistered name `other`; alice's later task `m₂`. -/
def m1 : ExtInput := ⟨1, 1, .target, 5⟩
def mb : ExtInput := ⟨2, 7, .target, 9⟩
def m3 : ExtInput := ⟨1, 3, .other, 8⟩
def m2 : ExtInput := ⟨1, 2, .target, 6⟩

def cA : Msg := .call 0 .target 0
def cB : Msg := .call 1 .other 0
def rqm : Msg := .rq .other e0p
def rep0 : Msg := .reply 0 (.ok (.bound gp))
def rep1 : Msg := .reply 1 (.ok .notFound)
def t15 : Msg := .task 1 5
def d150 : Msg := .done 1 50
def t26 : Msg := .task 2 6
def d260 : Msg := .done 2 60

def uA1 : US := { u0 with record := [(1, .accepted m1)] }
def uA2 : US := { u0 with record := [(3, .accepted m3), (1, .accepted m1)] }
def uA3 : US := { uA2 with lookups := [(0, .target)] }
def uB : US := { uA2 with lookups := [(1, .other), (0, .target)] }
def uC1 : US := { uB with routes := [(.target, gp, false)] }
def uC2 : US := { uB with routes := [(.target, gp, true)] }
def uD : US := { uC2 with record := [(1, .dispatched m1 100), (3, .accepted m3), (1, .accepted m1)], sent := [(1, gp)] }
def uE1 : US := { uD with results := [(1, 50)] }
def uE2 : US := { uE1 with record := (2, .accepted m2) :: uE1.record }
def uE3 : US := { uE2 with record := (2, .dispatched m2 101) :: uE2.record, sent := (2, gp) :: uE2.sent }
def uF : US := { uE3 with results := (2, 60) :: uE3.results }

def xR1 : RS := withP r0 (.resolve e1n 0 .target 0)
def xR2 : RS := withP r0 (.resolve e1n 1 .other 0)
def xR3 : RS := { r0 with reads := 1 }

def c1 : ClState := ⟨0, 1, 0⟩
def t1 : ClState := ⟨1, 0, 1⟩
def t2 : ClState := ⟨1, 1, 1⟩
def t3 : ClState := ⟨1, 2, 1⟩
def w1 : ClState := ⟨2, 0, 1⟩
def w2 : ClState := ⟨2, 1, 1⟩

/-- alice is the principal: her inputs are admitted. -/
theorem admits_alice (x : US) (hx : x.principal = 1) (m : ExtInput) (hm : m.cred = 1) : WU.Admits x m :=
  ⟨1, (), by simp [WU, hm, auth], trivial, .inl hx.symm⟩

/-! ### 1–3. `U` admits alice's `m₁` and `m₃`, ignores bob's input, and calls `R` for `target` -/

def VA : LocalView E D := observe k0 2
def s1 : S :=
  { s0 with right := setAt s0.right creU (some ⟨2, 0, 0, VA, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creU 2 0) s1 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem VA_data : VA.data = ueEnc u0 := by decide

def lwA : List (LocalStep E D) :=
  [.compute (ueEnc uA1),
    .compute (ueEnc uA1),
    .compute (ueEnc uA2),
    .compute (ueEnc uA3 + sg cA),
    .write e1p (ueEnc uA3) (sg cA),
    .compute (ueEnc uA3)]
def ΛA : LocalView E D := lrun VA lwA
def tA : List (GlobalStep Nat E D) :=
  [.compute 2 (ueEnc uA1),
    .compute 2 (ueEnc uA1),
    .compute 2 (ueEnc uA2),
    .compute 2 (ueEnc uA3 + sg cA),
    .write e1p (ueEnc uA3) (sg cA),
    .compute 2 (ueEnc uA3)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tA, k0.J ++ [⟨k0.η, creU, tA, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creU (some ⟨2, 0, 1, ΛA, 0⟩) }

theorem committable_A : LocalExecutionAtCount ℓ 0 VA lwA (some ΛA) := by
  refine ⟨⟨by simp [lwA], trivial, trivial, trivial, trivial, ⟨(by decide : ownerOf k0.M e1p = some 2), by decide⟩, trivial, rfl⟩, fun h => by simp [lwA] at h⟩

theorem user_conforms_A : (WU.program I Ty.ue).Translation VA lwA := by
  refine ⟨u0, by rw [VA_data]; exact ueDec_enc u0, Or.inr ⟨lwA.take 3, lrun VA (lwA.take 3), uA2,
    [.external m1, .external mb, .external m3], _, uA3, [.compute (ueEnc uA3)], ?_,
    Or.inr (Or.inr (Or.inl ⟨0, .target, e1p, rfl, rfl, rfl, (fun _ _ _ h => nomatch h), rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_A.1⟩⟩
  refine StandardProgram.Intake.external (P := WU.program I Ty.ue) (x1 := uA1) (.inr ⟨m1, rfl⟩) (.inr ⟨m1, rfl, .inr ⟨rfl, admits_alice u0 rfl m1 rfl, rfl⟩⟩) ?_
  refine StandardProgram.Intake.external (P := WU.program I Ty.ue) (x1 := uA1) (.inr ⟨mb, rfl⟩) (.inr ⟨mb, rfl, .inl rfl⟩) ?_
  exact StandardProgram.Intake.external (P := WU.program I Ty.ue) (x1 := uA2) (.inr ⟨m3, rfl⟩) (.inr ⟨m3, rfl, .inr ⟨rfl, admits_alice uA1 rfl m3 rfl, rfl⟩⟩) (.nil _ _)

theorem realized_A : Execution ℓ k0.M 2 tA (applyPath k0.M tA) :=
  ⟨by simp [tA], ⟨⟨ueEnc u0, by decide, trivial⟩, rfl,
    ⟨ueEnc uA1, by decide, trivial⟩, rfl,
    ⟨ueEnc uA1, by decide, trivial⟩, rfl,
    ⟨ueEnc uA2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨ueEnc uA3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creU 2 0 0 lwA) s2 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tA) (r := some ΛA) rfl (by decide) committable_A
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_A⟩ ⟨creU, realized_A, by decide, rfl, rfl⟩ ⟨ΛA, viewAfterCommit_id _, rfl⟩
    (by simp [tA, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creU none }

theorem step3 : CEMStep ℓ M0 s2 (.release creU 2 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 4–6. `U` ignores a retry of `m₁` (still accepted) and calls `R` for `other` -/

def VB : LocalView E D := observe k1 2
def s4 : S :=
  { s3 with right := setAt s3.right creU (some ⟨2, 1, 0, VB, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creU 2 1) s4 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VB_data : VB.data = ueEnc uA3 := by decide

def lwB : List (LocalStep E D) :=
  [.compute (ueEnc uA3),
    .compute (ueEnc uB + sg cB),
    .write e1p (ueEnc uB) (sg cB),
    .compute (ueEnc uB)]
def ΛB : LocalView E D := lrun VB lwB
def tB : List (GlobalStep Nat E D) :=
  [.compute 2 (ueEnc uA3),
    .compute 2 (ueEnc uB + sg cB),
    .write e1p (ueEnc uB) (sg cB),
    .compute 2 (ueEnc uB)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tB, k1.J ++ [⟨k1.η, creU, tB, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creU (some ⟨2, 1, 1, ΛB, 1⟩) }

theorem committable_B : LocalExecutionAtCount ℓ 0 VB lwB (some ΛB) := by
  refine ⟨⟨by simp [lwB], trivial, trivial, ⟨(by decide : ownerOf k1.M e1p = some 2), by decide⟩, trivial, rfl⟩, fun h => by simp [lwB] at h⟩

theorem user_conforms_B : (WU.program I Ty.ue).Translation VB lwB := by
  refine ⟨uA3, by rw [VB_data]; exact ueDec_enc uA3, Or.inr ⟨lwB.take 1, lrun VB (lwB.take 1), uA3,
    [.external m1], _, uB, [.compute (ueEnc uB)], ?_,
    Or.inr (Or.inr (Or.inl ⟨1, .other, e1p, rfl, rfl, rfl, (fun _ _ _ h => nomatch h), rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_B.1⟩⟩
  exact StandardProgram.Intake.external (P := WU.program I Ty.ue) (x1 := uA3) (.inr ⟨m1, rfl⟩) (.inr ⟨m1, rfl, .inl rfl⟩) (.nil _ _)

theorem realized_B : Execution ℓ k1.M 2 tB (applyPath k1.M tB) :=
  ⟨by simp [tB], ⟨⟨ueEnc uA3, by decide, trivial⟩, rfl,
    ⟨ueEnc uA3, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨ueEnc uB, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creU 2 1 0 lwB) s5 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tB) (r := some ΛB) rfl (by decide) committable_B
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, realized_B⟩ ⟨creU, realized_B, by decide, rfl, rfl⟩ ⟨ΛB, viewAfterCommit_id _, rfl⟩
    (by simp [tB, PrescribedNames, allocatedName])

def s6 : S := { s5 with right := setAt s5.right creU none }

theorem step6 : CEMStep ℓ M0 s5 (.release creU 2 1) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 7–9. `c` writes a register `rq(other, e₀⁺)` through `e₀⁺`, not an admin end of `R` -/

def VC : LocalView E D := observe k2 0
def s7 : S :=
  { s6 with right := setAt s6.right creC (some ⟨0, 2, 0, VC, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creC 0 2) s7 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VC_data : VC.data = clEnc c0 := by decide

def lwC : List (LocalStep E D) :=
  [.compute (clEnc c0 + total [.w e0p rqm]),
    .write e0p (clEnc c0 + total []) (sg rqm),
    .compute (clEnc c1)]
def ΛC : LocalView E D := lrun VC lwC
def tC : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c0 + total [.w e0p rqm]),
    .write e0p (clEnc c0 + total []) (sg rqm),
    .compute 0 (clEnc c1)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tC, k2.J ++ [⟨k2.η, creC, tC, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creC (some ⟨0, 2, 1, ΛC, 2⟩) }

theorem committable_C : LocalExecutionAtCount ℓ 0 VC lwC (some ΛC) := by
  refine ⟨⟨by simp [lwC], trivial, ⟨(by decide : ownerOf k2.M e0p = some 0), by decide⟩, trivial, rfl⟩, fun h => by simp [lwC] at h⟩

theorem client_conforms : clP.Translation VC lwC := by
  exact ⟨c0, by rw [VC_data]; rfl, Or.inr ⟨[], VC, c0, [], _, c1, [.compute (clEnc c1)], .nil _ _,
    Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩, Or.inl ⟨rfl, by simp [outSteps, actSteps, script, c0]⟩, rfl, _, committable_C.1⟩⟩

theorem realized_C : Execution ℓ k2.M 0 tC (applyPath k2.M tC) :=
  ⟨by simp [tC], ⟨⟨clEnc c0, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c0 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creC 0 2 0 lwC) s8 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC) (r := some ΛC) rfl (by decide) committable_C
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C⟩ ⟨creC, realized_C, by decide, rfl, rfl⟩ ⟨ΛC, viewAfterCommit_id _, rfl⟩
    (by simp [tC, PrescribedNames, allocatedName])

def s9 : S := { s8 with right := setAt s8.right creC none }

theorem step9 : CEMStep ℓ M0 s8 (.release creC 0 2) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 10–12. `R` answers the resolve of `target` with a fresh binding: a dup across `e₂⁺`, the new end `g⁺` moved to `U` -/

def VR1 : LocalView E D := observe k3 1
def s10 : S :=
  { s9 with right := setAt s9.right creR (some ⟨1, 3, 0, VR1, 3⟩), issued := fun y => s9.issued y ∨ y = 3 }

theorem step10 : CEMStep ℓ M0 s9 (.acquire creR 1 3) s10 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VR1_data : VR1.data = regEnc r0 := by decide

def lwR1 : List (LocalStep E D) :=
  [.read e1n (sg cB) (sg cA),
    .compute (regEnc xR1),
    .duplicate e2p g .pos,
    .transfer gp e1n,
    .compute (regEnc r0 + sg rep0),
    .write e1n (regEnc r0) (sg rep0),
    .compute (regEnc r0)]
def ΛR1 : LocalView E D := lrun VR1 lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read e1p (sg cB) (sg cA),
    .compute 1 (regEnc xR1),
    .duplicate 1 3 e2p g .pos,
    .transfer gp e1n 2,
    .compute 1 (regEnc r0 + sg rep0),
    .write e1n (regEnc r0) (sg rep0),
    .compute 1 (regEnc r0)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tR1, k3.J ++ [⟨k3.η, creR, tR1, none⟩], k3.η⟩
def s11 : S := { s10 with k := k4, right := setAt s10.right creR (some ⟨1, 3, 1, ΛR1, 3⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 VR1 lwR1 (some ΛR1) := by
  refine ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k3.M e1n = some 1), by decide⟩, trivial, ⟨(by decide : ownerOf k3.M e2p = some 1), ?_⟩, ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k3.M e1n = some 1))⟩, trivial, ⟨⟨Or.inl (Or.inl (by decide : ownerOf k3.M e1n = some 1)), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩, fun h => by simp [lwR1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [VR1, observe] at h <;> revert h <;> decide

theorem registry_conforms_1 : W.registryProgram I Ty.reg VR1 lwR1 := by
  refine ⟨⟨r0, by rw [VR1_data]; exact regDec_enc r0, Or.inr ⟨lwR1.take 2, lrun VR1 (lwR1.take 2), xR1,
    [.channel e1n (sg cA)], _, r0, [.compute (regEnc r0)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inl ⟨e1n, 0, .target, 0, e2p, g, .pos, rfl, rfl, by decide,
      fresh_entry gp (by decide), by decide, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R1.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xR1) ⟨e1n, cA, rfl⟩
    ⟨e1n, cA, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨0, (.target, 0), .target, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R1 : Execution ℓ k3.M 1 tR1 (applyPath k3.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc r0, by decide⟩, by decide,
    ⟨regEnc r0 + sg cA, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xR1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc r0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creR 1 3 0 lwR1) s11 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, 3, g, rfl, 2, rfl, rfl, rfl, rfl, (setAt_id_self g).symm⟩, realized_R1⟩ ⟨creR, realized_R1, by decide, rfl, rfl⟩ ⟨ΛR1, viewAfterCommit_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName, g])

def s12 : S := { s11 with right := setAt s11.right creR none }

theorem step12 : CEMStep ℓ M0 s11 (.release creR 1 3) s12 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 13–15. `R` answers `notFound` for `other` -/

def VR2 : LocalView E D := observe k4 1
def s13 : S :=
  { s12 with right := setAt s12.right creR (some ⟨1, 4, 0, VR2, 4⟩), issued := fun y => s12.issued y ∨ y = 4 }

theorem step13 : CEMStep ℓ M0 s12 (.acquire creR 1 4) s13 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creR) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VR2_data : VR2.data = regEnc r0 := by decide

def lwR2 : List (LocalStep E D) :=
  [.read e1n (0) (sg cB),
    .compute (regEnc xR2),
    .compute (regEnc r0 + sg rep1),
    .write e1n (regEnc r0) (sg rep1),
    .compute (regEnc r0)]
def ΛR2 : LocalView E D := lrun VR2 lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.read e1p (0) (sg cB),
    .compute 1 (regEnc xR2),
    .compute 1 (regEnc r0 + sg rep1),
    .write e1n (regEnc r0) (sg rep1),
    .compute 1 (regEnc r0)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tR2, k4.J ++ [⟨k4.η, creR, tR2, none⟩], k4.η⟩
def s14 : S := { s13 with k := k5, right := setAt s13.right creR (some ⟨1, 4, 1, ΛR2, 4⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 0 VR2 lwR2 (some ΛR2) := by
  refine ⟨⟨by simp [lwR2], ⟨(by decide : ownerOf k4.M e1n = some 1), by decide⟩, trivial, trivial, ⟨(by decide : ownerOf k4.M e1n = some 1), by decide⟩, trivial, rfl⟩, fun h => by simp [lwR2] at h⟩

theorem registry_conforms_2 : W.registryProgram I Ty.reg VR2 lwR2 := by
  refine ⟨⟨r0, by rw [VR2_data]; exact regDec_enc r0, Or.inr ⟨lwR2.take 2, lrun VR2 (lwR2.take 2), xR2,
    [.channel e1n (sg cB)], _, r0, [.compute (regEnc r0)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨e1n, 1, .other, 0, rfl, rfl, rfl, rfl⟩)))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R2.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xR2) ⟨e1n, cB, rfl⟩
    ⟨e1n, cB, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨1, (.other, 0), .other, 0, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R2 : Execution ℓ k4.M 1 tR2 (applyPath k4.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, regEnc r0, by decide⟩, by decide,
    ⟨regEnc r0 + sg cB, by decide, trivial⟩, rfl,
    ⟨regEnc xR2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc r0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step14 : CEMStep ℓ M0 s13 (.commit creR 1 4 0 lwR2) s14 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) committable_R2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_R2⟩ ⟨creR, realized_R2, by decide, rfl, rfl⟩ ⟨ΛR2, viewAfterCommit_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName])

def s15 : S := { s14 with right := setAt s14.right creR none }

theorem step15 : CEMStep ℓ M0 s14 (.release creR 1 4) s15 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 16–18. `R` reads the register through `e₀⁻`, not an admin end, and drops it -/

def VR3 : LocalView E D := observe k5 1
def s16 : S :=
  { s15 with right := setAt s15.right creR (some ⟨1, 5, 0, VR3, 5⟩), issued := fun y => s15.issued y ∨ y = 5 }

theorem step16 : CEMStep ℓ M0 s15 (.acquire creR 1 5) s16 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VR3_data : VR3.data = regEnc r0 := by decide

def lwR3 : List (LocalStep E D) :=
  [.read e0n (0) (sg rqm),
    .compute (regEnc xR3),
    .compute (regEnc r0)]
def ΛR3 : LocalView E D := lrun VR3 lwR3
def tR3 : List (GlobalStep Nat E D) :=
  [.read e0p (0) (sg rqm),
    .compute 1 (regEnc xR3),
    .compute 1 (regEnc r0)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tR3, k5.J ++ [⟨k5.η, creR, tR3, none⟩], k5.η⟩
def s17 : S := { s16 with k := k6, right := setAt s16.right creR (some ⟨1, 5, 1, ΛR3, 5⟩) }

theorem committable_R3 : LocalExecutionAtCount ℓ 0 VR3 lwR3 (some ΛR3) := by
  refine ⟨⟨by simp [lwR3], ⟨(by decide : ownerOf k5.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwR3] at h⟩

theorem registry_conforms_3 : W.registryProgram I Ty.reg VR3 lwR3 := by
  refine ⟨⟨r0, by rw [VR3_data]; exact regDec_enc r0, Or.inr ⟨lwR3.take 2, lrun VR3 (lwR3.take 2), xR3,
    [.channel e0n (sg rqm)], [], r0, [.compute (regEnc r0)], ?_,
    Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R3.1⟩⟩, cleared_of rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xR3) ⟨e0n, rqm, rfl⟩
    ⟨e0n, rqm, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_R3 : Execution ℓ k5.M 1 tR3 (applyPath k5.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, regEnc r0, by decide⟩, by decide,
    ⟨regEnc r0 + sg rqm, by decide, trivial⟩, rfl,
    ⟨regEnc xR3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step17 : CEMStep ℓ M0 s16 (.commit creR 1 5 0 lwR3) s17 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR3) rfl (by decide) committable_R3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_R3⟩ ⟨creR, realized_R3, by decide, rfl, rfl⟩ ⟨ΛR3, viewAfterCommit_id _, rfl⟩
    (by simp [tR3, PrescribedNames, allocatedName])

def s18 : S := { s17 with right := setAt s17.right creR none }

theorem step18 : CEMStep ℓ M0 s17 (.release creR 1 5) s18 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 19–21. `U` takes in the binding for `target` (a route) and ignores `notFound` for `other`; it settles the route -/

def VCu : LocalView E D := observe k6 2
def s19 : S :=
  { s18 with right := setAt s18.right creU (some ⟨2, 6, 0, VCu, 6⟩), issued := fun y => s18.issued y ∨ y = 6 }

theorem step19 : CEMStep ℓ M0 s18 (.acquire creU 2 6) s19 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VCu_data : VCu.data = ueEnc uB := by decide

def lwCu : List (LocalStep E D) :=
  [.read e1p (sg rep1) (sg rep0),
    .compute (ueEnc uC1),
    .read e1p (0) (sg rep1),
    .compute (ueEnc uC1),
    .compute (ueEnc uC2)]
def ΛCu : LocalView E D := lrun VCu lwCu
def tCu : List (GlobalStep Nat E D) :=
  [.read e1n (sg rep1) (sg rep0),
    .compute 2 (ueEnc uC1),
    .read e1n (0) (sg rep1),
    .compute 2 (ueEnc uC1),
    .compute 2 (ueEnc uC2)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tCu, k6.J ++ [⟨k6.η, creU, tCu, none⟩], k6.η⟩
def s20 : S := { s19 with k := k7, right := setAt s19.right creU (some ⟨2, 6, 1, ΛCu, 6⟩) }

theorem committable_Cu : LocalExecutionAtCount ℓ 0 VCu lwCu (some ΛCu) := by
  refine ⟨⟨by simp [lwCu], ⟨(by decide : ownerOf k6.M e1p = some 2), by decide⟩, trivial, ⟨(by decide : ownerOf k6.M e1p = some 2), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwCu] at h⟩

theorem user_conforms_C : (WU.program I Ty.ue).Translation VCu lwCu := by
  refine ⟨uB, by rw [VCu_data]; exact ueDec_enc uB, Or.inr ⟨lwCu.take 4, lrun VCu (lwCu.take 4), uC1,
    [.channel e1p (sg rep0), .channel e1p (sg rep1)], _, uC2, [.compute (ueEnc uC2)], ?_,
    Or.inr (Or.inl ⟨rfl, rfl⟩),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_Cu.1⟩⟩
  refine StandardProgram.Intake.channel (P := WU.program I Ty.ue) (x1 := uC1) (.inl ⟨e1p, rep0, rfl⟩)
    (.inl ⟨e1p, rep0, rfl, .inr (.inl ⟨0, gp, .target, rfl, rfl, rfl, rfl⟩)⟩) ?_
  exact StandardProgram.Intake.channel (P := WU.program I Ty.ue) (x1 := uC1) (.inl ⟨e1p, rep1, rfl⟩)
    (.inl ⟨e1p, rep1, rfl, .inl rfl⟩) (.nil _ _)

theorem realized_Cu : Execution ℓ k6.M 2 tCu (applyPath k6.M tCu) :=
  ⟨by simp [tCu], ⟨⟨by decide, by decide, ueEnc uB, by decide⟩, by decide,
    ⟨ueEnc uB + sg rep0, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, ueEnc uC1, by decide⟩, by decide,
    ⟨ueEnc uC1 + sg rep1, by decide, trivial⟩, rfl,
    ⟨ueEnc uC1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creU 2 6 0 lwCu) s20 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tCu) (r := some ΛCu) rfl (by decide) committable_Cu
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_Cu⟩ ⟨creU, realized_Cu, by decide, rfl, rfl⟩ ⟨ΛCu, viewAfterCommit_id _, rfl⟩
    (by simp [tCu, PrescribedNames, allocatedName])

def s21 : S := { s20 with right := setAt s20.right creU none }

theorem step21 : CEMStep ℓ M0 s20 (.release creU 2 6) s21 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 22–24. `U` dispatches `m₁` through the settled route `g⁺`: `task(1, 5)`, receipt `100` -/

def VD : LocalView E D := observe k7 2
def s22 : S :=
  { s21 with right := setAt s21.right creU (some ⟨2, 7, 0, VD, 7⟩), issued := fun y => s21.issued y ∨ y = 7 }

theorem step22 : CEMStep ℓ M0 s21 (.acquire creU 2 7) s22 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VD_data : VD.data = ueEnc uC2 := by decide

def lwD : List (LocalStep E D) :=
  [.compute (ueEnc uD + sg t15),
    .write gp (ueEnc uD) (sg t15),
    .compute (ueEnc uD)]
def ΛD : LocalView E D := lrun VD lwD
def tD : List (GlobalStep Nat E D) :=
  [.compute 2 (ueEnc uD + sg t15),
    .write gp (ueEnc uD) (sg t15),
    .compute 2 (ueEnc uD)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tD, k7.J ++ [⟨k7.η, creU, tD, none⟩], k7.η⟩
def s23 : S := { s22 with k := k8, right := setAt s22.right creU (some ⟨2, 7, 1, ΛD, 7⟩) }

theorem committable_D : LocalExecutionAtCount ℓ 0 VD lwD (some ΛD) := by
  refine ⟨⟨by simp [lwD], trivial, ⟨(by decide : ownerOf k7.M gp = some 2), by decide⟩, trivial, rfl⟩, fun h => by simp [lwD] at h⟩

theorem user_conforms_D : (WU.program I Ty.ue).Translation VD lwD := by
  refine ⟨uC2, by rw [VD_data]; exact ueDec_enc uC2, Or.inr ⟨lwD.take 0, lrun VD (lwD.take 0), uC2,
    [], _, uD, [.compute (ueEnc uD)], ?_,
    Or.inr (Or.inr (Or.inr ⟨1, m1, gp, 100, rfl, .head _, rfl, (fun _ _ _ h => nomatch h), rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_D.1⟩⟩
  exact .nil _ _

theorem realized_D : Execution ℓ k7.M 2 tD (applyPath k7.M tD) :=
  ⟨by simp [tD], ⟨⟨ueEnc uC2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨ueEnc uD, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step23 : CEMStep ℓ M0 s22 (.commit creU 2 7 0 lwD) s23 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tD) (r := some ΛD) rfl (by decide) committable_D
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_D⟩ ⟨creU, realized_D, by decide, rfl, rfl⟩ ⟨ΛD, viewAfterCommit_id _, rfl⟩
    (by simp [tD, PrescribedNames, allocatedName])

def s24 : S := { s23 with right := setAt s23.right creU none }

theorem step24 : CEMStep ℓ M0 s23 (.release creU 2 7) s24 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 25–27. `T` reads `task(1, 5)` through `g⁻` and replies `done(1, 50)` -/

def VT1 : LocalView E D := observe k8 3
def s25 : S :=
  { s24 with right := setAt s24.right creT (some ⟨3, 8, 0, VT1, 8⟩), issued := fun y => s24.issued y ∨ y = 8 }

theorem step25 : CEMStep ℓ M0 s24 (.acquire creT 3 8) s25 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide) (executable_of_no_empty_record (cre := creT) (by decide) (by decide) rfl)
    (by rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VT1_data : VT1.data = clEnc t0 := by decide

def lwT1 : List (LocalStep E D) :=
  [.read gn (0) (sg t15),
    .compute (clEnc t1),
    .compute (clEnc t1 + total [.w gn d150]),
    .write gn (clEnc t1 + total []) (sg d150),
    .compute (clEnc t2)]
def ΛT1 : LocalView E D := lrun VT1 lwT1
def tT1 : List (GlobalStep Nat E D) :=
  [.read gp (0) (sg t15),
    .compute 3 (clEnc t1),
    .compute 3 (clEnc t1 + total [.w gn d150]),
    .write gn (clEnc t1 + total []) (sg d150),
    .compute 3 (clEnc t2)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tT1, k8.J ++ [⟨k8.η, creT, tT1, none⟩], k8.η⟩
def s26 : S := { s25 with k := k9, right := setAt s25.right creT (some ⟨3, 8, 1, ΛT1, 8⟩) }

theorem committable_T1 : LocalExecutionAtCount ℓ 0 VT1 lwT1 (some ΛT1) := by
  refine ⟨⟨by simp [lwT1], ⟨(by decide : ownerOf k8.M gn = some 3), by decide⟩, trivial, trivial, ⟨(by decide : ownerOf k8.M gn = some 3), by decide⟩, trivial, rfl⟩, fun h => by simp [lwT1] at h⟩

theorem target_conforms_1 : clP.Translation VT1 lwT1 := by
  refine ⟨t0, by rw [VT1_data]; rfl, Or.inr ⟨lwT1.take 2, lrun VT1 (lwT1.take 2), t1,
    [.channel gn (sg t15)], _, t2, [.compute (clEnc t2)], ?_,
    Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩, Or.inl ⟨rfl, by simp [outSteps, actSteps, script, t1]⟩, rfl, _, committable_T1.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := t1) ⟨gn, t15, rfl⟩ ⟨gn, t15, rfl, rfl⟩ (.nil _ _)

theorem realized_T1 : Execution ℓ k8.M 3 tT1 (applyPath k8.M tT1) :=
  ⟨by simp [tT1], ⟨⟨by decide, by decide, clEnc t0, by decide⟩, by decide,
    ⟨clEnc t0 + sg t15, by decide, trivial⟩, rfl,
    ⟨clEnc t1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨clEnc t1 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step26 : CEMStep ℓ M0 s25 (.commit creT 3 8 0 lwT1) s26 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tT1) (r := some ΛT1) rfl (by decide) committable_T1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_T1⟩ ⟨creT, realized_T1, by decide, rfl, rfl⟩ ⟨ΛT1, viewAfterCommit_id _, rfl⟩
    (by simp [tT1, PrescribedNames, allocatedName])

def s27 : S := { s26 with right := setAt s26.right creT none }

theorem step27 : CEMStep ℓ M0 s26 (.release creT 3 8) s27 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 28–30. `T` moves its end `g⁻` over `e₃⁺` to `T₂` -/

def VT2 : LocalView E D := observe k9 3
def s28 : S :=
  { s27 with right := setAt s27.right creT (some ⟨3, 9, 0, VT2, 9⟩), issued := fun y => s27.issued y ∨ y = 9 }

theorem step28 : CEMStep ℓ M0 s27 (.acquire creT 3 9) s28 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide) (executable_of_no_empty_record (cre := creT) (by decide) (by decide) rfl)
    (by rintro (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VT2_data : VT2.data = clEnc t2 := by decide

def lwT2 : List (LocalStep E D) :=
  [.compute (clEnc t2 + total [.t gn e3p]),
    .transfer gn e3p,
    .compute (clEnc t3)]
def ΛT2 : LocalView E D := lrun VT2 lwT2
def tT2 : List (GlobalStep Nat E D) :=
  [.compute 3 (clEnc t2 + total [.t gn e3p]),
    .transfer gn e3p 4,
    .compute 3 (clEnc t3)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tT2, k9.J ++ [⟨k9.η, creT, tT2, none⟩], k9.η⟩
def s29 : S := { s28 with k := k10, right := setAt s28.right creT (some ⟨3, 9, 1, ΛT2, 9⟩) }

theorem committable_T2 : LocalExecutionAtCount ℓ 0 VT2 lwT2 (some ΛT2) := by
  refine ⟨⟨by simp [lwT2], trivial, ⟨(by decide : ownerOf k9.M gn = some 3), (by decide : ownerOf k9.M e3p = some 3)⟩, trivial, rfl⟩, fun h => by simp [lwT2] at h⟩

theorem target_conforms_2 : clP.Translation VT2 lwT2 := by
  exact ⟨t2, by rw [VT2_data]; rfl, Or.inr ⟨[], VT2, t2, [], _, t3, [.compute (clEnc t3)], .nil _ _,
    Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩, Or.inl ⟨rfl, by simp [outSteps, actSteps, script, t2]⟩, rfl, _, committable_T2.1⟩⟩

theorem realized_T2 : Execution ℓ k9.M 3 tT2 (applyPath k9.M tT2) :=
  ⟨by simp [tT2], ⟨⟨clEnc t2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨clEnc t2 + total [.t gn e3p], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step29 : CEMStep ℓ M0 s28 (.commit creT 3 9 0 lwT2) s29 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tT2) (r := some ΛT2) rfl (by decide) committable_T2
    ⟨⟨rfl, 4, rfl, rfl, rfl⟩, realized_T2⟩ ⟨creT, realized_T2, by decide, rfl, rfl⟩ ⟨ΛT2, viewAfterCommit_id _, rfl⟩
    (by simp [tT2, PrescribedNames, allocatedName])

def s30 : S := { s29 with right := setAt s29.right creT none }

theorem step30 : CEMStep ℓ M0 s29 (.release creT 3 9) s30 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 31–33. `U` records the result of `m₁`, ignores a retry of `m₁` (dispatched), admits `m₂` and dispatches it through `g⁺` -/

def VE : LocalView E D := observe k10 2
def s31 : S :=
  { s30 with right := setAt s30.right creU (some ⟨2, 10, 0, VE, 10⟩), issued := fun y => s30.issued y ∨ y = 10 }

theorem step31 : CEMStep ℓ M0 s30 (.acquire creU 2 10) s31 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VE_data : VE.data = ueEnc uD := by decide

def lwE : List (LocalStep E D) :=
  [.read gp (0) (sg d150),
    .compute (ueEnc uE1),
    .compute (ueEnc uE1),
    .compute (ueEnc uE2),
    .compute (ueEnc uE3 + sg t26),
    .write gp (ueEnc uE3) (sg t26),
    .compute (ueEnc uE3)]
def ΛE : LocalView E D := lrun VE lwE
def tE : List (GlobalStep Nat E D) :=
  [.read gn (0) (sg d150),
    .compute 2 (ueEnc uE1),
    .compute 2 (ueEnc uE1),
    .compute 2 (ueEnc uE2),
    .compute 2 (ueEnc uE3 + sg t26),
    .write gp (ueEnc uE3) (sg t26),
    .compute 2 (ueEnc uE3)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tE, k10.J ++ [⟨k10.η, creU, tE, none⟩], k10.η⟩
def s32 : S := { s31 with k := k11, right := setAt s31.right creU (some ⟨2, 10, 1, ΛE, 10⟩) }

theorem committable_E : LocalExecutionAtCount ℓ 0 VE lwE (some ΛE) := by
  refine ⟨⟨by simp [lwE], ⟨(by decide : ownerOf k10.M gp = some 2), by decide⟩, trivial, trivial, trivial, trivial, ⟨(by decide : ownerOf k10.M gp = some 2), by decide⟩, trivial, rfl⟩, fun h => by simp [lwE] at h⟩

theorem user_conforms_E : (WU.program I Ty.ue).Translation VE lwE := by
  refine ⟨uD, by rw [VE_data]; exact ueDec_enc uD, Or.inr ⟨lwE.take 4, lrun VE (lwE.take 4), uE2,
    [.channel gp (sg d150), .external m1, .external m2], _, uE3, [.compute (ueEnc uE3)], ?_,
    Or.inr (Or.inr (Or.inr ⟨2, m2, gp, 101, rfl, .head _, rfl, (fun _ _ _ h => nomatch h), rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_E.1⟩⟩
  refine StandardProgram.Intake.channel (P := WU.program I Ty.ue) (x1 := uE1) (.inl ⟨gp, d150, rfl⟩)
    (.inl ⟨gp, d150, rfl, .inr (.inr (.inr ⟨1, 50, rfl, rfl, rfl, rfl⟩))⟩) ?_
  refine StandardProgram.Intake.external (P := WU.program I Ty.ue) (x1 := uE1) (.inr ⟨m1, rfl⟩) (.inr ⟨m1, rfl, .inl rfl⟩) ?_
  exact StandardProgram.Intake.external (P := WU.program I Ty.ue) (x1 := uE2) (.inr ⟨m2, rfl⟩) (.inr ⟨m2, rfl, .inr ⟨rfl, admits_alice uE1 rfl m2 rfl, rfl⟩⟩) (.nil _ _)

theorem realized_E : Execution ℓ k10.M 2 tE (applyPath k10.M tE) :=
  ⟨by simp [tE], ⟨⟨by decide, by decide, ueEnc uD, by decide⟩, by decide,
    ⟨ueEnc uD + sg d150, by decide, trivial⟩, rfl,
    ⟨ueEnc uE1, by decide, trivial⟩, rfl,
    ⟨ueEnc uE1, by decide, trivial⟩, rfl,
    ⟨ueEnc uE2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨ueEnc uE3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step32 : CEMStep ℓ M0 s31 (.commit creU 2 10 0 lwE) s32 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tE) (r := some ΛE) rfl (by decide) committable_E
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_E⟩ ⟨creU, realized_E, by decide, rfl, rfl⟩ ⟨ΛE, viewAfterCommit_id _, rfl⟩
    (by simp [tE, PrescribedNames, allocatedName])

def s33 : S := { s32 with right := setAt s32.right creU none }

theorem step33 : CEMStep ℓ M0 s32 (.release creU 2 10) s33 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 34–36. `T₂`, the new owner of `g⁻`, reads `task(2, 6)` and replies `done(2, 60)` -/

def VW : LocalView E D := observe k11 4
def s34 : S :=
  { s33 with right := setAt s33.right creT2 (some ⟨4, 11, 0, VW, 11⟩), issued := fun y => s33.issued y ∨ y = 11 }

theorem step34 : CEMStep ℓ M0 s33 (.acquire creT2 4 11) s34 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide) (executable_of_no_empty_record (cre := creT2) (by decide) (by decide) rfl)
    (by rintro (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VW_data : VW.data = clEnc w0 := by decide

def lwW1 : List (LocalStep E D) :=
  [.read gn (0) (sg t26),
    .compute (clEnc w1),
    .compute (clEnc w1 + total [.w gn d260]),
    .write gn (clEnc w1 + total []) (sg d260),
    .compute (clEnc w2)]
def ΛW1 : LocalView E D := lrun VW lwW1
def tW1 : List (GlobalStep Nat E D) :=
  [.read gp (0) (sg t26),
    .compute 4 (clEnc w1),
    .compute 4 (clEnc w1 + total [.w gn d260]),
    .write gn (clEnc w1 + total []) (sg d260),
    .compute 4 (clEnc w2)]
def k12 : EMState Nat E D := ⟨applyPath k11.M tW1, k11.J ++ [⟨k11.η, creT2, tW1, none⟩], k11.η⟩
def s35 : S := { s34 with k := k12, right := setAt s34.right creT2 (some ⟨4, 11, 1, ΛW1, 11⟩) }

theorem committable_W1 : LocalExecutionAtCount ℓ 0 VW lwW1 (some ΛW1) := by
  refine ⟨⟨by simp [lwW1], ⟨(by decide : ownerOf k11.M gn = some 4), by decide⟩, trivial, trivial, ⟨(by decide : ownerOf k11.M gn = some 4), by decide⟩, trivial, rfl⟩, fun h => by simp [lwW1] at h⟩

theorem mover_conforms : clP.Translation VW lwW1 := by
  refine ⟨w0, by rw [VW_data]; rfl, Or.inr ⟨lwW1.take 2, lrun VW (lwW1.take 2), w1,
    [.channel gn (sg t26)], _, w2, [.compute (clEnc w2)], ?_,
    Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩, Or.inl ⟨rfl, by simp [outSteps, actSteps, script, w1]⟩, rfl, _, committable_W1.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := w1) ⟨gn, t26, rfl⟩ ⟨gn, t26, rfl, rfl⟩ (.nil _ _)

theorem realized_W1 : Execution ℓ k11.M 4 tW1 (applyPath k11.M tW1) :=
  ⟨by simp [tW1], ⟨⟨by decide, by decide, clEnc w0, by decide⟩, by decide,
    ⟨clEnc w0 + sg t26, by decide, trivial⟩, rfl,
    ⟨clEnc w1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨clEnc w1 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step35 : CEMStep ℓ M0 s34 (.commit creT2 4 11 0 lwW1) s35 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tW1) (r := some ΛW1) rfl (by decide) committable_W1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_W1⟩ ⟨creT2, realized_W1, by decide, rfl, rfl⟩ ⟨ΛW1, viewAfterCommit_id _, rfl⟩
    (by simp [tW1, PrescribedNames, allocatedName])

def s36 : S := { s35 with right := setAt s35.right creT2 none }

theorem step36 : CEMStep ℓ M0 s35 (.release creT2 4 11) s36 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ### 37–39. `U` records the result of `m₂` -/

def VF : LocalView E D := observe k12 2
def s37 : S :=
  { s36 with right := setAt s36.right creU (some ⟨2, 12, 0, VF, 12⟩), issued := fun y => s36.issued y ∨ y = 12 }

theorem step37 : CEMStep ℓ M0 s36 (.acquire creU 2 12) s37 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem VF_data : VF.data = ueEnc uE3 := by decide

def lwF : List (LocalStep E D) :=
  [.read gp (0) (sg d260),
    .compute (ueEnc uF),
    .compute (ueEnc uF)]
def ΛF : LocalView E D := lrun VF lwF
def tF : List (GlobalStep Nat E D) :=
  [.read gn (0) (sg d260),
    .compute 2 (ueEnc uF),
    .compute 2 (ueEnc uF)]
def k13 : EMState Nat E D := ⟨applyPath k12.M tF, k12.J ++ [⟨k12.η, creU, tF, none⟩], k12.η⟩
def s38 : S := { s37 with k := k13, right := setAt s37.right creU (some ⟨2, 12, 1, ΛF, 12⟩) }

theorem committable_F : LocalExecutionAtCount ℓ 0 VF lwF (some ΛF) := by
  refine ⟨⟨by simp [lwF], ⟨(by decide : ownerOf k12.M gp = some 2), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwF] at h⟩

theorem user_conforms_F : (WU.program I Ty.ue).Translation VF lwF := by
  refine ⟨uE3, by rw [VF_data]; exact ueDec_enc uE3, Or.inr ⟨lwF.take 2, lrun VF (lwF.take 2), uF,
    [.channel gp (sg d260)], _, uF, [.compute (ueEnc uF)], ?_,
    Or.inl ⟨rfl, rfl, List.cons_ne_nil _ _⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_F.1⟩⟩
  exact StandardProgram.Intake.channel (P := WU.program I Ty.ue) (x1 := uF) (.inl ⟨gp, d260, rfl⟩)
    (.inl ⟨gp, d260, rfl, .inr (.inr (.inr ⟨2, 60, rfl, rfl, rfl, rfl⟩))⟩) (.nil _ _)

theorem realized_F : Execution ℓ k12.M 2 tF (applyPath k12.M tF) :=
  ⟨by simp [tF], ⟨⟨by decide, by decide, ueEnc uE3, by decide⟩, by decide,
    ⟨ueEnc uE3 + sg d260, by decide, trivial⟩, rfl,
    ⟨ueEnc uF, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step38 : CEMStep ℓ M0 s37 (.commit creU 2 12 0 lwF) s38 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tF) (r := some ΛF) rfl (by decide) committable_F
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_F⟩ ⟨creU, realized_F, by decide, rfl, rfl⟩ ⟨ΛF, viewAfterCommit_id _, rfl⟩
    (by simp [tF, PrescribedNames, allocatedName])

def s39 : S := { s38 with right := setAt s38.right creU none }

theorem step39 : CEMStep ℓ M0 s38 (.release creU 2 12) s39 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## The run conforms: a typed Concrete Execution Model run (type stability) -/

theorem reg_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : W.registryProgram I Ty.reg Λ lw) :
    I.program .reg Λ lw := by rw [reg_program_eq]; exact h
theorem ue_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WU.program I Ty.ue).Translation Λ lw) :
    I.program .ue Λ lw := by rw [ue_program_eq]; exact h

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creR ∨ c = creU ∨ c = creT ∨ c = creT2

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc c0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, c0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (regEnc r0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.reg, r0, rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (ueEnc u0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.ue, u0, rfl, trivial, rfl⟩
  · have h3 : M0.2.lookup 3 = some (clEnc t0) := by decide
    rw [h3] at hd; cases hd
    exact ⟨.cl, t0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h4 : M0.2.lookup 4 = some (clEnc w0) := by decide
    rw [h4] at hd; cases hd
    exact ⟨.cl, w0, rfl, trivial, ⟨rfl, rfl⟩⟩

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

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s39 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .ue) (st := u0) (by rw [VA_data]; rfl) (ue_prog user_conforms_A)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .ue) (st := uA3) (by rw [VB_data]; rfl) (ue_prog user_conforms_B)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step8 rfl (τ := .cl) (st := c0) (by rw [VC_data]; rfl) (client_conforms)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step11 rfl (τ := .reg) (st := r0) (by rw [VR1_data]; rfl) (reg_prog registry_conforms_1)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step14 rfl (τ := .reg) (st := r0) (by rw [VR2_data]; rfl) (reg_prog registry_conforms_2)) <|
  .step (conformingStep_of_not_commit step15 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step17 rfl (τ := .reg) (st := r0) (by rw [VR3_data]; rfl) (reg_prog registry_conforms_3)) <|
  .step (conformingStep_of_not_commit step18 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step20 rfl (τ := .ue) (st := uB) (by rw [VCu_data]; rfl) (ue_prog user_conforms_C)) <|
  .step (conformingStep_of_not_commit step21 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step23 rfl (τ := .ue) (st := uC2) (by rw [VD_data]; rfl) (ue_prog user_conforms_D)) <|
  .step (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step25 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step26 rfl (τ := .cl) (st := t0) (by rw [VT1_data]; rfl) (target_conforms_1)) <|
  .step (conformingStep_of_not_commit step27 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step28 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step29 rfl (τ := .cl) (st := t2) (by rw [VT2_data]; rfl) (target_conforms_2)) <|
  .step (conformingStep_of_not_commit step30 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step31 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step32 rfl (τ := .ue) (st := uD) (by rw [VE_data]; rfl) (ue_prog user_conforms_E)) <|
  .step (conformingStep_of_not_commit step33 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step34 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step35 rfl (τ := .cl) (st := w0) (by rw [VW_data]; rfl) (mover_conforms)) <|
  .step (conformingStep_of_not_commit step36 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step37 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step38 rfl (τ := .ue) (st := uE3) (by rw [VF_data]; rfl) (ue_prog user_conforms_F)) <|
  .single (conformingStep_of_not_commit step39 (fun _ _ _ _ _ h => by cases h))

/-- Type stability on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k13.J).executor b = some c → Conforming c → k13.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k13.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run, and the general theorems on it -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creU 2 0, s1⟩,
   ⟨s1, .commit creU 2 0 0 lwA, s2⟩,
   ⟨s2, .release creU 2 0, s3⟩,
   ⟨s3, .acquire creU 2 1, s4⟩,
   ⟨s4, .commit creU 2 1 0 lwB, s5⟩,
   ⟨s5, .release creU 2 1, s6⟩,
   ⟨s6, .acquire creC 0 2, s7⟩,
   ⟨s7, .commit creC 0 2 0 lwC, s8⟩,
   ⟨s8, .release creC 0 2, s9⟩,
   ⟨s9, .acquire creR 1 3, s10⟩,
   ⟨s10, .commit creR 1 3 0 lwR1, s11⟩,
   ⟨s11, .release creR 1 3, s12⟩,
   ⟨s12, .acquire creR 1 4, s13⟩,
   ⟨s13, .commit creR 1 4 0 lwR2, s14⟩,
   ⟨s14, .release creR 1 4, s15⟩,
   ⟨s15, .acquire creR 1 5, s16⟩,
   ⟨s16, .commit creR 1 5 0 lwR3, s17⟩,
   ⟨s17, .release creR 1 5, s18⟩,
   ⟨s18, .acquire creU 2 6, s19⟩,
   ⟨s19, .commit creU 2 6 0 lwCu, s20⟩,
   ⟨s20, .release creU 2 6, s21⟩,
   ⟨s21, .acquire creU 2 7, s22⟩,
   ⟨s22, .commit creU 2 7 0 lwD, s23⟩,
   ⟨s23, .release creU 2 7, s24⟩,
   ⟨s24, .acquire creT 3 8, s25⟩,
   ⟨s25, .commit creT 3 8 0 lwT1, s26⟩,
   ⟨s26, .release creT 3 8, s27⟩,
   ⟨s27, .acquire creT 3 9, s28⟩,
   ⟨s28, .commit creT 3 9 0 lwT2, s29⟩,
   ⟨s29, .release creT 3 9, s30⟩,
   ⟨s30, .acquire creU 2 10, s31⟩,
   ⟨s31, .commit creU 2 10 0 lwE, s32⟩,
   ⟨s32, .release creU 2 10, s33⟩,
   ⟨s33, .acquire creT2 4 11, s34⟩,
   ⟨s34, .commit creT2 4 11 0 lwW1, s35⟩,
   ⟨s35, .release creT2 4 11, s36⟩,
   ⟨s36, .acquire creU 2 12, s37⟩,
   ⟨s37, .commit creU 2 12 0 lwF, s38⟩,
   ⟨s38, .release creU 2 12, s39⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22, rfl, step23, rfl, step24, rfl, step25, rfl, step26, rfl, step27, rfl, step28, rfl, step29, rfl, step30, rfl, step31, rfl, step32, rfl, step33, rfl, step34, rfl, step35, rfl, step36, rfl, step37, rfl, step38, rfl, step39, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-- Every commit of `R` on the run is one of the registry's (its retained histories). -/
theorem registry_translations : SatisfiedThroughout (fun h => ∀ c ∈ h, W.registryProgram I Ty.reg c.view c.steps) creR tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s10.right creR = some ⟨1, 3, 0, VR1, 3⟩))
    exact registry_conforms_1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s13.right creR = some ⟨1, 4, 0, VR2, 4⟩))
    exact registry_conforms_2
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s16.right creR = some ⟨1, 5, 0, VR3, 5⟩))
    exact registry_conforms_3

/-- Every commit of `U` on the run is one of the User executor's. -/
theorem user_translations : SatisfiedThroughout (fun h => ∀ c ∈ h, (WU.program I Ty.ue).Translation c.view c.steps) creU tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s1.right creU = some ⟨2, 0, 0, VA, 0⟩))
    exact user_conforms_A
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creU = some ⟨2, 1, 0, VB, 1⟩))
    exact user_conforms_B
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creU = some ⟨2, 6, 0, VCu, 6⟩))
    exact user_conforms_C
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s22.right creU = some ⟨2, 7, 0, VD, 7⟩))
    exact user_conforms_D
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s31.right creU = some ⟨2, 10, 0, VE, 10⟩))
    exact user_conforms_E
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s37.right creU = some ⟨2, 12, 0, VF, 12⟩))
    exact user_conforms_F

/-- The standard registry to member migration on the run for `R`
(`StandardRegistryWitness.satisfies_contract_throughout`). -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (fun h => W.registry.Contract h) creR tr :=
  StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := Ty.reg) coreRun valid_M0 regDec_enc messages
    (fun t _ d hd => by
      have h1 : M0.2.lookup 1 = some (regEnc r0) := by decide
      have hd' : d = regEnc r0 := Option.some.inj (hd.symm.trans h1)
      subst hd'
      exact ⟨r0, regDec_enc r0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    registry_translations

theorem user_creation (t : Nat) (d : D) (hd : creationData M0 (stateAt M0 tr t).k.J creU = some d) :
    WU.decode d = some u0 := by
  have h2 : M0.2.lookup 2 = some (ueEnc u0) := by decide
  have hd' : d = ueEnc u0 := Option.some.inj (hd.symm.trans h2)
  subst hd'
  exact ueDec_enc u0

/-- The User Executor contract on the run for `U`: the User Executor contract (`UserExecutor.Contract`:
    record retention, dispatch from acceptance, stable principal, delegations granted, routes from bindings)
    and the delegated responses, on its retained histories at every prefix of the run
    (`UserExecutorWitness.satisfies_contract_throughout`). -/
theorem user_satisfies_contract_throughout :
    SatisfiedThroughout (fun h => WU.executor.Contract h ∧
      WU.executor.ResponsesAuthorized WU.response WU.responseOf WU.respond h) creU tr :=
  UserExecutorWitness.satisfies_contract_throughout coreRun valid_M0 ueDec_enc
    (fun t _ d hd => ⟨u0, user_creation t d hd⟩) user_translations

/-- The User Executor contract task results on the run for `U` (`UserExecutorWitness.results_grounded`): a
    recorded result is kept or removed with its key retired, and a new one is a reply for its key read
    through the endpoint of the original dispatch for that key, written in an earlier commit. -/
theorem user_results_grounded_throughout :
    SatisfiedThroughout (fun h => WU.executor.ResultsGrounded WU.taskResults h) creU tr := by
  intro t ht
  have hl := retained_linked coreRun valid_M0 t ht creU
  have hB := user_translations t ht
  cases hh : retainedHistory creU (tr.take t) with
  | nil => intro k cm hk; simp at hk
  | cons c h' =>
    rw [hh] at hl hB
    have hd := hl.1
    exact UserExecutorWitness.results_grounded ueDec_enc (user_creation t _ hd) rfl (hd ▸ hl) hB

/-! ## Computed on the run -/

/-- Computed (deferred dispatch): `m₁` is accepted in the first commit of `U` (step 2), while
    its target has no route; the binding is resolved through `R` over later commits (steps 11,
    20); the dispatch `task(1, 5)` is written in a later commit (step 23) through the route
    `g⁺`, with receipt `100`, and reaches the far end `g⁻`, held by `T`. -/
theorem deferred_dispatch :
    k1.M.2.lookup 2 = some (ueEnc uA3) ∧ findKey 1 uA3.record = some (.accepted m1) ∧ uA3.routes = [] ∧
    k7.M.2.lookup 2 = some (ueEnc uC2) ∧ findKey 1 uC2.record = some (.accepted m1) ∧ uC2.routes = [(.target, gp, true)] ∧
    k8.M.2.lookup 2 = some (ueEnc uD) ∧ findKey 1 uD.record = some (.dispatched m1 100) ∧
    (observe k8 3).incoming gn = sg t15 ∧ ownerOf k8.M gn = some 3 :=
  ⟨by decide, rfl, rfl, by decide, rfl, rfl, by decide, rfl, by decide, by decide⟩

/-- Computed (retry while accepted): the retry of `m₁` in step 5 left the record and the sent
    dispatches unchanged (its intake ends in the state it started from), and no dispatch was
    written. -/
theorem retry_while_accepted :
    k2.M.2.lookup 2 = some (ueEnc uB) ∧ uB.record = uA3.record ∧ uB.sent = [] ∧ (observe k2 1).incoming e1n = sg cA + sg cB :=
  ⟨by decide, rfl, rfl, by decide⟩

/-- Computed (retry after dispatch): the retry of `m₁` in step 32 is ignored; the record keeps
    `dispatched(m₁, 100)`, the receipt, for key `1`, and only one `task` for key `1` was written. -/
theorem retry_after_dispatch_receipt :
    findKey 1 uE1.record = some (.dispatched m1 100) ∧ uE2.record = (2, .accepted m2) :: uE1.record ∧
    findKey 1 uF.record = some (.dispatched m1 100) := ⟨rfl, rfl, rfl⟩

/-- The receipt and the result of `m₁` are visible to alice, `U`'s principal, at the end of the
    run (the User Executor contract egress, with no observer policy beyond the principal). -/
theorem receipt_visible :
    WU.executor.Visible WU.taskResults (fun _ _ _ => False) 1 (ueEnc uF) (.status 1 (.dispatched m1 100)) ∧
    WU.executor.Visible WU.taskResults (fun _ _ _ => False) 1 (ueEnc uF) (.result 1 50) := by
  have hx : WU.decode (ueEnc uF) = some uF := ueDec_enc uF
  refine ⟨⟨?_, 1, ?_, .inl rfl⟩, ⟨?_, .dispatched m1 100, 1, ?_, ?_, .inl rfl⟩⟩
  · rw [UserExecutorWitness.record_of hx]; rfl
  · rw [UserExecutorWitness.principal_of hx]; rfl
  · simp [UserExecutorWitness.taskResults, hx]; rfl
  · rw [UserExecutorWitness.record_of hx]; rfl
  · rw [UserExecutorWitness.principal_of hx]; rfl

/-- Computed (another principal's credential): bob's credential verifies, and bob is allowed,
    but bob is neither `U`'s principal nor a delegate, so `BoundAuthorized` fails and his input
    is never admitted: no record entry for its key at any commit of `U`. -/
theorem other_principal_refused :
    auth mb.cred = some (2, ()) ∧ ¬ WU.Admits u0 mb ∧ findKey 7 uA2.record = none ∧ findKey 7 uF.record = none := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  rintro ⟨u, c, h, -, hu | hu⟩
  · change auth 2 = some (u, c) at h
    simp only [auth, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hu; exact absurd hu (by decide)
  · exact absurd hu (by simp [u0])

/-- Computed (wrong target): `R` answers `notFound` for the unregistered name `other`; `U`
    ignores the answer, so `other` never gets a route, and alice's `m₃` for it stays accepted
    and is never dispatched. -/
theorem wrong_target_not_dispatched :
    entryOf Nm.other r0.table = none ∧ (observe k5 2).incoming e1p = sg rep0 + sg rep1 ∧
    (∀ p b, (Nm.other, p, b) ∉ uF.routes) ∧ findKey 3 uF.record = some (.accepted m3) ∧
    ∀ κ p, (κ, p) ∈ uF.sent → κ ≠ 3 := by
  refine ⟨rfl, by decide, ?_, rfl, ?_⟩
  · intro p b h; simp [uF, uE3, uE2, uE1, uD, uC2] at h
  · intro κ p h; simp [uF, uE3, uE2, uE1, uD] at h; rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-- Computed (an end that is not an admin end cannot register): `R` has no admin end, the
    register handler requires one (`p ∈ admin`), and after `R` read `rq(other, e₀⁺)` through
    `e₀⁻` its table is unchanged. -/
theorem register_without_admin_dropped :
    e0n ∉ r0.admin ∧ k6.M.2.lookup 1 = some (regEnc r0) ∧ r0.table = [(.target, e2p)] :=
  ⟨by simp [r0, emptyRS], by decide, rfl⟩

/-- Computed (delivery is not claimed when the far end moves): the binding names `T`'s
    registration (`target ↦ e₂⁺`, far end `e₂⁻` held by `T`), but before `m₂` is dispatched `T`
    moved `g⁻` to `T₂`: at the dispatch and at the read `T₂` holds `g⁻`, so conditional delivery's retention
    hypothesis fails for `T`, and the reply recorded as `m₂`'s result is `T₂`'s. -/
theorem delivery_to_mover :
    entryOf Nm.target r0.table = some e2p ∧ ownerOf k10.M e2n = some 3 ∧
    ownerOf k10.M gn = some 4 ∧ ownerOf k11.M gn = some 4 ∧ (observe k11 4).incoming gn = sg t26 ∧
    findKey 2 uF.results = some 60 ∧ findKey 2 uF.sent = some gp :=
  ⟨rfl, by decide, by decide, by decide, by decide, rfl, rfl⟩

end Entelia.SEL.Runs.Routing
