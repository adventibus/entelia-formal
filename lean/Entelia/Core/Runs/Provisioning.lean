/-
  Entelia-Core — The provisioning run (`spec/core.md`: formalization of the contracts step 5)

  A Concrete Execution Model instance whose five types are Standard Programs: the User (the User program,
  `UserRootParams.userProgram`), the Generic Registry witness as Root (`Witness/GenericRegistry.lean`), the
  Generic Provider witness (`Witness/GenericProvider.lean`), and two scripted programs that exist only to
  exercise the run, a client `cli` and the provisioned `child`. The instance and the scripts
  are witness choices, not Core concepts.

  Environment interpretation: registry data has RegistryRef `Self` (a self environment, an independent
  registry); every other type has no RegistryRef (the clause is void for it, which is not a self environment).

  `M₀ = {u, r}` (bootstrap): `u = 0` with `{user []}`, `r = 1` (Root) with an empty table, `e₀⁻`
  reserved, one channel `e₀`, `e₀⁺` owned by `u` and `e₀⁻` by `r`. The run:
  1. `u` takes in `[send create(1,1), send create(2,2)]` and writes both on `e₀⁺`;
  2. Root reads both through `e₀⁻` (two jobs) and creates the provider `P` (`1 ↦ e₁⁺`);
  3. Root creates the client `C` (`2 ↦ e₂⁺`);
  4. `C` writes `lookup(1)` through `e₂⁻`;
  5. Root reads it through `e₂⁺` and answers it by fresh binding: `g⁺` to `C`, `g⁻` to `P`;
  6. `C` writes two provisioning requests, `prov(1)` and `prov(0)`, through `g⁺`;
  7. `P` reads both through `g⁻` and executes `prov(1)`: it spawns the child with one access
     grant, a dup across `e₁⁻` (its endpoint to Root) whose new end it transfers to the child,
     hands `f₅⁺` to `C` over `g⁻` and answers `ok [f₅⁺]`;
  8. `P` refuses `prov(0)` with a written refusal (`Prov` allows only `prov(1)`);
  9. the child writes `lookup(2)` through its granted endpoint `f₄⁺`;
  10. Root reads it through `f₄⁻` and answers it: the child gets an endpoint to `C`.
  Releases and reacquisitions let Root, `C` and `P` observe new arrivals.
-/

import Entelia.Core.Witness.GenericRegistry
import Entelia.Core.Bootstrap.Proofs.User
import Entelia.Core.Contract.Proofs.Provisioning

namespace Entelia.Core.Runs.Provisioning

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness

/-! ## Messages and types -/

abbrev E := ChannelName Nat Nat

abbrev Req := Bootstrap.RootRequest Nat E Nat
abbrev It := Bootstrap.AdminItem Nat E Nat

/-- Messages: the states of the five types (the witnesses' queues as message chains),
    registry requests, provisioning requests, and answers. -/
inductive Msg where
  | user (l : List It)
  | reg (D : List (Nat × Endpoint E)) (res : List (Endpoint E)) (nq : Nat) (q : Msg)
  | prov (q : Msg)
  | cli (k : Nat)
  | child (sent : Bool)
  | qnil
  | qcons (m : Msg) (ρ : Endpoint E) (s : Nat) (rest : Msg)
  | pcons (m : Msg) (ρ : Option (Endpoint E)) (rest : Msg)
  | req (r : Req)
  | provReq (k : Nat)
  | ok (m : Msg) (Ns : List (Endpoint E))
  | refused (m : Msg)
  deriving DecidableEq, Inhabited

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l

/-- The registry queue as a message chain. -/
def encQ : List (Witness.RegistryJob E Msg) → Msg
  | [] => .qnil
  | (m, ρ, s) :: Q => .qcons m ρ s (encQ Q)

def decQ : Msg → Option (List (Witness.RegistryJob E Msg))
  | .qnil => some []
  | .qcons m ρ s r => (decQ r).map ((m, ρ, s) :: ·)
  | _ => none

theorem decQ_encQ : ∀ Q, decQ (encQ Q) = some Q
  | [] => rfl
  | (m, ρ, s) :: Q => by simp [encQ, decQ, decQ_encQ Q]

theorem encQ_of_decQ : ∀ (q : Msg) (Q : List (Witness.RegistryJob E Msg)), decQ q = some Q → q = encQ Q
  | .qnil, Q, h => by cases h; rfl
  | .qcons m ρ s r, Q, h => by
    cases hr : decQ r with
    | none => simp [decQ, hr] at h
    | some Q' =>
      simp only [decQ, hr, Option.map_some, Option.some.injEq] at h
      subst h; rw [encQ_of_decQ r Q' hr]; rfl
  | .user _, _, h | .reg _ _ _ _, _, h | .prov _, _, h | .cli _, _, h | .child _, _, h
  | .pcons _ _ _, _, h | .req _, _, h | .provReq _, _, h | .ok _ _, _, h | .refused _, _, h => by
    cases h

/-- The provider queue as a message chain. -/
def encP : List (Msg × Option (Endpoint E)) → Msg
  | [] => .qnil
  | (m, ρ) :: Q => .pcons m ρ (encP Q)

def decP : Msg → Option (List (Msg × Option (Endpoint E)))
  | .qnil => some []
  | .pcons m ρ r => (decP r).map ((m, ρ) :: ·)
  | _ => none

theorem decP_encP : ∀ Q, decP (encP Q) = some Q
  | [] => rfl
  | (m, ρ) :: Q => by simp [encP, decP, decP_encP Q]

theorem encP_of_decP : ∀ (q : Msg) (Q : List (Msg × Option (Endpoint E))), decP q = some Q → q = encP Q
  | .qnil, Q, h => by cases h; rfl
  | .pcons m ρ r, Q, h => by
    cases hr : decP r with
    | none => simp [decP, hr] at h
    | some Q' =>
      simp only [decP, hr, Option.map_some, Option.some.injEq] at h
      subst h; rw [encP_of_decP r Q' hr]; rfl
  | .user _, _, h | .reg _ _ _ _, _, h | .prov _, _, h | .cli _, _, h | .child _, _, h
  | .qcons _ _ _ _, _, h | .req _, _, h | .provReq _, _, h | .ok _ _, _, h | .refused _, _, h => by
    cases h

/-- The types. -/
inductive Ty where
  | user
  | root
  | prov
  | cli
  | child
  deriving DecidableEq

def St : Ty → Type
  | .user => List It
  | .root => RegistryState Nat E Msg
  | .prov => List (Msg × Option (Endpoint E))
  | .cli => Nat
  | .child => Bool

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.user, l⟩ => .user l
  | ⟨.root, x⟩ => .reg x.D x.reserved x.nextSeq (encQ x.queue)
  | ⟨.prov, x⟩ => .prov (encP x)
  | ⟨.cli, k⟩ => .cli k
  | ⟨.child, b⟩ => .child b

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .user l => some ⟨.user, l⟩
  | .reg D res nq q => (decQ q).map fun Q => ⟨.root, ⟨D, res, Q, nq⟩⟩
  | .prov q => (decP q).map fun Q => ⟨.prov, Q⟩
  | .cli k => some ⟨.cli, k⟩
  | .child b => some ⟨.child, b⟩
  | _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.user, _⟩ => rfl
  | ⟨.root, x⟩ => by
    show (decQ (encQ x.queue)).map _ = _
    rw [decQ_encQ]; rfl
  | ⟨.prov, x⟩ =>
    congrArg (Option.map (fun Q : List (Msg × Option (Endpoint E)) => (⟨Ty.prov, Q⟩ : Σ τ : Ty, St τ)))
      (decP_encP x)
  | ⟨.cli, _⟩ => rfl
  | ⟨.child, _⟩ => rfl

theorem enc_of_decM (m : Msg) (x : Σ τ : Ty, St τ) (h : decM m = some x) : m = enc x := by
  cases m with
  | user l => cases h; rfl
  | reg D res nq q =>
    change (decQ q).map _ = _ at h
    cases hq : decQ q with
    | none => rw [hq] at h; cases h
    | some Q =>
      rw [hq] at h; cases h; rw [encQ_of_decQ q Q hq]; rfl
  | prov q =>
    change (decP q).map _ = _ at h
    cases hq : decP q with
    | none => rw [hq] at h; cases h
    | some Q =>
      rw [hq] at h; cases h; rw [encP_of_decP q Q hq]; rfl
  | cli k => cases h; rfl
  | child b => cases h; rfl
  | qnil | qcons _ _ _ _ | pcons _ _ _ | req _ | provReq _ | ok _ _ | refused _ => cases h

def Init : (τ : Ty) → St τ → Prop
  | .user, l => l = []
  | .root, x => x.queue = [] ∧ x.nextSeq = 0
  | .prov, x => x = []
  | .cli, k => k = (0 : Nat)
  | .child, b => b = false

/-- The instance without programs, over which the programs are written. -/
abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

theorem dec0_iff (d : D) (x : Σ τ : Ty, St τ) : I0.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

/-! ## The protocol, the roles and the parameters -/

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩

/-- Answers: `ok N` and `refused`; no `Stop`; no environment messages in this run. -/
def π : Protocol E Msg where
  ans
    | .ok m Ns => some (m, .ok Ns)
    | .refused m => some (m, .refused)
    | _ => none
  stop _ := False
  env _ := none

def toReq : Req → Registry.Request Nat Nat E
  | .create n k => .create n k
  | .register n f => .register n f
  | .unregister n => .unregister n
  | .lookup n => .lookup n

def regOf : Msg → Option (Registry.Request Nat Nat E)
  | .req r => some (toReq r)
  | _ => none

def regEnc (x : RegistryState Nat E Msg) : D := mk [.reg x.D x.reserved x.nextSeq (encQ x.queue)]

def regGet (d : D) : Option (RegistryState Nat E Msg) :=
  match MessageMultiset.theOnly d with
  | some (.reg D res nq q) => (decQ q).map fun Q => ⟨D, res, Q, nq⟩
  | _ => none

theorem regGet_enc (x : RegistryState Nat E Msg) : regGet (regEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.reg x.D x.reserved x.nextSeq (encQ x.queue))) with
    | some (.reg D res nq q) => (decQ q).map fun Q => (⟨D, res, Q, nq⟩ : RegistryState Nat E Msg)
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]
  show (decQ (encQ x.queue)).map _ = _
  rw [decQ_encQ]; rfl

/-- The initial data of a created child, by kind: `1` a provider, `2` a client. -/
def initOf : Nat → D
  | 1 => mk [.prov .qnil]
  | 2 => mk [.cli 0]
  | _ => mk [.child false]

/-- The environment interpretation: registry data has RegistryRef `Self` (a self environment); data of
    every other type has none. -/
def envRef (d : D) : Option (RegistryRef E) :=
  match regGet d with
  | some _ => some .self
  | none => none

/-- Root's provider part: only Create, of a provider or a client. -/
def regProvider : Provider.Role E Msg where
  isRequest _ := False
  accepts _ _ _ := False
  prov _ r m v ks := r = none ∧ ks = [] ∧ ∃ n k, m = .req (.create n k) ∧ (k = 1 ∨ k = 2) ∧
    v = initOf k

/-- Root's role: configuration (Create, Register, Unregister) only through `e₀⁻`, Lookup
    through any endpoint. -/
def regRole : Registry.Role Nat Nat E Msg where
  request := regOf
  entry d n := (regGet d).bind fun x => entryOf n x.D
  reserved d p := ∃ x, regGet d = some x ∧ p ∈ x.reserved
  allow _ p μ := match μ with
    | .req (.lookup _) => True
    | .req _ => p = e0n
    | _ => False
  provider := regProvider

def ρE : EnvironmentInterpretation E D := Registry.environment regRole envRef

def WR : GenericRegistry Nat Nat E Msg where
  π := π
  role := regRole
  ρE := ρE
  okMsg := .ok
  refusalMsg := .refused
  enc := regEnc
  get := regGet

def provEnc (x : List (Msg × Option (Endpoint E))) : D := mk [.prov (encP x)]

def provGet (d : D) : Option (List (Msg × Option (Endpoint E))) :=
  match MessageMultiset.theOnly d with
  | some (.prov q) => decP q
  | _ => none

theorem provGet_enc (x : List (Msg × Option (Endpoint E))) : provGet (provEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.prov (encP x))) with
    | some (.prov q) => decP q
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]
  exact decP_encP x

/-- The provider's role: every provisioning request is accepted at intake; `Prov` allows the
    child `{child false}` for `prov(1)` only, with any access grants. -/
def provRole : Provider.Role E Msg where
  isRequest m := ∃ k, m = .provReq k
  accepts _ _ _ := True
  prov _ _ m v _ := m = .provReq 1 ∧ v = mk [.child false]

def WP : GenericProvider E Msg where
  π := π
  role := provRole
  ρE := ρE
  okMsg := .ok
  refusalMsg := .refused
  enc := provEnc
  get := provGet

/-! ## The User and the two scripted programs -/

/-- The User's parameters (the User program): `e₀⁺` and requests as single messages. Only the User part
    of `UserRootParams` is used: Root is the registry witness, not `UserRootParams.rootProgram`. -/
def A : Bootstrap.UserRootParams Nat E Nat D where
  e0 := e0p
  requestEnc r := mk [.req r]
  requestDec d := match MessageMultiset.theOnly d with
    | some (.req r) => some r
    | _ => none
  init := initOf
  userEnc l := mk [.user l]
  userDec d := match MessageMultiset.theOnly d with
    | some (.user l) => some l
    | _ => none
  rootEnc _ := 0
  rootDec _ := none

def lk1 : Msg := .req (.lookup 1)
def lk2 : Msg := .req (.lookup 2)
def pr1 : Msg := .provReq 1
def pr0 : Msg := .provReq 0

/-- The client: `lookup(1)`, then `prov(1)` and `prov(0)`, each through an endpoint it owns. -/
def cliP : StandardProgram I0 Ty.cli where
  X := Nat
  Control := Nat
  control k := k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cli k) => some k
    | _ => none
  enc k := mk [.cli k]
  Init k := k = 0
  Admit _ _ _ := False
  H _ _ _ _ := False
  T _ x o x' :=
    (x = 0 ∧ x' = 1 ∧ ∃ p, o = [.compute (mk [.cli 0] + MessageMultiset.single lk1),
      .write p (mk [.cli 0]) (MessageMultiset.single lk1)]) ∨
    (x = 1 ∧ x' = 2 ∧ ∃ p, o = [.compute (mk [.cli 1] + MessageMultiset.single pr1),
      .write p (mk [.cli 1]) (MessageMultiset.single pr1), .compute (mk [.cli 1] + MessageMultiset.single pr0),
      .write p (mk [.cli 1]) (MessageMultiset.single pr0)])
  Rest _ _ := True
  Rt a b := b = a + 1
  Rh _ _ := False

/-- The child: `lookup(2)` once, through an endpoint it owns. -/
def childP : StandardProgram I0 Ty.child where
  X := Bool
  Control := Bool
  control b := b
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.child b) => some b
    | _ => none
  enc b := mk [.child b]
  Init b := b = false
  Admit _ _ _ := False
  H _ _ _ _ := False
  T _ x o x' := x = false ∧ x' = true ∧
    ∃ p, o = [.compute (mk [.child false] + MessageMultiset.single lk2), .write p (mk [.child false]) (MessageMultiset.single lk2)]
  Rest _ _ := True
  Rt a b := a = false ∧ b = true
  Rh _ _ := False

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user => (A.userProgram I0 Ty.user).Translation
  | .root => (WR.program I0 Ty.root).Translation
  | .prov => (WP.program I0 Ty.prov).Translation
  | .cli => cliP.Translation
  | .child => childP.Translation

/-- The Concrete Execution Model instance of the run. -/
abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def programOf : (τ : I.T) → StandardProgram I τ
  | .user => A.userProgram I Ty.user
  | .root => WR.program I Ty.root
  | .prov => WP.program I Ty.prov
  | .cli => cliP.reindex I Ty.cli
  | .child => childP.reindex I Ty.child

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .user => (StandardProgram.reindex_translation (P := A.userProgram I0 Ty.user) (I' := I) (τ' := Ty.user) rfl).symm
  | .root => (StandardProgram.reindex_translation (P := WR.program I0 Ty.root) (I' := I) (τ' := Ty.root) rfl).symm
  | .prov => (StandardProgram.reindex_translation (P := WP.program I0 Ty.prov) (I' := I) (τ' := Ty.prov) rfl).symm
  | .cli => (StandardProgram.reindex_translation (P := cliP) (I' := I) (τ' := Ty.cli) rfl).symm
  | .child => (StandardProgram.reindex_translation (P := childP) (I' := I) (τ' := Ty.child) rfl).symm

theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

/-! ## Program refinement: the five are well-formed Standard Programs, hence Typed Program Model types -/

theorem typeOf_single_enc (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

theorem initOf_typed (k : Nat) : TypedInitialData I (initOf k) := by
  match k with
  | 0 => exact ⟨.child, false, rfl, rfl⟩
  | 1 => exact ⟨.prov, [], rfl, rfl⟩
  | 2 => exact ⟨.cli, (0 : Nat), rfl, rfl⟩
  | _ + 3 => exact ⟨.child, false, rfl, rfl⟩

theorem user_wellFormed : (A.userProgram I Ty.user).WellFormed :=
  A.user_wellFormed (fun _ => rfl) (fun l => typeOf_single_enc ⟨.user, l⟩)

theorem root_wellFormed : (WR.program I Ty.root).WellFormed :=
  WR.wellFormed regGet_enc (fun x => typeOf_single_enc ⟨.root, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ ⟨_, _, _, k, _, _, hv⟩ => hv ▸ initOf_typed k)

theorem provider_wellFormed : (WP.program I Ty.prov).WellFormed :=
  WP.wellFormed provGet_enc (fun x => typeOf_single_enc ⟨.prov, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ ⟨_, hv⟩ => hv ▸ ⟨.child, false, rfl, rfl⟩)

theorem client_wellFormed : (programOf .cli).WellFormed where
  dec_enc _ := rfl
  typed k := typeOf_single_enc ⟨.cli, k⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ (⟨_, _, p, rfl⟩ | ⟨_, _, p, rfl⟩) hs <;> simp at hs
  no_read := by
    rintro _ x o _ p u v (⟨_, _, q, rfl⟩ | ⟨_, _, q, rfl⟩) hs <;> simp at hs

theorem child_wellFormed : (programOf .child).WellFormed where
  dec_enc _ := rfl
  typed b := typeOf_single_enc ⟨.child, b⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ ⟨_, _, p, rfl⟩ hs
    simp at hs
  no_read := by
    rintro _ x o _ p u v ⟨_, _, q, rfl⟩ hs
    simp at hs

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .user => user_wellFormed
  | .root => root_wellFormed
  | .prov => provider_wellFormed
  | .cli => client_wellFormed
  | .child => child_wellFormed

/-- Program refinement for this instance: the five types are Typed Program Model types (executor type,
clauses 1–4). -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem keptFor_all : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => instance_program_eq τ) (fun τ _ => wellFormed τ)

theorem initAgree : ∀ τ, StandardProgram.InitAgree I τ (programOf τ)
  | .user => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.user, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩
  | .root => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.root, s0⟩).1 hd; subst h; exact ⟨s0, regGet_enc s0, hi⟩
  | .prov => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.prov, s0⟩).1 hd; subst h; exact ⟨s0, provGet_enc s0, hi⟩
  | .cli => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.cli, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩
  | .child => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.child, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- Root's initial state: an empty table, `e₀⁻` reserved, no jobs. -/
def xR0 : RegistryState Nat E Msg := ⟨[], [e0n], [], 0⟩

/-- `M₀ = {u, r}` with one channel (bootstrap). -/
def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 (mk [.user []])).insert 1 (regEnc xR0))

def creU : ExecutorIdentity Nat := .initial 0
def creR : ExecutorIdentity Nat := .initial 1

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  subst hc
  cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem executable_of {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

/-- The view a local execution reaches (`applyLocalStep` is total except on `terminate`). -/
def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## 1. `u` writes `create(1,1)` and `create(2,2)` on `e₀⁺` -/

def ΛU0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creU (some ⟨0, 0, 0, ΛU0, 0⟩),
            issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creU 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide)
    (executable_of (cre := creU) (by decide) (by decide) rfl) (fun h => h))
    (fun _ _ _ _ _ h => by cases h)

def r1 : Req := .create 1 1
def r2 : Req := .create 2 2
def μ1 : Msg := .req r1
def μ2 : Msg := .req r2
def m1 : D := A.requestEnc r1
def m2 : D := A.requestEnc r2

def l1 : List It := [.send r1, .send r2]
def dU1 : D := A.userEnc l1

def lwU1 : List (LocalStep E D) :=
  [.compute dU1, .compute (dU1 + m1), .write e0p dU1 m1, .compute (dU1 + m2), .write e0p dU1 m2,
    .compute (A.userEnc [])]
def ΛU1 : LocalView E D := lrun ΛU0 lwU1
def tU1 : List (GlobalStep Nat E D) :=
  [.compute 0 dU1, .compute 0 (dU1 + m1), .write e0p dU1 m1, .compute 0 (dU1 + m2), .write e0p dU1 m2,
    .compute 0 (A.userEnc [])]
def k1 : EMState Nat E D := ⟨applyPath k0.M tU1, k0.J ++ [⟨k0.η, creU, tU1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creU (some ⟨0, 0, 1, ΛU1, 0⟩) }

theorem committable_U1 : LocalExecutionAtCount ℓ 0 ΛU0 lwU1 (some ΛU1) :=
  ⟨⟨by simp [lwU1], trivial, trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩,
    trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwU1] at h⟩

theorem ΛU0_data : ΛU0.data = mk [.user []] := by decide

theorem user_conforms_1 : (A.userProgram I Ty.user).Translation ΛU0 lwU1 := by
  refine ⟨[], by rw [ΛU0_data]; rfl, Or.inr ⟨[.compute dU1], { ΛU0 with data := dU1 }, l1,
    [.external l1], _, [], [.compute (A.userEnc [])], ?_,
    Or.inr (Or.inl ⟨[r1, r2], by simp, rfl, rfl⟩), Or.inl ⟨rfl, by simp [Bootstrap.UserRootParams.sendFragment]⟩,
    rfl, _, committable_U1.1⟩⟩
  exact StandardProgram.Intake.external (P := A.userProgram I Ty.user) (x1 := l1) trivial rfl (.nil _ _)

theorem realized_U1 : Execution ℓ k0.M 0 tU1 (applyPath k0.M tU1) :=
  ⟨by simp [tU1], ⟨⟨mk [.user []], by decide, trivial⟩, rfl, ⟨dU1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨dU1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨dU1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creU 0 0 0 lwU1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU1) (r := some ΛU1) rfl (by decide) committable_U1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_U1⟩ ⟨creU, realized_U1, by decide, rfl, rfl⟩
    ⟨ΛU1, updR_id _, rfl⟩ (by simp [tU1, PrescribedNames, allocatedName])

/-! ## 2. Root reads both requests and creates the provider -/

def ΛR0 : LocalView E D := observe k1 1
def s3 : S :=
  { s2 with right := setAt s2.right creR (some ⟨1, 1, 0, ΛR0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 1 }

theorem step3 : CEMStep ℓ M0 s2 (.acquire creR 1 1) s3 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem arrived1 : ΛR0.incoming e0n = m1 + m2 := by decide

theorem ΛR0_data : ΛR0.data = regEnc xR0 := by decide

/-- The channel to the provider: canonical name `(1, 0, 6)`. -/
def e1 : E := .allocated 1 0 6
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

def vP : D := initOf 1
def ok1 : D := MessageMultiset.single (.ok μ1 [])
def ok2 : D := MessageMultiset.single (.ok μ2 [])

def xR1 : RegistryState Nat E Msg := xR0.enqueue μ1 e0n
def xR2 : RegistryState Nat E Msg := xR1.enqueue μ2 e0n
def xR3 : RegistryState Nat E Msg := ⟨[(1, e1p)], [e0n], [(μ2, e0n, 1)], 2⟩

def lwR1 : List (LocalStep E D) :=
  [.read e0n m2 m1, .compute (regEnc xR1), .read e0n 0 m2, .compute (regEnc xR2),
    .compute (regEnc xR2 + vP), .spawn vP e1 .pos, .compute (regEnc xR3 + ok1),
    .write e0n (regEnc xR3) ok1, .compute (regEnc xR3)]
def ΛR1 : LocalView E D := lrun ΛR0 lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read e0p m2 m1, .compute 1 (regEnc xR1), .read e0p 0 m2, .compute 1 (regEnc xR2),
    .compute 1 (regEnc xR2 + vP), .spawn 1 2 vP e1 .pos, .compute 1 (regEnc xR3 + ok1),
    .write e0n (regEnc xR3) ok1, .compute 1 (regEnc xR3)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) := by
  refine ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨⟨regEnc xR2, rfl⟩, ?_⟩, trivial, ⟨Or.inl (by decide : ownerOf k1.M e0n = some 1), rfl⟩, trivial,
    rfl⟩, fun h => by simp [lwR1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR0, observe] at h <;> revert h <;> decide

/-- Root's first commit is a step of the registry witness: two accepted reads through `e₀⁻`,
    then the Create of the head job. -/
theorem root_conforms_1 : (WR.program I Ty.root).Translation ΛR0 lwR1 := by
  refine ⟨xR0, by rw [ΛR0_data]; exact regGet_enc xR0, Or.inr ⟨lwR1.take 4,
    lrun ΛR0 (lwR1.take 4), xR2, [.channel e0n m1, .channel e0n m2],
    [.compute (regEnc xR2 + vP), .spawn vP e1 .pos, .compute (regEnc xR3 + ok1),
      .write e0n (regEnc xR3) ok1], xR3, [.compute (regEnc xR3)], ?_,
    Or.inr ⟨μ1, e0n, 0, [(μ2, e0n, 1)], rfl, Or.inr (Or.inr (Or.inl
      ⟨1, 1, vP, e1, .pos, rfl, rfl, by decide, ⟨rfl, rfl, 1, 1, rfl, Or.inl rfl, rfl⟩,
        Or.inl rfl, rfl, rfl⟩))⟩,
    Or.inl ⟨rfl, by simp [GenericRegistry.createSteps, GenericRegistry.answerSteps]⟩, rfl, _, committable_R1.1⟩⟩
  refine StandardProgram.Intake.channel (P := WR.program I Ty.root) (x1 := xR1) ⟨e0n, μ1, rfl⟩
    ⟨e0n, μ1, rfl, Or.inr ⟨Or.inl ⟨by decide, rfl⟩, rfl⟩⟩ ?_
  refine StandardProgram.Intake.channel (P := WR.program I Ty.root) (x1 := xR2) ⟨e0n, μ2, rfl⟩
    ⟨e0n, μ2, rfl, Or.inr ⟨Or.inl ⟨by decide, rfl⟩, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_R1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc xR0, by decide⟩, by decide,
    ⟨regEnc xR0 + m1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, regEnc xR1, by decide⟩, by decide,
    ⟨regEnc xR1 + m2, by decide, trivial⟩, rfl,
    ⟨regEnc xR2, by decide, trivial⟩, rfl,
    ⟨regEnc xR2, by decide, by decide, by decide⟩, rfl,
    ⟨regEnc xR2 + vP, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xR3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step4 : CEMStep ℓ M0 s3 (.commit creR 1 1 0 lwR1) s4 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, 2, e1, rfl, rfl, rfl, rfl, (setAt_id_self e1).symm⟩, realized_R1⟩
    ⟨creR, realized_R1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName, e1])

/-! ## 3. Root creates the client -/

/-- The channel to the client: canonical name `(1, 1, 2)`. -/
def e2 : E := .allocated 1 1 2
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩

def vC : D := initOf 2
def xR4 : RegistryState Nat E Msg := ⟨[(2, e2p), (1, e1p)], [e0n], [], 2⟩

def lwR2 : List (LocalStep E D) :=
  [.compute (regEnc xR3 + vC), .spawn vC e2 .pos, .compute (regEnc xR4 + ok2),
    .write e0n (regEnc xR4) ok2, .compute (regEnc xR4)]
def ΛR2 : LocalView E D := lrun ΛR1 lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.compute 1 (regEnc xR3 + vC), .spawn 1 3 vC e2 .pos, .compute 1 (regEnc xR4 + ok2),
    .write e0n (regEnc xR4) ok2, .compute 1 (regEnc xR4)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR2, k2.J ++ [⟨k2.η, creR, tR2, none⟩], k2.η⟩
def s5 : S := { s4 with k := k3, right := setAt s4.right creR (some ⟨1, 1, 2, ΛR2, 1⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 1 ΛR1 lwR2 (some ΛR2) := by
  refine ⟨⟨by simp [lwR2], trivial, ⟨⟨regEnc xR3, rfl⟩, ?_⟩, trivial,
    ⟨Or.inl (Or.inl (by decide : ownerOf k1.M e0n = some 1)), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR2] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR1, lrun, lwR1, List.foldl, applyLocalStep, Option.getD, ΛR0, observe] at h <;>
    revert h <;> decide

theorem ΛR1_data : ΛR1.data = regEnc xR3 := rfl

theorem root_conforms_2 : (WR.program I Ty.root).Translation ΛR1 lwR2 :=
  ⟨xR3, by rw [ΛR1_data]; exact regGet_enc xR3, Or.inr ⟨[], ΛR1, xR3, [],
    [.compute (regEnc xR3 + vC), .spawn vC e2 .pos, .compute (regEnc xR4 + ok2),
      .write e0n (regEnc xR4) ok2], xR4, [.compute (regEnc xR4)], .nil _ _,
    Or.inr ⟨μ2, e0n, 1, [], rfl, Or.inr (Or.inr (Or.inl
      ⟨2, 2, vC, e2, .pos, rfl, rfl, by decide, ⟨rfl, rfl, 2, 2, rfl, Or.inr rfl, rfl⟩,
        Or.inl rfl, rfl, rfl⟩))⟩,
    Or.inl ⟨rfl, by simp [GenericRegistry.createSteps, GenericRegistry.answerSteps]⟩, rfl, _, committable_R2.1⟩⟩

theorem realized_R2 : Execution ℓ k2.M 1 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨regEnc xR3, by decide, trivial⟩, rfl,
    ⟨regEnc xR3, by decide, by decide, by decide⟩, rfl,
    ⟨regEnc xR3 + vC, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xR4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creR 1 1 1 lwR2) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) committable_R2
    ⟨⟨rfl, 3, e2, rfl, rfl, rfl, rfl, (setAt_id_self e2).symm⟩, realized_R2⟩
    ⟨creR, realized_R2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName, e2])

/-- Create, twice: the provider `2` and the client `3`, each with its typed initial state;
    Root keeps and has registered their spawn ends. -/
def creP : ExecutorIdentity Nat := .allocated 0 2 6
def creC : ExecutorIdentity Nat := .allocated 0 3 2

theorem created :
    (identities M0 k3.J).executor 2 = some creP ∧ k3.M.2.lookup 2 = some vP ∧
      (identities M0 k3.J).executor 3 = some creC ∧ k3.M.2.lookup 3 = some vC ∧
      ownerOf k3.M e1p = some 1 ∧ ownerOf k3.M e1n = some 2 ∧
      ownerOf k3.M e2p = some 1 ∧ ownerOf k3.M e2n = some 3 ∧
      k3.M.2.lookup 1 = some (regEnc xR4) := by decide

/-! ## 4. The client writes `lookup(1)` through `e₂⁻` -/

def ΛC0 : LocalView E D := observe k3 3
def s6 : S :=
  { s5 with right := setAt s5.right creC (some ⟨3, 2, 0, ΛC0, 3⟩),
            issued := fun y => s5.issued y ∨ y = 2 }

theorem step6 : CEMStep ℓ M0 s5 (.acquire creC 3 2) s6 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide)
    (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

def lk1s : D := MessageMultiset.single lk1

def lwC1 : List (LocalStep E D) :=
  [.compute (mk [.cli 0] + lk1s), .write e2n (mk [.cli 0]) lk1s, .compute (mk [.cli 1])]
def ΛC1 : LocalView E D := lrun ΛC0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 3 (mk [.cli 0] + lk1s), .write e2n (mk [.cli 0]) lk1s, .compute 3 (mk [.cli 1])]
def k4 : EMState Nat E D := ⟨applyPath k3.M tC1, k3.J ++ [⟨k3.η, creC, tC1, none⟩], k3.η⟩
def s7 : S := { s6 with k := k4, right := setAt s6.right creC (some ⟨3, 2, 1, ΛC1, 3⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 ΛC0 lwC1 (some ΛC1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k3.M e2n = some 3), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC1] at h⟩

theorem ΛC0_data : ΛC0.data = mk [.cli 0] := by decide

theorem client_conforms_1 : cliP.Translation ΛC0 lwC1 :=
  ⟨(0 : Nat), by rw [ΛC0_data]; rfl, Or.inr ⟨[], ΛC0, (0 : Nat), [],
    [.compute (mk [.cli 0] + lk1s), .write e2n (mk [.cli 0]) lk1s], (1 : Nat),
    [.compute (mk [.cli 1])], .nil _ _, Or.inr (Or.inl ⟨rfl, rfl, e2n, rfl⟩), Or.inl ⟨rfl, by simp⟩,
    rfl, _, committable_C1.1⟩⟩

theorem realized_C1 : Execution ℓ k3.M 3 tC1 (applyPath k3.M tC1) :=
  ⟨by simp [tC1], ⟨⟨mk [.cli 0], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨mk [.cli 0], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step7 : CEMStep ℓ M0 s6 (.commit creC 3 2 0 lwC1) s7 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tC1) (r := some ΛC1) rfl (by decide) committable_C1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C1⟩ ⟨creC, realized_C1, by decide, rfl, rfl⟩ ⟨ΛC1, updR_id _, rfl⟩
    (by simp [tC1, PrescribedNames, allocatedName])

/-! ## 5. Root reacquires and answers `lookup(1)` by fresh binding -/

def s8 : S := { s7 with right := setAt s7.right creR none }

theorem step8 : CEMStep ℓ M0 s7 (.release creR 1 1) s8 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛR3 : LocalView E D := observe k4 1
def s9 : S :=
  { s8 with right := setAt s8.right creR (some ⟨1, 3, 0, ΛR3, 4⟩),
            issued := fun y => s8.issued y ∨ y = 3 }

theorem step9 : CEMStep ℓ M0 s8 (.acquire creR 1 3) s9 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem arrived2 : ΛR3.incoming e2p = lk1s := by decide

theorem ΛR3_data : ΛR3.data = regEnc xR4 := by decide

/-- The discovery channel: canonical name `(3, 0, 3)`. -/
def g : E := .allocated 3 0 3
def gp : Endpoint E := ⟨g, .pos⟩
def gn : Endpoint E := ⟨g, .neg⟩

def xR5 : RegistryState Nat E Msg := xR4.enqueue lk1 e2p
def xR6 : RegistryState Nat E Msg := ⟨[(2, e2p), (1, e1p)], [e0n], [], 3⟩
def okL1 : D := MessageMultiset.single (.ok lk1 [gp])

def lwR3 : List (LocalStep E D) :=
  [.read e2p 0 lk1s, .compute (regEnc xR5), .duplicate e1p g .pos, .transfer gp e2p,
    .compute (regEnc xR6 + okL1), .write e2p (regEnc xR6) okL1, .compute (regEnc xR6)]
def ΛR4 : LocalView E D := lrun ΛR3 lwR3
def tR3 : List (GlobalStep Nat E D) :=
  [.read e2n 0 lk1s, .compute 1 (regEnc xR5), .duplicate 1 2 e1p g .pos, .transfer gp e2p 3,
    .compute 1 (regEnc xR6 + okL1), .write e2p (regEnc xR6) okL1, .compute 1 (regEnc xR6)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tR3, k4.J ++ [⟨k4.η, creR, tR3, none⟩], k4.η⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right creR (some ⟨1, 3, 1, ΛR4, 4⟩) }

theorem committable_R3 : LocalExecutionAtCount ℓ 0 ΛR3 lwR3 (some ΛR4) := by
  refine ⟨⟨by simp [lwR3], ⟨(by decide : ownerOf k4.M e2p = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k4.M e1p = some 1), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k4.M e2p = some 1))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k4.M e2p = some 1)), Or.inl (by decide)⟩, rfl⟩,
    trivial, rfl⟩, fun h => by simp [lwR3] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR3, observe] at h <;> revert h <;> decide

/-- Root's commit is a step of the registry witness: `lookup(1)` read through `e₂⁺` and
    accepted (`Allow` admits Lookup through any endpoint), then executed by fresh binding. -/
theorem root_conforms_3 : (WR.program I Ty.root).Translation ΛR3 lwR3 := by
  refine ⟨xR4, by rw [ΛR3_data]; exact regGet_enc xR4, Or.inr ⟨lwR3.take 2,
    lrun ΛR3 (lwR3.take 2), xR5, [.channel e2p lk1s],
    [.duplicate e1p g .pos, .transfer gp e2p, .compute (regEnc xR6 + okL1), .write e2p (regEnc xR6) okL1],
    xR6, [.compute (regEnc xR6)], ?_,
    Or.inr ⟨lk1, e2p, 2, [], rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨1, e1p, g, .pos, rfl, rfl, (by decide : ownerOf k4.M e1p = some 1),
        (by decide : ownerOf k4.M e2p = some 1), rfl, rfl⟩)))))⟩,
    Or.inl ⟨rfl, by simp [GenericRegistry.lookupSteps, GenericRegistry.answerSteps]⟩, rfl, _, committable_R3.1⟩⟩
  refine StandardProgram.Intake.channel (P := WR.program I Ty.root) (x1 := xR5) ⟨e2p, lk1, rfl⟩
    ⟨e2p, lk1, rfl, Or.inr ⟨Or.inl ⟨by decide, trivial⟩, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_R3 : Execution ℓ k4.M 1 tR3 (applyPath k4.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, regEnc xR4, by decide⟩, by decide,
    ⟨regEnc xR4 + lk1s, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xR5, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xR6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CEMStep ℓ M0 s9 (.commit creR 1 3 0 lwR3) s10 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR4) rfl (by decide) committable_R3
    ⟨⟨rfl, rfl, 2, g, rfl, 3, rfl, rfl, rfl, rfl, (setAt_id_self g).symm⟩, realized_R3⟩
    ⟨creR, realized_R3, by decide, rfl, rfl⟩ ⟨ΛR4, updR_id _, rfl⟩
    (by simp [tR3, PrescribedNames, allocatedName, g])

/-- Discovery on the run: the client holds `g⁺` and the provider `g⁻`. -/
theorem discovered : ownerOf k5.M gp = some 3 ∧ ownerOf k5.M gn = some 2 := by decide

/-! ## 6. The client reacquires and writes `prov(1)` and `prov(0)` through `g⁺` -/

def s11 : S := { s10 with right := setAt s10.right creC none }

theorem step11 : CEMStep ℓ M0 s10 (.release creC 3 2) s11 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛC2 : LocalView E D := observe k5 3
def s12 : S :=
  { s11 with right := setAt s11.right creC (some ⟨3, 4, 0, ΛC2, 5⟩),
             issued := fun y => s11.issued y ∨ y = 4 }

theorem step12 : CEMStep ℓ M0 s11 (.acquire creC 3 4) s12 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide)
    (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Lookup's result, seen by the client: it owns `g⁺`. -/
theorem sees_g : ΛC2.owned gp := (by decide : ownerOf k5.M gp = some 3)

def pr1s : D := MessageMultiset.single pr1
def pr0s : D := MessageMultiset.single pr0

def lwC2 : List (LocalStep E D) :=
  [.compute (mk [.cli 1] + pr1s), .write gp (mk [.cli 1]) pr1s, .compute (mk [.cli 1] + pr0s),
    .write gp (mk [.cli 1]) pr0s, .compute (mk [.cli 2])]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.compute 3 (mk [.cli 1] + pr1s), .write gp (mk [.cli 1]) pr1s, .compute 3 (mk [.cli 1] + pr0s),
    .write gp (mk [.cli 1]) pr0s, .compute 3 (mk [.cli 2])]
def k6 : EMState Nat E D := ⟨applyPath k5.M tC2, k5.J ++ [⟨k5.η, creC, tC2, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creC (some ⟨3, 4, 1, ΛC3, 5⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], trivial, ⟨(by decide : ownerOf k5.M gp = some 3), rfl⟩, trivial,
    ⟨(by decide : ownerOf k5.M gp = some 3), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC2] at h⟩

theorem ΛC2_data : ΛC2.data = mk [.cli 1] := by decide

theorem client_conforms_2 : cliP.Translation ΛC2 lwC2 :=
  ⟨(1 : Nat), by rw [ΛC2_data]; rfl, Or.inr ⟨[], ΛC2, (1 : Nat), [],
    [.compute (mk [.cli 1] + pr1s), .write gp (mk [.cli 1]) pr1s, .compute (mk [.cli 1] + pr0s),
      .write gp (mk [.cli 1]) pr0s], (2 : Nat),
    [.compute (mk [.cli 2])], .nil _ _, Or.inr (Or.inr ⟨rfl, rfl, gp, rfl⟩), Or.inl ⟨rfl, by simp⟩,
    rfl, _, committable_C2.1⟩⟩

theorem realized_C2 : Execution ℓ k5.M 3 tC2 (applyPath k5.M tC2) :=
  ⟨by simp [tC2], ⟨⟨mk [.cli 1], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨mk [.cli 1], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨mk [.cli 1], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creC 3 4 0 lwC2) s13 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩
    ⟨ΛC3, updR_id _, rfl⟩ (by simp [tC2, PrescribedNames, allocatedName])

/-! ## 7. The provider reads both requests and provisions the child with one access grant -/

def ΛP0 : LocalView E D := observe k6 2
def s14 : S :=
  { s13 with right := setAt s13.right creP (some ⟨2, 5, 0, ΛP0, 6⟩),
             issued := fun y => s13.issued y ∨ y = 5 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creP 2 5) s14 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide)
    (executable_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem arrived3 : ΛP0.incoming gn = pr0s + pr1s := by decide

theorem ΛP0_data : ΛP0.data = provEnc [] := by decide

/-- The child's channel `(5, 0, 6)`, the granted channel `(5, 0, 7)` and the handover channel
    `(5, 0, 9)`. -/
def e3 : E := .allocated 5 0 6
def f4 : E := .allocated 5 0 7
def f5 : E := .allocated 5 0 9
def e3p : Endpoint E := ⟨e3, .pos⟩
def e3n : Endpoint E := ⟨e3, .neg⟩
def f4p : Endpoint E := ⟨f4, .pos⟩
def f4n : Endpoint E := ⟨f4, .neg⟩
def f5p : Endpoint E := ⟨f5, .pos⟩
def f5n : Endpoint E := ⟨f5, .neg⟩

def vH : D := mk [.child false]
def xP1 : List (Msg × Option (Endpoint E)) := [(pr1, some gn)]
def xP2 : List (Msg × Option (Endpoint E)) := [(pr1, some gn), (pr0, some gn)]
def xP3 : List (Msg × Option (Endpoint E)) := [(pr0, some gn)]
def okP : D := MessageMultiset.single (.ok pr1 [f5p])

/-- The one access grant: a dup across `e₁⁻`, the provider's endpoint to Root. -/
def gs : List (Endpoint E × E × Sign) := [(e1n, f4, .pos)]

def oP1 : List (LocalStep E D) := WP.provisioningSteps (provEnc xP2) (provEnc xP3) vH e3 .pos gs f5 .pos gn pr1

def lwP1 : List (LocalStep E D) :=
  [.read gn pr0s pr1s, .compute (provEnc xP1), .read gn 0 pr0s, .compute (provEnc xP2),
    .compute (provEnc xP2 + vH), .spawn vH e3 .pos, .duplicate e1n f4 .pos, .transfer f4p e3p,
    .duplicate e3p f5 .pos, .transfer f5p gn, .compute (provEnc xP3 + okP), .write gn (provEnc xP3) okP,
    .compute (provEnc xP3)]
def ΛP1 : LocalView E D := lrun ΛP0 lwP1
def tP1 : List (GlobalStep Nat E D) :=
  [.read gp pr0s pr1s, .compute 2 (provEnc xP1), .read gp 0 pr0s, .compute 2 (provEnc xP2),
    .compute 2 (provEnc xP2 + vH), .spawn 2 4 vH e3 .pos, .duplicate 2 1 e1n f4 .pos, .transfer f4p e3p 4,
    .duplicate 2 4 e3p f5 .pos, .transfer f5p gn 3, .compute 2 (provEnc xP3 + okP),
    .write gn (provEnc xP3) okP, .compute 2 (provEnc xP3)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tP1, k6.J ++ [⟨k6.η, creP, tP1, none⟩], k6.η⟩
def s15 : S := { s14 with k := k7, right := setAt s14.right creP (some ⟨2, 5, 1, ΛP1, 6⟩) }

theorem committable_P1 : LocalExecutionAtCount ℓ 0 ΛP0 lwP1 (some ΛP1) := by
  refine ⟨⟨by simp [lwP1], ⟨(by decide : ownerOf k6.M gn = some 2), by decide⟩, trivial,
    ⟨(by decide : ownerOf k6.M gn = some 2), by decide⟩, trivial, trivial,
    ⟨⟨provEnc xP2, rfl⟩, ?_⟩,
    ⟨Or.inl (by decide : ownerOf k6.M e1n = some 2), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inr rfl))⟩,
    ⟨⟨Or.inl (Or.inl (Or.inr rfl)), Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl),
      Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k6.M gn = some 2))),
        Or.inl (by decide)⟩)⟩, trivial,
    ⟨⟨Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k6.M gn = some 2))),
        Or.inl (by decide)⟩), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwP1] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

theorem ΛP0_get : provGet ΛP0.data = some [] := by rw [ΛP0_data]; exact provGet_enc []

/-- The provider's commit is a step of the provider witness: two accepted reads through `g⁻`,
    then the provisioning of the head job `prov(1)` with the access grant `(e₁⁻, f₄, +)`, the
    handover of `f₅⁺` over `g⁻` and the answer `ok [f₅⁺]`. -/
theorem provider_conforms_1 : (WP.program I Ty.prov).Translation ΛP0 lwP1 := by
  refine ⟨[], ΛP0_get, Or.inr ⟨lwP1.take 4, lrun ΛP0 (lwP1.take 4), xP2,
    [.channel gn pr1s, .channel gn pr0s], oP1, xP3, [.compute (provEnc xP3)], ?_,
    Or.inr (Or.inl ⟨pr1, gn, rfl, Or.inr (Or.inr ⟨vH, e3, .pos, gs, f5, .pos,
      (by decide : ownerOf k6.M gn = some 2), ?_, ⟨rfl, rfl⟩, Or.inl rfl, rfl⟩)⟩),
    Or.inl ⟨rfl, by simp [oP1, GenericProvider.provisioningSteps, GenericProvider.handoverSteps, grantSteps, gs]⟩, rfl,
    _, committable_P1.1⟩⟩
  · refine StandardProgram.Intake.channel (P := WP.program I Ty.prov) (x1 := xP1) (.inl ⟨gn, pr1, rfl⟩)
      (.inl ⟨gn, pr1, rfl, Or.inr ⟨⟨1, rfl⟩, trivial, rfl⟩⟩) ?_
    refine StandardProgram.Intake.channel (P := WP.program I Ty.prov) (x1 := xP2) (.inl ⟨gn, pr0, rfl⟩)
      (.inl ⟨gn, pr0, rfl, Or.inr ⟨⟨0, rfl⟩, trivial, rfl⟩⟩) ?_
    exact .nil _ _
  · intro g hg
    rw [gs, List.mem_singleton] at hg
    subst hg
    exact (by decide : ownerOf k6.M e1n = some 2)

theorem realized_P1 : Execution ℓ k6.M 2 tP1 (applyPath k6.M tP1) :=
  ⟨by simp [tP1], ⟨⟨by decide, by decide, provEnc [], by decide⟩, by decide,
    ⟨provEnc [] + pr1s, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, provEnc xP1, by decide⟩, by decide,
    ⟨provEnc xP1 + pr0s, by decide, trivial⟩, rfl,
    ⟨provEnc xP2, by decide, trivial⟩, rfl,
    ⟨provEnc xP2, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨provEnc xP2 + vH, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨provEnc xP3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creP 2 5 0 lwP1) s15 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP1) (r := some ΛP1) rfl (by decide) committable_P1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, 4, e3, rfl, 1, f4, rfl, 4, rfl, 4, f5, rfl, 3, rfl, rfl, rfl, rfl,
      by rw [setAt_id_self, setAt_id_self, setAt_id_self]; rfl⟩, realized_P1⟩
    ⟨creP, realized_P1, by decide, rfl, rfl⟩ ⟨ΛP1, updR_id _, rfl⟩
    (by simp [tP1, PrescribedNames, allocatedName, e3, f4, f5])

/-- The child `4`, created by the provider's record `7` at its step `6`. -/
def creH : ExecutorIdentity Nat := .allocated 0 7 6

/-- Initial capabilities of a child on the run: the child is new, has the typed initial state
    `{child false}`, and holds its spawn end's dual `e₃⁻`, the granted end `f₄⁺` (whose peer `f₄⁻` Root
    holds) and the handover end `f₅⁻` (whose peer `f₅⁺` the client holds). -/
theorem provisioned :
    (identities M0 k7.J).executor 4 = some creH ∧ k7.M.2.lookup 4 = some vH ∧
      ownerOf k7.M e3n = some 4 ∧ ownerOf k7.M f4p = some 4 ∧ ownerOf k7.M f5n = some 4 ∧
      ownerOf k7.M f4n = some 1 ∧ ownerOf k7.M f5p = some 3 ∧ ownerOf k7.M e3p = some 2 := by
  decide

/-! ## 8. The provider refuses `prov(0)` -/

def refP : D := MessageMultiset.single (.refused pr0)

def lwP2 : List (LocalStep E D) :=
  [.compute (provEnc [] + refP), .write gn (provEnc []) refP, .compute (provEnc [])]
def ΛP2 : LocalView E D := lrun ΛP1 lwP2
def tP2 : List (GlobalStep Nat E D) :=
  [.compute 2 (provEnc [] + refP), .write gn (provEnc []) refP, .compute 2 (provEnc [])]
def k8 : EMState Nat E D := ⟨applyPath k7.M tP2, k7.J ++ [⟨k7.η, creP, tP2, none⟩], k7.η⟩
def s16 : S := { s15 with k := k8, right := setAt s15.right creP (some ⟨2, 5, 2, ΛP2, 6⟩) }

theorem ΛP1_gn : ΛP1.owned gn := by
  simp only [ΛP1, lrun, lwP1, List.foldl, applyLocalStep, Option.getD, ΛP0, observe]
  exact ⟨Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k6.M gn = some 2))),
    Or.inl (by decide)⟩), Or.inl (by decide)⟩

theorem committable_P2 : LocalExecutionAtCount ℓ 1 ΛP1 lwP2 (some ΛP2) :=
  ⟨⟨by simp [lwP2], trivial, ⟨ΛP1_gn, rfl⟩, trivial, rfl⟩, fun h => by simp [lwP2] at h⟩

theorem ΛP1_data : ΛP1.data = provEnc xP3 := rfl

theorem provider_conforms_2 : (WP.program I Ty.prov).Translation ΛP1 lwP2 :=
  ⟨xP3, by rw [ΛP1_data]; exact provGet_enc xP3, Or.inr ⟨[], ΛP1, xP3, [],
    [.compute (provEnc [] + refP), .write gn (provEnc []) refP], [], [.compute (provEnc [])],
    .nil _ _, Or.inr (Or.inl ⟨pr0, gn, rfl, Or.inr (Or.inl rfl)⟩), Or.inl ⟨rfl, by simp⟩, rfl, _,
    committable_P2.1⟩⟩

theorem realized_P2 : Execution ℓ k7.M 2 tP2 (applyPath k7.M tP2) :=
  ⟨by simp [tP2], ⟨⟨provEnc xP3, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨provEnc [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step16 : CEMStep ℓ M0 s15 (.commit creP 2 5 1 lwP2) s16 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP2) (r := some ΛP2) rfl (by decide) committable_P2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_P2⟩ ⟨creP, realized_P2, by decide, rfl, rfl⟩ ⟨ΛP2, updR_id _, rfl⟩
    (by simp [tP2, PrescribedNames, allocatedName])

/-- The client holds both answers on `g⁺`: `ok [f₅⁺]` and the refusal. -/
theorem answered : (observe k8 3).incoming gp = okP + refP := by decide

/-! ## 9. The child writes `lookup(2)` through its granted endpoint `f₄⁺` -/

def ΛH0 : LocalView E D := observe k8 4
def s17 : S :=
  { s16 with right := setAt s16.right creH (some ⟨4, 6, 0, ΛH0, 8⟩),
             issued := fun y => s16.issued y ∨ y = 6 }

theorem step17 : CEMStep ℓ M0 s16 (.acquire creH 4 6) s17 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide)
    (executable_of (cre := creH) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The child's initial capabilities, as its first right observes them. -/
theorem child_view : ΛH0.owned e3n ∧ ΛH0.owned f4p ∧ ΛH0.owned f5n :=
  ⟨(by decide : ownerOf k8.M e3n = some 4), (by decide : ownerOf k8.M f4p = some 4),
    (by decide : ownerOf k8.M f5n = some 4)⟩

def lk2s : D := MessageMultiset.single lk2

def lwH : List (LocalStep E D) :=
  [.compute (vH + lk2s), .write f4p vH lk2s, .compute (mk [.child true])]
def ΛH1 : LocalView E D := lrun ΛH0 lwH
def tH : List (GlobalStep Nat E D) :=
  [.compute 4 (vH + lk2s), .write f4p vH lk2s, .compute 4 (mk [.child true])]
def k9 : EMState Nat E D := ⟨applyPath k8.M tH, k8.J ++ [⟨k8.η, creH, tH, none⟩], k8.η⟩
def s18 : S := { s17 with k := k9, right := setAt s17.right creH (some ⟨4, 6, 1, ΛH1, 8⟩) }

theorem committable_H : LocalExecutionAtCount ℓ 0 ΛH0 lwH (some ΛH1) :=
  ⟨⟨by simp [lwH], trivial, ⟨(by decide : ownerOf k8.M f4p = some 4), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwH] at h⟩

theorem ΛH0_data : ΛH0.data = vH := by decide

theorem child_conforms : childP.Translation ΛH0 lwH :=
  ⟨false, by rw [ΛH0_data]; rfl, Or.inr ⟨[], ΛH0, false, [],
    [.compute (vH + lk2s), .write f4p vH lk2s], true, [.compute (mk [.child true])], .nil _ _,
    Or.inr ⟨rfl, rfl, f4p, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_H.1⟩⟩

theorem realized_H : Execution ℓ k8.M 4 tH (applyPath k8.M tH) :=
  ⟨by simp [tH], ⟨⟨vH, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨vH, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creH 4 6 0 lwH) s18 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tH) (r := some ΛH1) rfl (by decide) committable_H
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_H⟩ ⟨creH, realized_H, by decide, rfl, rfl⟩ ⟨ΛH1, updR_id _, rfl⟩
    (by simp [tH, PrescribedNames, allocatedName])

/-! ## 10. Root reacquires, reads the child's `lookup(2)` through `f₄⁻` and answers it -/

def s19 : S := { s18 with right := setAt s18.right creR none }

theorem step19 : CEMStep ℓ M0 s18 (.release creR 1 3) s19 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛR5 : LocalView E D := observe k9 1
def s20 : S :=
  { s19 with right := setAt s19.right creR (some ⟨1, 7, 0, ΛR5, 9⟩),
             issued := fun y => s19.issued y ∨ y = 7 }

theorem step20 : CEMStep ℓ M0 s19 (.acquire creR 1 7) s20 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

/-- Interaction through the granted capability: Root's new right holds `f₄⁻`, the peer of the
    child's granted end, with the child's `lookup(2)` on it. -/
theorem arrived4 : ΛR5.owned f4n ∧ ΛR5.incoming f4n = lk2s :=
  ⟨(by decide : ownerOf k9.M f4n = some 1), by decide⟩

theorem ΛR5_data : ΛR5.data = regEnc xR6 := by decide

/-- The channel Root binds for the child: canonical name `(7, 0, 3)`. -/
def hc : E := .allocated 7 0 3
def hcp : Endpoint E := ⟨hc, .pos⟩
def hcn : Endpoint E := ⟨hc, .neg⟩

def xR7 : RegistryState Nat E Msg := xR6.enqueue lk2 f4n
def xR8 : RegistryState Nat E Msg := ⟨[(2, e2p), (1, e1p)], [e0n], [], 4⟩
def okL2 : D := MessageMultiset.single (.ok lk2 [hcp])

def lwR4 : List (LocalStep E D) :=
  [.read f4n 0 lk2s, .compute (regEnc xR7), .duplicate e2p hc .pos, .transfer hcp f4n,
    .compute (regEnc xR8 + okL2), .write f4n (regEnc xR8) okL2, .compute (regEnc xR8)]
def ΛR6 : LocalView E D := lrun ΛR5 lwR4
def tR4 : List (GlobalStep Nat E D) :=
  [.read f4p 0 lk2s, .compute 1 (regEnc xR7), .duplicate 1 3 e2p hc .pos, .transfer hcp f4n 4,
    .compute 1 (regEnc xR8 + okL2), .write f4n (regEnc xR8) okL2, .compute 1 (regEnc xR8)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tR4, k9.J ++ [⟨k9.η, creR, tR4, none⟩], k9.η⟩
def s21 : S := { s20 with k := k10, right := setAt s20.right creR (some ⟨1, 7, 1, ΛR6, 9⟩) }

theorem committable_R4 : LocalExecutionAtCount ℓ 0 ΛR5 lwR4 (some ΛR6) := by
  refine ⟨⟨by simp [lwR4], ⟨(by decide : ownerOf k9.M f4n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k9.M e2p = some 1), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k9.M f4n = some 1))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k9.M f4n = some 1)), Or.inl (by decide)⟩, rfl⟩,
    trivial, rfl⟩, fun h => by simp [lwR4] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR5, observe] at h <;> revert h <;> decide

/-- Root's commit is a step of the registry witness: the child's `lookup(2)`, read through
    `f₄⁻`, accepted and executed: the child gets an endpoint to the client. -/
theorem root_conforms_4 : (WR.program I Ty.root).Translation ΛR5 lwR4 := by
  refine ⟨xR6, by rw [ΛR5_data]; exact regGet_enc xR6, Or.inr ⟨lwR4.take 2,
    lrun ΛR5 (lwR4.take 2), xR7, [.channel f4n lk2s],
    [.duplicate e2p hc .pos, .transfer hcp f4n, .compute (regEnc xR8 + okL2), .write f4n (regEnc xR8) okL2],
    xR8, [.compute (regEnc xR8)], ?_,
    Or.inr ⟨lk2, f4n, 3, [], rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨2, e2p, hc, .pos, rfl, rfl, (by decide : ownerOf k9.M e2p = some 1),
        (by decide : ownerOf k9.M f4n = some 1), rfl, rfl⟩)))))⟩,
    Or.inl ⟨rfl, by simp [GenericRegistry.lookupSteps, GenericRegistry.answerSteps]⟩, rfl, _, committable_R4.1⟩⟩
  refine StandardProgram.Intake.channel (P := WR.program I Ty.root) (x1 := xR7) ⟨f4n, lk2, rfl⟩
    ⟨f4n, lk2, rfl, Or.inr ⟨Or.inl ⟨by decide, trivial⟩, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_R4 : Execution ℓ k9.M 1 tR4 (applyPath k9.M tR4) :=
  ⟨by simp [tR4], ⟨⟨by decide, by decide, regEnc xR6, by decide⟩, by decide,
    ⟨regEnc xR6 + lk2s, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xR7, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xR8, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step21 : CEMStep ℓ M0 s20 (.commit creR 1 7 0 lwR4) s21 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR4) (r := some ΛR6) rfl (by decide) committable_R4
    ⟨⟨rfl, rfl, 3, hc, rfl, 4, rfl, rfl, rfl, rfl, (setAt_id_self hc).symm⟩, realized_R4⟩
    ⟨creR, realized_R4, by decide, rfl, rfl⟩ ⟨ΛR6, updR_id _, rfl⟩
    (by simp [tR4, PrescribedNames, allocatedName, hc])

/-- The granted capability used: the child holds an endpoint to the client, from Root's
    answer to the request it sent through its granted end. -/
theorem child_connected : ownerOf k10.M hcp = some 4 ∧ ownerOf k10.M hcn = some 3 := by decide

/-! ## The run conforms: a typed Concrete Execution Model run (type stability) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creU ∨ c = creR ∨ c = creP ∨ c = creC ∨ c = creH

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (mk [.user []]) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.user, [], rfl, trivial, rfl⟩
  · have h1 : M0.2.lookup 1 = some (regEnc xR0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.root, xR0, decM_enc ⟨.root, xR0⟩, trivial, ⟨rfl, rfl⟩⟩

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

theorem user_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (A.userProgram I Ty.user).Translation Λ lw) :
    I.program .user Λ lw := by rw [instance_program_eq .user]; exact h
theorem root_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WR.program I Ty.root).Translation Λ lw) :
    I.program .root Λ lw := by rw [instance_program_eq .root]; exact h
theorem provider_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WP.program I Ty.prov).Translation Λ lw) :
    I.program .prov Λ lw := by rw [instance_program_eq .prov]; exact h
theorem client_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : cliP.Translation Λ lw) : I.program .cli Λ lw := h
theorem child_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : childP.Translation Λ lw) : I.program .child Λ lw := h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s21 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .user) (st := []) (by rw [ΛU0_data]; rfl) (user_instance_program user_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step4 rfl (τ := .root) (st := xR0) (by rw [ΛR0_data]; exact decM_enc ⟨.root, xR0⟩) (root_instance_program root_conforms_1)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .root) (st := xR3) (by rw [ΛR1_data]; exact decM_enc ⟨.root, xR3⟩) (root_instance_program root_conforms_2)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step7 rfl (τ := .cli) (st := (0 : Nat)) (by rw [ΛC0_data]; rfl) (client_instance_program client_conforms_1)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step10 rfl (τ := .root) (st := xR4) (by rw [ΛR3_data]; exact decM_enc ⟨.root, xR4⟩) (root_instance_program root_conforms_3)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step13 rfl (τ := .cli) (st := (1 : Nat)) (by rw [ΛC2_data]; rfl) (client_instance_program client_conforms_2)) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step15 rfl (τ := .prov) (st := ([] : List (Msg × Option (Endpoint E)))) (by rw [ΛP0_data]; exact decM_enc ⟨.prov, []⟩) (provider_instance_program provider_conforms_1)) <|
  .step (conformingStep_of_commit step16 rfl (τ := .prov) (st := xP3) (by rw [ΛP1_data]; exact decM_enc ⟨.prov, xP3⟩) (provider_instance_program provider_conforms_2)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step18 rfl (τ := .child) (st := false) (by rw [ΛH0_data]; rfl) (child_instance_program child_conforms)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step20 (fun _ _ _ _ _ h => by cases h)) <|
  .single (conformingStep_of_commit step21 rfl (τ := .root) (st := xR6) (by rw [ΛR5_data]; exact decM_enc ⟨.root, xR6⟩) (root_instance_program root_conforms_4))

/-- Type stability on the run: every executor of the conforming set holds data of the type of its
    initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k10.J).executor b = some c → Conforming c → k10.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k10.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run, and the witnesses' contracts on it -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creU 0 0, s1⟩,
   ⟨s1, .commit creU 0 0 0 lwU1, s2⟩,
   ⟨s2, .acquire creR 1 1, s3⟩,
   ⟨s3, .commit creR 1 1 0 lwR1, s4⟩,
   ⟨s4, .commit creR 1 1 1 lwR2, s5⟩,
   ⟨s5, .acquire creC 3 2, s6⟩,
   ⟨s6, .commit creC 3 2 0 lwC1, s7⟩,
   ⟨s7, .release creR 1 1, s8⟩,
   ⟨s8, .acquire creR 1 3, s9⟩,
   ⟨s9, .commit creR 1 3 0 lwR3, s10⟩,
   ⟨s10, .release creC 3 2, s11⟩,
   ⟨s11, .acquire creC 3 4, s12⟩,
   ⟨s12, .commit creC 3 4 0 lwC2, s13⟩,
   ⟨s13, .acquire creP 2 5, s14⟩,
   ⟨s14, .commit creP 2 5 0 lwP1, s15⟩,
   ⟨s15, .commit creP 2 5 1 lwP2, s16⟩,
   ⟨s16, .acquire creH 4 6, s17⟩,
   ⟨s17, .commit creH 4 6 0 lwH, s18⟩,
   ⟨s18, .release creR 1 3, s19⟩,
   ⟨s19, .acquire creR 1 7, s20⟩,
   ⟨s20, .commit creR 1 7 0 lwR4, s21⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, trivial⟩

/-- Payloads are empty in `M₀`. -/
theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e0
  · subst hc; cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

/-- No restore in the run: every transition only extends the journal. -/
theorem journal_extends : ∀ st ∈ tr, st.pre.k.J <+: st.post.k.J := by
  intro st hst
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact List.prefix_refl _ | exact List.prefix_append _ _

theorem creData_constant {c : ExecutorIdentity Nat} {d d' : D} (hf : creationData M0 k10.J c = some d') {t : Nat}
    (ht : t ≤ tr.length) (hd : creationData M0 (stateAt M0 tr t).k.J c = some d) : d = d' := by
  have hp := stateFrom_journal_prefix (ℓ := ℓ) (distributedInit M0) tr coreRun journal_extends t tr.length ht
  have h' := creData_prefix hp hd
  have he : (stateFrom (distributedInit M0) tr tr.length).k.J = k10.J := rfl
  rw [he, hf] at h'
  exact Option.some.inj h'.symm

/-- The provider contract on the run: the provider satisfies contract P on its retained history at every
    prefix of the run (`GenericProvider.satisfies_contract_throughout`). -/
theorem provider_satisfies_contract_throughout : SatisfiedThroughout (Provider.Contract π ρE provRole) creP tr := by
  refine WP.satisfies_contract_throughout (I := I) (τ := Ty.prov) coreRun valid_M0 ⟨fun _ _ => rfl, fun _ => rfl⟩
    (fun _ h => h.elim) provGet_enc ?_ ?_
  · intro t ht d hd
    rw [creData_constant (d' := vP) (by decide) ht hd]
    rfl
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
      exact provider_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s15.right creP = some ⟨2, 5, 1, ΛP1, 6⟩))
      exact provider_conforms_2

theorem interpretsState : WR.InterpretsState where
  entry d x n h := by
    change regGet d = some x at h
    show (regGet d).bind _ = _; rw [h]; rfl
  reserved d x p h := by
    change regGet d = some x at h
    exact ⟨fun ⟨x', h', hp⟩ => by rw [h] at h'; cases h'; exact hp, fun hp => ⟨x, h, hp⟩⟩

/-- The registry contract on the run: Root satisfies contract R on its retained history at every prefix of the
    run (`GenericRegistry.satisfies_contract_throughout`). -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (Registry.Contract regRole π ρE ℓ) creR tr := by
  refine WR.satisfies_contract_throughout (I := I) (τ := Ty.root) coreRun valid_M0 ⟨fun _ _ => rfl, fun _ => rfl⟩
    (fun _ h => h.elim) regGet_enc interpretsState ?_ ?_
  · intro t ht d hd
    have hd' : d = regEnc xR0 := by
      have h1 : M0.2.lookup 1 = some (regEnc xR0) := by decide
      exact Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨xR0, regGet_enc xR0, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s3.right creR = some ⟨1, 1, 0, ΛR0, 1⟩))
      exact root_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creR = some ⟨1, 1, 1, ΛR1, 1⟩))
      exact root_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creR = some ⟨1, 3, 0, ΛR3, 4⟩))
      exact root_conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s20.right creR = some ⟨1, 7, 0, ΛR5, 9⟩))
      exact root_conforms_4

/-! ## Provisioned child/V-2 on the run: the child's exact initial capabilities, with non-empty `G` -/

theorem canonicalNames_P : CanonicalNamesFor creP tr := by
  intro st hst w x n lw hl r hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
    simp [CanonicalNames, localAllocatedName, lwP1, e3, f4, f5]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s15.right creP = some ⟨2, 5, 1, ΛP1, 6⟩))
    simp [CanonicalNames, localAllocatedName, lwP2]

theorem lwP1_spawn_shape {i : Nat} {v : D} {e : E} {σ : Sign}
    (h : lwP1[i]? = some (LocalStep.spawn v e σ)) : e = e3 ∧ σ = .pos := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [lwP1] at h
  exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem lwP1_transfer_shape {j : Nat} {p q : Endpoint E} (h : lwP1[j]? = some (LocalStep.transfer p q)) :
    (p = f4p ∧ q = e3p) ∨ (p = f5p ∧ q = gn) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    simp [lwP1] at h
  · exact .inl ⟨h.1.symm, h.2.symm⟩
  · exact .inr ⟨h.1.symm, h.2.symm⟩

/-- The provisioning commit's effect (the provider contract), from the witness's `provisioning_effect`. -/
theorem provisioning_effect_P : Provider.ProvisioningResult (ProvisioningEnvironment ρE) provRole pr1 (some gn) [f5p]
    ΛP0 lwP1 ((4 + 1) :: ((accessGrants (4 + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]) ++
      [4 + 2 + 2 * gs.length, 4 + 2 + 2 * gs.length + 1])) :=
  GenericProvider.provisioning_effect (W := WP) (wi := lwP1.take 4) (Λk := lrun ΛP0 (lwP1.take 4))
    (xk := xP2) (x' := xP3) (v := vH) (e := e3) (σ := .pos) (gs := gs) (f := f5) (τ' := .pos)
    (ρ := gn) (m := pr1) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨rfl, rfl⟩ (Or.inl rfl)

/-- Initial capabilities of a child on the run, exactly: right after the provisioning commit, the child `4`
    owns exactly its spawn end's dual `e₃⁻`, the granted end `f₄⁺` and the handover end `f₅⁻`
    (`provisioning_correctness`, with the effect from the provider witness). -/
theorem child_exact : ∀ r, ownerOf k7.M r = some 4 ↔ r = e3n ∨ r = f4p ∨ r = f5n := by
  obtain ⟨i, q, v, acc, hand, heff⟩ := provisioning_effect_P
  obtain ⟨-, -, b, hq, -, -, hall⟩ := provisioning_correctness I (fun _ => True) M0
    (ProvisioningEnvironment ρE) provRole tr creP 14 ΛP0 lwP1 pr1 (some gn) [f5p] _ i q v acc hand
    ⟨coreRun, valid_M0, payload_M0_empty⟩ canonicalNames_P ⟨_, 2, 5, 0, _, rfl, rfl, rfl, rfl⟩ heff
    (fun τ _ Λ w v e σ hb hs => programs.childrenTyped τ Λ w v e σ hb hs)
    (fun r hr => by
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
      exact ⟨.prov, [], by rw [ΛP0_data]; exact decM_enc ⟨.prov, []⟩, trivial, provider_instance_program provider_conforms_1⟩)
  obtain ⟨hq1, hq2⟩ := lwP1_spawn_shape heff.1
  obtain ⟨qc, qs⟩ := q
  cases hq1; cases hq2
  have hs15 : (stateAt M0 tr (14 + 1)).k = k7 := rfl
  rw [hs15] at hq hall
  have hb : b = 4 := Option.some.inj (hq.symm.trans (by decide : ownerOf k7.M e3n = some 4))
  subst hb
  intro r
  constructor
  · intro h
    rcases (hall r).1 h with h | ⟨a, ha, h⟩ | ⟨hd, hh, h⟩
    · exact .inl h
    · rcases lwP1_transfer_shape (heff.2.2.1 a ha).2 with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact .inr (.inl (h.trans h1))
      · cases h2
    · subst hh
      have hx := heff.2.2.2.1.2.1
      rcases lwP1_transfer_shape hx with ⟨-, h2⟩ | ⟨h1, -⟩
      · cases h2
      · obtain ⟨hf, hσ⟩ := hd
        simp only [Provider.Handover.requesterEnd, f5p, Endpoint.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact .inr (.inr h)
  · rintro (rfl | rfl | rfl) <;> decide

end Entelia.Core.Runs.Provisioning
