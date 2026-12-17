/-
  Entelia-Core — The composition run (`spec/core.md`: formalization and verification)

  The whole composition of the composition unit on a concrete run: discovery, provisioning with a handover,
  a requester's choice of environment delivery by inheritance, environment acceptance and persistent access,
  with a requester that reads the lookup and provisioning answers, records the returned endpoints and uses
  them. `system_composition` is instantiated on it.

  A Concrete Execution Model instance with five types, all Standard Programs: the User (the User program,
  `UserRootParams.userProgram`, only its User part used), Root as the Generic Registry witness, the Generic
  Provider witness, and two concrete programs, the requester `A` and the child `B`. The
  instance and the two programs are witness choices, not Core concepts:
  * `A` keeps a RegistryRef `Endpoint(r)` (the creator's environment: Root creates it with the far end of
    its spawn end) and a list of recorded endpoints. Its intake reads any single message and records
    the endpoint of an `ok` answer to the request it is waiting for; its transitions write
    `lookup(1)` through `r`, then `prov(1)` through the endpoint recorded from the lookup
    answer, then deliver its own environment (inheritance) through the endpoint recorded
    from the provisioning answer: a dup across `r`, the transfer of the new end over it, and
    one `env` message.
  * `B` keeps a RegistryRef and a flag. Its intake accepts `env(d)` through `h` when its
    RegistryRef is `Pending(h)` and then records `Endpoint(d)`; its transition writes
    `lookup(1)` through its `Endpoint(d)`, once.
  Environment interpretation: registry data has RegistryRef `Self` (a self environment) and is the only
  registry data; `A`'s and `B`'s data carry their RegistryRef; the User's and the provider's
  data have none (the clause is void for them, which is not a self environment).

  `M₀ = {u, r}` (bootstrap) as in runs A and B. The run (20 Concrete Execution Model transitions):
  1–2. `u` writes `create(1,1)` and `create(2,2)` on `e₀⁺`;
  3–5. Root creates the provider `P` (`1 ↦ e₁⁺`) and the requester `A` (`2 ↦ e₂⁺`, with
     RegistryRef `Endpoint(e₂⁻)`);
  6–7. `A` writes `lookup(1)` through its RegistryRef `e₂⁻`;
  8–10. Root answers it by fresh binding: `g⁺` to `A`, `g⁻` to `P`, `ok [g⁺]` on `e₂⁺`;
  11–13. `A` reads the answer, records `g⁺` and writes `prov(1)` through it;
  14–15. `P` provisions `B` with data `Pending(f₅⁻)` (a requester's choice of environment), hands `f₅⁺` to
     `A` over `g⁻` and answers `ok [f₅⁺]`;
  16–18. `A` reads the answer, records `f₅⁺` and delivers: a dup across `e₂⁻` whose new end
     `d⁺` it transfers to `B` over `f₅⁺` (Root gets `d⁻`), and `env(d⁺)` on `f₅⁺`;
  19–20. `B` reads `env(d⁺)` through `f₅⁻`, records `Endpoint(d⁺)` and writes `lookup(1)`
     through `d⁺`, which reaches Root.
-/

import Entelia.Core.Witness.GenericRegistry
import Entelia.Core.Bootstrap.Proofs.User
import Entelia.Core.Contract.Proofs.SystemComposition

namespace Entelia.Core.Runs.Composition

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness

/-! ## Messages and types -/

abbrev E := ChannelName Nat Nat

abbrev Req := Bootstrap.RootRequest Nat E Nat
abbrev It := Bootstrap.AdminItem Nat E Nat

/-- Messages: the states of the five types (the witnesses' queues as message chains),
    registry requests, provisioning requests, answers, and the environment message. -/
inductive Msg where
  | user (l : List It)
  | reg (D : List (Nat × Endpoint E)) (res : List (Endpoint E)) (nq : Nat) (q : Msg)
  | prov (q : Msg)
  | rq (k : Nat) (r : Endpoint E) (got : List (Endpoint E))
  | ch (r : RegistryRef E) (used : Bool)
  | qnil
  | qcons (m : Msg) (ρ : Endpoint E) (s : Nat) (rest : Msg)
  | pcons (m : Msg) (ρ : Option (Endpoint E)) (rest : Msg)
  | req (r : Req)
  | provReq (k : Nat)
  | ok (m : Msg) (Ns : List (Endpoint E))
  | refused (m : Msg)
  | env (d : Endpoint E)
  deriving DecidableEq, Inhabited

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l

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
  | .user _, _, h | .reg _ _ _ _, _, h | .prov _, _, h | .rq _ _ _, _, h | .ch _ _, _, h
  | .pcons _ _ _, _, h | .req _, _, h | .provReq _, _, h | .ok _ _, _, h | .refused _, _, h
  | .env _, _, h => by
    cases h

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
  | .user _, _, h | .reg _ _ _ _, _, h | .prov _, _, h | .rq _ _ _, _, h | .ch _ _, _, h
  | .qcons _ _ _ _, _, h | .req _, _, h | .provReq _, _, h | .ok _ _, _, h | .refused _, _, h
  | .env _, _, h => by
    cases h

/-- The requester's state: its phase, its RegistryRef endpoint, the endpoints it recorded. -/
structure RqState where
  k : Nat
  r : Endpoint E
  got : List (Endpoint E)

/-- The child's state: its RegistryRef, and whether it has used its environment. -/
structure ChState where
  r : RegistryRef E
  used : Bool

/-- The types. -/
inductive Ty where
  | user
  | root
  | prov
  | requester
  | child
  deriving DecidableEq

def St : Ty → Type
  | .user => List It
  | .root => RegistryState Nat E Msg
  | .prov => List (Msg × Option (Endpoint E))
  | .requester => RqState
  | .child => ChState

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.user, l⟩ => .user l
  | ⟨.root, x⟩ => .reg x.D x.reserved x.nextSeq (encQ x.queue)
  | ⟨.prov, x⟩ => .prov (encP x)
  | ⟨.requester, x⟩ => .rq x.k x.r x.got
  | ⟨.child, x⟩ => .ch x.r x.used

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .user l => some ⟨.user, l⟩
  | .reg D res nq q => (decQ q).map fun Q => ⟨.root, ⟨D, res, Q, nq⟩⟩
  | .prov q => (decP q).map fun Q => ⟨.prov, Q⟩
  | .rq k r got => some ⟨.requester, ⟨k, r, got⟩⟩
  | .ch r u => some ⟨.child, ⟨r, u⟩⟩
  | _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.user, _⟩ => rfl
  | ⟨.root, x⟩ => by
    show (decQ (encQ x.queue)).map _ = _
    rw [decQ_encQ]; rfl
  | ⟨.prov, x⟩ =>
    congrArg (Option.map (fun Q : List (Msg × Option (Endpoint E)) => (⟨Ty.prov, Q⟩ : Σ τ : Ty, St τ)))
      (decP_encP x)
  | ⟨.requester, _⟩ => rfl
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
  | rq k r got => cases h; rfl
  | ch r u => cases h; rfl
  | qnil | qcons _ _ _ _ | pcons _ _ _ | req _ | provReq _ | ok _ _ | refused _ | env _ => cases h

def Init : (τ : Ty) → St τ → Prop
  | .user, l => l = []
  | .root, x => x.queue = [] ∧ x.nextSeq = 0
  | .prov, x => x = []
  | .requester, x => x.k = 0 ∧ x.got = []
  | .child, x => x.used = false

/-- The instance without programs, over which the programs are written. -/
abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The protocol, the roles and the parameters -/

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩

/-- Answers `ok N` and `refused`; no `Stop`; the environment message `env(d)`. -/
def π : Protocol E Msg where
  ans
    | .ok m Ns => some (m, .ok Ns)
    | .refused m => some (m, .refused)
    | _ => none
  stop _ := False
  env
    | .env d => some d
    | _ => none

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

def rqEnc (x : RqState) : D := mk [.rq x.k x.r x.got]
def chEnc (x : ChState) : D := mk [.ch x.r x.used]

/-- The environment interpretation: registry data has RegistryRef `Self` (a self environment) and is the only
    registry data; the requester's and the child's data carry their RegistryRef; the User's
    and the provider's data have none. -/
def envRef (d : D) : Option (RegistryRef E) :=
  match regGet d with
  | some _ => some .self
  | none =>
    match MessageMultiset.theOnly d with
    | some (.rq _ r _) => some (.endpoint r)
    | some (.ch r _) => some r
    | _ => none

/-- Root's provider part: only Create, of a provider (kind `1`, an empty queue) or of a
    requester (kind `2`, phase `0` with a RegistryRef endpoint and nothing recorded). -/
def regProvider : Provider.Role E Msg where
  isRequest _ := False
  accepts _ _ _ := False
  prov _ r m v ks := r = none ∧ ks = [] ∧ ∃ n k, m = .req (.create n k) ∧
    ((k = 1 ∧ v = mk [.prov .qnil]) ∨ (k = 2 ∧ ∃ p, v = mk [.rq 0 p []]))

/-- Root's role: configuration only through `e₀⁻`, Lookup through any endpoint. -/
def regRole : Registry.Role Nat Nat E Msg where
  request := regOf
  entry d n := (regGet d).bind fun x => entryOf n x.D
  reserved d p := ∃ x, regGet d = some x ∧ p ∈ x.reserved
  allow _ p μ := match μ with
    | .req (.lookup _) => True
    | .req _ => p = e0n
    | _ => False
  provider := regProvider

def ρE : EnvironmentInterpretation E D :=
  ⟨envRef, fun d => (regGet d).isSome = true, fun d p => ∃ n, regRole.entry d n = some p,
    regRole.reserved⟩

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

/-- The provider's role: every provisioning request is accepted at intake; `Prov` allows, for
    `prov(1)` only, a child whose RegistryRef is `Pending(h)` (a requester's choice of environment), with
    any access grants. -/
def provRole : Provider.Role E Msg where
  isRequest m := ∃ k, m = .provReq k
  accepts _ _ _ := True
  prov _ _ m v _ := m = .provReq 1 ∧ ∃ h, v = mk [.ch (.pending h) false]

def WP : GenericProvider E Msg where
  π := π
  role := provRole
  ρE := ρE
  okMsg := .ok
  refusalMsg := .refused
  enc := provEnc
  get := provGet

/-! ## The User, the requester and the child -/

/-- The User's parameters (the User program). Only the User part of `UserRootParams` is used. -/
def A : Bootstrap.UserRootParams Nat E Nat D where
  e0 := e0p
  requestEnc r := mk [.req r]
  requestDec d := match MessageMultiset.theOnly d with
    | some (.req r) => some r
    | _ => none
  init _ := mk [.prov .qnil]
  userEnc l := mk [.user l]
  userDec d := match MessageMultiset.theOnly d with
    | some (.user l) => some l
    | _ => none
  rootEnc _ := 0
  rootDec _ := none

def lk1 : Msg := .req (.lookup 1)
def lk1s : D := MessageMultiset.single lk1
def pr1 : Msg := .provReq 1
def pr1s : D := MessageMultiset.single pr1

/-- The requester's intake: an `ok` answer with one endpoint to the request it waits for
    (`lookup(1)` in phase `1`, `prov(1)` in phase `3`) is recorded; anything else is read and
    ignored. -/
def RqState.record (x : RqState) (μ : Msg) : RqState :=
  match μ with
  | .ok m [n] => if (x.k = 1 ∧ m = lk1) ∨ (x.k = 3 ∧ m = pr1) then ⟨x.k + 1, x.r, n :: x.got⟩ else x
  | _ => x

/-- The requester. Phase `0`: `lookup(1)` through its RegistryRef endpoint. Phase `2`, with the
    lookup answer's endpoint `gL` recorded: `prov(1)` through `gL`. Phase `4`, with the
    provisioning answer's endpoint `g` recorded: a requester's choice of environment delivery by inheritance
    through `g`: a dup across its RegistryRef endpoint, the transfer of the new end over `g`, and one
    `env` message carrying it. -/
def rqP : StandardProgram I0 Ty.requester where
  X := RqState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.rq k r got) => some ⟨k, r, got⟩
    | _ => none
  enc := rqEnc
  Init x := x.k = 0 ∧ x.got = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x.record μ
  T _ x o x' :=
    (x.k = 0 ∧ x' = ⟨1, x.r, x.got⟩ ∧
      o = [.compute (rqEnc x + lk1s), .write x.r (rqEnc x) lk1s]) ∨
    (∃ gL, x.k = 2 ∧ x.got = [gL] ∧ x' = ⟨3, x.r, x.got⟩ ∧
      o = [.compute (rqEnc x + pr1s), .write gL (rqEnc x) pr1s]) ∨
    (∃ gL g f σ, x.k = 4 ∧ x.got = [g, gL] ∧ x' = ⟨5, x.r, x.got⟩ ∧
      o = [.duplicate x.r f σ, .transfer ⟨f, σ⟩ g, .compute (rqEnc x + MessageMultiset.single (.env ⟨f, σ⟩)),
        .write g (rqEnc x) (MessageMultiset.single (.env ⟨f, σ⟩))])
  Rest _ _ := True
  Rt a b := a < b
  Rh a b := a < b

/-- The child's intake: from `Pending(h)`, `env(d)` read through `h` makes the RegistryRef
    `Endpoint(d)`; anything else is read and ignored. -/
def ChState.accept (x : ChState) (p : Endpoint E) (μ : Msg) : ChState :=
  match x.r, μ with
  | .pending h, .env d => if p = h then ⟨.endpoint d, x.used⟩ else x
  | _, _ => x

/-- The child: with RegistryRef `Endpoint(d)`, `lookup(1)` through `d`, once. -/
def chP : StandardProgram I0 Ty.child where
  X := ChState
  Control := Bool
  control x := x.used
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.ch r u) => some ⟨r, u⟩
    | _ => none
  enc := chEnc
  Init x := x.used = false
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x.accept p μ
  T _ x o x' := ∃ d, x.r = .endpoint d ∧ x.used = false ∧ x' = ⟨x.r, true⟩ ∧
    o = [.compute (chEnc x + lk1s), .write d (chEnc x) lk1s]
  Rest _ _ := True
  Rt a b := a = false ∧ b = true
  Rh _ _ := False

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user => (A.userProgram I0 Ty.user).Translation
  | .root => (WR.program I0 Ty.root).Translation
  | .prov => (WP.program I0 Ty.prov).Translation
  | .requester => rqP.Translation
  | .child => chP.Translation

/-- The Concrete Execution Model instance of the run. -/
abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def programOf : (τ : I.T) → StandardProgram I τ
  | .user => A.userProgram I Ty.user
  | .root => WR.program I Ty.root
  | .prov => WP.program I Ty.prov
  | .requester => rqP.reindex I Ty.requester
  | .child => chP.reindex I Ty.child

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .user => (StandardProgram.reindex_translation (P := A.userProgram I0 Ty.user) (I' := I) (τ' := Ty.user) rfl).symm
  | .root => (StandardProgram.reindex_translation (P := WR.program I0 Ty.root) (I' := I) (τ' := Ty.root) rfl).symm
  | .prov => (StandardProgram.reindex_translation (P := WP.program I0 Ty.prov) (I' := I) (τ' := Ty.prov) rfl).symm
  | .requester => (StandardProgram.reindex_translation (P := rqP) (I' := I) (τ' := Ty.requester) rfl).symm
  | .child => (StandardProgram.reindex_translation (P := chP) (I' := I) (τ' := Ty.child) rfl).symm

theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

/-! ## Program refinement: the five are well-formed Standard Programs, hence Typed Program Model types -/

theorem typeOf_single_enc (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

theorem user_wellFormed : (A.userProgram I Ty.user).WellFormed :=
  A.user_wellFormed (fun _ => rfl) (fun l => typeOf_single_enc ⟨.user, l⟩)

theorem root_wellFormed : (WR.program I Ty.root).WellFormed := by
  refine WR.wellFormed regGet_enc (fun x => typeOf_single_enc ⟨.root, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ ?_
  rintro _ _ _ _ _ ⟨-, -, n, k, -, ⟨-, rfl⟩ | ⟨-, p, rfl⟩⟩
  · exact ⟨.prov, [], rfl, rfl⟩
  · exact ⟨.requester, ⟨0, p, []⟩, (dec_iff _ ⟨.requester, ⟨0, p, []⟩⟩).2 rfl, ⟨rfl, rfl⟩⟩

theorem provider_wellFormed : (WP.program I Ty.prov).WellFormed := by
  refine WP.wellFormed provGet_enc (fun x => typeOf_single_enc ⟨.prov, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ ?_
  rintro _ _ _ _ _ ⟨-, h, rfl⟩
  exact ⟨.child, ⟨.pending h, false⟩, (dec_iff _ ⟨.child, ⟨.pending h, false⟩⟩).2 rfl, rfl⟩

theorem requester_wellFormed : (programOf .requester).WellFormed where
  dec_enc _ := rfl
  typed x := typeOf_single_enc ⟨.requester, x⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) hs <;>
      simp at hs
  no_read := by
    rintro _ x o _ p u v (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) hs <;>
      simp at hs

theorem child_wellFormed : (programOf .child).WellFormed where
  dec_enc _ := rfl
  typed x := typeOf_single_enc ⟨.child, x⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ ⟨_, _, _, _, rfl⟩ hs
    simp at hs
  no_read := by
    rintro _ x o _ p u v ⟨_, _, _, _, rfl⟩ hs
    simp at hs

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .user => user_wellFormed
  | .root => root_wellFormed
  | .prov => provider_wellFormed
  | .requester => requester_wellFormed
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
  | .requester => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.requester, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩
  | .child => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.child, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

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

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## 1–2. `u` writes `create(1,1)` and `create(2,2)` on `e₀⁺` -/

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

/-! ## 3–5. Root creates the provider and the requester -/

def ΛR0 : LocalView E D := observe k1 1
def s3 : S :=
  { s2 with right := setAt s2.right creR (some ⟨1, 1, 0, ΛR0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 1 }

theorem step3 : CEMStep ℓ M0 s2 (.acquire creR 1 1) s3 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR0_data : ΛR0.data = regEnc xR0 := by decide

/-- The channel to the provider: canonical name `(1, 0, 6)`. -/
def e1 : E := .allocated 1 0 6
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

/-- The channel to the requester: canonical name `(1, 1, 2)`. -/
def e2 : E := .allocated 1 1 2
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩

def vP : D := mk [.prov .qnil]
/-- The requester's initial data: phase `0`, RegistryRef `Endpoint(e₂⁻)` (the creator's environment), nothing
    recorded. -/
def xA0 : RqState := ⟨0, e2n, []⟩
def vA : D := rqEnc xA0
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

theorem root_conforms_1 : (WR.program I Ty.root).Translation ΛR0 lwR1 := by
  refine ⟨xR0, by rw [ΛR0_data]; exact regGet_enc xR0, Or.inr ⟨lwR1.take 4,
    lrun ΛR0 (lwR1.take 4), xR2, [.channel e0n m1, .channel e0n m2],
    [.compute (regEnc xR2 + vP), .spawn vP e1 .pos, .compute (regEnc xR3 + ok1),
      .write e0n (regEnc xR3) ok1], xR3, [.compute (regEnc xR3)], ?_,
    Or.inr ⟨μ1, e0n, 0, [(μ2, e0n, 1)], rfl, Or.inr (Or.inr (Or.inl
      ⟨1, 1, vP, e1, .pos, rfl, rfl, by decide, ⟨rfl, rfl, 1, 1, rfl, Or.inl ⟨rfl, rfl⟩⟩,
        Or.inl (by decide), rfl, rfl⟩))⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R1.1⟩⟩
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

def xR4 : RegistryState Nat E Msg := ⟨[(2, e2p), (1, e1p)], [e0n], [], 2⟩

def lwR2 : List (LocalStep E D) :=
  [.compute (regEnc xR3 + vA), .spawn vA e2 .pos, .compute (regEnc xR4 + ok2),
    .write e0n (regEnc xR4) ok2, .compute (regEnc xR4)]
def ΛR2 : LocalView E D := lrun ΛR1 lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.compute 1 (regEnc xR3 + vA), .spawn 1 3 vA e2 .pos, .compute 1 (regEnc xR4 + ok2),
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

/-- Root's Create of the requester: its data names its spawn end's far end `e₂⁻` as its
    RegistryRef (the creator's environment). -/
theorem root_conforms_2 : (WR.program I Ty.root).Translation ΛR1 lwR2 :=
  ⟨xR3, by rw [ΛR1_data]; exact regGet_enc xR3, Or.inr ⟨[], ΛR1, xR3, [],
    [.compute (regEnc xR3 + vA), .spawn vA e2 .pos, .compute (regEnc xR4 + ok2),
      .write e0n (regEnc xR4) ok2], xR4, [.compute (regEnc xR4)], .nil _ _,
    Or.inr ⟨μ2, e0n, 1, [], rfl, Or.inr (Or.inr (Or.inl
      ⟨2, 2, vA, e2, .pos, rfl, rfl, by decide, ⟨rfl, rfl, 2, 2, rfl, Or.inr ⟨rfl, e2n, rfl⟩⟩,
        Or.inr (Or.inr (by decide)), rfl, rfl⟩))⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R2.1⟩⟩

theorem realized_R2 : Execution ℓ k2.M 1 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨regEnc xR3, by decide, trivial⟩, rfl,
    ⟨regEnc xR3, by decide, by decide, by decide⟩, rfl,
    ⟨regEnc xR3 + vA, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xR4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creR 1 1 1 lwR2) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) committable_R2
    ⟨⟨rfl, 3, e2, rfl, rfl, rfl, rfl, (setAt_id_self e2).symm⟩, realized_R2⟩
    ⟨creR, realized_R2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName, e2])

def creP : ExecutorIdentity Nat := .allocated 0 2 6
def creA : ExecutorIdentity Nat := .allocated 0 3 2

theorem created :
    (identities M0 k3.J).executor 2 = some creP ∧ k3.M.2.lookup 2 = some vP ∧
      (identities M0 k3.J).executor 3 = some creA ∧ k3.M.2.lookup 3 = some vA ∧
      ownerOf k3.M e1n = some 2 ∧ ownerOf k3.M e2n = some 3 ∧ ownerOf k3.M e2p = some 1 := by
  decide

/-! ## 6–7. The requester writes `lookup(1)` through its RegistryRef endpoint -/

def ΛA0 : LocalView E D := observe k3 3
def s6 : S :=
  { s5 with right := setAt s5.right creA (some ⟨3, 2, 0, ΛA0, 3⟩),
            issued := fun y => s5.issued y ∨ y = 2 }

theorem step6 : CEMStep ℓ M0 s5 (.acquire creA 3 2) s6 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide)
    (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA0_data : ΛA0.data = rqEnc xA0 := by decide

def xA1 : RqState := ⟨1, e2n, []⟩

def lwA1 : List (LocalStep E D) :=
  [.compute (rqEnc xA0 + lk1s), .write e2n (rqEnc xA0) lk1s, .compute (rqEnc xA1)]
def ΛA1 : LocalView E D := lrun ΛA0 lwA1
def tA1 : List (GlobalStep Nat E D) :=
  [.compute 3 (rqEnc xA0 + lk1s), .write e2n (rqEnc xA0) lk1s, .compute 3 (rqEnc xA1)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tA1, k3.J ++ [⟨k3.η, creA, tA1, none⟩], k3.η⟩
def s7 : S := { s6 with k := k4, right := setAt s6.right creA (some ⟨3, 2, 1, ΛA1, 3⟩) }

theorem committable_A1 : LocalExecutionAtCount ℓ 0 ΛA0 lwA1 (some ΛA1) :=
  ⟨⟨by simp [lwA1], trivial, ⟨(by decide : ownerOf k3.M e2n = some 3), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwA1] at h⟩

/-- The requester's first commit: phase `0`, `lookup(1)` through its RegistryRef `e₂⁻`. -/
theorem requester_conforms_1 : rqP.Translation ΛA0 lwA1 :=
  ⟨xA0, by rw [ΛA0_data]; rfl, Or.inr ⟨[], ΛA0, xA0, [],
    [.compute (rqEnc xA0 + lk1s), .write e2n (rqEnc xA0) lk1s], xA1, [.compute (rqEnc xA1)], .nil _ _,
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A1.1⟩⟩

theorem realized_A1 : Execution ℓ k3.M 3 tA1 (applyPath k3.M tA1) :=
  ⟨by simp [tA1], ⟨⟨rqEnc xA0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨rqEnc xA0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step7 : CEMStep ℓ M0 s6 (.commit creA 3 2 0 lwA1) s7 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tA1) (r := some ΛA1) rfl (by decide) committable_A1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A1⟩ ⟨creA, realized_A1, by decide, rfl, rfl⟩ ⟨ΛA1, updR_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])

/-! ## 8–10. Root answers `lookup(1)` by fresh binding -/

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

theorem ΛR3_data : ΛR3.data = regEnc xR4 := by decide

/-- The discovery channel: canonical name `(3, 0, 3)`. -/
def g : E := .allocated 3 0 3
def gp : Endpoint E := ⟨g, .pos⟩
def gn : Endpoint E := ⟨g, .neg⟩

def xR5 : RegistryState Nat E Msg := xR4.enqueue lk1 e2p
def xR6 : RegistryState Nat E Msg := ⟨[(2, e2p), (1, e1p)], [e0n], [], 3⟩
def okL1μ : Msg := .ok lk1 [gp]
def okL1 : D := MessageMultiset.single okL1μ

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

theorem root_conforms_3 : (WR.program I Ty.root).Translation ΛR3 lwR3 := by
  refine ⟨xR4, by rw [ΛR3_data]; exact regGet_enc xR4, Or.inr ⟨lwR3.take 2,
    lrun ΛR3 (lwR3.take 2), xR5, [.channel e2p lk1s],
    [.duplicate e1p g .pos, .transfer gp e2p, .compute (regEnc xR6 + okL1), .write e2p (regEnc xR6) okL1],
    xR6, [.compute (regEnc xR6)], ?_,
    Or.inr ⟨lk1, e2p, 2, [], rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨1, e1p, g, .pos, rfl, rfl, (by decide : ownerOf k4.M e1p = some 1),
        (by decide : ownerOf k4.M e2p = some 1), rfl, rfl⟩)))))⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R3.1⟩⟩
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

/-! ## 11–13. The requester reads the lookup answer, records `g⁺` and uses it -/

def s11 : S := { s10 with right := setAt s10.right creA none }

theorem step11 : CEMStep ℓ M0 s10 (.release creA 3 2) s11 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛA2 : LocalView E D := observe k5 3
def s12 : S :=
  { s11 with right := setAt s11.right creA (some ⟨3, 4, 0, ΛA2, 5⟩),
             issued := fun y => s11.issued y ∨ y = 4 }

theorem step12 : CEMStep ℓ M0 s11 (.acquire creA 3 4) s12 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide)
    (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The lookup answer reaches the requester on its RegistryRef endpoint `e₂⁻`. -/
theorem arrivedL : ΛA2.incoming e2n = okL1 := by decide

theorem ΛA2_data : ΛA2.data = rqEnc xA1 := by decide

/-- After reading the answer: phase `2`, `g⁺` recorded. -/
def xA2 : RqState := ⟨2, e2n, [gp]⟩
def xA3 : RqState := ⟨3, e2n, [gp]⟩

def lwA2 : List (LocalStep E D) :=
  [.read e2n 0 okL1, .compute (rqEnc xA2), .compute (rqEnc xA2 + pr1s), .write gp (rqEnc xA2) pr1s,
    .compute (rqEnc xA3)]
def ΛA3 : LocalView E D := lrun ΛA2 lwA2
def tA2 : List (GlobalStep Nat E D) :=
  [.read e2p 0 okL1, .compute 3 (rqEnc xA2), .compute 3 (rqEnc xA2 + pr1s), .write gp (rqEnc xA2) pr1s,
    .compute 3 (rqEnc xA3)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tA2, k5.J ++ [⟨k5.η, creA, tA2, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creA (some ⟨3, 4, 1, ΛA3, 5⟩) }

theorem committable_A2 : LocalExecutionAtCount ℓ 0 ΛA2 lwA2 (some ΛA3) :=
  ⟨⟨by simp [lwA2], ⟨(by decide : ownerOf k5.M e2n = some 3), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k5.M gp = some 3), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwA2] at h⟩

/-- The requester's second commit: it reads `ok [g⁺]` through `e₂⁻`, records `g⁺` (phase
    `2`), and writes `prov(1)` through the recorded endpoint. -/
theorem requester_conforms_2 : rqP.Translation ΛA2 lwA2 := by
  refine ⟨xA1, by rw [ΛA2_data]; rfl, Or.inr ⟨lwA2.take 2, lrun ΛA2 (lwA2.take 2), xA2,
    [.channel e2n okL1], [.compute (rqEnc xA2 + pr1s), .write gp (rqEnc xA2) pr1s], xA3,
    [.compute (rqEnc xA3)], ?_, Or.inr (Or.inr (Or.inl ⟨gp, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A2.1⟩⟩
  exact StandardProgram.Intake.channel (P := rqP) (x1 := xA2) ⟨e2n, okL1μ, rfl⟩ ⟨e2n, okL1μ, rfl, rfl⟩
    (.nil _ _)

theorem realized_A2 : Execution ℓ k5.M 3 tA2 (applyPath k5.M tA2) :=
  ⟨by simp [tA2], ⟨⟨by decide, by decide, rqEnc xA1, by decide⟩, by decide,
    ⟨rqEnc xA1 + okL1, by decide, trivial⟩, rfl,
    ⟨rqEnc xA2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨rqEnc xA2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creA 3 4 0 lwA2) s13 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tA2) (r := some ΛA3) rfl (by decide) committable_A2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_A2⟩ ⟨creA, realized_A2, by decide, rfl, rfl⟩
    ⟨ΛA3, updR_id _, rfl⟩ (by simp [tA2, PrescribedNames, allocatedName])

/-! ## 14–15. The provider provisions the child with `Pending(f₅⁻)` (a requester's choice of environment) -/

def ΛP0 : LocalView E D := observe k6 2
def s14 : S :=
  { s13 with right := setAt s13.right creP (some ⟨2, 5, 0, ΛP0, 6⟩),
             issued := fun y => s13.issued y ∨ y = 5 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creP 2 5) s14 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide)
    (executable_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem arrivedP : ΛP0.incoming gn = pr1s := by decide

theorem ΛP0_data : ΛP0.data = provEnc [] := by decide

/-- The child's channel `(5, 0, 4)` and the handover channel `(5, 0, 5)`. -/
def e3 : E := .allocated 5 0 4
def f5 : E := .allocated 5 0 5
def e3p : Endpoint E := ⟨e3, .pos⟩
def e3n : Endpoint E := ⟨e3, .neg⟩
def f5p : Endpoint E := ⟨f5, .pos⟩
def f5n : Endpoint E := ⟨f5, .neg⟩

/-- The child's initial data: RegistryRef `Pending(f₅⁻)`, its handover end (a requester's choice of
environment). -/
def xB0 : ChState := ⟨.pending f5n, false⟩
def vB : D := chEnc xB0
def xP1 : List (Msg × Option (Endpoint E)) := [(pr1, some gn)]
def okPμ : Msg := .ok pr1 [f5p]
def okP : D := MessageMultiset.single okPμ

def oP1 : List (LocalStep E D) := WP.provisioningSteps (provEnc xP1) (provEnc []) vB e3 .pos [] f5 .pos gn pr1

def lwP1 : List (LocalStep E D) :=
  [.read gn 0 pr1s, .compute (provEnc xP1), .compute (provEnc xP1 + vB), .spawn vB e3 .pos,
    .duplicate e3p f5 .pos, .transfer f5p gn, .compute (provEnc [] + okP), .write gn (provEnc []) okP,
    .compute (provEnc [])]
def ΛP1 : LocalView E D := lrun ΛP0 lwP1
def tP1 : List (GlobalStep Nat E D) :=
  [.read gp 0 pr1s, .compute 2 (provEnc xP1), .compute 2 (provEnc xP1 + vB), .spawn 2 4 vB e3 .pos,
    .duplicate 2 4 e3p f5 .pos, .transfer f5p gn 3, .compute 2 (provEnc [] + okP),
    .write gn (provEnc []) okP, .compute 2 (provEnc [])]
def k7 : EMState Nat E D := ⟨applyPath k6.M tP1, k6.J ++ [⟨k6.η, creP, tP1, none⟩], k6.η⟩
def s15 : S := { s14 with k := k7, right := setAt s14.right creP (some ⟨2, 5, 1, ΛP1, 6⟩) }

theorem committable_P1 : LocalExecutionAtCount ℓ 0 ΛP0 lwP1 (some ΛP1) := by
  refine ⟨⟨by simp [lwP1], ⟨(by decide : ownerOf k6.M gn = some 2), by decide⟩, trivial, trivial,
    ⟨⟨provEnc xP1, rfl⟩, ?_⟩,
    ⟨Or.inr rfl, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inl (by decide : ownerOf k6.M gn = some 2)))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k6.M gn = some 2))), Or.inl (by decide)⟩, rfl⟩,
    trivial, rfl⟩,
    fun h => by simp [lwP1] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

theorem ΛP0_get : provGet ΛP0.data = some [] := by rw [ΛP0_data]; exact provGet_enc []

/-- The provider's commit is a step of the provider witness: `prov(1)` read through `g⁻`,
    then provisioned with data `Pending(f₅⁻)` (a requester's choice of environment), no access grant, the
    handover of `f₅⁺` over `g⁻` and the answer `ok [f₅⁺]`. -/
theorem provider_conforms_1 : (WP.program I Ty.prov).Translation ΛP0 lwP1 := by
  refine ⟨[], ΛP0_get, Or.inr ⟨lwP1.take 2, lrun ΛP0 (lwP1.take 2), xP1,
    [.channel gn pr1s], oP1, [], [.compute (provEnc [])], ?_,
    Or.inr (Or.inl ⟨pr1, gn, rfl, Or.inr (Or.inr ⟨vB, e3, .pos, [], f5, .pos,
      (by decide : ownerOf k6.M gn = some 2), fun _ h => by simp at h, ⟨rfl, f5n, rfl⟩,
      Or.inr (Or.inr (Or.inr ⟨f5n, rfl, by decide⟩)), rfl⟩)⟩),
    Or.inl ⟨rfl, by simp [oP1, GenericProvider.provisioningSteps, GenericProvider.handoverSteps, grantSteps]⟩, rfl,
    _, committable_P1.1⟩⟩
  refine StandardProgram.Intake.channel (P := WP.program I Ty.prov) (x1 := xP1) (.inl ⟨gn, pr1, rfl⟩)
    (.inl ⟨gn, pr1, rfl, Or.inr ⟨⟨1, rfl⟩, trivial, rfl⟩⟩) ?_
  exact .nil _ _

theorem realized_P1 : Execution ℓ k6.M 2 tP1 (applyPath k6.M tP1) :=
  ⟨by simp [tP1], ⟨⟨by decide, by decide, provEnc [], by decide⟩, by decide,
    ⟨provEnc [] + pr1s, by decide, trivial⟩, rfl,
    ⟨provEnc xP1, by decide, trivial⟩, rfl,
    ⟨provEnc xP1, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨provEnc xP1 + vB, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨provEnc [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creP 2 5 0 lwP1) s15 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP1) (r := some ΛP1) rfl (by decide) committable_P1
    ⟨⟨rfl, rfl, rfl, 4, e3, rfl, 4, f5, rfl, 3, rfl, rfl, rfl, rfl,
      by rw [setAt_id_self, setAt_id_self]; rfl⟩, realized_P1⟩
    ⟨creP, realized_P1, by decide, rfl, rfl⟩ ⟨ΛP1, updR_id _, rfl⟩
    (by simp [tP1, PrescribedNames, allocatedName, e3, f5])

/-- The child `4`, created by the provider's record `7` at its step `4`. -/
def creB : ExecutorIdentity Nat := .allocated 0 7 4

theorem provisioned :
    (identities M0 k7.J).executor 4 = some creB ∧ k7.M.2.lookup 4 = some vB ∧
      ownerOf k7.M e3n = some 4 ∧ ownerOf k7.M f5n = some 4 ∧ ownerOf k7.M f5p = some 3 ∧
      ownerOf k7.M e3p = some 2 := by
  decide

/-! ## 16–18. The requester reads the provisioning answer, records `f₅⁺` and delivers -/

def s16 : S := { s15 with right := setAt s15.right creA none }

theorem step16 : CEMStep ℓ M0 s15 (.release creA 3 4) s16 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛA4 : LocalView E D := observe k7 3
def s17 : S :=
  { s16 with right := setAt s16.right creA (some ⟨3, 6, 0, ΛA4, 7⟩),
             issued := fun y => s16.issued y ∨ y = 6 }

theorem step17 : CEMStep ℓ M0 s16 (.acquire creA 3 6) s17 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide)
    (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The provisioning answer reaches the requester on the recorded `g⁺`. -/
theorem arrivedA : ΛA4.incoming gp = okP := by decide

theorem ΛA4_data : ΛA4.data = rqEnc xA3 := by decide

/-- After reading the answer: phase `4`, `f₅⁺` recorded. -/
def xA4 : RqState := ⟨4, e2n, [f5p, gp]⟩
def xA5 : RqState := ⟨5, e2n, [f5p, gp]⟩

/-- The delivered channel: canonical name `(6, 0, 3)`. -/
def dd : E := .allocated 6 0 3
def ddp : Endpoint E := ⟨dd, .pos⟩
def ddn : Endpoint E := ⟨dd, .neg⟩

def envμ : Msg := .env ddp
def envs : D := MessageMultiset.single envμ

def lwA3 : List (LocalStep E D) :=
  [.read gp 0 okP, .compute (rqEnc xA4), .duplicate e2n dd .pos, .transfer ddp f5p,
    .compute (rqEnc xA4 + envs), .write f5p (rqEnc xA4) envs, .compute (rqEnc xA5)]
def ΛA5 : LocalView E D := lrun ΛA4 lwA3
def tA3 : List (GlobalStep Nat E D) :=
  [.read gn 0 okP, .compute 3 (rqEnc xA4), .duplicate 3 1 e2n dd .pos, .transfer ddp f5p 4,
    .compute 3 (rqEnc xA4 + envs), .write f5p (rqEnc xA4) envs, .compute 3 (rqEnc xA5)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tA3, k7.J ++ [⟨k7.η, creA, tA3, none⟩], k7.η⟩
def s18 : S := { s17 with k := k8, right := setAt s17.right creA (some ⟨3, 6, 1, ΛA5, 7⟩) }

theorem committable_A3 : LocalExecutionAtCount ℓ 0 ΛA4 lwA3 (some ΛA5) := by
  refine ⟨⟨by simp [lwA3], ⟨(by decide : ownerOf k7.M gp = some 3), by decide⟩, trivial,
    ⟨(by decide : ownerOf k7.M e2n = some 3), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k7.M f5p = some 3))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k7.M f5p = some 3)), Or.inl (by decide)⟩, rfl⟩,
    trivial, rfl⟩, fun h => by simp [lwA3] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛA4, observe] at h <;> revert h <;> decide

/-- The requester's third commit: it reads `ok [f₅⁺]` through `g⁺`, records `f₅⁺` (phase
    `4`), and delivers its environment through it by inheritance: a dup across its RegistryRef
    `e₂⁻`, the transfer of `d⁺` over `f₅⁺`, and `env(d⁺)` on `f₅⁺`. -/
theorem requester_conforms_3 : rqP.Translation ΛA4 lwA3 := by
  refine ⟨xA3, by rw [ΛA4_data]; rfl, Or.inr ⟨lwA3.take 2, lrun ΛA4 (lwA3.take 2), xA4,
    [.channel gp okP], [.duplicate e2n dd .pos, .transfer ddp f5p, .compute (rqEnc xA4 + envs),
      .write f5p (rqEnc xA4) envs], xA5, [.compute (rqEnc xA5)], ?_,
    Or.inr (Or.inr (Or.inr ⟨gp, f5p, dd, .pos, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A3.1⟩⟩
  exact StandardProgram.Intake.channel (P := rqP) (x1 := xA4) ⟨gp, okPμ, rfl⟩ ⟨gp, okPμ, rfl, rfl⟩ (.nil _ _)

theorem realized_A3 : Execution ℓ k7.M 3 tA3 (applyPath k7.M tA3) :=
  ⟨by simp [tA3], ⟨⟨by decide, by decide, rqEnc xA3, by decide⟩, by decide,
    ⟨rqEnc xA3 + okP, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨rqEnc xA4, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨rqEnc xA4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creA 3 6 0 lwA3) s18 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tA3) (r := some ΛA5) rfl (by decide) committable_A3
    ⟨⟨rfl, rfl, 1, dd, rfl, 4, rfl, rfl, rfl, rfl, (setAt_id_self dd).symm⟩, realized_A3⟩
    ⟨creA, realized_A3, by decide, rfl, rfl⟩ ⟨ΛA5, updR_id _, rfl⟩
    (by simp [tA3, PrescribedNames, allocatedName, dd])

/-- After the delivery: the child holds `d⁺` with `env(d⁺)` on `f₅⁻`; Root holds `d⁻`. -/
theorem delivered :
    ownerOf k8.M ddp = some 4 ∧ ownerOf k8.M ddn = some 1 ∧ (observe k8 4).incoming f5n = envs := by
  decide

/-! ## 19–20. The child accepts `env(d⁺)` and uses its environment -/

def ΛB0 : LocalView E D := observe k8 4
def s19 : S :=
  { s18 with right := setAt s18.right creB (some ⟨4, 7, 0, ΛB0, 8⟩),
             issued := fun y => s18.issued y ∨ y = 7 }

theorem step19 : CEMStep ℓ M0 s18 (.acquire creB 4 7) s19 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide)
    (executable_of (cre := creB) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

theorem ΛB0_data : ΛB0.data = vB := by decide

def xB1 : ChState := ⟨.endpoint ddp, false⟩
def xB2 : ChState := ⟨.endpoint ddp, true⟩

def lwB : List (LocalStep E D) :=
  [.read f5n 0 envs, .compute (chEnc xB1), .compute (chEnc xB1 + lk1s), .write ddp (chEnc xB1) lk1s,
    .compute (chEnc xB2)]
def ΛB1 : LocalView E D := lrun ΛB0 lwB
def tB : List (GlobalStep Nat E D) :=
  [.read f5p 0 envs, .compute 4 (chEnc xB1), .compute 4 (chEnc xB1 + lk1s),
    .write ddp (chEnc xB1) lk1s, .compute 4 (chEnc xB2)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tB, k8.J ++ [⟨k8.η, creB, tB, none⟩], k8.η⟩
def s20 : S := { s19 with k := k9, right := setAt s19.right creB (some ⟨4, 7, 1, ΛB1, 8⟩) }

theorem committable_B : LocalExecutionAtCount ℓ 0 ΛB0 lwB (some ΛB1) :=
  ⟨⟨by simp [lwB], ⟨(by decide : ownerOf k8.M f5n = some 4), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k8.M ddp = some 4), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwB] at h⟩

/-- The child's commit: it reads `env(d⁺)` through its handover end `f₅⁻`, records
    `Endpoint(d⁺)`, and writes `lookup(1)` through it. -/
theorem child_conforms : chP.Translation ΛB0 lwB := by
  refine ⟨xB0, by rw [ΛB0_data]; rfl, Or.inr ⟨lwB.take 2, lrun ΛB0 (lwB.take 2), xB1,
    [.channel f5n envs], [.compute (chEnc xB1 + lk1s), .write ddp (chEnc xB1) lk1s], xB2,
    [.compute (chEnc xB2)], ?_, Or.inr ⟨ddp, rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _,
    committable_B.1⟩⟩
  exact StandardProgram.Intake.channel (P := chP) (x1 := xB1) ⟨f5n, envμ, rfl⟩ ⟨f5n, envμ, rfl, rfl⟩ (.nil _ _)

theorem realized_B : Execution ℓ k8.M 4 tB (applyPath k8.M tB) :=
  ⟨by simp [tB], ⟨⟨by decide, by decide, vB, by decide⟩, by decide,
    ⟨vB + envs, by decide, trivial⟩, rfl,
    ⟨chEnc xB1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨chEnc xB1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creB 4 7 0 lwB) s20 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tB) (r := some ΛB1) rfl (by decide) committable_B
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_B⟩ ⟨creB, realized_B, by decide, rfl, rfl⟩
    ⟨ΛB1, updR_id _, rfl⟩ (by simp [tB, PrescribedNames, allocatedName])

/-- The child uses its environment: its RegistryRef is `Endpoint(d⁺)`, it still holds `d⁺`,
    and its `lookup(1)` is on Root's `d⁻`. -/
theorem used :
    k9.M.2.lookup 4 = some (chEnc xB2) ∧ ownerOf k9.M ddp = some 4 ∧
      ownerOf k9.M ddn = some 1 ∧ (observe k9 1).incoming ddn = lk1s := by
  decide

/-! ## The run conforms: a typed Concrete Execution Model run (type stability) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creU ∨ c = creR ∨ c = creP ∨ c = creA ∨ c = creB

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

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s20 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .user) (st := []) (by rw [ΛU0_data]; rfl) (user_instance_program user_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step4 rfl (τ := .root) (st := xR0) (by rw [ΛR0_data]; exact decM_enc ⟨.root, xR0⟩) (root_instance_program root_conforms_1)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .root) (st := xR3) (by rw [ΛR1_data]; exact decM_enc ⟨.root, xR3⟩) (root_instance_program root_conforms_2)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step7 rfl (τ := .requester) (st := xA0) (by rw [ΛA0_data]; rfl) requester_conforms_1) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step10 rfl (τ := .root) (st := xR4) (by rw [ΛR3_data]; exact decM_enc ⟨.root, xR4⟩) (root_instance_program root_conforms_3)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step13 rfl (τ := .requester) (st := xA1) (by rw [ΛA2_data]; rfl) requester_conforms_2) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step15 rfl (τ := .prov) (st := ([] : List (Msg × Option (Endpoint E)))) (by rw [ΛP0_data]; exact decM_enc ⟨.prov, []⟩) (provider_instance_program provider_conforms_1)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step18 rfl (τ := .requester) (st := xA3) (by rw [ΛA4_data]; rfl) requester_conforms_3) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .single (conformingStep_of_commit step20 rfl (τ := .child) (st := xB0) (by rw [ΛB0_data]; rfl) child_conforms)

/-- Type stability on the run: every executor of the conforming set holds data of the type of its
    initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k9.J).executor b = some c → Conforming c → k9.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k9.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creU 0 0, s1⟩,
   ⟨s1, .commit creU 0 0 0 lwU1, s2⟩,
   ⟨s2, .acquire creR 1 1, s3⟩,
   ⟨s3, .commit creR 1 1 0 lwR1, s4⟩,
   ⟨s4, .commit creR 1 1 1 lwR2, s5⟩,
   ⟨s5, .acquire creA 3 2, s6⟩,
   ⟨s6, .commit creA 3 2 0 lwA1, s7⟩,
   ⟨s7, .release creR 1 1, s8⟩,
   ⟨s8, .acquire creR 1 3, s9⟩,
   ⟨s9, .commit creR 1 3 0 lwR3, s10⟩,
   ⟨s10, .release creA 3 2, s11⟩,
   ⟨s11, .acquire creA 3 4, s12⟩,
   ⟨s12, .commit creA 3 4 0 lwA2, s13⟩,
   ⟨s13, .acquire creP 2 5, s14⟩,
   ⟨s14, .commit creP 2 5 0 lwP1, s15⟩,
   ⟨s15, .release creA 3 4, s16⟩,
   ⟨s16, .acquire creA 3 6, s17⟩,
   ⟨s17, .commit creA 3 6 0 lwA3, s18⟩,
   ⟨s18, .acquire creB 4 7, s19⟩,
   ⟨s19, .commit creB 4 7 0 lwB, s20⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15,
    rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, trivial⟩

/-- Payloads are empty in `M₀`. -/
theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e0
  · subst hc; cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-- No restore in the run: every transition only extends the journal. -/
theorem journal_extends : ∀ st ∈ tr, st.pre.k.J <+: st.post.k.J := by
  intro st hst
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact List.prefix_refl _ | exact List.prefix_append _ _

theorem creData_constant {c : ExecutorIdentity Nat} {d d' : D} (hf : creationData M0 k9.J c = some d') {t : Nat}
    (ht : t ≤ tr.length) (hd : creationData M0 (stateAt M0 tr t).k.J c = some d) : d = d' := by
  have hp := stateFrom_journal_prefix (ℓ := ℓ) (distributedInit M0) tr coreRun journal_extends t tr.length ht
  have h' := creData_prefix hp hd
  have he : (stateFrom (distributedInit M0) tr tr.length).k.J = k9.J := rfl
  rw [he, hf] at h'
  exact Option.some.inj h'.symm

theorem interpretsState : WR.InterpretsState where
  entry d x n h := by
    change regGet d = some x at h
    show (regGet d).bind _ = _; rw [h]; rfl
  reserved d x p h := by
    change regGet d = some x at h
    exact ⟨fun ⟨x', h', hp⟩ => by rw [h] at h'; cases h'; exact hp, fun hp => ⟨x, h, hp⟩⟩

/-! ## The witnesses' contracts on the run (applications of the general theorems) -/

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
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
      exact provider_conforms_1

/-- The registry contract on the run: Root satisfies contract R at every prefix
(`GenericRegistry.satisfies_contract_throughout`). -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (Registry.Contract regRole π ρE ℓ) creR tr := by
  refine WR.satisfies_contract_throughout (I := I) (τ := Ty.root) coreRun valid_M0 ⟨fun _ _ => rfl, fun _ => rfl⟩
    (fun _ h => h.elim) regGet_enc interpretsState ?_ ?_
  · intro t _ d hd
    have hd' : d = regEnc xR0 := by
      have h1 : M0.2.lookup 1 = some (regEnc xR0) := by decide
      exact Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨xR0, regGet_enc xR0, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-! ## Canonical names for every commit -/

theorem canonicalNames_all : CanonicalNamesAll tr := by
  intro cre st hst w x n lw hl r hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s1.right creU = some ⟨0, 0, 0, ΛU0, 0⟩))
    simp [CanonicalNames, localAllocatedName, lwU1]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s3.right creR = some ⟨1, 1, 0, ΛR0, 1⟩))
    simp [CanonicalNames, localAllocatedName, lwR1, e1]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creR = some ⟨1, 1, 1, ΛR1, 1⟩))
    simp [CanonicalNames, localAllocatedName, lwR2, e2]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s6.right creA = some ⟨3, 2, 0, ΛA0, 3⟩))
    simp [CanonicalNames, localAllocatedName, lwA1]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creR = some ⟨1, 3, 0, ΛR3, 4⟩))
    simp [CanonicalNames, localAllocatedName, lwR3, g]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s12.right creA = some ⟨3, 4, 0, ΛA2, 5⟩))
    simp [CanonicalNames, localAllocatedName, lwA2]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
    simp [CanonicalNames, localAllocatedName, lwP1, e3, f5]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s17.right creA = some ⟨3, 6, 0, ΛA4, 7⟩))
    simp [CanonicalNames, localAllocatedName, lwA3, dd]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creB = some ⟨4, 7, 0, ΛB0, 8⟩))
    simp [CanonicalNames, localAllocatedName, lwB]

/-! ## Retained histories at the observation points (computed) -/

theorem histR10 : retainedHistory creR (tr.take 10) =
    [⟨3, 1, ΛR0, lwR1⟩, ⟨4, 2, ΛR1, lwR2⟩, ⟨9, 4, ΛR3, lwR3⟩] := rfl

theorem histP15 : retainedHistory creP (tr.take 15) = [⟨14, 6, ΛP0, lwP1⟩] := rfl

theorem histA20 : retainedHistory creA (tr.take 20) =
    [⟨6, 3, ΛA0, lwA1⟩, ⟨12, 5, ΛA2, lwA2⟩, ⟨17, 7, ΛA4, lwA3⟩] := rfl

/-! ## Moves in the commits of the composition (computed) -/

theorem movesR3 : ∀ (j : Nat) t r, lwR3[j]? = some t → Moves r t → j = 3 := by
  intro j t r ht hm
  rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [lwR3] at ht <;> subst ht <;>
    simp [Moves] at hm ⊢

theorem movesP1 : ∀ (j : Nat) t r, lwP1[j]? = some t → Moves r t → j = 5 := by
  intro j t r ht hm
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [lwP1] at ht <;> subst ht <;>
    simp [Moves] at hm ⊢

/-! ## Ownership along the run (computed) -/

/-- Retention from a point on: `p` has no owner before `j0`, and from `j0` to `j2` it is owned
    by the address `a`, which is `cre`'s. Then whoever holds `p` keeps it to `j2`. -/
theorem keptByHolder_of {p : Endpoint E} {cre : ExecutorIdentity Nat} {a j0 j2 : Nat}
    (hnone : ∀ j, j < j0 → ownerOf (stateAt M0 tr j).k.M p = none)
    (hsome : ∀ j, j0 ≤ j → j ≤ j2 → ownerOf (stateAt M0 tr j).k.M p = some a ∧
      (identities M0 (stateAt M0 tr j).k.J).executor a = some cre) :
    KeptByHolder M0 tr p j2 := by
  intro c j j' hjj' hj' ⟨b, hb, ho⟩
  have hj0 : j0 ≤ j := by
    refine Nat.le_of_not_lt fun hlt => ?_
    rw [hnone j hlt] at ho; cases ho
  obtain ⟨h1, h2⟩ := hsome j hj0 (by omega)
  have hab : b = a := Option.some.inj (ho.symm.trans h1)
  subst hab
  have hc : c = cre := Option.some.inj (hb.symm.trans h2)
  subst hc
  exact ⟨b, (hsome j' (by omega) hj').2, (hsome j' (by omega) hj').1⟩

theorem keptByHolder_gp : KeptByHolder M0 tr gp 15 := by
  refine keptByHolder_of (j0 := 10) (a := 3) (cre := creA) ?_ ?_
  · intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | decide | omega
  · intro j h1 h2
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | omega | exact ⟨by decide, by decide⟩

theorem keptByHolder_f5p : KeptByHolder M0 tr f5p 20 := by
  refine keptByHolder_of (j0 := 15) (a := 3) (cre := creA) ?_ ?_
  · intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | decide | omega
  · intro j h1 h2
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | omega | exact ⟨by decide, by decide⟩

theorem keptByHolder_f5n : KeptByHolder M0 tr f5n 20 := by
  refine keptByHolder_of (j0 := 15) (a := 4) (cre := creB) ?_ ?_
  · intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | decide | omega
  · intro j h1 h2
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | omega | exact ⟨by decide, by decide⟩

theorem keptByHolder_ddn : KeptByHolder M0 tr ddn 20 := by
  refine keptByHolder_of (j0 := 18) (a := 1) (cre := creR) ?_ ?_
  · intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | decide | omega
  · intro j h1 h2
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | omega | exact ⟨by decide, by decide⟩

theorem keptByHolder_ddp : KeptByHolder M0 tr ddp 20 := by
  refine keptByHolder_of (j0 := 18) (a := 4) (cre := creB) ?_ ?_
  · intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | decide | omega
  · intro j h1 h2
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | omega | exact ⟨by decide, by decide⟩

/-! ## The composition conditions on the run (checked) -/

theorem viewAfterSteps_R3 : viewAfterSteps ΛR3 lwR3 = some ΛR4 := rfl

/-- The lookup conditions on Root's history retained at `10`: the only commit executing the
    lookup is its commit at `9`, where `A` holds `e₂⁻`, `P` holds `e₁⁻` (the far end of entry
    `1`), and only the transfer of `g⁺` moves an endpoint. -/
theorem lookup_conditions : LookupConditions M0 regRole tr creA creP lk1 e2p gp
    (retainedHistory creR (tr.take 10)) := by
  rw [histR10]
  intro c hc S heff
  obtain ⟨n, hn, i, j, q, f, σ, hi, hq, hj, hN, hS⟩ := heff
  simp only [List.cons.injEq, and_true] at hN
  rw [← hN] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact absurd (List.mem_of_getElem? hj) (by simp [lwR1])
  · exact absurd (List.mem_of_getElem? hj) (by simp [lwR2])
  · have hj3 : j = 3 := movesR3 j _ gp hj rfl
    subst hj3
    refine ⟨⟨3, by decide, by decide⟩, ?_, ?_⟩
    · intro n' q' hn' hq'
      simp only [regRole, regOf, lk1, toReq, Option.some.injEq,
        Registry.Request.lookup.injEq] at hn'
      subst hn'
      have hq1 : q' = e1p := by
        rcases hq' with h | ⟨Λ', hΛ, h⟩
        · change (regGet ΛR3.data).bind (fun x => entryOf 1 x.D) = some q' at h
          rw [ΛR3_data, regGet_enc] at h
          exact (Option.some.inj h).symm
        · rw [viewAfterSteps_R3] at hΛ; cases hΛ
          change (regGet ΛR4.data).bind (fun x => entryOf 1 x.D) = some q' at h
          rw [show ΛR4.data = regEnc xR6 from rfl, regGet_enc] at h
          exact (Option.some.inj h).symm
      subst hq1
      exact ⟨2, by decide, by decide⟩
    · intro _ _ _ _ _ _ j' t ht hj' r _ hm
      exact hj' ((hS j').2 (.inr (movesR3 j' t r ht hm)))

/-- The provisioning conditions on `P`'s history retained at `15`: its only commit, at
    `14 ≥ 10`, provisions with `Pending(f₅⁻)`, writes no `env` on `f₅⁺`, and only the transfer
    of `f₅⁺` (a handover step) moves an endpoint. -/
theorem provisioning_conditions : ProvisioningConditions π ρE provRole 10 pr1 gn f5p
    (retainedHistory creP (tr.take 15)) := by
  rw [histP15]
  intro c hc S i q v acc hd heff
  simp only [List.mem_singleton] at hc
  subst hc
  obtain ⟨hsp, -, -, hho, -, hS, -⟩ := heff
  obtain ⟨-, hj2, hN⟩ := hho
  simp only [List.cons.injEq, and_true] at hN
  rw [← hN] at hj2
  have h5 : hd.transferIndex = 5 := movesP1 _ _ f5p hj2 rfl
  have hv : v = vB := by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [lwP1] at hsp
    exact hsp.1.symm
  subst hv
  have hch : hd.childEnd = f5n := by
    obtain ⟨j1, j2, f, σ⟩ := hd
    simp only [Provider.Handover.requesterEnd, f5p, Endpoint.mk.injEq] at hN
    obtain ⟨rfl, rfl⟩ := hN
    rfl
  have hS5 : 5 ∈ S := (hS 5).2 (.inr (.inr ⟨hd, rfl, .inr h5.symm⟩))
  refine ⟨by decide, by rw [hch]; rfl, ?_, ?_, ?_⟩
  · intro j u w hw
    rw [← hN] at hw
    exact absurd (List.mem_of_getElem? hw) (by simp [lwP1, f5p, gn, f5, g])
  · intro j t ht hj r _ hm
    exact hj (by rw [movesP1 j t r ht hm]; exact hS5)
  · intro j t hlt ht r _ hm
    have := movesP1 j t r ht hm
    omega

theorem provider_conforms_each_commit : ∀ j' Λ lw, CommitsAt tr j' creP Λ lw →
    ConformingCommitIn I (fun _ => True) (stateAt M0 tr j') creP lw := by
  rintro j' Λ lw ⟨st, w, x, n, r, hst, hl, -, -⟩
  rcases j' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j'
  all_goals first
    | (cases hst; done)
    | (obtain rfl := Option.some.inj hst.symm; cases hl; done)
    | skip
  obtain rfl := Option.some.inj hst.symm
  cases hl
  intro r hr
  obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
  exact ⟨.prov, [], by rw [ΛP0_data]; exact decM_enc ⟨.prov, []⟩, trivial, provider_instance_program provider_conforms_1⟩

theorem countSingle {μ μ' : Msg} (h : 0 < MessageMultiset.count μ' (MessageMultiset.single μ)) : μ' = μ := by
  change 0 < List.count μ' [μ] at h
  by_cases hne : μ' = μ
  · exact hne
  · rw [List.count_singleton] at h
    simp [Ne.symm hne] at h

/-- `A`'s a requester's choice of environment delivery at `17`: inheritance through `e₂⁻` (Root holds
    `e₂⁺`), `d⁺` transferred over `f₅⁺`, exactly one `env(d⁺)` on `f₅⁺`. -/
theorem delivery : EnvironmentDelivery π f5p (some e2n) ddp lwA3 := by
  refine ⟨⟨5, rqEnc xA4, envs, envμ, rfl, rfl, by decide, ?_⟩, 2, 3, dd, .pos, rfl, rfl, rfl⟩
  intro j u' v' μ' hj hne hc
  rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [lwA3, f5p, e2n, ddp, f5, e2, dd] at hj
  obtain ⟨-, rfl⟩ := hj
  exact ⟨rfl, countSingle hc⟩

theorem undisturbed : DeliveryUndisturbed lwA3 f5p (some e2n) ddp := by
  intro t ht
  simp only [lwA3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Moves, ddp, f5p, e2n, dd, f5, e2, Endpoint.dual, Sign.flip]

theorem noEnvironmentMessage_other_commits_A : ∀ c ∈ retainedHistory creA (tr.take (19 + 1)), c.traceIndex ≠ 17 →
    c.traceIndex ≤ 19 → NoEnvironmentMessageOn π f5p c.steps := by
  intro c hc h17 _
  rw [show 19 + 1 = 20 from rfl, histA20] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · intro j u v hj
    exact absurd (List.mem_of_getElem? hj) (by simp [lwA1, f5p, e2n, f5, e2])
  · intro j u v hj
    exact absurd (List.mem_of_getElem? hj) (by simp [lwA2, f5p, gp, f5, g])
  · exact absurd rfl h17

theorem viewAfterSteps_B : viewAfterSteps ΛB0 lwB = some ΛB1 := rfl

theorem registryRef_B0_pending : ρE.registryRef ΛB0.data = some (.pending f5n) := rfl

/-- The child's acceptance (the initial environment contract) on its only commit. -/
theorem child_accepts_environment : AcceptsEnvironment π ρE ΛB0 lwB := by
  intro Λ' hΛ
  rw [viewAfterSteps_B] at hΛ; cases hΛ
  have hnr : regGet ΛB1.data = none := rfl
  refine ⟨fun h hh => .inr ⟨ddp, rfl, (by decide : ownerOf k8.M ddp = some 4), ?_, ?_,
    0, 0, envs, ?_, envμ, rfl, by decide⟩, fun d hd => ?_⟩
  · rintro ⟨n, hn⟩
    change (regGet ΛB1.data).bind (fun x => entryOf n x.D) = some ddp at hn
    rw [hnr] at hn; cases hn
  · intro h
    change (regGet ΛB1.data).isSome = true at h
    rw [hnr] at h; cases h
  · rw [registryRef_B0_pending] at hh; cases hh; rfl
  · rw [registryRef_B0_pending] at hd; cases hd

theorem child_acceptance_throughout : SatisfiedThroughout (EnvironmentAcceptanceContract π ρE) creB tr := by
  refine satisfiedThroughout_of_commits (P := AcceptsEnvironment π ρE) ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creB = some ⟨4, 7, 0, ΛB0, 8⟩))
    exact child_accepts_environment

theorem creB_executor {J : List (Record Nat E D)} (hJ : J[7 - 1]? = some ⟨k6.η, creP, tP1, none⟩)
    {b : Nat} (h : (identities M0 J).executor b = some creB) : b = 4 := by
  obtain ⟨j, hj, -, a, v, e, σ, hs⟩ := identities_executor_allocated h
  rw [hJ] at hj; cases hj
  simp [tP1] at hs
  exact hs.2.1.symm

theorem registryRef_kept : RegistryRefKept M0 ρE tr creB 19 20 := by
  intro j' h1 h2 b dB b' dB' hb hdB hb' hdB'
  obtain rfl : j' = 20 := by omega
  obtain rfl := creB_executor rfl hb
  obtain rfl := creB_executor rfl hb'
  rw [hdB'] at hdB
  cases hdB
  rfl

/-! ## The composition unit on the run (an application of `system_composition`) -/

/-- The composition unit, steps 1–5, on the run (`system_composition`). From Root's ok-answer `[g⁺]` to
    `lookup(1)` in its history retained at `10` and `P`'s ok-answer `[f₅⁺]` to `prov(1)`
    through `g⁻` in its history retained at `15`: an accepted lookup executed before `10`
    connects `A` and `P` by `g`; an accepted request through `g⁻`, executed between `10` and
    `15` while `A` holds `g⁺`, creates `B` with data allowed by `Prov` and typed; at `20`
    `A` holds `f₅⁺`, `B` holds `f₅⁻`, and `B` has persistent access to Root through `d⁺`. -/
theorem composed :
    ∃ jR j2 v, jR < 10 ∧ 10 ≤ j2 ∧ j2 < 15 ∧
      (∃ (ro : MessageOccurrence Msg), ∃ Λ, ReadOccurrence (retainedHistory creR (tr.take 10)) ro e2p ∧
        ro.message = lk1 ∧ viewAt (retainedHistory creR (tr.take 10)) ro.step = some Λ ∧
        regRole.allow Λ e2p lk1) ∧
      OwnerIs M0 (stateAt M0 tr (jR + 1)) creA gp ∧ OwnerIs M0 (stateAt M0 tr (jR + 1)) creP gn ∧
      g ∉ (stateAt M0 tr jR).k.M.1.L ∧
      OwnerIs M0 (stateAt M0 tr j2) creA gp ∧
      (∃ (ro : MessageOccurrence Msg), ∃ Λ, ReadOccurrence (retainedHistory creP (tr.take 15)) ro gn ∧
        ro.message = pr1 ∧ viewAt (retainedHistory creP (tr.take 15)) ro.step = some Λ ∧
        provRole.accepts Λ gn pr1) ∧
      (∃ Λi G, provRole.prov Λi (some gn) pr1 v G) ∧ TypedInitialData I v ∧
      (∃ b, (identities M0 (stateAt M0 tr (j2 + 1)).k.J).executor b = some creB ∧
        b ∉ (stateAt M0 tr j2).k.M.2.dom ∧ (stateAt M0 tr (j2 + 1)).k.M.2.lookup b = some v) ∧
      OwnerIs M0 (stateAt M0 tr 20) creA f5p ∧ OwnerIs M0 (stateAt M0 tr 20) creB f5n ∧
      PersistentAccess M0 ρE (stateAt M0 tr 20) creB creR ddp :=
  system_composition I (fun _ => True) M0 π ρE regRole provRole tr creA creR creP creB creR e2p
    10 lk1 1 gp 15 pr1 f5p 17 19 20 ddp runHypotheses canonicalNames_all (registry_satisfies_contract_throughout 10 (by decide)) rfl
    ⟨⟨(2, 5), okL1μ, 0⟩, ⟨regEnc xR6, okL1, by rw [histR10]; rfl, by decide⟩, rfl⟩
    lookup_conditions (provider_satisfies_contract_throughout 15 (by decide)) ⟨1, rfl⟩
    ⟨⟨(0, 7), okPμ, 0⟩, ⟨provEnc [], okP, by rw [histP15]; rfl, by decide⟩, rfl⟩
    provisioning_conditions (keptByHolder_gp creA)
    (fun τ _ Λ w v e σ hb hs => programs.childrenTyped τ Λ w v e σ hb hs) provider_conforms_each_commit
    (by decide) (by decide) (by decide) (keptByHolder_f5p creA)
    ⟨ΛA4, lwA3, some e2n, ⟨_, 3, 6, 0, _, rfl, rfl, rfl, rfl⟩, delivery, undisturbed,
      ⟨1, by decide, by decide⟩⟩
    noEnvironmentMessage_other_commits_A keptByHolder_f5n ⟨4, by decide, by decide⟩ child_acceptance_throughout
    ⟨ΛB0, lwB, ⟨_, 4, 7, 0, _, rfl, rfl, rfl, rfl⟩, registryRef_B0_pending,
      fun ΛB' h => ⟨ddp, by rw [viewAfterSteps_B] at h; cases h; rfl⟩⟩
    (keptByHolder_ddn creR) (keptByHolder_ddp creB) registryRef_kept

end Entelia.Core.Runs.Composition
