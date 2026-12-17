/-
  Entelia-Core — A Concrete Execution Model run of User and Root (stage contracts and witnesses,
  `spec/core.md` formalization of the Standard Program Model)

  A witness for the User program and the Root program: The Concrete Execution Model instance with three
  types, all Standard Programs: `user` (the User of the User program), `root` (Root of the Root program) and
  `svc` (a service Root creates, which sends one message on an endpoint it owns). The service exists only to
  exercise the run: it is not part of the User–Root semantics.

  `M₀ = {u, r}`: `u = 0` with `{user []}`, `r = 1` with `{root [] []}`, one channel `e₀`,
  `e₀⁺` owned by `u` and `e₀⁻` by `r`. The run, every step a Concrete Execution Model step:
  1. `u` takes in the administrator's input `[send create(7,1), send lookup(7),
     send register(9, e₀⁻)]` and writes the three requests on `e₀⁺`.
  2. Root reads the three requests through `e₀⁻`: `create(7,1)` and `lookup(7)` become jobs;
     `register(9, e₀⁻)` is refused (negative case: the configuration endpoint itself is not
     registered). It then creates the service `s` with `{svc false}` and records
     `(7, e₁⁺)` (Create).
  3. Root connects the requester of `lookup(7)` to `s` (Lookup): `u` gets `f⁺`, `s` gets `f⁻`.
  4. `s` writes `create(8,1)` on `e₁⁻`, a non-administrative endpoint of Root.
  5. `u` releases and reacquires its right, takes in `registerVia(10, f⁺)`, duplicates `f⁺`
     into `g`, hands `g⁺` to Root over `e₀⁺` and writes `register(10, g⁺)`.
  6. Root releases and reacquires its right, reads `register(10, g⁺)` through `e₀⁻` and
     records `(10, g⁺)` (Register), and reads `create(8,1)` through `e₁⁺`, which is refused
     (negative case: a configuration request through a non-administrative endpoint).
  Along the run: program refinement (`programs`), type stability (`typed_run`), retention
  (`user_retention_run`), the configuration endpoint and registry consistency
  (`configuration_endpoint_run`), name uniqueness (`names_run`), request provenance (`provenance_run`),
  discovery (`discovery_run`), and the two refusals (`refuse_register_e0n`, `refuse_nonadmin`, and their
  effect on the run: `final_root`).
-/

import Entelia.Core.Bootstrap.Proofs.UserRoot
import Entelia.Core.StandardProgram.Proofs.History

namespace Entelia.Core.Runs.BootstrapRun

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core

/-! ## The instance -/

abbrev E := ChannelName Nat Nat

abbrev Req := Bootstrap.RootRequest Nat E Nat
abbrev It := Bootstrap.AdminItem Nat E Nat
abbrev Jb := Bootstrap.RootJob Nat E Nat

/-- Messages: the states of the three types, and requests. -/
inductive Msg where
  | user (l : List It)
  | root (es : List (Nat × Endpoint E)) (js : List Jb)
  | svc (sent : Bool)
  | req (r : Req)
  deriving DecidableEq

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l

/-- The types. -/
inductive Ty where
  | user
  | root
  | svc
  deriving DecidableEq

def St : Ty → Type
  | .user => List It
  | .root => List (Nat × Endpoint E) × List Jb
  | .svc => Bool

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.user, l⟩ => .user l
  | ⟨.root, x⟩ => .root x.1 x.2
  | ⟨.svc, b⟩ => .svc b

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .user l => some ⟨.user, l⟩
  | .root es js => some ⟨.root, (es, js)⟩
  | .svc b => some ⟨.svc, b⟩
  | .req _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.user, _⟩ => rfl
  | ⟨.root, _⟩ => rfl
  | ⟨.svc, _⟩ => rfl

theorem enc_of_decM (m : Msg) (x : Σ τ : Ty, St τ) (h : decM m = some x) : m = enc x := by
  cases m <;> cases h <;> rfl

def Init : (τ : Ty) → St τ → Prop
  | .user, l => l = []
  | .root, x => x = ([], [])
  | .svc, b => b = false

/-- The instance without programs, over which the Standard Programs are written. -/
abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## User and Root (the User program, the Root program) and the service -/

/-- The parameters of User and Root: `e₀⁺`, requests as single messages, and the service as
    the only initial state Root creates. -/
def A : Bootstrap.UserRootParams Nat E Nat D where
  e0 := ⟨.initial 0, .pos⟩
  requestEnc r := mk [.req r]
  requestDec d := match MessageMultiset.theOnly d with
    | some (.req r) => some r
    | _ => none
  init _ := mk [.svc false]
  userEnc l := mk [.user l]
  userDec d := match MessageMultiset.theOnly d with
    | some (.user l) => some l
    | _ => none
  rootEnc x := mk [.root x.1 x.2]
  rootDec d := match MessageMultiset.theOnly d with
    | some (.root es js) => some (es, js)
    | _ => none

/-- The service's one request. -/
def m4 : D := A.requestEnc (.create 8 1)

/-- The service: it sends `create(8,1)` once, on an endpoint it owns. -/
def svcProgram : StandardProgram I0 Ty.svc where
  X := Bool
  Control := Bool
  control b := b
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.svc b) => some b
    | _ => none
  enc b := mk [.svc b]
  Init b := b = false
  Admit _ _ _ := False
  H _ _ _ _ := False
  T _ x o x' := x = false ∧ x' = true ∧
    ∃ p, o = [.compute (mk [.svc false] + m4), .write p (mk [.svc false]) m4]
  Rest _ _ := True
  Rt a b := a = false ∧ b = true
  Rh _ _ := False

def program : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user => (A.userProgram I0 Ty.user).Translation
  | .root => (A.rootProgram I0 Ty.root).Translation
  | .svc => svcProgram.Translation

/-- The Concrete Execution Model instance of this run. -/
abbrev I : Instance E D := cemInstance E Msg Ty St Init program decM

abbrev ℓ : D → D → Prop := I.ℓ

/-- The Standard Program of each type, over `I`. -/
def programOf : (τ : I.T) → StandardProgram I τ
  | .user => A.userProgram I Ty.user
  | .root => A.rootProgram I Ty.root
  | .svc => svcProgram.reindex I Ty.svc

theorem program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .user => (StandardProgram.reindex_translation (P := A.userProgram I0 Ty.user) (I' := I) (τ' := Ty.user) rfl).symm
  | .root => (StandardProgram.reindex_translation (P := A.rootProgram I0 Ty.root) (I' := I) (τ' := Ty.root) rfl).symm
  | .svc => (StandardProgram.reindex_translation (P := svcProgram) (I' := I) (τ' := Ty.svc) rfl).symm

theorem program_eq_user : I.program Ty.user = (A.userProgram I Ty.user).Translation := program_eq .user
theorem program_eq_root : I.program Ty.root = (A.rootProgram I Ty.root).Translation := program_eq .root

theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

/-! ## Program refinement: the three are well-formed Standard Programs, hence Typed Program Model types -/

theorem user_dec_enc : ∀ x, A.userDec (A.userEnc x) = some x := fun _ => rfl
theorem root_dec_enc : ∀ x, A.rootDec (A.rootEnc x) = some x := fun _ => rfl

theorem user_wellFormed : (A.userProgram I Ty.user).WellFormed := A.user_wellFormed user_dec_enc (fun _ => rfl)

theorem root_wellFormed : (A.rootProgram I Ty.root).WellFormed :=
  A.root_wellFormed root_dec_enc (fun _ => rfl) (fun _ => ⟨.svc, false, rfl, rfl⟩)

theorem svc_wellFormed : (programOf .svc).WellFormed where
  dec_enc _ := rfl
  typed _ := rfl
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
  | .svc => svc_wellFormed

/-- Program refinement for this instance: the three types are Typed Program Model types (executor type,
clauses 1–4). -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf program_eq wellFormed

theorem kept : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => program_eq τ) (fun τ _ => wellFormed τ)

theorem initAgree : ∀ τ, StandardProgram.InitAgree I τ (programOf τ)
  | .user => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.user, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩
  | .root => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.root, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩
  | .svc => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.svc, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩

/-! ## The initial configuration -/

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩

theorem A_e0 : A.e0 = e0p := rfl
theorem A_e0d : A.e0.dual = e0n := rfl

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- `M₀ = {u, r}` with one channel. -/
def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 (mk [.user []])).insert 1 (mk [.root [] []]))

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

/-- Payloads are empty in `M₀` (the hypothesis of message provenance). -/
theorem pl_M0 (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e0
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

/-- The service, created by Root's commit, the second record, at its step `8`. -/
def creS : ExecutorIdentity Nat := .allocated 0 2 8

def Aset (c : ExecutorIdentity Nat) : Prop := c = creU ∨ c = creR ∨ c = creS

theorem initTyped : InitTypedIn I (fun _ => True) M0 Aset := by
  intro a d hd hA
  rcases hA with h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (mk [.user []]) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.user, [], rfl, trivial, rfl⟩
  · have h1 : M0.2.lookup 1 = some (mk [.root [] []]) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.root, ([], []), rfl, trivial, rfl⟩

/-- The view a local execution reaches (`applyLocalStep` is total except on `terminate`). -/
def viewReached (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## 1. `u` takes in the administrator's input and writes three requests on `e₀⁺` -/

def ΛU0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creU (some ⟨0, 0, 0, ΛU0, 0⟩),
            issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creU 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide)
    (executable_of (cre := creU) (by decide) (by decide) rfl) (fun h => h))
    (fun _ _ _ _ _ h => by cases h)

def r1 : Req := .create 7 1
def r2 : Req := .lookup 7
def r3 : Req := .register 9 e0n
def m1 : D := A.requestEnc r1
def m2 : D := A.requestEnc r2
def m3 : D := A.requestEnc r3

/-- The administrator's input. -/
def l1 : List It := [.send r1, .send r2, .send r3]
def dU1 : D := A.userEnc l1

def lwU1 : List (LocalStep E D) :=
  [.compute dU1, .compute (dU1 + m1), .write e0p dU1 m1, .compute (dU1 + m2), .write e0p dU1 m2,
    .compute (dU1 + m3), .write e0p dU1 m3, .compute (A.userEnc [])]
def ΛU1 : LocalView E D := viewReached ΛU0 lwU1
def tU1 : List (GlobalStep Nat E D) :=
  [.compute 0 dU1, .compute 0 (dU1 + m1), .write e0p dU1 m1, .compute 0 (dU1 + m2), .write e0p dU1 m2,
    .compute 0 (dU1 + m3), .write e0p dU1 m3, .compute 0 (A.userEnc [])]
def k1 : EMState Nat E D := ⟨applyPath k0.M tU1, k0.J ++ [⟨k0.η, creU, tU1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creU (some ⟨0, 0, 1, ΛU1, 0⟩) }

theorem committable_U1 : LocalExecutionAtCount ℓ 0 ΛU0 lwU1 (some ΛU1) :=
  ⟨⟨by simp [lwU1], trivial, trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩,
    trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩,
    trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwU1] at h⟩

theorem ΛU0_data : ΛU0.data = mk [.user []] := by decide

/-- `u`'s commit is a step of `B_User`: one external event, then the send transition. -/
theorem user_translation1 : (A.userProgram I Ty.user).Translation ΛU0 lwU1 := by
  refine ⟨[], by rw [ΛU0_data]; rfl, Or.inr ⟨[.compute dU1], { ΛU0 with data := dU1 }, l1,
    [.external l1], _, [], [.compute (A.userEnc [])], ?_,
    Or.inr (Or.inl ⟨[r1, r2, r3], by simp, rfl, rfl⟩), Or.inl ⟨rfl, by simp [Bootstrap.UserRootParams.sendFragment]⟩,
    rfl, _, committable_U1.1⟩⟩
  exact StandardProgram.Intake.external (P := A.userProgram I Ty.user) (x1 := l1) trivial rfl (.nil _ _)

theorem execU1 : Execution ℓ k0.M 0 tU1 (applyPath k0.M tU1) :=
  ⟨by simp [tU1], ⟨⟨mk [.user []], by decide, trivial⟩, rfl, ⟨dU1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨dU1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨dU1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨dU1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creU 0 0 0 lwU1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU1) (r := some ΛU1) rfl (by decide) committable_U1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, execU1⟩ ⟨creU, execU1, by decide, rfl, rfl⟩
    ⟨ΛU1, updR_id _, rfl⟩ (by simp [tU1, PrescribedNames, allocatedName])

/-! ## 2. Root reads the requests, refuses `register(9, e₀⁻)`, and creates the service -/

def ΛR0 : LocalView E D := observe k1 1
def s3 : S :=
  { s2 with right := setAt s2.right creR (some ⟨1, 1, 0, ΛR0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 1 }

theorem step3 : CEMStep ℓ M0 s2 (.acquire creR 1 1) s3 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: the three requests are in the view of Root's new right. -/
theorem arrived1 : ΛR0.incoming e0n = m1 + m2 + m3 := by decide

theorem ΛR0_data : ΛR0.data = mk [.root [] []] := by decide

/-- The channel to the service: canonical name `(1, 0, 8)`. -/
def e1 : E := .allocated 1 0 8
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

abbrev X := List (Nat × Endpoint E) × List Jb
def x1 : X := ([], [.create 7 1])
def x2 : X := ([], [.create 7 1, .connect 7 e0n])
def x4 : X := ([(7, e1p)], [.connect 7 e0n])
def vS : D := A.init 1

def lwR1 : List (LocalStep E D) :=
  [.read e0n (m2 + m3) m1, .compute (A.rootEnc x1), .read e0n m3 m2, .compute (A.rootEnc x2),
    .read e0n 0 m3, .compute (A.rootEnc x2), .compute (A.rootEnc x2 + vS), .spawn vS e1 .pos,
    .compute (A.rootEnc x4)]
def ΛR1 : LocalView E D := viewReached ΛR0 lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read e0p (m2 + m3) m1, .compute 1 (A.rootEnc x1), .read e0p m3 m2, .compute 1 (A.rootEnc x2),
    .read e0p 0 m3, .compute 1 (A.rootEnc x2), .compute 1 (A.rootEnc x2 + vS), .spawn 1 2 vS e1 .pos,
    .compute 1 (A.rootEnc x4)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) := by
  refine ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨⟨A.rootEnc x2, rfl⟩, ?_⟩, trivial, rfl⟩, fun h => by simp [lwR1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR0, observe] at h <;> revert h <;> decide

/-- Root's commit is a step of `B_Root`: three handled reads through `e₀⁻` (two jobs, and
    `register(9, e₀⁻)` dropped), then the create transition. -/
theorem root_translation1 : (A.rootProgram I Ty.root).Translation ΛR0 lwR1 := by
  refine ⟨([], []), by rw [ΛR0_data]; rfl, Or.inr ⟨lwR1.take 6, viewReached ΛR0 (lwR1.take 6), x2,
    [.channel e0n m1, .channel e0n m2, .channel e0n m3],
    [.compute (A.rootEnc x2 + vS), .spawn vS e1 .pos], x4, [.compute (A.rootEnc x4)], ?_,
    Or.inr (Or.inr (Or.inl ⟨7, 1, [.connect 7 e0n], e1, .pos, rfl, by decide, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R1.1⟩⟩
  refine StandardProgram.Intake.channel (P := A.rootProgram I Ty.root) (x1 := x1) ⟨e0n, m1, rfl⟩
    ⟨e0n, m1, rfl, Or.inr (Or.inl ⟨rfl, 7, 1, rfl, rfl⟩)⟩ ?_
  refine StandardProgram.Intake.channel (P := A.rootProgram I Ty.root) (x1 := x2) ⟨e0n, m2, rfl⟩
    ⟨e0n, m2, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨7, rfl, rfl⟩)))⟩ ?_
  refine StandardProgram.Intake.channel (P := A.rootProgram I Ty.root) (x1 := x2) ⟨e0n, m3, rfl⟩
    ⟨e0n, m3, rfl, Or.inl rfl⟩ ?_
  exact .nil _ _

theorem execR1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, mk [.root [] []], by decide⟩, by decide,
    ⟨mk [.root [] []] + m1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, A.rootEnc x1, by decide⟩, by decide,
    ⟨A.rootEnc x1 + m2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, A.rootEnc x2, by decide⟩, by decide,
    ⟨A.rootEnc x2 + m3, by decide, trivial⟩, rfl,
    ⟨A.rootEnc x2, by decide, trivial⟩, rfl,
    ⟨A.rootEnc x2, by decide, by decide, by decide⟩, rfl,
    ⟨A.rootEnc x2 + vS, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step4 : CEMStep ℓ M0 s3 (.commit creR 1 1 0 lwR1) s4 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, 2, e1, rfl, rfl, (setAt_id_self e1).symm⟩, execR1⟩
    ⟨creR, execR1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName, e1])

/-- Create: the service `2`, created by Root's record `2` at step `8`, with the typed initial
    state `{svc false}`; Root owns `e₁⁺` and has recorded `(7, e₁⁺)`; `register(9, e₀⁻)` left
    no entry. -/
theorem created :
    (identities M0 k2.J).executor 2 = some creS ∧ k2.M.2.lookup 2 = some (mk [.svc false]) ∧
      ownerOf k2.M e1p = some 1 ∧ ownerOf k2.M e1n = some 2 ∧
      k2.M.2.lookup 1 = some (A.rootEnc x4) := by decide

/-! ## 3. Root connects the requester of `lookup(7)` to the service -/

/-- The new channel: canonical name `(1, 1, 1)`. -/
def f : E := .allocated 1 1 1
def fp : Endpoint E := ⟨f, .pos⟩
def fn : Endpoint E := ⟨f, .neg⟩

def x5 : X := ([(7, e1p)], [])

def lwR2 : List (LocalStep E D) := [.duplicate e1p f .pos, .transfer fp e0n, .compute (A.rootEnc x5)]
def ΛR2 : LocalView E D := viewReached ΛR1 lwR2
def tR2 : List (GlobalStep Nat E D) := [.duplicate 1 2 e1p f .pos, .transfer fp e0n 0, .compute 1 (A.rootEnc x5)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR2, k2.J ++ [⟨k2.η, creR, tR2, none⟩], k2.η⟩
def s5 : S := { s4 with k := k3, right := setAt s4.right creR (some ⟨1, 1, 2, ΛR2, 1⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 1 ΛR1 lwR2 (some ΛR2) := by
  refine ⟨⟨by simp [lwR2], ⟨Or.inr rfl, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inl (by decide : ownerOf k1.M e0n = some 1)))⟩,
    trivial, rfl⟩, fun h => by simp [lwR2] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR1, viewReached, lwR1, List.foldl, applyLocalStep, Option.getD, ΛR0, observe] at h <;>
    revert h <;> decide

theorem ΛR1_data : ΛR1.data = A.rootEnc x4 := rfl

/-- Root's second commit is a step of `B_Root`: the connect transition for `lookup(7)`. -/
theorem root_translation2 : (A.rootProgram I Ty.root).Translation ΛR1 lwR2 :=
  ⟨x4, by rw [ΛR1_data]; rfl, Or.inr ⟨[], ΛR1, x4, [], [.duplicate e1p f .pos, .transfer fp e0n], x5,
    [.compute (A.rootEnc x5)], .nil _ _,
    Or.inr (Or.inr (Or.inr ⟨7, e0n, [], e1p, f, .pos, rfl, List.mem_cons_self, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R2.1⟩⟩

theorem execR2 : Execution ℓ k2.M 1 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨A.rootEnc x4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creR 1 1 1 lwR2) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) committable_R2
    ⟨⟨2, f, rfl, 0, rfl, rfl, (setAt_id_self f).symm⟩, execR2⟩
    ⟨creR, execR2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName, f])

/-- Lookup on the run: `u` holds `f⁺` and the service `f⁻`. -/
theorem connected : ownerOf k3.M fp = some 0 ∧ ownerOf k3.M fn = some 2 := by decide

/-! ## 4. The service writes `create(8,1)` on `e₁⁻`, a non-administrative endpoint of Root -/

def ΛS0 : LocalView E D := observe k3 2
def s6 : S :=
  { s5 with right := setAt s5.right creS (some ⟨2, 2, 0, ΛS0, 3⟩),
            issued := fun y => s5.issued y ∨ y = 2 }

theorem step6 : CEMStep ℓ M0 s5 (.acquire creS 2 2) s6 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide)
    (executable_of (cre := creS) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

def lwS : List (LocalStep E D) :=
  [.compute (mk [.svc false] + m4), .write e1n (mk [.svc false]) m4, .compute (mk [.svc true])]
def ΛS1 : LocalView E D := viewReached ΛS0 lwS
def tS : List (GlobalStep Nat E D) :=
  [.compute 2 (mk [.svc false] + m4), .write e1n (mk [.svc false]) m4, .compute 2 (mk [.svc true])]
def k4 : EMState Nat E D := ⟨applyPath k3.M tS, k3.J ++ [⟨k3.η, creS, tS, none⟩], k3.η⟩
def s7 : S := { s6 with k := k4, right := setAt s6.right creS (some ⟨2, 2, 1, ΛS1, 3⟩) }

theorem committable_S : LocalExecutionAtCount ℓ 0 ΛS0 lwS (some ΛS1) :=
  ⟨⟨by simp [lwS], trivial, ⟨(by decide : ownerOf k3.M e1n = some 2), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwS] at h⟩

theorem ΛS0_data : ΛS0.data = mk [.svc false] := by decide

theorem svc_translation : svcProgram.Translation ΛS0 lwS :=
  ⟨false, by rw [ΛS0_data]; rfl, Or.inr ⟨[], ΛS0, false, [],
    [.compute (mk [.svc false] + m4), .write e1n (mk [.svc false]) m4], true,
    [.compute (mk [.svc true])], .nil _ _, Or.inr ⟨rfl, rfl, e1n, rfl⟩, Or.inl ⟨rfl, by simp⟩,
    rfl, _, committable_S.1⟩⟩

theorem execS : Execution ℓ k3.M 2 tS (applyPath k3.M tS) :=
  ⟨by simp [tS], ⟨⟨mk [.svc false], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨mk [.svc false], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step7 : CEMStep ℓ M0 s6 (.commit creS 2 2 0 lwS) s7 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tS) (r := some ΛS1) rfl (by decide) committable_S
    ⟨⟨rfl, rfl, rfl, rfl⟩, execS⟩ ⟨creS, execS, by decide, rfl, rfl⟩ ⟨ΛS1, updR_id _, rfl⟩
    (by simp [tS, PrescribedNames, allocatedName])

/-! ## 5. `u` reacquires and takes the register path for `f⁺` -/

def s8 : S := { s7 with right := setAt s7.right creU none }

theorem step8 : CEMStep ℓ M0 s7 (.release creU 0 0) s8 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛU2 : LocalView E D := observe k4 0
def s9 : S :=
  { s8 with right := setAt s8.right creU (some ⟨0, 3, 0, ΛU2, 4⟩),
            issued := fun y => s8.issued y ∨ y = 3 }

theorem step9 : CEMStep ℓ M0 s8 (.acquire creU 0 3) s9 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide)
    (executable_of (cre := creU) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Lookup's result, seen by the User: it owns `f⁺`. -/
theorem sees_f : ΛU2.owned fp := (by decide : ownerOf k4.M fp = some 0)

/-- The registered channel: canonical name `(3, 0, 2)`. -/
def g : E := .allocated 3 0 2
def gp : Endpoint E := ⟨g, .pos⟩
def gn : Endpoint E := ⟨g, .neg⟩

def r5 : Req := .register 10 gp
def m5 : D := A.requestEnc r5
def l2 : List It := [.registerVia 10 fp]
def dU2 : D := A.userEnc l2

def lwU2 : List (LocalStep E D) :=
  [.compute dU2, .duplicate fp g .pos, .transfer gp e0p, .compute (dU2 + m5), .write e0p dU2 m5,
    .compute (A.userEnc [])]
def ΛU3 : LocalView E D := viewReached ΛU2 lwU2
def tU2 : List (GlobalStep Nat E D) :=
  [.compute 0 dU2, .duplicate 0 2 fp g .pos, .transfer gp e0p 1, .compute 0 (dU2 + m5), .write e0p dU2 m5,
    .compute 0 (A.userEnc [])]
def k5 : EMState Nat E D := ⟨applyPath k4.M tU2, k4.J ++ [⟨k4.η, creU, tU2, none⟩], k4.η⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right creU (some ⟨0, 3, 1, ΛU3, 4⟩) }

theorem committable_U2 : LocalExecutionAtCount ℓ 0 ΛU2 lwU2 (some ΛU3) := by
  refine ⟨⟨by simp [lwU2], trivial, ⟨(by decide : ownerOf k4.M fp = some 0), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k4.M e0p = some 0))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k4.M e0p = some 0)), Or.inl (by decide)⟩, rfl⟩,
    trivial, rfl⟩, fun h => by simp [lwU2] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛU2, observe] at h <;> revert h <;> decide

theorem ΛU2_data : ΛU2.data = mk [.user []] := by decide

/-- `u`'s commit is a step of `B_User`: one external event, then the register path. -/
theorem user_translation2 : (A.userProgram I Ty.user).Translation ΛU2 lwU2 := by
  refine ⟨[], by rw [ΛU2_data]; rfl, Or.inr ⟨[.compute dU2], { ΛU2 with data := dU2 }, l2,
    [.external l2], _, [], [.compute (A.userEnc [])], ?_,
    Or.inr (Or.inr ⟨10, fp, g, .pos, rfl, rfl⟩), Or.inl ⟨rfl, by simp [Bootstrap.UserRootParams.registerFragment]⟩,
    rfl, _, committable_U2.1⟩⟩
  exact StandardProgram.Intake.external (P := A.userProgram I Ty.user) (x1 := l2) trivial rfl (.nil _ _)

theorem execU2 : Execution ℓ k4.M 0 tU2 (applyPath k4.M tU2) :=
  ⟨by simp [tU2], ⟨⟨mk [.user []], by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨dU2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨dU2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CEMStep ℓ M0 s9 (.commit creU 0 3 0 lwU2) s10 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU2) (r := some ΛU3) rfl (by decide) committable_U2
    ⟨⟨rfl, 2, g, rfl, 1, rfl, rfl, rfl, rfl, (setAt_id_self g).symm⟩, execU2⟩
    ⟨creU, execU2, by decide, rfl, rfl⟩ ⟨ΛU3, updR_id _, rfl⟩
    (by simp [tU2, PrescribedNames, allocatedName, g])

/-! ## 6. Root reacquires, registers `(10, g⁺)`, and refuses `create(8,1)` from `e₁⁺` -/

def s11 : S := { s10 with right := setAt s10.right creR none }

theorem step11 : CEMStep ℓ M0 s10 (.release creR 1 1) s11 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛR3 : LocalView E D := observe k5 1
def s12 : S :=
  { s11 with right := setAt s11.right creR (some ⟨1, 4, 0, ΛR3, 5⟩),
             issued := fun y => s11.issued y ∨ y = 4 }

theorem step12 : CEMStep ℓ M0 s11 (.acquire creR 1 4) s12 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: Root's new right shows `register(10, g⁺)` on `e₀⁻`, `create(8,1)` on
    `e₁⁺`, and owns `g⁺`. -/
theorem arrived2 : ΛR3.incoming e0n = m5 ∧ ΛR3.incoming e1p = m4 ∧ ΛR3.owned gp :=
  ⟨by decide, by decide, (by decide : ownerOf k5.M gp = some 1)⟩

theorem ΛR3_data : ΛR3.data = A.rootEnc x5 := by decide

def x6 : X := ([(10, gp), (7, e1p)], [])

def lwR3 : List (LocalStep E D) :=
  [.read e0n 0 m5, .compute (A.rootEnc x6), .read e1p 0 m4, .compute (A.rootEnc x6), .compute (A.rootEnc x6)]
def ΛR4 : LocalView E D := viewReached ΛR3 lwR3
def tR3 : List (GlobalStep Nat E D) :=
  [.read e0p 0 m5, .compute 1 (A.rootEnc x6), .read e1n 0 m4, .compute 1 (A.rootEnc x6),
    .compute 1 (A.rootEnc x6)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tR3, k5.J ++ [⟨k5.η, creR, tR3, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creR (some ⟨1, 4, 1, ΛR4, 5⟩) }

theorem committable_R3 : LocalExecutionAtCount ℓ 0 ΛR3 lwR3 (some ΛR4) :=
  ⟨⟨by simp [lwR3], ⟨(by decide : ownerOf k5.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k5.M e1p = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwR3] at h⟩

/-- Root's commit is a step of `B_Root`: `register(10, g⁺)` through `e₀⁻` is allowed and
    recorded; `create(8,1)` through `e₁⁺` is dropped. -/
theorem root_translation3 : (A.rootProgram I Ty.root).Translation ΛR3 lwR3 := by
  refine ⟨x5, by rw [ΛR3_data]; rfl, Or.inr ⟨lwR3.take 4, viewReached ΛR3 (lwR3.take 4), x6,
    [.channel e0n m5, .channel e1p m4], [], x6, [.compute (A.rootEnc x6)], ?_, Or.inl ⟨rfl, rfl, by simp⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R3.1⟩⟩
  refine StandardProgram.Intake.channel (P := A.rootProgram I Ty.root) (x1 := x6) ⟨e0n, m5, rfl⟩
    ⟨e0n, m5, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, 10, gp, rfl,
      ⟨(by decide : ownerOf k5.M gp = some 1), by decide, by decide⟩, rfl⟩))⟩ ?_
  refine StandardProgram.Intake.channel (P := A.rootProgram I Ty.root) (x1 := x6) ⟨e1p, m4, rfl⟩
    ⟨e1p, m4, rfl, Or.inl rfl⟩ ?_
  exact .nil _ _

theorem execR3 : Execution ℓ k5.M 1 tR3 (applyPath k5.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, A.rootEnc x5, by decide⟩, by decide,
    ⟨A.rootEnc x5 + m5, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, A.rootEnc x6, by decide⟩, by decide,
    ⟨A.rootEnc x6 + m4, by decide, trivial⟩, rfl,
    ⟨A.rootEnc x6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creR 1 4 0 lwR3) s13 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR4) rfl (by decide) committable_R3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, execR3⟩ ⟨creR, execR3, by decide, rfl, rfl⟩
    ⟨ΛR4, updR_id _, rfl⟩ (by simp [tR3, PrescribedNames, allocatedName])

/-- The final registry: `(10, g⁺)` and `(7, e₁⁺)`, no jobs: neither `register(9, e₀⁻)` nor
    `create(8,1)` had an effect. -/
theorem final_root : k6.M.2.lookup 1 = some (A.rootEnc x6) := by decide

/-! ## The run conforms: as a typed Concrete Execution Model run (type stability), and with User and Root
(`UserRootStep`) -/

def CS (s s' : S) : Prop := ∃ l, ConformingCEMStep I M0 Aset (fun _ => True) s l s'

theorem cs_other {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : CS s s' :=
  ⟨l, h, fun cre w x n lw he => absurd he (hl cre w x n lw)⟩

theorem cs_commit {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    {r0 : Right Nat Nat E D} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s')
    (hR : s.right cre = some r0) {τ : Ty} {st : St τ} (hd : I.dec r0.view.data = some ⟨τ, st⟩)
    (hB : I.program τ r0.view lw) : CS s s' := by
  refine ⟨_, h, fun cre' w' x' n' lw' he => ?_⟩
  injection he with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  refine ⟨fun _ r hr => by rw [hR] at hr; cases hr; exact ⟨τ, st, hd, hB⟩, ?_⟩
  intro _ _ _ _ v e σ hm
  obtain ⟨τ', s0, h1, h2⟩ := programs.childrenTyped τ _ lw v e σ hB (List.mem_of_getElem? hm)
  exact ⟨τ', s0, h1, trivial, h2⟩

theorem program_of_user {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (A.userProgram I Ty.user).Translation Λ lw) :
    I.program .user Λ lw := by rw [program_eq_user]; exact h

theorem program_of_root {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (A.rootProgram I Ty.root).Translation Λ lw) :
    I.program .root Λ lw := by rw [program_eq_root]; exact h

theorem runCS : StateMachine.Steps ⟨CS⟩ s0 s13 :=
  .step (cs_other step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_commit step2 rfl (τ := .user) (st := []) (by rw [ΛU0_data]; rfl) (program_of_user user_translation1)) <|
  .step (cs_other step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_commit step4 rfl (τ := .root) (st := ([], [])) (by rw [ΛR0_data]; rfl) (program_of_root root_translation1)) <|
  .step (cs_commit step5 rfl (τ := .root) (st := x4) rfl (program_of_root root_translation2)) <|
  .step (cs_other step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_commit step7 rfl (τ := .svc) (st := false) (by rw [ΛS0_data]; rfl) svc_translation) <|
  .step (cs_other step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_commit step10 rfl (τ := .user) (st := []) (by rw [ΛU2_data]; rfl) (program_of_user user_translation2)) <|
  .step (cs_other step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step12 (fun _ _ _ _ _ h => by cases h)) <|
  .single (cs_commit step13 rfl (τ := .root) (st := x5) (by rw [ΛR3_data]; rfl) (program_of_root root_translation3))

/-- Type stability on the run: every executor of the conforming set holds data of the type of its
    initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k6.J).executor b = some c → Aset c → k6.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k6.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 kept initTyped runCS

/-- The run as a Distributed Execution Model run conforming for `Aset`. -/
theorem runG : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 Aset (fun _ => True) s l s'⟩ s0 s13 :=
  steps_mono (fun _ _ ⟨l, h1, h2⟩ => ⟨l, h1.toDEMStep, h2⟩) runCS

/-- A step that is not a commit of `c` constrains nothing for `c`. -/
theorem stepConformsTo_of_not_commit {τ : I.T} (P : StandardProgram I τ) (c : ExecutorIdentity Nat) {s : S} {l : Label Nat Nat Nat E D}
    (hl : ∀ w x n lw, l ≠ .commit c w x n lw) : StepConformsTo P c s l :=
  fun w x n lw he => absurd he (hl w x n lw)

/-- A commit of `c` under its right, a step of `P` with canonical names. -/
theorem stepConformsTo_of_commit {τ : I.T} (P : StandardProgram I τ) {c : ExecutorIdentity Nat} {s : S} {w x n : Nat}
    {lw : List (LocalStep E D)} {r0 : Right Nat Nat E D} (hR : s.right c = some r0)
    (hB : P.Translation r0.view lw) (hc : CanonicalNames r0.id r0.count 1 lw) :
    StepConformsTo P c s (.commit c w x n lw) := by
  intro w' x' n' lw' he r hr
  injection he with _ _ _ _ h5
  subst h5
  rw [hR] at hr; cases hr
  exact ⟨Or.inr hB, hc⟩

abbrev URS (s s' : S) : Prop := ∃ l, Bootstrap.UserRootStep A I Ty.user Ty.root M0 0 1 s l s'

theorem urs_other {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : URS s s' :=
  ⟨l, h, stepConformsTo_of_not_commit _ _ (fun w x n lw => hl _ w x n lw),
    stepConformsTo_of_not_commit _ _ (fun w x n lw => hl _ w x n lw)⟩

theorem cU_ne_cR : creU ≠ creR := by decide
theorem cS_ne_cU : creS ≠ creU := by decide
theorem cS_ne_cR : creS ≠ creR := by decide

theorem runURS : StateMachine.Steps ⟨URS⟩ s0 s13 :=
  .step (urs_other step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step ⟨_, step2, stepConformsTo_of_commit _ rfl user_translation1 (by simp [CanonicalNames, localAllocatedName, lwU1]),
    stepConformsTo_of_not_commit _ _ (fun _ _ _ _ h => by cases h)⟩ <|
  .step (urs_other step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step ⟨_, step4, stepConformsTo_of_not_commit _ _ (fun _ _ _ _ h => by cases h),
    stepConformsTo_of_commit _ rfl root_translation1 (by simp [CanonicalNames, localAllocatedName, lwR1, e1])⟩ <|
  .step ⟨_, step5, stepConformsTo_of_not_commit _ _ (fun _ _ _ _ h => by cases h),
    stepConformsTo_of_commit _ rfl root_translation2 (by simp [CanonicalNames, localAllocatedName, lwR2, f])⟩ <|
  .step (urs_other step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step ⟨_, step7, stepConformsTo_of_not_commit _ _ (fun _ _ _ _ h => by cases h),
    stepConformsTo_of_not_commit _ _ (fun _ _ _ _ h => by cases h)⟩ <|
  .step (urs_other step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (urs_other step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step ⟨_, step10, stepConformsTo_of_commit _ rfl user_translation2 (by simp [CanonicalNames, localAllocatedName, lwU2, g]),
    stepConformsTo_of_not_commit _ _ (fun _ _ _ _ h => by cases h)⟩ <|
  .step (urs_other step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (urs_other step12 (fun _ _ _ _ _ h => by cases h)) <|
  .single ⟨_, step13, stepConformsTo_of_not_commit _ _ (fun _ _ _ _ h => by cases h),
    stepConformsTo_of_commit _ rfl root_translation3 (by simp [CanonicalNames, localAllocatedName, lwR3])⟩

/-! ## The User–Root guarantees on the run -/

theorem u_live_M0 : (0 : Nat) ∈ M0.2.dom := by decide
theorem u_owns_e0p : ownerOf M0 A.e0 = some 0 := by decide
theorem r_owns_e0n : ownerOf M0 A.e0.dual = some 1 := by decide
theorem r_data_M0 : M0.2.lookup 1 = some (mk [.root [] []]) := by decide

/-- Retention on the run (`user_live_retains_e0`): the User is live with its initial identity and
    owns `e₀⁺` at the end. -/
theorem user_retention_run :
    (0 : Nat) ∈ k6.M.2.dom ∧ (identities M0 k6.J).executor 0 = some (.initial 0) ∧ ownerOf k6.M A.e0 = some 0 :=
  Bootstrap.user_live_retains_e0 A (τ := Ty.user) valid_M0 u_live_M0 u_owns_e0p
    (steps_mono (fun _ _ ⟨l, h, hu, _⟩ => ⟨l, h, hu⟩) runURS)

/-- The configuration endpoint on the run (`root_configuration_endpoint`): at the end, Root keeps
    `e₀⁻`, every entry is an endpoint Root owns, and `e₀⁻` is not an entry. -/
theorem configuration_endpoint_run :
    ownerOf k6.M A.e0.dual = some 1 ∧ (∀ n q, (n, q) ∈ x6.1 → ownerOf k6.M q = some 1) ∧
      ∀ n, (n, A.e0.dual) ∉ x6.1 :=
  Bootstrap.root_configuration_endpoint A valid_M0 root_dec_enc (by decide) u_live_M0 u_owns_e0p r_data_M0 rfl r_owns_e0n runURS 1 _ x6
    (by decide) final_root rfl

/-- Name uniqueness on the run (`root_names_unique`, program invariant preservation). -/
theorem names_run : ∃ x, A.rootDec (A.rootEnc x6) = some x ∧ (Bootstrap.entryNames x.1).Nodup :=
  Bootstrap.root_names_unique A valid_M0 program_eq_root root_wellFormed (initAgree .root) initTyped runG (b := 1) (c := creR) (d0 := mk [.root [] []])
    (by decide) (Or.inr (Or.inl rfl)) final_root (by decide) rfl

/-- Request provenance on the run (`request_provenance`): `register(10, g⁺)`, which Root read
    from `e₀⁺`'s payload in its last commit, was written at `e₀⁺` by a commit of the User
    that is a step of `B_User` from a view whose data is the User's data just before that
    commit in the history, realized by that record, as the request of an item that was in
    the User's state or came with an external event of that commit. -/
theorem provenance_run :
    ∃ rec' ∈ k6.J, rec'.actorIdentity = .initial 0 ∧
      ∃ (Λ : LocalView E D) (lw : List (LocalStep E D)) (d v' : D),
        (A.userProgram I Ty.user).Translation Λ lw ∧ LocalStep.write A.e0 d v' ∈ lw ∧ 0 < MessageMultiset.count (.req r5) v' ∧
        (∃ J0, (J0 ++ [rec']) <+: k6.J ∧ (replay M0 J0).2.lookup 0 = some Λ.data ∧
          ∃ (α : Endpoint E → D) (ρn : E → E), RealizationWalk 0 id α lw rec'.steps ρn) ∧
        ∃ (x0 : List It) (evs : List (InputEvent E D (List It))) (i : It), A.userDec Λ.data = some x0 ∧
          (∃ wi Λk xk, (A.userProgram I Ty.user).Intake Λ x0 wi Λk xk evs) ∧
          (i ∈ x0 ∨ ∃ l, InputEvent.external l ∈ evs ∧ i ∈ l) ∧ A.RequestOf i v' := by
  obtain ⟨rec', hr', h⟩ := Bootstrap.request_provenance A (Im := I) (τu := Ty.user) (τr := Ty.root)
    valid_M0 pl_M0 u_live_M0 u_owns_e0p runURS 6 (rec := ⟨k5.η, creR, tR3, none⟩) (u := 0) (v := m5)
    (m := .req r5) (by rw [List.take_of_length_le (by decide : s13.k.J.length ≤ 6)]
                       exact List.mem_append_right k5.J (List.mem_singleton_self _))
    (by simp [tR3, A_e0]) (by decide)
  have htk : s13.k.J.take 6 = k6.J := List.take_of_length_le (by decide)
  rw [htk] at hr' h
  exact ⟨rec', hr', h⟩

/-- Discovery on the run (`root_discovery`): for `lookup(7)`, read through `e₀⁻`, the
    requester (the owner of `e₀⁺`) holds `f⁺` and the owner of `e₁⁻` (the service) `f⁻`. -/
theorem discovery_run :
    ∃ creq cq, ownerOf k2.M e0n.dual = some creq ∧ ownerOf k2.M e1p.dual = some cq ∧
      f ∉ k2.M.1.L ∧ ownerOf k3.M fp = some creq ∧ ownerOf k3.M fn = some cq :=
  Bootstrap.root_discovery (wi := []) step5 (fun _ h => absurd h List.not_mem_nil)
    (by simp [CanonicalNames, localAllocatedName, f]) (by decide)

/-! ## The two refusals -/

theorem requestDec_requestEnc (r : Req) : A.requestDec (A.requestEnc r) = some r := rfl

/-- `register(n, e₀⁻)` is refused: every handler edge for it leaves Root's state unchanged. -/
theorem refuse_register_e0n (Λ : LocalView E D) (x : X) (n : Nat) (p : Endpoint E) (x' : X)
    (h : A.RootHandler Λ x p (A.requestEnc (.register n A.e0.dual)) x') : x' = x := by
  rcases h with h | ⟨_, n', k, hq, _⟩ | ⟨_, n', f', hq, ⟨_, hne, _⟩, _⟩ | ⟨_, n', hq, _⟩ |
    ⟨n', hq, _⟩
  · exact h
  · cases hq
  · rw [requestDec_requestEnc] at hq; cases hq; exact absurd rfl hne
  · cases hq
  · cases hq

/-- A configuration request through a non-administrative endpoint is refused: every handler
    edge for `create(n, k)` read through `p ≠ e₀⁻` leaves Root's state unchanged. -/
theorem refuse_nonadmin (Λ : LocalView E D) (x : X) (n k : Nat) (p : Endpoint E) (hp : p ≠ A.e0.dual)
    (x' : X) (h : A.RootHandler Λ x p (A.requestEnc (.create n k)) x') : x' = x := by
  rcases h with h | ⟨hp', _⟩ | ⟨hp', _⟩ | ⟨hp', _⟩ | ⟨n', hq, _⟩
  · exact h
  · exact absurd hp' hp
  · exact absurd hp' hp
  · exact absurd hp' hp
  · cases hq

/-- Both refusals occur in the run: Root read `register(9, e₀⁻)` through `e₀⁻` (commit 2)
    and `create(8,1)` through `e₁⁺` (commit 6); the handler edges for them can only keep
    Root's state, and the final registry has neither an entry for `e₀⁻` nor a job. -/
theorem refusals_run :
    LocalStep.read e0n 0 m3 ∈ lwR1 ∧ m3 = A.requestEnc (.register 9 A.e0.dual) ∧
      LocalStep.read e1p 0 m4 ∈ lwR3 ∧ m4 = A.requestEnc (.create 8 1) ∧ e1p ≠ A.e0.dual ∧
      k6.M.2.lookup 1 = some (A.rootEnc x6) ∧ (∀ n, (n, A.e0.dual) ∉ x6.1) ∧ x6.2 = [] :=
  ⟨by simp [lwR1], rfl, by simp [lwR3], rfl, by decide, final_root, configuration_endpoint_run.2.2, rfl⟩

end Entelia.Core.Runs.BootstrapRun
