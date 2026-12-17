/-
  Concrete Execution Model — A concrete typed Concrete Execution Model run (stage concrete run,
  `spec/cem.md` the Lean formalization of the concrete model)

  A witness: the general results are parametric in the types, and this run fixes four of
  them only to exercise those results. The chain Root → provider → developer is the choice
  of this witness (`Rg.child`, `Prov`), not a restriction of the Concrete Execution Model or of the programs
  of `WitnessPrograms.lean`; production programs belong to SEL.

  The actual Concrete Execution Model instance (the concrete instance) with four types: `user`, `root` (the
  registry program of concrete programs), `prov` (the provider program of concrete programs) and `dev` (a
  developer program). Data and payloads are the free monoid `MessageMultiset Msg`; a state of type `τ` is
  the singleton `{⟨τ, s⟩}`, and `dec_CEM(d) = (τ, s)` exactly then (`dec_iff`). Every type keeps its
  type (`kept`), and the registry and provider spawn only typed initial states (`children`).

  `M₀ = {u, r}` (initial configuration): `u = 0` with `{user}`, Root `r = 1` with `{root []}`, one channel
  `e₀`, `e₀⁺` owned by `u` and `e₀⁻` by `r`. Both are typed initial states (`initTypedIn_M0`).

  The run, every step a Concrete Execution Model step:
  1. `u` asks Root to create a provider: it writes `create(7)` and a status request
     `data(0)` on `e₀⁺`. Root's new right sees them (interaction).
  2. Root creates and registers the provider `P` in one commit (`RegistryStep.create`): it reads
     `create(7)`, spawns `P` with the typed initial state `{prov e₁⁻}`, keeps `e₁⁺` and
     records `(7, e₁⁺)`. It answers `data(0)` with `ok` (`RegistryStep.reply`).
  3. `u` does not see `ok` in its held right; it releases, acquires a new right, reads `ok`,
     and asks for `lookup(7)` (and `create(8)`, for later).
  4. Root, in a new right, reads `lookup(7)` and connects `u` to `P` (`RegistryStep.connect`):
     `u` owns `f⁺`, `P` owns `f⁻` (discovery).
  5. `u`, in a new right, writes `make(1)` and `make(2)` on `f⁺`, to `P`.
  6. `P` reads `make(1)` and provisions `a` with `{dev 1}`: `u` gets an end of a channel to
     `a`, and `a` an access channel to Root (provisioning and access, for the actual
     requester). In a new right, `P` provisions `b` with `{dev 2}` the same way.
  7. `a` asks Root for `register(9)` over its access channel; Root records it
     (`RegistryStep.register`), then unregisters `P` (`RegistryStep.unregister`).
  8. `P` hands its endpoints back over `e₁`, and ends in a new activation from a closed view.
     `a`'s access channel to Root is not affected (`access_kept`).
  9. `a` writes to `u`. `b`, created typed, violates its program: it overwrites its data
     with a message no type decodes.
  10. Root creates a provider for `create(8)`; Root's Worker fails (revoke); a restore to the
     journal prefix after both provisioning commits.
  Along the run: the witness types are Typed Program Model types (`programs`, clauses 1–4); type stability
  for the conforming executors right after `b`'s violation (`type_stability_despite_b`) and after the restore
  (`type_stability_after_restore`), typed creation for `a` and `b` (`a_typed`, `b_typed`), `b`'s violation
  (`b_violates`), registration consistency (`registration_run`), discovery, provisioning, access
  (`lookup_connects_requester`, `provision_connects_child`, `provisioned_child_reaches_registry`,
  `owner_kept_along_segment`), message provenance (`provenance_run`) and freshness of prescribed names
  (`restore_replays`).
-/

import Entelia.CEM.WitnessPrograms

namespace Entelia.CEM.Run

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM

/-! ## The instance -/

/-- Messages: the states of the four types, and the messages programs exchange. -/
inductive Msg where
  | user
  | root (es : List (Nat × Endpoint (ChannelName Nat Nat)))
  | prov (q : Endpoint (ChannelName Nat Nat))
  | dev (k : Nat)
  | create (n : Nat)
  | register (n : Nat)
  | lookup (n : Nat)
  | make (k : Nat)
  | ok
  | data (k : Nat)
  deriving DecidableEq

abbrev E := ChannelName Nat Nat
abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l

/-- The types. -/
inductive Ty where
  | user
  | root
  | prov
  | dev
  deriving DecidableEq

/-- Their states. -/
def St : Ty → Type
  | .user => Unit
  | .root => List (Nat × Endpoint E)
  | .prov => Endpoint E
  | .dev => Nat

/-- A state as a message. -/
def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.user, _⟩ => .user
  | ⟨.root, es⟩ => .root es
  | ⟨.prov, q⟩ => .prov q
  | ⟨.dev, k⟩ => .dev k

/-- Its partial inverse. -/
def decM : Msg → Option (Σ τ : Ty, St τ)
  | .user => some ⟨.user, ()⟩
  | .root es => some ⟨.root, es⟩
  | .prov q => some ⟨.prov, q⟩
  | .dev k => some ⟨.dev, k⟩
  | _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.user, ()⟩ => rfl
  | ⟨.root, _⟩ => rfl
  | ⟨.prov, _⟩ => rfl
  | ⟨.dev, _⟩ => rfl

theorem enc_of_decM (m : Msg) (x : Σ τ : Ty, St τ) (h : decM m = some x) : m = enc x := by
  cases m <;> cases h <;> rfl

/-- Initial states: Root starts with an empty registry. -/
def Init : (τ : Ty) → St τ → Prop
  | .root, es => es = []
  | _, _ => True

/-- Root's state. -/
def decR (d : D) : Option (List (Nat × Endpoint E)) :=
  match MessageMultiset.theOnly d with
  | some (.root es) => some es
  | _ => none

def encR (es : List (Nat × Endpoint E)) : D := mk [.root es]

theorem decR_encR (es : List (Nat × Endpoint E)) : decR (encR es) = some es := rfl

/-- The registry program of concrete programs, with a minimal policy: providers named `7` and `8` may be
    created and looked up, and the name `9` registered. -/
def Rg : RegistryProgram Nat E D where
  dec := decR
  enc := encR
  create n := mk [.create n]
  register n := mk [.register n]
  lookup n := mk [.lookup n]
  allowCreate n := n = 7 ∨ n = 8
  allowRegister n := n = 9
  allowLookup n := n = 7 ∨ n = 8
  child v := ∃ q, v = mk [.prov q]

/-- The provider's state: its registry connection. -/
def decP (d : D) : Option (Endpoint E) :=
  match MessageMultiset.theOnly d with
  | some (.prov q) => some q
  | _ => none

def encP (q : Endpoint E) : D := mk [.prov q]

/-- The provider's policy: on `make(k)`, a developer executor with state `k`. -/
def Prov (_ : Endpoint E) (v v0 : D) : Prop := ∃ k, v = mk [.make k] ∧ v0 = mk [.dev k]

/-- A developer executor's state. -/
def decD (d : D) : Option Nat :=
  match MessageMultiset.theOnly d with
  | some (.dev k) => some k
  | _ => none

/-- The user program (concrete programs): write messages it takes as external input on an endpoint, or
    read a message, keeping its state. -/
inductive UserStep (Λ : LocalView E D) : List (LocalStep E D) → Prop
  | send (p : Endpoint E) (m : D) : UserStep Λ [.compute (mk [.user] + m), .write p (mk [.user]) m]
  | recv (p : Endpoint E) (u v : D) : UserStep Λ [.read p u v, .compute (mk [.user])]

/-- A developer program: write a message on an endpoint, keeping its state. -/
inductive DevStep (Λ : LocalView E D) : List (LocalStep E D) → Prop
  | send (k : Nat) (p : Endpoint E) (m : D) :
      decD Λ.data = some k → DevStep Λ [.compute (mk [.dev k] + m), .write p (mk [.dev k]) m]

/-- The programs, the empty execution included (the empty execution of a program): a step of the type's
    program that is locally legal on the view (Typed Program Model clause 2). -/
def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user, Λ, lw => lw = [] ∨ (UserStep Λ lw ∧ ∃ r, LocalExecution (fun _ _ => True) Λ lw r)
  | .root, Λ, lw => lw = [] ∨ (RegistryStep Rg Λ lw ∧ ∃ r, LocalExecution (fun _ _ => True) Λ lw r)
  | .prov, Λ, lw => lw = [] ∨
      (ProviderStep decP encP Prov id Λ lw ∧ ∃ r, LocalExecution (fun _ _ => True) Λ lw r)
  | .dev, Λ, lw => lw = [] ∨ (DevStep Λ lw ∧ ∃ r, LocalExecution (fun _ _ => True) Λ lw r)

/-- The Concrete Execution Model instance of this run. -/
abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

/-- `ℓ_CEM`: computation is unrestricted. -/
abbrev ℓ : D → D → Prop := I.ℓ

/-- Open types, both directions, for this instance. -/
theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

theorem typeOf_decP {d : D} {q : Endpoint E} (hd : decP d = some q) : typeOf I d = some .prov := by
  unfold decP at hd
  show Option.map Sigma.fst ((MessageMultiset.theOnly d).bind decM) = _
  cases h : MessageMultiset.theOnly d with
  | none => rw [h] at hd; cases hd
  | some m => rw [h] at hd; cases m <;> (cases hd <;> rfl)

/-- Clause 3 for every type. -/
theorem kept : TypeKeptFor I (fun _ => True) := by
  intro τ _ Λ Λ' w hB hlx
  have hp := localExecution_data hlx
  cases τ with
  | user =>
    change w = [] ∨ (UserStep Λ w ∧ ∃ r, LocalExecution (fun _ _ => True) Λ w r) at hB
    rcases hB with rfl | ⟨h, _⟩
    · exact absurd rfl hlx.1
    · cases h <;> (rw [hp]; rfl)
  | root =>
    change w = [] ∨ (RegistryStep Rg Λ w ∧ ∃ r, LocalExecution (fun _ _ => True) Λ w r) at hB
    rcases hB with rfl | ⟨h, _⟩
    · exact absurd rfl hlx.1
    · obtain ⟨st, hs⟩ := registryStep_data h
      rw [hp, hs]; rfl
  | prov =>
    change w = [] ∨ (ProviderStep decP encP Prov id Λ w ∧ ∃ r, LocalExecution (fun _ _ => True) Λ w r) at hB
    rcases hB with rfl | ⟨h, _⟩
    · exact absurd rfl hlx.1
    · cases h with
      | provision => rw [hp]; rfl
      | handBack st ps hd => rw [hp, dataAfterSteps_transfers]; exact typeOf_decP hd
      | terminate st hd => rw [hp]; exact typeOf_decP hd
  | dev =>
    change w = [] ∨ (DevStep Λ w ∧ ∃ r, LocalExecution (fun _ _ => True) Λ w r) at hB
    rcases hB with rfl | ⟨h, _⟩
    · exact absurd rfl hlx.1
    · cases h; rw [hp]; rfl

/-- Clause 4 for every type: children are typed initial states. -/
theorem children : ChildrenTypedFor I (fun _ => True) := by
  intro τ _ Λ w v e σ hB hs
  cases τ with
  | user =>
    change w = [] ∨ (UserStep Λ w ∧ ∃ r, LocalExecution (fun _ _ => True) Λ w r) at hB
    rcases hB with rfl | ⟨h, _⟩
    · cases hs
    · cases h <;> simp at hs
  | root =>
    change w = [] ∨ (RegistryStep Rg Λ w ∧ ∃ r, LocalExecution (fun _ _ => True) Λ w r) at hB
    rcases hB with rfl | ⟨h, _⟩
    · cases hs
    · obtain ⟨q, rfl⟩ := registryStep_spawn h hs
      exact ⟨.prov, q, rfl, trivial⟩
  | prov =>
    change w = [] ∨ (ProviderStep decP encP Prov id Λ w ∧ ∃ r, LocalExecution (fun _ _ => True) Λ w r) at hB
    rcases hB with rfl | ⟨h, _⟩
    · cases hs
    · obtain ⟨_, _, k, _, rfl⟩ := providerStep_spawn h hs
      exact ⟨.dev, k, rfl, trivial⟩
  | dev =>
    change w = [] ∨ (DevStep Λ w ∧ ∃ r, LocalExecution (fun _ _ => True) Λ w r) at hB
    rcases hB with rfl | ⟨h, _⟩
    · cases hs
    · cases h; simp at hs

theorem userStep_congr {Λ1 Λ2 : LocalView E D} {lw : List (LocalStep E D)} (h : UserStep Λ1 lw) :
    UserStep Λ2 lw := by
  cases h with
  | send p m => exact .send p m
  | recv p u v => exact .recv p u v

theorem devStep_congr {Λ1 Λ2 : LocalView E D} {lw : List (LocalStep E D)} (h : DevStep Λ1 lw)
    (hp : Λ1.data = Λ2.data) : DevStep Λ2 lw := by
  cases h with
  | send k p m hd => exact .send k p m (hp ▸ hd)

theorem localExecution_congr {Λ1 Λ2 : LocalView E D} {lw : List (LocalStep E D)} (h : Λ1.Agree Λ2)
    (hl : ∃ r, LocalExecution (fun _ _ => True) Λ1 lw r) : ∃ r, LocalExecution (fun _ _ => True) Λ2 lw r := by
  obtain ⟨r, hne, hp⟩ := hl
  obtain ⟨r2, h2, _⟩ := localExecutionPath_agree lw Λ1 Λ2 r h hp
  exact ⟨r2, hne, h2⟩

theorem program_congr {τ : Ty} {Λ1 Λ2 : LocalView E D} {lw : List (LocalStep E D)} (h : Λ1.Agree Λ2)
    (hB : B τ Λ1 lw) : B τ Λ2 lw := by
  cases τ with
  | user => rcases hB with h0 | ⟨hs, hl⟩
            · exact Or.inl h0
            · exact Or.inr ⟨userStep_congr hs, localExecution_congr h hl⟩
  | root => rcases hB with h0 | ⟨hs, hl⟩
            · exact Or.inl h0
            · exact Or.inr ⟨registryStep_congr hs h.data, localExecution_congr h hl⟩
  | prov => rcases hB with h0 | ⟨hs, hl⟩
            · exact Or.inl h0
            · exact Or.inr ⟨providerStep_congr hs h.data, localExecution_congr h hl⟩
  | dev => rcases hB with h0 | ⟨hs, hl⟩
           · exact Or.inl h0
           · exact Or.inr ⟨devStep_congr hs h.data, localExecution_congr h hl⟩

/-- The witness types are Typed Program Model types (executor type): all four clauses hold. -/
theorem programs : I.WellFormed where
  observable τ _ _ _ h := ⟨program_congr h, program_congr h.symm⟩
  legal τ Λ w hB hw := by
    cases τ <;> (rcases hB with h0 | ⟨_, hl⟩; exact absurd h0 hw; exact hl)
  typeKept τ Λ Λ' w hB hl := kept τ trivial Λ Λ' w hB hl
  childrenTyped τ Λ w v e σ hB hs := children τ trivial Λ w v e σ hB hs

/-! ## The initial configuration -/

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- Initial configuration: `M₀ = {u, r}` with one channel. -/
def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 (mk [.user])).insert 1 (mk [.root []]))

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

theorem initialNames_M0 : InitialNames M0 := by
  intro e he
  have : e = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using he
  exact ⟨0, this⟩

/-- Payloads are empty in `M₀` (the hypothesis of message provenance). -/
theorem payloadAt_M0 (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e0
  · subst hc; cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

/-- An executor with no empty record is executable. -/
theorem executable_of_no_empty_record {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

/-- `u` and `r` are executable in `distributedInit(M₀)`. -/
theorem executable_init : Executable M0 k0 0 ∧ Executable M0 k0 1 :=
  ⟨executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl,
    executable_of_no_empty_record (cre := creR) (by decide) (by decide) rfl⟩

/-- `ViewAfterCommit` with the identity renaming. -/
theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

/-- The executors of the conforming set: all but `b`. -/
def creP : ExecutorIdentity Nat := .allocated 0 2 3
def creA : ExecutorIdentity Nat := .allocated 0 8 4
def creB : ExecutorIdentity Nat := .allocated 0 9 4
def creP2 : ExecutorIdentity Nat := .allocated 0 17 3

def A (c : ExecutorIdentity Nat) : Prop := c = creU ∨ c = creR ∨ c = creP ∨ c = creA ∨ c = creP2

/-- Typed initialization: `u` and `r` start in typed initial states. -/
theorem initTypedIn_M0 : InitTypedIn I (fun _ => True) M0 A := by
  intro a d hd hA
  rcases hA with h | h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (mk [.user]) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.user, (), rfl, trivial, trivial⟩
  · have h1 : M0.2.lookup 1 = some (mk [.root []]) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.root, [], rfl, trivial, rfl⟩

/-! ## 1. `u` asks Root to create a provider -/

def ΛU0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creU (some ⟨0, 0, 0, ΛU0, 0⟩),
            issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creU 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) executable_init.1 (fun h => h))
    (fun _ _ _ _ _ h => by cases h)

def mU1 : D := mk [.create 7, .data 0]
def lwU1 : List (LocalStep E D) := [.compute (mk [.user] + mU1), .write e0p (mk [.user]) mU1]
def ΛU1a : LocalView E D := { ΛU0 with data := mk [.user] + mU1 }
def ΛU1 : LocalView E D :=
  { ΛU1a with data := mk [.user], incoming := setAt ΛU1a.incoming e0p.dual (ΛU1a.incoming e0p.dual + mU1) }
def tU1 : List (GlobalStep Nat E D) := [.compute 0 (mk [.user] + mU1), .write e0p (mk [.user]) mU1]
def k1 : EMState Nat E D := ⟨applyPath k0.M tU1, k0.J ++ [⟨k0.η, creU, tU1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creU (some ⟨0, 0, 1, ΛU1, 0⟩) }

theorem userU1 : UserStep ΛU0 lwU1 := UserStep.send e0p mU1

theorem lexecU1 : LocalExecutionAtCount ℓ 0 ΛU0 lwU1 (some ΛU1) :=
  ⟨⟨by simp [lwU1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, rfl⟩,
    fun h => by simp [lwU1] at h⟩

theorem execU1 : Execution ℓ k0.M 0 tU1 (applyPath k0.M tU1) :=
  ⟨by simp [tU1], ⟨⟨mk [.user], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩,
    rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creU 0 0 0 lwU1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU1) (r := some ΛU1) rfl (by decide) lexecU1
    ⟨⟨rfl, rfl, rfl⟩, execU1⟩ ⟨creU, execU1, by decide, rfl, rfl⟩ ⟨ΛU1, updR_id _, rfl⟩
    (by simp [tU1, PrescribedNames, allocatedName])

/-! ## 2. Root creates and registers `P`, and answers -/

def ΛR0 : LocalView E D := observe k1 1
def s3 : S :=
  { s2 with right := setAt s2.right creR (some ⟨1, 1, 0, ΛR0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 1 }

theorem step3 : CEMStep ℓ M0 s2 (.acquire creR 1 1) s3 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: the request committed by `u` on `e₀` is in the view of a right of `r`
    acquired after that commit. -/
theorem interaction_request : ΛR0.incoming e0n = mU1 := by decide

/-- The new channel to `P`: canonical name `(1, 0, 3)`, which is its actual name. -/
def e1 : E := .allocated 1 0 3
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

def lwR1 : List (LocalStep E D) :=
  [.read e0n (mk [.data 0]) (mk [.create 7]), .compute (encR [] + mk [.prov e1n]),
    .spawn (mk [.prov e1n]) e1 .pos, .compute (encR [(7, e1p)])]
def ΛR1a : LocalView E D :=
  { ΛR0 with data := ΛR0.data + mk [.create 7], incoming := setAt ΛR0.incoming e0n (mk [.data 0]) }
def ΛR1b : LocalView E D := { ΛR1a with data := encR [] + mk [.prov e1n] }
def ΛR1c : LocalView E D :=
  { ΛR1b with owned := fun r => ΛR1b.owned r ∨ r = e1p, incoming := setAt ΛR1b.incoming e1p 0 }
def ΛR1 : LocalView E D := { ΛR1c with data := encR [(7, e1p)] }
def tR1 : List (GlobalStep Nat E D) :=
  [.read e0p (mk [.data 0]) (mk [.create 7]), .compute 1 (encR [] + mk [.prov e1n]),
    .spawn 1 2 (mk [.prov e1n]) e1 .pos, .compute 1 (encR [(7, e1p)])]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem regR1 : RegistryStep Rg ΛR0 lwR1 :=
  RegistryStep.create [] 7 e0n (mk [.data 0]) _ (mk [.prov e1n]) e1 .pos (by decide) (Or.inl rfl)
    ⟨e1n, rfl⟩

theorem fresh_e1 : ¬ ΛR1b.KnowsChannel e1 := by
  rintro ⟨s, h⟩
  cases s
  · exact absurd h (by decide : ¬ ownerOf k1.M e1p = some 1)
  · exact absurd h (by decide : ¬ ownerOf k1.M e1n = some 1)

theorem lexecR1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) :=
  ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨⟨encR [], rfl⟩, fresh_e1⟩, trivial, rfl⟩, fun h => by simp [lwR1] at h⟩

theorem execR1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, mk [.root []], by decide⟩, by decide,
    ⟨mk [.root [], .create 7], by decide, trivial⟩, rfl,
    ⟨encR [], by decide, by decide, by decide⟩, rfl,
    ⟨encR [] + mk [.prov e1n], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step4 : CEMStep ℓ M0 s3 (.commit creR 1 1 0 lwR1) s4 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) lexecR1
    ⟨⟨rfl, rfl, 2, e1, rfl, rfl, (setAt_id_self e1).symm⟩, execR1⟩
    ⟨creR, execR1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩ (by simp [tR1, PrescribedNames, allocatedName, e1])

/-- `P`, the executor `2`, created by Root's record `2` at step `3`, with the typed initial
    state Root chose, naming its registry connection `e₁⁻`; Root owns `e₁⁺` and has
    registered it. -/
theorem created_P :
    (identities M0 k2.J).executor 2 = some creP ∧ k2.M.2.lookup 2 = some (mk [.prov e1n]) ∧
      ownerOf k2.M e1p = some 1 ∧ ownerOf k2.M e1n = some 2 ∧
      k2.M.2.lookup 1 = some (encR [(7, e1p)]) := by decide

def lwR2 : List (LocalStep E D) :=
  [.read e0n 0 (mk [.data 0]), .compute (encR [(7, e1p)] + mk [.ok]),
    .write e0n (encR [(7, e1p)]) (mk [.ok])]
def ΛR2a : LocalView E D :=
  { ΛR1 with data := ΛR1.data + mk [.data 0], incoming := setAt ΛR1.incoming e0n 0 }
def ΛR2b : LocalView E D := { ΛR2a with data := encR [(7, e1p)] + mk [.ok] }
def ΛR2 : LocalView E D :=
  { ΛR2b with data := encR [(7, e1p)],
              incoming := setAt ΛR2b.incoming e0n.dual (ΛR2b.incoming e0n.dual + mk [.ok]) }
def tR2 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (mk [.data 0]), .compute 1 (encR [(7, e1p)] + mk [.ok]),
    .write e0n (encR [(7, e1p)]) (mk [.ok])]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR2, k2.J ++ [⟨k2.η, creR, tR2, none⟩], k2.η⟩
def s5 : S := { s4 with k := k3, right := setAt s4.right creR (some ⟨1, 1, 2, ΛR2, 1⟩) }

theorem regR2 : RegistryStep Rg ΛR1 lwR2 :=
  RegistryStep.reply [(7, e1p)] e0n 0 (mk [.data 0]) (mk [.ok]) rfl

theorem lexecR2 : LocalExecutionAtCount ℓ 1 ΛR1 lwR2 (some ΛR2) :=
  ⟨⟨by simp [lwR2], ⟨Or.inl (by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨Or.inl (by decide : ownerOf k1.M e0n = some 1), rfl⟩, rfl⟩, fun h => by simp [lwR2] at h⟩

theorem execR2 : Execution ℓ k2.M 1 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, encR [(7, e1p)], by decide⟩, by decide,
    ⟨encR [(7, e1p)] + mk [.data 0], by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creR 1 1 1 lwR2) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) lexecR2
    ⟨⟨rfl, rfl, rfl, rfl⟩, execR2⟩ ⟨creR, execR2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName])

/-! ## 3. `u` observes the answer and asks for a lookup -/

/-- The answer is on `e₀⁻`, and `u`'s held right does not show it (view advancement by own commits). -/
theorem reply_hidden :
    payloadOf k3.M e0n = some (mk [.ok]) ∧ ΛU1.incoming e0p = 0 := ⟨by decide, by decide⟩

def s6 : S := { s5 with right := setAt s5.right creU none }

theorem step6 : CEMStep ℓ M0 s5 (.release creU 0 0) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛU2 : LocalView E D := observe k3 0
def s7 : S :=
  { s6 with right := setAt s6.right creU (some ⟨0, 2, 0, ΛU2, 3⟩),
            issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creU 0 2) s7 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: the answer committed by `r` is in the view of a right of `u` acquired
    after that commit. -/
theorem interaction_response : ΛU2.incoming e0p = mk [.ok] := by decide

def lwU2 : List (LocalStep E D) := [.read e0p 0 (mk [.ok]), .compute (mk [.user])]
def ΛU2a : LocalView E D := { ΛU2 with data := ΛU2.data + mk [.ok], incoming := setAt ΛU2.incoming e0p 0 }
def ΛU3 : LocalView E D := { ΛU2a with data := mk [.user] }
def tU2 : List (GlobalStep Nat E D) := [.read e0n 0 (mk [.ok]), .compute 0 (mk [.user])]
def k4 : EMState Nat E D := ⟨applyPath k3.M tU2, k3.J ++ [⟨k3.η, creU, tU2, none⟩], k3.η⟩
def s8 : S := { s7 with k := k4, right := setAt s7.right creU (some ⟨0, 2, 1, ΛU3, 3⟩) }

theorem userU2 : UserStep ΛU2 lwU2 := UserStep.recv e0p 0 (mk [.ok])

theorem lexecU2 : LocalExecutionAtCount ℓ 0 ΛU2 lwU2 (some ΛU3) :=
  ⟨⟨by simp [lwU2], ⟨(by decide : ownerOf k3.M e0p = some 0), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwU2] at h⟩

theorem execU2 : Execution ℓ k3.M 0 tU2 (applyPath k3.M tU2) :=
  ⟨by simp [tU2], ⟨⟨by decide, by decide, mk [.user], by decide⟩, by decide,
    ⟨mk [.user, .ok], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creU 0 2 0 lwU2) s8 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU2) (r := some ΛU3) rfl (by decide) lexecU2
    ⟨⟨rfl, rfl, rfl⟩, execU2⟩ ⟨creU, execU2, by decide, rfl, rfl⟩ ⟨ΛU3, updR_id _, rfl⟩
    (by simp [tU2, PrescribedNames, allocatedName])

def mU2 : D := mk [.lookup 7, .create 8]
def lwU3 : List (LocalStep E D) := [.compute (mk [.user] + mU2), .write e0p (mk [.user]) mU2]
def ΛU4a : LocalView E D := { ΛU3 with data := mk [.user] + mU2 }
def ΛU4 : LocalView E D :=
  { ΛU4a with data := mk [.user], incoming := setAt ΛU4a.incoming e0p.dual (ΛU4a.incoming e0p.dual + mU2) }
def tU3 : List (GlobalStep Nat E D) := [.compute 0 (mk [.user] + mU2), .write e0p (mk [.user]) mU2]
def k5 : EMState Nat E D := ⟨applyPath k4.M tU3, k4.J ++ [⟨k4.η, creU, tU3, none⟩], k4.η⟩
def s9 : S := { s8 with k := k5, right := setAt s8.right creU (some ⟨0, 2, 2, ΛU4, 3⟩) }

theorem userU3 : UserStep ΛU3 lwU3 := UserStep.send e0p mU2

theorem lexecU3 : LocalExecutionAtCount ℓ 1 ΛU3 lwU3 (some ΛU4) :=
  ⟨⟨by simp [lwU3], trivial, ⟨(by decide : ownerOf k3.M e0p = some 0), rfl⟩, rfl⟩,
    fun h => by simp [lwU3] at h⟩

theorem execU3 : Execution ℓ k4.M 0 tU3 (applyPath k4.M tU3) :=
  ⟨by simp [tU3], ⟨⟨mk [.user], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩,
    rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creU 0 2 1 lwU3) s9 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU3) (r := some ΛU4) rfl (by decide) lexecU3
    ⟨⟨rfl, rfl, rfl⟩, execU3⟩ ⟨creU, execU3, by decide, rfl, rfl⟩ ⟨ΛU4, updR_id _, rfl⟩
    (by simp [tU3, PrescribedNames, allocatedName])

/-! ## 4. Root connects `u` to `P` (discovery) -/

def s10 : S := { s9 with right := setAt s9.right creR none }

theorem step10 : CEMStep ℓ M0 s9 (.release creR 1 1) s10 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛR3 : LocalView E D := observe k5 1
def s11 : S :=
  { s10 with right := setAt s10.right creR (some ⟨1, 3, 0, ΛR3, 5⟩),
             issued := fun y => s10.issued y ∨ y = 3 }

theorem step11 : CEMStep ℓ M0 s10 (.acquire creR 1 3) s11 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The new channel between `u` and `P`: canonical name `(3, 0, 2)`. -/
def f : E := .allocated 3 0 2
def fp : Endpoint E := ⟨f, .pos⟩
def fn : Endpoint E := ⟨f, .neg⟩

def lwR3 : List (LocalStep E D) :=
  connectSteps e0n (mk [.create 8]) (mk [.lookup 7]) e1p f .pos (encR [(7, e1p)])
def ΛR4a : LocalView E D :=
  { ΛR3 with data := ΛR3.data + mk [.lookup 7], incoming := setAt ΛR3.incoming e0n (mk [.create 8]) }
def ΛR4b : LocalView E D :=
  { ΛR4a with
    owned := fun r => (ΛR4a.owned r ∨ r = ⟨f, .pos⟩) ∨ (r = ⟨f, Sign.pos.flip⟩ ∧ ΛR4a.owned e1p.dual),
    incoming := setAt (setAt ΛR4a.incoming ⟨f, .pos⟩ 0) ⟨f, Sign.pos.flip⟩ 0 }
def ΛR4c : LocalView E D :=
  { ΛR4b with owned := fun r => ΛR4b.owned r ∧ (r ≠ ⟨f, .pos⟩ ∨ ΛR4b.owned e0n.dual) }
def ΛR4 : LocalView E D := { ΛR4c with data := encR [(7, e1p)] }
def tR3 : List (GlobalStep Nat E D) :=
  [.read e0p (mk [.create 8]) (mk [.lookup 7]), .duplicate 1 2 e1p f .pos, .transfer ⟨f, .pos⟩ e0n 0,
    .compute 1 (encR [(7, e1p)])]
def k6 : EMState Nat E D := ⟨applyPath k5.M tR3, k5.J ++ [⟨k5.η, creR, tR3, none⟩], k5.η⟩
def s12 : S := { s11 with k := k6, right := setAt s11.right creR (some ⟨1, 3, 1, ΛR4, 5⟩) }

theorem regR3 : RegistryStep Rg ΛR3 lwR3 :=
  RegistryStep.connect [(7, e1p)] 7 e0n (mk [.create 8]) e1p f .pos (by decide) (Or.inl rfl)
    List.mem_cons_self

theorem fresh_f : ¬ ΛR4a.KnowsChannel f := by
  rintro ⟨s, h⟩
  cases s
  · exact absurd h (by decide : ¬ ownerOf k5.M fp = some 1)
  · exact absurd h (by decide : ¬ ownerOf k5.M fn = some 1)

theorem lexecR3 : LocalExecutionAtCount ℓ 0 ΛR3 lwR3 (some ΛR4) :=
  ⟨⟨by simp [lwR3, connectSteps], ⟨(by decide : ownerOf k5.M e0n = some 1), by decide⟩,
    ⟨(by decide : ownerOf k5.M e1p = some 1), fresh_f⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k5.M e0n = some 1))⟩, trivial, rfl⟩,
    fun h => by simp [lwR3, connectSteps] at h⟩

theorem execR3 : Execution ℓ k5.M 1 tR3 (applyPath k5.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, encR [(7, e1p)], by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨encR [(7, e1p)] + mk [.lookup 7], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step12 : CEMStep ℓ M0 s11 (.commit creR 1 3 0 lwR3) s12 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR4) rfl (by decide) lexecR3
    ⟨⟨rfl, 2, f, rfl, 0, rfl, rfl, (setAt_id_self f).symm⟩, execR3⟩
    ⟨creR, execR3, by decide, rfl, rfl⟩ ⟨ΛR4, updR_id _, rfl⟩ (by simp [tR3, PrescribedNames, allocatedName, f])

/-- Discovery on the run (concrete programs): the requester `u` (the owner of `e₀⁺`) holds one end of the
    new channel, and `P` (the owner of `e₁⁻`) the other. -/
theorem discovered :
    ∃ creq cq, ownerOf k5.M e0n.dual = some creq ∧ ownerOf k5.M e1p.dual = some cq ∧
      f ∉ k5.M.1.L ∧ ownerOf k6.M fp = some creq ∧ ownerOf k6.M fn = some cq :=
  lookup_connects_requester step12 (by simp [connectSteps, CanonicalNames, localAllocatedName, f])

theorem discovered_u_P : ownerOf k6.M fp = some 0 ∧ ownerOf k6.M fn = some 2 := by decide

/-! ## 5. `u` asks `P` for two executors -/

def s13 : S := { s12 with right := setAt s12.right creU none }

theorem step13 : CEMStep ℓ M0 s12 (.release creU 0 2) s13 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛU5 : LocalView E D := observe k6 0
def s14 : S :=
  { s13 with right := setAt s13.right creU (some ⟨0, 4, 0, ΛU5, 6⟩),
             issued := fun y => s13.issued y ∨ y = 4 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creU 0 4) s14 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

def mU3 : D := mk [.make 1, .make 2]
def lwU4 : List (LocalStep E D) := [.compute (mk [.user] + mU3), .write fp (mk [.user]) mU3]
def ΛU6a : LocalView E D := { ΛU5 with data := mk [.user] + mU3 }
def ΛU6 : LocalView E D :=
  { ΛU6a with data := mk [.user], incoming := setAt ΛU6a.incoming fp.dual (ΛU6a.incoming fp.dual + mU3) }
def tU4 : List (GlobalStep Nat E D) := [.compute 0 (mk [.user] + mU3), .write fp (mk [.user]) mU3]
def k7 : EMState Nat E D := ⟨applyPath k6.M tU4, k6.J ++ [⟨k6.η, creU, tU4, none⟩], k6.η⟩
def s15 : S := { s14 with k := k7, right := setAt s14.right creU (some ⟨0, 4, 1, ΛU6, 6⟩) }

theorem userU4 : UserStep ΛU5 lwU4 := UserStep.send fp mU3

theorem lexecU4 : LocalExecutionAtCount ℓ 0 ΛU5 lwU4 (some ΛU6) :=
  ⟨⟨by simp [lwU4], trivial, ⟨(by decide : ownerOf k6.M fp = some 0), rfl⟩, rfl⟩,
    fun h => by simp [lwU4] at h⟩

theorem execU4 : Execution ℓ k6.M 0 tU4 (applyPath k6.M tU4) :=
  ⟨by simp [tU4], ⟨⟨mk [.user], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩,
    rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creU 0 4 0 lwU4) s15 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU4) (r := some ΛU6) rfl (by decide) lexecU4
    ⟨⟨rfl, rfl, rfl⟩, execU4⟩ ⟨creU, execU4, by decide, rfl, rfl⟩ ⟨ΛU6, updR_id _, rfl⟩
    (by simp [tU4, PrescribedNames, allocatedName])

/-! ## 6. `P` provisions `a` and `b` for `u` -/

def ΛP0 : LocalView E D := observe k7 2
def s16 : S :=
  { s15 with right := setAt s15.right creP (some ⟨2, 5, 0, ΛP0, 7⟩),
             issued := fun y => s15.issued y ∨ y = 5 }

theorem step16 : CEMStep ℓ M0 s15 (.acquire creP 2 5) s16 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The names of `P`'s first provisioning commit, canonical for right `5`, number `0`. -/
def fA : E := .allocated 5 0 3
def eA : E := .allocated 5 0 4
def gA : E := .allocated 5 0 6
def va : D := mk [.dev 1]

def lwPa : List (LocalStep E D) :=
  provisionSteps fn (mk [.make 2]) (mk [.make 1]) (encP e1n + va) e1n fA .pos va eA .pos gA .pos
    (encP e1n)

abbrev Λa1 : LocalView E D :=
  { ΛP0 with data := ΛP0.data + mk [.make 1], incoming := setAt ΛP0.incoming fn (mk [.make 2]) }
abbrev Λa2 : LocalView E D := { Λa1 with data := encP e1n + va }
abbrev Λa3 : LocalView E D :=
  { Λa2 with
    owned := fun r => (Λa2.owned r ∨ r = ⟨fA, .pos⟩) ∨
      (r = ⟨fA, Sign.pos.flip⟩ ∧ Λa2.owned e1n.dual),
    incoming := setAt (setAt Λa2.incoming ⟨fA, .pos⟩ 0) ⟨fA, Sign.pos.flip⟩ 0 }
abbrev Λa4 : LocalView E D :=
  { Λa3 with owned := fun r => Λa3.owned r ∨ r = ⟨eA, .pos⟩, incoming := setAt Λa3.incoming ⟨eA, .pos⟩ 0 }
abbrev Λa5 : LocalView E D :=
  { Λa4 with owned := fun r => Λa4.owned r ∧ (r ≠ ⟨fA, .pos⟩ ∨ Λa4.owned (⟨eA, .pos⟩ : Endpoint E).dual) }
abbrev Λa6 : LocalView E D :=
  { Λa5 with
    owned := fun r => (Λa5.owned r ∨ r = ⟨gA, .pos⟩) ∨
      (r = ⟨gA, Sign.pos.flip⟩ ∧ Λa5.owned (⟨eA, .pos⟩ : Endpoint E).dual),
    incoming := setAt (setAt Λa5.incoming ⟨gA, .pos⟩ 0) ⟨gA, Sign.pos.flip⟩ 0 }
abbrev Λa7 : LocalView E D :=
  { Λa6 with owned := fun r => Λa6.owned r ∧ (r ≠ ⟨gA, .pos⟩ ∨ Λa6.owned fn.dual) }
abbrev Λa8 : LocalView E D := { Λa7 with data := encP e1n }

def tPa : List (GlobalStep Nat E D) :=
  [.read fp (mk [.make 2]) (mk [.make 1]), .compute 2 (encP e1n + va), .duplicate 2 1 e1n fA .pos,
    .spawn 2 3 va eA .pos, .transfer ⟨fA, .pos⟩ ⟨eA, .pos⟩ 3, .duplicate 2 3 ⟨eA, .pos⟩ gA .pos,
    .transfer ⟨gA, .pos⟩ fn 0, .compute 2 (encP e1n)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tPa, k7.J ++ [⟨k7.η, creP, tPa, none⟩], k7.η⟩
def s17 : S := { s16 with k := k8, right := setAt s16.right creP (some ⟨2, 5, 1, Λa8, 7⟩) }

theorem provPa : ProviderStep decP encP Prov id ΛP0 lwPa :=
  ProviderStep.provision e1n e1n fn (mk [.make 2]) (mk [.make 1]) va fA eA gA .pos .pos .pos
    (by decide) ⟨1, rfl, rfl⟩

theorem lexecPa : LocalExecutionAtCount ℓ 0 ΛP0 lwPa (some Λa8) := by
  refine ⟨⟨by simp [lwPa, provisionSteps], ⟨(by decide : ownerOf k7.M fn = some 2), by decide⟩,
    trivial, ⟨(by decide : ownerOf k7.M e1n = some 2), ?_⟩, ⟨⟨encP e1n, rfl⟩, ?_⟩,
    ⟨Or.inl (Or.inl (Or.inr rfl)), Or.inr rfl⟩, ⟨⟨Or.inr rfl, Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl
      (by decide : ownerOf k7.M fn = some 2))), Or.inl (by decide)⟩)⟩,
    trivial, rfl⟩, fun h => by simp [lwPa, provisionSteps] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

theorem execPa : Execution ℓ k7.M 2 tPa (applyPath k7.M tPa) :=
  ⟨by simp [tPa], ⟨⟨by decide, by decide, mk [.prov e1n], by decide⟩, by decide,
    ⟨mk [.prov e1n, .make 1], by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨encP e1n, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨encP e1n + va, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem setAt3 : setAt (setAt (setAt id fA fA) eA eA) gA gA = id := by
  rw [setAt_id_self, setAt_id_self, setAt_id_self]

theorem step17 : CEMStep ℓ M0 s16 (.commit creP 2 5 0 lwPa) s17 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tPa) (r := some Λa8) rfl (by decide) lexecPa
    ⟨⟨rfl, rfl, 1, fA, rfl, 3, eA, rfl, 3, rfl, 3, gA, rfl, 0, rfl, rfl, setAt3.symm⟩, execPa⟩
    ⟨creP, execPa, by decide, rfl, rfl⟩ ⟨Λa8, updR_id _, rfl⟩
    (by simp [tPa, PrescribedNames, allocatedName, fA, eA, gA])

/-- Provisioning and access on the run, for the actual requester `u`: `a` exists with the
    data `P` chose; `u` holds an end of a new channel to `a`; `a` holds an end of a new
    channel whose other end Root owns; `P` keeps its end of `a`'s channel. -/
theorem provisioned_a :
    (identities M0 k8.J).executor 3 = some creA ∧ k8.M.2.lookup 3 = some va ∧
      ownerOf k8.M ⟨gA, .pos⟩ = some 0 ∧ ownerOf k8.M ⟨gA, .neg⟩ = some 3 ∧
      ownerOf k8.M ⟨fA, .pos⟩ = some 3 ∧ ownerOf k8.M ⟨fA, .neg⟩ = some 1 ∧
      ownerOf k8.M ⟨eA, .pos⟩ = some 2 ∧ ownerOf k8.M ⟨eA, .neg⟩ = some 3 := by decide

def s18 : S := { s17 with right := setAt s17.right creP none }

theorem step18 : CEMStep ℓ M0 s17 (.release creP 2 5) s18 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛP1 : LocalView E D := observe k8 2
def s19 : S :=
  { s18 with right := setAt s18.right creP (some ⟨2, 6, 0, ΛP1, 8⟩),
             issued := fun y => s18.issued y ∨ y = 6 }

theorem step19 : CEMStep ℓ M0 s18 (.acquire creP 2 6) s19 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creP) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The names of `P`'s second provisioning commit, canonical for right `6`, number `0`. -/
def fB : E := .allocated 6 0 3
def eB : E := .allocated 6 0 4
def gB : E := .allocated 6 0 6
def vb : D := mk [.dev 2]

def lwPb : List (LocalStep E D) :=
  provisionSteps fn 0 (mk [.make 2]) (encP e1n + vb) e1n fB .pos vb eB .pos gB .pos (encP e1n)

abbrev Λb1 : LocalView E D :=
  { ΛP1 with data := ΛP1.data + mk [.make 2], incoming := setAt ΛP1.incoming fn 0 }
abbrev Λb2 : LocalView E D := { Λb1 with data := encP e1n + vb }
abbrev Λb3 : LocalView E D :=
  { Λb2 with
    owned := fun r => (Λb2.owned r ∨ r = ⟨fB, .pos⟩) ∨
      (r = ⟨fB, Sign.pos.flip⟩ ∧ Λb2.owned e1n.dual),
    incoming := setAt (setAt Λb2.incoming ⟨fB, .pos⟩ 0) ⟨fB, Sign.pos.flip⟩ 0 }
abbrev Λb4 : LocalView E D :=
  { Λb3 with owned := fun r => Λb3.owned r ∨ r = ⟨eB, .pos⟩, incoming := setAt Λb3.incoming ⟨eB, .pos⟩ 0 }
abbrev Λb5 : LocalView E D :=
  { Λb4 with owned := fun r => Λb4.owned r ∧ (r ≠ ⟨fB, .pos⟩ ∨ Λb4.owned (⟨eB, .pos⟩ : Endpoint E).dual) }
abbrev Λb6 : LocalView E D :=
  { Λb5 with
    owned := fun r => (Λb5.owned r ∨ r = ⟨gB, .pos⟩) ∨
      (r = ⟨gB, Sign.pos.flip⟩ ∧ Λb5.owned (⟨eB, .pos⟩ : Endpoint E).dual),
    incoming := setAt (setAt Λb5.incoming ⟨gB, .pos⟩ 0) ⟨gB, Sign.pos.flip⟩ 0 }
abbrev Λb7 : LocalView E D :=
  { Λb6 with owned := fun r => Λb6.owned r ∧ (r ≠ ⟨gB, .pos⟩ ∨ Λb6.owned fn.dual) }
abbrev Λb8 : LocalView E D := { Λb7 with data := encP e1n }

def tPb : List (GlobalStep Nat E D) :=
  [.read fp 0 (mk [.make 2]), .compute 2 (encP e1n + vb), .duplicate 2 1 e1n fB .pos,
    .spawn 2 4 vb eB .pos, .transfer ⟨fB, .pos⟩ ⟨eB, .pos⟩ 4, .duplicate 2 4 ⟨eB, .pos⟩ gB .pos,
    .transfer ⟨gB, .pos⟩ fn 0, .compute 2 (encP e1n)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tPb, k8.J ++ [⟨k8.η, creP, tPb, none⟩], k8.η⟩
def s20 : S := { s19 with k := k9, right := setAt s19.right creP (some ⟨2, 6, 1, Λb8, 8⟩) }

theorem provPb : ProviderStep decP encP Prov id ΛP1 lwPb :=
  ProviderStep.provision e1n e1n fn 0 (mk [.make 2]) vb fB eB gB .pos .pos .pos (by decide)
    ⟨2, rfl, rfl⟩

theorem lexecPb : LocalExecutionAtCount ℓ 0 ΛP1 lwPb (some Λb8) := by
  refine ⟨⟨by simp [lwPb, provisionSteps], ⟨(by decide : ownerOf k8.M fn = some 2), by decide⟩,
    trivial, ⟨(by decide : ownerOf k8.M e1n = some 2), ?_⟩, ⟨⟨encP e1n, rfl⟩, ?_⟩,
    ⟨Or.inl (Or.inl (Or.inr rfl)), Or.inr rfl⟩, ⟨⟨Or.inr rfl, Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl
      (by decide : ownerOf k8.M fn = some 2))), Or.inl (by decide)⟩)⟩,
    trivial, rfl⟩, fun h => by simp [lwPb, provisionSteps] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP1, observe] at h <;> revert h <;> decide

theorem execPb : Execution ℓ k8.M 2 tPb (applyPath k8.M tPb) :=
  ⟨by simp [tPb], ⟨⟨by decide, by decide, mk [.prov e1n], by decide⟩, by decide,
    ⟨mk [.prov e1n, .make 2], by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨encP e1n, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨encP e1n + vb, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem setAt3b : setAt (setAt (setAt id fB fB) eB eB) gB gB = id := by
  rw [setAt_id_self, setAt_id_self, setAt_id_self]

theorem step20 : CEMStep ℓ M0 s19 (.commit creP 2 6 0 lwPb) s20 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tPb) (r := some Λb8) rfl (by decide) lexecPb
    ⟨⟨rfl, rfl, 1, fB, rfl, 4, eB, rfl, 4, rfl, 4, gB, rfl, 0, rfl, rfl, setAt3b.symm⟩, execPb⟩
    ⟨creP, execPb, by decide, rfl, rfl⟩ ⟨Λb8, updR_id _, rfl⟩
    (by simp [tPb, PrescribedNames, allocatedName, fB, eB, gB])

theorem provisioned_b :
    (identities M0 k9.J).executor 4 = some creB ∧ k9.M.2.lookup 4 = some vb ∧
      ownerOf k9.M ⟨gB, .pos⟩ = some 0 ∧ ownerOf k9.M ⟨gB, .neg⟩ = some 4 ∧
      ownerOf k9.M ⟨fB, .pos⟩ = some 4 ∧ ownerOf k9.M ⟨fB, .neg⟩ = some 1 := by decide

/-! ## 7. `a` asks Root to register it; Root registers it and unregisters `P` -/

def ΛA0 : LocalView E D := observe k9 3
def s21 : S :=
  { s20 with right := setAt s20.right creA (some ⟨3, 7, 0, ΛA0, 9⟩),
             issued := fun y => s20.issued y ∨ y = 7 }

theorem step21 : CEMStep ℓ M0 s20 (.acquire creA 3 7) s21 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

def fAp : Endpoint E := ⟨fA, .pos⟩
def fAn : Endpoint E := ⟨fA, .neg⟩

def lwA1 : List (LocalStep E D) := [.compute (mk [.dev 1] + mk [.register 9]), .write fAp (mk [.dev 1]) (mk [.register 9])]
def ΛA1a : LocalView E D := { ΛA0 with data := mk [.dev 1] + mk [.register 9] }
def ΛA1 : LocalView E D :=
  { ΛA1a with data := mk [.dev 1],
              incoming := setAt ΛA1a.incoming fAp.dual (ΛA1a.incoming fAp.dual + mk [.register 9]) }
def tA1 : List (GlobalStep Nat E D) :=
  [.compute 3 (mk [.dev 1] + mk [.register 9]), .write fAp (mk [.dev 1]) (mk [.register 9])]
def k10 : EMState Nat E D := ⟨applyPath k9.M tA1, k9.J ++ [⟨k9.η, creA, tA1, none⟩], k9.η⟩
def s22 : S := { s21 with k := k10, right := setAt s21.right creA (some ⟨3, 7, 1, ΛA1, 9⟩) }

theorem devA1 : DevStep ΛA0 lwA1 := DevStep.send 1 fAp (mk [.register 9]) (by decide)

theorem lexecA1 : LocalExecutionAtCount ℓ 0 ΛA0 lwA1 (some ΛA1) :=
  ⟨⟨by simp [lwA1], trivial, ⟨(by decide : ownerOf k9.M fAp = some 3), rfl⟩, rfl⟩,
    fun h => by simp [lwA1] at h⟩

theorem execA1 : Execution ℓ k9.M 3 tA1 (applyPath k9.M tA1) :=
  ⟨by simp [tA1], ⟨⟨va, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step22 : CEMStep ℓ M0 s21 (.commit creA 3 7 0 lwA1) s22 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tA1) (r := some ΛA1) rfl (by decide) lexecA1
    ⟨⟨rfl, rfl, rfl⟩, execA1⟩ ⟨creA, execA1, by decide, rfl, rfl⟩ ⟨ΛA1, updR_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])

def s23 : S := { s22 with right := setAt s22.right creR none }

theorem step23 : CEMStep ℓ M0 s22 (.release creR 1 3) s23 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛR5 : LocalView E D := observe k10 1
def s24 : S :=
  { s23 with right := setAt s23.right creR (some ⟨1, 8, 0, ΛR5, 10⟩),
             issued := fun y => s23.issued y ∨ y = 8 }

theorem step24 : CEMStep ℓ M0 s23 (.acquire creR 1 8) s24 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creR) (by decide) (by decide) rfl)
    (by rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

def lwR4 : List (LocalStep E D) := [.read fAn 0 (mk [.register 9]), .compute (encR [(9, fAn), (7, e1p)])]
def ΛR6a : LocalView E D :=
  { ΛR5 with data := ΛR5.data + mk [.register 9], incoming := setAt ΛR5.incoming fAn 0 }
def ΛR6 : LocalView E D := { ΛR6a with data := encR [(9, fAn), (7, e1p)] }
def tR4 : List (GlobalStep Nat E D) := [.read fAp 0 (mk [.register 9]), .compute 1 (encR [(9, fAn), (7, e1p)])]
def k11 : EMState Nat E D := ⟨applyPath k10.M tR4, k10.J ++ [⟨k10.η, creR, tR4, none⟩], k10.η⟩
def s25 : S := { s24 with k := k11, right := setAt s24.right creR (some ⟨1, 8, 1, ΛR6, 10⟩) }

theorem regR4 : RegistryStep Rg ΛR5 lwR4 :=
  RegistryStep.register [(7, e1p)] 9 fAn 0 (by decide) rfl

theorem lexecR4 : LocalExecutionAtCount ℓ 0 ΛR5 lwR4 (some ΛR6) :=
  ⟨⟨by simp [lwR4], ⟨(by decide : ownerOf k10.M fAn = some 1), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwR4] at h⟩

theorem execR4 : Execution ℓ k10.M 1 tR4 (applyPath k10.M tR4) :=
  ⟨by simp [tR4], ⟨⟨by decide, by decide, encR [(7, e1p)], by decide⟩, by decide,
    ⟨encR [(7, e1p)] + mk [.register 9], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step25 : CEMStep ℓ M0 s24 (.commit creR 1 8 0 lwR4) s25 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR4) (r := some ΛR6) rfl (by decide) lexecR4
    ⟨⟨rfl, rfl, rfl⟩, execR4⟩ ⟨creR, execR4, by decide, rfl, rfl⟩ ⟨ΛR6, updR_id _, rfl⟩
    (by simp [tR4, PrescribedNames, allocatedName])

def lwR5 : List (LocalStep E D) := [.compute (encR [(9, fAn)])]
def ΛR7 : LocalView E D := { ΛR6 with data := encR [(9, fAn)] }
def tR5 : List (GlobalStep Nat E D) := [.compute 1 (encR [(9, fAn)])]
def k12 : EMState Nat E D := ⟨applyPath k11.M tR5, k11.J ++ [⟨k11.η, creR, tR5, none⟩], k11.η⟩
def s26 : S := { s25 with k := k12, right := setAt s25.right creR (some ⟨1, 8, 2, ΛR7, 10⟩) }

theorem regR5 : RegistryStep Rg ΛR6 lwR5 :=
  RegistryStep.unregister [(9, fAn), (7, e1p)] [(9, fAn)] rfl
    (fun _ h => List.mem_cons.2 (Or.inl (List.mem_singleton.1 h)))

theorem lexecR5 : LocalExecutionAtCount ℓ 1 ΛR6 lwR5 (some ΛR7) :=
  ⟨⟨by simp [lwR5], trivial, rfl⟩, fun h => by simp [lwR5] at h⟩

theorem execR5 : Execution ℓ k11.M 1 tR5 (applyPath k11.M tR5) :=
  ⟨by simp [tR5], ⟨⟨encR [(9, fAn), (7, e1p)], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step26 : CEMStep ℓ M0 s25 (.commit creR 1 8 1 lwR5) s26 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR5) (r := some ΛR7) rfl (by decide) lexecR5
    ⟨⟨rfl, rfl⟩, execR5⟩ ⟨creR, execR5, by decide, rfl, rfl⟩ ⟨ΛR7, updR_id _, rfl⟩
    (by simp [tR5, PrescribedNames, allocatedName])

/-- Registered and unregistered: Root's registry names `a`'s access channel, and Root still
    owns `e₁⁺` after unregistering `P`. -/
theorem registered :
    k12.M.2.lookup 1 = some (encR [(9, fAn)]) ∧ ownerOf k12.M fAn = some 1 ∧
      ownerOf k12.M e1p = some 1 ∧ ownerOf k12.M e1n = some 2 := by decide

/-! ## 8. `P` hands its endpoints back and ends -/

def s27 : S := { s26 with right := setAt s26.right creP none }

theorem step27 : CEMStep ℓ M0 s26 (.release creP 2 6) s27 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛP2 : LocalView E D := observe k12 2
def s28 : S :=
  { s27 with right := setAt s27.right creP (some ⟨2, 9, 0, ΛP2, 12⟩),
             issued := fun y => s27.issued y ∨ y = 9 }

theorem step28 : CEMStep ℓ M0 s27 (.acquire creP 2 9) s28 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

def lwP3 : List (LocalStep E D) :=
  [.transfer fn e1n, .transfer ⟨eA, .pos⟩ e1n, .transfer ⟨eB, .pos⟩ e1n, .transfer e1n e1n]
abbrev Λh1 : LocalView E D :=
  { ΛP2 with owned := fun r => ΛP2.owned r ∧ (r ≠ fn ∨ ΛP2.owned e1n.dual) }
abbrev Λh2 : LocalView E D :=
  { Λh1 with owned := fun r => Λh1.owned r ∧ (r ≠ ⟨eA, .pos⟩ ∨ Λh1.owned e1n.dual) }
abbrev Λh3 : LocalView E D :=
  { Λh2 with owned := fun r => Λh2.owned r ∧ (r ≠ ⟨eB, .pos⟩ ∨ Λh2.owned e1n.dual) }
abbrev Λh4 : LocalView E D :=
  { Λh3 with owned := fun r => Λh3.owned r ∧ (r ≠ e1n ∨ Λh3.owned e1n.dual) }
def tP3 : List (GlobalStep Nat E D) :=
  [.transfer fn e1n 1, .transfer ⟨eA, .pos⟩ e1n 1, .transfer ⟨eB, .pos⟩ e1n 1, .transfer e1n e1n 1]
def k13 : EMState Nat E D := ⟨applyPath k12.M tP3, k12.J ++ [⟨k12.η, creP, tP3, none⟩], k12.η⟩
def s29 : S := { s28 with k := k13, right := setAt s28.right creP (some ⟨2, 9, 1, Λh4, 12⟩) }

theorem provP3 : ProviderStep decP encP Prov id ΛP2 lwP3 :=
  ProviderStep.handBack e1n [fn, ⟨eA, .pos⟩, ⟨eB, .pos⟩] (by decide)

theorem lexecP3 : LocalExecutionAtCount ℓ 0 ΛP2 lwP3 (some Λh4) := by
  have hF : ΛP2.owned fn := (by decide : ownerOf k12.M fn = some 2)
  have hA : ΛP2.owned ⟨eA, .pos⟩ := (by decide : ownerOf k12.M ⟨eA, .pos⟩ = some 2)
  have hB : ΛP2.owned ⟨eB, .pos⟩ := (by decide : ownerOf k12.M ⟨eB, .pos⟩ = some 2)
  have h1 : ΛP2.owned e1n := (by decide : ownerOf k12.M e1n = some 2)
  exact ⟨⟨by simp [lwP3], ⟨hF, h1⟩,
    ⟨⟨hA, Or.inl (by decide)⟩, ⟨h1, Or.inl (by decide)⟩⟩,
    ⟨⟨⟨hB, Or.inl (by decide)⟩, Or.inl (by decide)⟩, ⟨⟨h1, Or.inl (by decide)⟩, Or.inl (by decide)⟩⟩,
    ⟨⟨⟨⟨h1, Or.inl (by decide)⟩, Or.inl (by decide)⟩, Or.inl (by decide)⟩,
      ⟨⟨⟨h1, Or.inl (by decide)⟩, Or.inl (by decide)⟩, Or.inl (by decide)⟩⟩,
    rfl⟩, fun h => by simp [lwP3] at h⟩

theorem execP3 : Execution ℓ k12.M 2 tP3 (applyPath k12.M tP3) :=
  ⟨by simp [tP3], ⟨⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step29 : CEMStep ℓ M0 s28 (.commit creP 2 9 0 lwP3) s29 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP3) (r := some Λh4) rfl (by decide) lexecP3
    ⟨⟨1, rfl, 1, rfl, 1, rfl, 1, rfl, rfl⟩, execP3⟩ ⟨creP, execP3, by decide, rfl, rfl⟩
    ⟨Λh4, updR_id _, rfl⟩ (by simp [tP3, PrescribedNames, allocatedName])

theorem applyPath_app : ∀ (M : RawState4 Nat E D) (w w' : List (GlobalStep Nat E D)),
    applyPath M (w ++ w') = applyPath (applyPath M w) w'
  | _, [], _ => rfl
  | M, t :: w, w' => applyPath_app (apply M t) w w'

/-- A check, by evaluation, that `a` owns no end of a channel allocated by `T`. -/
def chk (M : RawState4 Nat E D) (a : Nat) (T : List (GlobalStep Nat E D)) : Bool :=
  T.all fun t => match allocatedName t with
    | some c => decide (ownerOf M ⟨c, .pos⟩ ≠ some a) && decide (ownerOf M ⟨c, .neg⟩ ≠ some a)
    | none => true

theorem none_of_chk {M : RawState4 Nat E D} {T : List (GlobalStep Nat E D)}
    (hk : M = applyPath k0.M T) {a : Nat}
    (h0 : ownerOf M e0p ≠ some a ∧ ownerOf M e0n ≠ some a) (hT : chk M a T = true) :
    ∀ r, ownerOf M r ≠ some a := by
  rintro ⟨c, sg⟩ h
  have hc : c ∈ (applyPath k0.M T).1.L := by
    rw [← hk]; exact ownerOf_isSome.1 (by rw [h]; rfl)
  rcases mem_L_applyPath k0.M T c hc with h1 | ⟨t, ht, hte⟩
  · have : c = e0 := by
      simpa [k0, init, M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h1
    subst this
    cases sg
    · exact h0.1 h
    · exact h0.2 h
  · have := List.all_eq_true.1 hT t ht
    rw [hte] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    cases sg
    · exact this.1 h
    · exact this.2 h

def tAll : List (GlobalStep Nat E D) :=
  tU1 ++ tR1 ++ tR2 ++ tU2 ++ tU3 ++ tR3 ++ tU4 ++ tPa ++ tPb ++ tA1 ++ tR4 ++ tR5 ++ tP3

theorem k13_M : k13.M = applyPath k0.M tAll := by
  simp only [tAll, applyPath_app]; rfl

/-- After the hand-back, `P` owns no endpoint. -/
theorem none_P (r : Endpoint E) : ownerOf k13.M r ≠ some 2 :=
  none_of_chk k13_M ⟨by decide, by decide⟩ (by decide) r

/-- What `P` handed back is Root's; `a` and `b` keep their ends, and `u` its end to `P`'s
    former channel is now connected to Root. -/
theorem handed_back :
    ownerOf k13.M e1n = some 1 ∧ ownerOf k13.M fn = some 1 ∧
      ownerOf k13.M ⟨eA, .pos⟩ = some 1 ∧ ownerOf k13.M ⟨eB, .pos⟩ = some 1 ∧
      ownerOf k13.M ⟨eA, .neg⟩ = some 3 ∧ ownerOf k13.M ⟨eB, .neg⟩ = some 4 := by decide

def s30 : S := { s29 with right := setAt s29.right creP none }

theorem step30 : CEMStep ℓ M0 s29 (.release creP 2 9) s30 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛP3 : LocalView E D := observe k13 2
def s31 : S :=
  { s30 with right := setAt s30.right creP (some ⟨2, 10, 0, ΛP3, 13⟩),
             issued := fun y => s30.issued y ∨ y = 10 }

theorem step31 : CEMStep ℓ M0 s30 (.acquire creP 2 10) s31 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creP) (by decide) (by decide) rfl)
    (by rintro ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

theorem closedP3 : ΛP3.Closed := fun p hp => absurd hp (none_P p)

def lwP4 : List (LocalStep E D) := [.terminate]
def tP4 : List (GlobalStep Nat E D) := [.terminate 2]
def k14 : EMState Nat E D := ⟨applyPath k13.M tP4, k13.J ++ [⟨k13.η, creP, tP4, none⟩], k13.η⟩
def s32 : S := { s31 with k := k14, right := setAt s31.right creP none }

theorem provP4 : ProviderStep decP encP Prov id ΛP3 lwP4 := ProviderStep.terminate e1n (by decide)

theorem lexecP4 : LocalExecutionAtCount ℓ 0 ΛP3 lwP4 none :=
  ⟨⟨by simp [lwP4], fun r hr => none_P r hr, rfl, rfl⟩, fun _ => ⟨rfl, closedP3⟩⟩

theorem owns_none_P : k13.M.1.ownedEndpoints 2 = ∅ := by
  apply FinSet.ext
  intro p
  simp only [SharedState.mem_ownedEndpoints_iff, FinSet.not_mem_empty, iff_false]
  rintro ⟨hp, ho⟩
  exact none_P p (by rw [ownerOf_eq_some]; exact ⟨hp, ho⟩)

theorem execP4 : Execution ℓ k13.M 2 tP4 (applyPath k13.M tP4) :=
  ⟨by simp [tP4], ⟨⟨by decide, owns_none_P⟩, rfl, trivial⟩, rfl⟩

theorem step32 : CEMStep ℓ M0 s31 (.commit creP 2 10 0 lwP4) s32 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP4) (r := none) rfl (by decide) lexecP4
    ⟨⟨rfl, rfl⟩, execP4⟩ ⟨creP, execP4, by decide, rfl, rfl⟩ rfl
    (by simp [tP4, PrescribedNames, allocatedName])

/-- `P` has ended and its right with it; `a` and `b` continue. -/
theorem P_ended :
    k14.M.2.lookup 2 = none ∧ s32.right creP = none ∧
      k14.M.2.lookup 3 = some va ∧ k14.M.2.lookup 4 = some vb :=
  ⟨by decide, rfl, by decide, by decide⟩

/-- A commit from `P`'s earlier Worker is refused: no right of `P` is held. -/
theorem stale_P_refused (w x n : Nat) (lw : List (LocalStep E D)) (s' : S) :
    ¬ CEMStep ℓ M0 s32 (.commit creP w x n lw) s' := by
  intro h
  have hn : s32.right creP = none := rfl
  cases h with
  | other h _ =>
    cases h with
    | commit hR => rw [hn] at hR; cases hR
    | commitEmpty hR => rw [hn] at hR; cases hR
  | commit hR => rw [hn] at hR; cases hR

/-! ## 9. `a` continues; `b` violates its program -/

def lwA2 : List (LocalStep E D) :=
  [.compute (mk [.dev 1] + mk [.data 1]), .write ⟨gA, .neg⟩ (mk [.dev 1]) (mk [.data 1])]
def ΛA2a : LocalView E D := { ΛA1 with data := mk [.dev 1] + mk [.data 1] }
def ΛA2 : LocalView E D :=
  { ΛA2a with data := mk [.dev 1],
              incoming := setAt ΛA2a.incoming (⟨gA, .neg⟩ : Endpoint E).dual
                (ΛA2a.incoming (⟨gA, .neg⟩ : Endpoint E).dual + mk [.data 1]) }
def tA2 : List (GlobalStep Nat E D) :=
  [.compute 3 (mk [.dev 1] + mk [.data 1]), .write ⟨gA, .neg⟩ (mk [.dev 1]) (mk [.data 1])]
def k15 : EMState Nat E D := ⟨applyPath k14.M tA2, k14.J ++ [⟨k14.η, creA, tA2, none⟩], k14.η⟩
def s33 : S := { s32 with k := k15, right := setAt s32.right creA (some ⟨3, 7, 2, ΛA2, 9⟩) }

theorem devA2 : DevStep ΛA1 lwA2 := DevStep.send 1 ⟨gA, .neg⟩ (mk [.data 1]) rfl

theorem lexecA2 : LocalExecutionAtCount ℓ 1 ΛA1 lwA2 (some ΛA2) :=
  ⟨⟨by simp [lwA2], trivial, ⟨(by decide : ownerOf k9.M ⟨gA, .neg⟩ = some 3), rfl⟩, rfl⟩,
    fun h => by simp [lwA2] at h⟩

theorem execA2 : Execution ℓ k14.M 3 tA2 (applyPath k14.M tA2) :=
  ⟨by simp [tA2], ⟨⟨va, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step33 : CEMStep ℓ M0 s32 (.commit creA 3 7 1 lwA2) s33 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tA2) (r := some ΛA2) rfl (by decide) lexecA2
    ⟨⟨rfl, rfl, rfl⟩, execA2⟩ ⟨creA, execA2, by decide, rfl, rfl⟩ ⟨ΛA2, updR_id _, rfl⟩
    (by simp [tA2, PrescribedNames, allocatedName])

/-- `a` runs on after `P` ended: its message is on its channel to `u`. -/
theorem a_continues : payloadOf k15.M ⟨gA, .neg⟩ = some (mk [.data 1]) ∧
    ownerOf k15.M ⟨gA, .pos⟩ = some 0 := by decide

def ΛB0 : LocalView E D := observe k15 4
def s34 : S :=
  { s33 with right := setAt s33.right creB (some ⟨4, 11, 0, ΛB0, 15⟩),
             issued := fun y => s33.issued y ∨ y = 11 }

theorem step34 : CEMStep ℓ M0 s33 (.acquire creB 4 11) s34 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide) (executable_of_no_empty_record (cre := creB) (by decide) (by decide) rfl)
    (by rintro (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

/-- `b` violates its program: it overwrites its data with a message no type decodes. -/
def lwB : List (LocalStep E D) := [.compute (mk [.ok])]
def ΛB1 : LocalView E D := { ΛB0 with data := mk [.ok] }
def tB : List (GlobalStep Nat E D) := [.compute 4 (mk [.ok])]
def k16 : EMState Nat E D := ⟨applyPath k15.M tB, k15.J ++ [⟨k15.η, creB, tB, none⟩], k15.η⟩
def s35 : S := { s34 with k := k16, right := setAt s34.right creB (some ⟨4, 11, 1, ΛB1, 15⟩) }

theorem execB : Execution ℓ k15.M 4 tB (applyPath k15.M tB) :=
  ⟨by simp [tB], ⟨⟨vb, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step35 : CEMStep ℓ M0 s34 (.commit creB 4 11 0 lwB) s35 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tB) (r := some ΛB1) rfl (by decide)
    ⟨⟨by simp [lwB], trivial, rfl⟩, fun h => by simp [lwB] at h⟩
    ⟨⟨rfl, rfl⟩, execB⟩ ⟨creB, execB, by decide, rfl, rfl⟩ ⟨ΛB1, updR_id _, rfl⟩
    (by simp [tB, PrescribedNames, allocatedName])

/-! ## 10. Root creates a provider for `create(8)`; a Worker failure; a restore -/

def e2 : E := .allocated 8 2 3
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩

def lwR6 : List (LocalStep E D) :=
  [.read e0n 0 (mk [.create 8]), .compute (encR [(9, fAn)] + mk [.prov e2n]),
    .spawn (mk [.prov e2n]) e2 .pos, .compute (encR [(8, e2p), (9, fAn)])]
def ΛR8a : LocalView E D := { ΛR7 with data := ΛR7.data + mk [.create 8], incoming := setAt ΛR7.incoming e0n 0 }
def ΛR8b : LocalView E D := { ΛR8a with data := encR [(9, fAn)] + mk [.prov e2n] }
def ΛR8c : LocalView E D :=
  { ΛR8b with owned := fun r => ΛR8b.owned r ∨ r = e2p, incoming := setAt ΛR8b.incoming e2p 0 }
def ΛR8 : LocalView E D := { ΛR8c with data := encR [(8, e2p), (9, fAn)] }
def tR6 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (mk [.create 8]), .compute 1 (encR [(9, fAn)] + mk [.prov e2n]),
    .spawn 1 5 (mk [.prov e2n]) e2 .pos, .compute 1 (encR [(8, e2p), (9, fAn)])]
def k17 : EMState Nat E D := ⟨applyPath k16.M tR6, k16.J ++ [⟨k16.η, creR, tR6, none⟩], k16.η⟩
def s36 : S := { s35 with k := k17, right := setAt s35.right creR (some ⟨1, 8, 3, ΛR8, 10⟩) }

theorem regR6 : RegistryStep Rg ΛR7 lwR6 :=
  RegistryStep.create [(9, fAn)] 8 e0n 0 _ (mk [.prov e2n]) e2 .pos rfl (Or.inr rfl) ⟨e2n, rfl⟩

theorem fresh_e2 : ¬ ΛR8b.KnowsChannel e2 := by
  rintro ⟨s, h⟩
  cases s <;>
    simp only [ΛR8b, ΛR8a, ΛR7, ΛR6, ΛR6a, ΛR5, observe] at h <;>
    revert h <;> decide

theorem lexecR6 : LocalExecutionAtCount ℓ 2 ΛR7 lwR6 (some ΛR8) :=
  ⟨⟨by simp [lwR6], ⟨(by decide : ownerOf k10.M e0n = some 1), by decide⟩, trivial,
    ⟨⟨encR [(9, fAn)], rfl⟩, fresh_e2⟩, trivial, rfl⟩, fun h => by simp [lwR6] at h⟩

theorem execR6 : Execution ℓ k16.M 1 tR6 (applyPath k16.M tR6) :=
  ⟨by simp [tR6], ⟨⟨by decide, by decide, encR [(9, fAn)], by decide⟩, by decide,
    ⟨encR [(9, fAn)] + mk [.create 8], by decide, trivial⟩, rfl,
    ⟨encR [(9, fAn)], by decide, by decide, by decide⟩, rfl,
    ⟨encR [(9, fAn)] + mk [.prov e2n], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step36 : CEMStep ℓ M0 s35 (.commit creR 1 8 2 lwR6) s36 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR6) (r := some ΛR8) rfl (by decide) lexecR6
    ⟨⟨rfl, rfl, 5, e2, rfl, rfl, (setAt_id_self e2).symm⟩, execR6⟩
    ⟨creR, execR6, by decide, rfl, rfl⟩ ⟨ΛR8, updR_id _, rfl⟩ (by simp [tR6, PrescribedNames, allocatedName, e2])

theorem created_P2 :
    (identities M0 k17.J).executor 5 = some creP2 ∧ k17.M.2.lookup 5 = some (mk [.prov e2n]) ∧
      ownerOf k17.M e2p = some 1 ∧ k17.M.2.lookup 1 = some (encR [(8, e2p), (9, fAn)]) := by
  decide

/-- Root's Worker fails: its right is revoked; the failed Worker makes no transition. -/
def s37 : S := { s36 with right := setAt s36.right creR none }

theorem step37 : CEMStep ℓ M0 s36 (.revoke creR) s37 :=
  .other DEMStep.revoke (fun _ _ _ _ _ h => by cases h)

/-- A restore to the journal prefix of length `9`, after both provisioning commits. -/
def k18 : EMState Nat E D := ⟨replay M0 (k17.J.take 9), k17.J.take 9, k17.η + 1⟩
def s38 : S := { k := k18, right := fun _ => none, issued := s37.issued, forgotten := fun f => s37.forgotten f ∧ f < 9 }

theorem step38 : CEMStep ℓ M0 s37 (.restore 9) s38 :=
  .other (DEMStep.restore ⟨by decide, rfl⟩ id) (fun _ _ _ _ _ h => by cases h)

/-- After the restore, executors, channels and registry agree: the registry has the entry
    for `P`, whose endpoint Root owns; `P`, `a` and `b` are live with their data; the later
    provider does not exist; no right is held. -/
theorem restored :
    k18.M.2.lookup 1 = some (encR [(7, e1p)]) ∧ ownerOf k18.M e1p = some 1 ∧
      ownerOf k18.M e1n = some 2 ∧ k18.M.2.lookup 2 = some (encP e1n) ∧
      k18.M.2.lookup 3 = some va ∧ k18.M.2.lookup 4 = some vb ∧ k18.M.2.lookup 5 = none ∧
      ∀ cre, s38.right cre = none :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl⟩

/-! ## The run -/

theorem run17 : CEMReachable ℓ M0 s17 :=
  .step ⟨_, step1⟩ <|
  .step ⟨_, step2⟩ <|
  .step ⟨_, step3⟩ <|
  .step ⟨_, step4⟩ <|
  .step ⟨_, step5⟩ <|
  .step ⟨_, step6⟩ <|
  .step ⟨_, step7⟩ <|
  .step ⟨_, step8⟩ <|
  .step ⟨_, step9⟩ <|
  .step ⟨_, step10⟩ <|
  .step ⟨_, step11⟩ <|
  .step ⟨_, step12⟩ <|
  .step ⟨_, step13⟩ <|
  .step ⟨_, step14⟩ <|
  .step ⟨_, step15⟩ <|
  .step ⟨_, step16⟩ <|
  .single ⟨_, step17⟩

theorem run37 : CEMReachable ℓ M0 s37 :=
  StateMachine.Steps.trans run17 (
  .step ⟨_, step18⟩ <|
  .step ⟨_, step19⟩ <|
  .step ⟨_, step20⟩ <|
  .step ⟨_, step21⟩ <|
  .step ⟨_, step22⟩ <|
  .step ⟨_, step23⟩ <|
  .step ⟨_, step24⟩ <|
  .step ⟨_, step25⟩ <|
  .step ⟨_, step26⟩ <|
  .step ⟨_, step27⟩ <|
  .step ⟨_, step28⟩ <|
  .step ⟨_, step29⟩ <|
  .step ⟨_, step30⟩ <|
  .step ⟨_, step31⟩ <|
  .step ⟨_, step32⟩ <|
  .step ⟨_, step33⟩ <|
  .step ⟨_, step34⟩ <|
  .step ⟨_, step35⟩ <|
  .step ⟨_, step36⟩ <|
  .single ⟨_, step37⟩)

theorem run : CEMReachable ℓ M0 s38 := StateMachine.Steps.trans run37 (.single ⟨_, step38⟩)

/-! ## Type stability and typed creation on the run (stability and preservation of types) -/

/-- A Concrete Execution Model step conforming for `A` with typed creation, all four types in `T`. -/
def CS (s s' : S) : Prop := ∃ l, ConformingCEMStep I M0 A (fun _ => True) s l s'

theorem cs_other {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : CS s s' :=
  ⟨l, h, fun cre w x n lw he => absurd he (hl cre w x n lw)⟩

theorem cs_commit {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    (h : CEMStep ℓ M0 s (.commit cre w x n lw) s') (hc : A cre → ConformingCommit I s cre lw)
    (ht : CommitCreatesTyped I (fun _ => True) M0 A s lw s') : CS s s' := by
  refine ⟨_, h, fun cre' w' x' n' lw' he => ?_⟩
  injection he with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  exact ⟨hc, ht⟩

theorem typedCreation_of_no_spawn {s s' : S} {lw : List (LocalStep E D)} (h : ∀ v e σ, LocalStep.spawn v e σ ∉ lw) :
    CommitCreatesTyped I (fun _ => True) M0 A s lw s' :=
  fun _ _ _ _ v e σ hm => absurd (List.mem_of_getElem? hm) (h v e σ)

/-- A commit of a conforming executor: its program step, and typed children by clause 4. -/
theorem cs_conf {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    {r0 : Right Nat Nat E D} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s')
    (hR : s.right cre = some r0) {τ : Ty} {st : St τ} (hd : I.dec r0.view.data = some ⟨τ, st⟩)
    (hB : I.program τ r0.view lw) : CS s s' :=
  cs_commit h (fun _ r hr => by rw [hR] at hr; cases hr; exact ⟨τ, st, hd, hB⟩)
    (fun _ _ _ _ v e σ hm => by
      obtain ⟨τ', s0, h1, h2⟩ := children τ trivial _ lw v e σ hB (List.mem_of_getElem? hm)
      exact ⟨τ', s0, h1, trivial, h2⟩)

theorem runCS35 : StateMachine.Steps ⟨CS⟩ s0 s35 :=
  .step (cs_other step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step2 rfl (τ := .user) (st := ()) (by rw [show ΛU0.data = mk [.user] by decide]; rfl) (Or.inr ⟨userU1, _, lexecU1.1⟩)) <|
  .step (cs_other step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step4 rfl (τ := .root) (st := []) (by rw [show ΛR0.data = mk [.root []] by decide]; rfl) (Or.inr ⟨regR1, _, lexecR1.1⟩)) <|
  .step (cs_conf step5 rfl (τ := .root) (st := [(7, e1p)]) rfl (Or.inr ⟨regR2, _, lexecR2.1⟩)) <|
  .step (cs_other step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step8 rfl (τ := .user) (st := ()) (by rw [show ΛU2.data = mk [.user] by decide]; rfl) (Or.inr ⟨userU2, _, lexecU2.1⟩)) <|
  .step (cs_conf step9 rfl (τ := .user) (st := ()) rfl (Or.inr ⟨userU3, _, lexecU3.1⟩)) <|
  .step (cs_other step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step12 rfl (τ := .root) (st := [(7, e1p)]) (by rw [show ΛR3.data = mk [.root [(7, e1p)]] by decide]; rfl) (Or.inr ⟨regR3, _, lexecR3.1⟩)) <|
  .step (cs_other step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step15 rfl (τ := .user) (st := ()) (by rw [show ΛU5.data = mk [.user] by decide]; rfl) (Or.inr ⟨userU4, _, lexecU4.1⟩)) <|
  .step (cs_other step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step17 rfl (τ := .prov) (st := e1n) (by rw [show ΛP0.data = mk [.prov e1n] by decide]; rfl) (Or.inr ⟨provPa, _, lexecPa.1⟩)) <|
  .step (cs_other step18 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step20 rfl (τ := .prov) (st := e1n) (by rw [show ΛP1.data = mk [.prov e1n] by decide]; rfl) (Or.inr ⟨provPb, _, lexecPb.1⟩)) <|
  .step (cs_other step21 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step22 rfl (τ := .dev) (st := (1 : Nat)) (by rw [show ΛA0.data = mk [.dev 1] by decide]; rfl) (Or.inr ⟨devA1, _, lexecA1.1⟩)) <|
  .step (cs_other step23 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step24 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step25 rfl (τ := .root) (st := [(7, e1p)]) (by rw [show ΛR5.data = mk [.root [(7, e1p)]] by decide]; rfl) (Or.inr ⟨regR4, _, lexecR4.1⟩)) <|
  .step (cs_conf step26 rfl (τ := .root) (st := [(9, fAn), (7, e1p)]) rfl (Or.inr ⟨regR5, _, lexecR5.1⟩)) <|
  .step (cs_other step27 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step28 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step29 rfl (τ := .prov) (st := e1n) (by rw [show ΛP2.data = mk [.prov e1n] by decide]; rfl) (Or.inr ⟨provP3, _, lexecP3.1⟩)) <|
  .step (cs_other step30 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step31 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step32 rfl (τ := .prov) (st := e1n) (by rw [show ΛP3.data = mk [.prov e1n] by decide]; rfl) (Or.inr ⟨provP4, _, lexecP4.1⟩)) <|
  .step (cs_conf step33 rfl (τ := .dev) (st := (1 : Nat)) rfl (Or.inr ⟨devA2, _, lexecA2.1⟩)) <|
  .step (cs_other step34 (fun _ _ _ _ _ h => by cases h)) <|
  .single (cs_commit step35 (fun h => by simp [A, creB, creU, creR, creP, creA, creP2] at h) (typedCreation_of_no_spawn (by intro v e σ h; simp [lwB] at h)))

theorem runCS : StateMachine.Steps ⟨CS⟩ s0 s38 :=
  StateMachine.Steps.trans runCS35 (
  .step (cs_conf step36 rfl (τ := .root) (st := [(9, fAn)]) rfl (Or.inr ⟨regR6, _, lexecR6.1⟩)) <|
  .step (cs_other step37 (fun _ _ _ _ _ h => by cases h)) <|
  .single (cs_other step38 (fun _ _ _ _ _ h => by cases h)))

/-- Type stability on the run: every executor of the conforming set (all but `b`) decodes, in the final
    state after the restore, with the type of its creation; `b`'s violation does not affect
    them. -/
theorem type_stability_after_restore : ∀ b c d, (identities M0 k18.J).executor b = some c → A c → k18.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k18.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 kept initTypedIn_M0 runCS

/-- Type stability where `b` is broken: right after `b`'s violating commit, `b`'s data decodes as no
    type, and every executor of the conforming set still decodes with the type of its
    creation. -/
theorem type_stability_despite_b :
    (∀ b c d, (identities M0 k16.J).executor b = some c → A c → k16.M.2.lookup b = some d →
      ∃ d0 τ st, creationData M0 k16.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
        I.Init τ st ∧ typeOf I d = some τ) ∧
      k16.M.2.lookup 4 = some (mk [.ok]) ∧ typeOf I (mk [.ok]) = none :=
  ⟨type_stability_in valid_M0 kept initTypedIn_M0 runCS35, by decide, rfl⟩

/-- Typed creation for `a`: `P`'s provisioning commit conforms, so `a` starts typed. -/
theorem a_typed : TypedInitialData I va := by
  obtain ⟨v, _, _, _, hv, ht⟩ := typed_creation_in children step17
    (fun r hr => by
      cases hr
      exact ⟨.prov, e1n, by rw [show ΛP0.data = mk [.prov e1n] by decide]; rfl, trivial,
        Or.inr ⟨provPa, _, lexecPa.1⟩⟩)
    3 (by decide) (by decide)
  change k8.M.2.lookup 3 = some v at hv
  rw [show k8.M.2.lookup 3 = some va by decide] at hv
  cases hv
  exact ht

/-- Typed creation for `b`: `b` too was created as a valid typed executor. -/
theorem b_typed : TypedInitialData I vb := by
  obtain ⟨v, _, _, _, hv, ht⟩ := typed_creation_in children step20
    (fun r hr => by
      cases hr
      exact ⟨.prov, e1n, by rw [show ΛP1.data = mk [.prov e1n] by decide]; rfl, trivial,
        Or.inr ⟨provPb, _, lexecPb.1⟩⟩)
    4 (by decide) (by decide)
  change k9.M.2.lookup 4 = some v at hv
  rw [show k9.M.2.lookup 4 = some vb by decide] at hv
  cases hv
  exact ht

/-- `b`, typed `dev` when it commits, violates its program: its commit is not in `B_dev`. -/
theorem b_violates : typeOf I ΛB0.data = some .dev ∧ ¬ ConformingCommit I s34 creB lwB := by
  have hp : ΛB0.data = mk [.dev 2] := by decide
  refine ⟨by rw [hp]; rfl, fun h => ?_⟩
  obtain ⟨τ, st, hd, hB⟩ := h _ rfl
  change I.dec ΛB0.data = _ at hd
  rw [hp] at hd
  cases hd
  change lwB = [] ∨ (DevStep ΛB0 lwB ∧ ∃ r, LocalExecution (fun _ _ => True) ΛB0 lwB r) at hB
  rcases hB with h | ⟨h, _⟩
  · cases h
  · revert h
    generalize hl : lwB = l
    intro h
    cases h
    simp [lwB] at hl

/-! ## Registration consistency on the run -/

/-- A Concrete Execution Model step in which every commit of Root is empty or a step of the registry program,
    with canonical names. Nothing is required of any other executor. -/
def RStep (s s' : S) : Prop :=
  ∃ l, CEMStep ℓ M0 s l s' ∧
    ∀ w x n lw, l = .commit (.initial 1) w x n lw → ∀ r, s.right (.initial 1) = some r →
      (lw = [] ∨ RegistryStep Rg r.view lw) ∧ CanonicalNames r.id r.count 1 lw

theorem other_step {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ w x n lw, l ≠ .commit (.initial 1) w x n lw) : RStep s s' :=
  ⟨l, h, fun w x n lw he => absurd he (hl w x n lw)⟩

theorem root_step {s s' : S} {w x n : Nat} {lw : List (LocalStep E D)} {r0 : Right Nat Nat E D}
    (h : CEMStep ℓ M0 s (.commit creR w x n lw) s') (hr : s.right creR = some r0)
    (hreg : RegistryStep Rg r0.view lw) (hc : CanonicalNames r0.id r0.count 1 lw) : RStep s s' := by
  refine ⟨_, h, fun w' x' n' lw' he r hr' => ?_⟩
  injection he with _ h2 h3 h4 h5
  subst h2 h3 h4 h5
  have : r = r0 := by
    have hr0 : s.right (.initial 1) = some r0 := hr
    rw [hr0] at hr'; exact (Option.some.inj hr').symm
  subst this
  exact ⟨Or.inr hreg, hc⟩

macro "nr" : term =>
  `(fun _ _ _ _ he => by simp [creU, creR, creP, creA, creB, creP2] at he)

theorem runR26 : StateMachine.Steps ⟨RStep⟩ s0 s26 :=
  .step (other_step step1 nr) <|
  .step (other_step step2 nr) <|
  .step (other_step step3 nr) <|
  .step (root_step step4 rfl regR1 (by simp [lwR1, CanonicalNames, localAllocatedName, e1])) <|
  .step (root_step step5 rfl regR2 (by simp [lwR2, CanonicalNames, localAllocatedName])) <|
  .step (other_step step6 nr) <|
  .step (other_step step7 nr) <|
  .step (other_step step8 nr) <|
  .step (other_step step9 nr) <|
  .step (other_step step10 nr) <|
  .step (other_step step11 nr) <|
  .step (root_step step12 rfl regR3 (by simp [lwR3, connectSteps, CanonicalNames, localAllocatedName, f])) <|
  .step (other_step step13 nr) <|
  .step (other_step step14 nr) <|
  .step (other_step step15 nr) <|
  .step (other_step step16 nr) <|
  .step (other_step step17 nr) <|
  .step (other_step step18 nr) <|
  .step (other_step step19 nr) <|
  .step (other_step step20 nr) <|
  .step (other_step step21 nr) <|
  .step (other_step step22 nr) <|
  .step (other_step step23 nr) <|
  .step (other_step step24 nr) <|
  .step (root_step step25 rfl regR4 (by simp [lwR4, CanonicalNames, localAllocatedName])) <|
  .single (root_step step26 rfl regR5 (by simp [lwR5, CanonicalNames, localAllocatedName]))

theorem runR35 : StateMachine.Steps ⟨RStep⟩ s0 s35 :=
  StateMachine.Steps.trans runR26 (
  .step (other_step step27 nr) <|
  .step (other_step step28 nr) <|
  .step (other_step step29 nr) <|
  .step (other_step step30 nr) <|
  .step (other_step step31 nr) <|
  .step (other_step step32 nr) <|
  .step (other_step step33 nr) <|
  .step (other_step step34 nr) <|
  .single (other_step step35 nr))

theorem runR : StateMachine.Steps ⟨RStep⟩ s0 s38 :=
  StateMachine.Steps.trans runR35 (
  .step (root_step step36 rfl regR6 (by simp [lwR6, CanonicalNames, localAllocatedName, e2])) <|
  .step (other_step step37 nr) <|
  .single (other_step step38 nr))

/-- In `M₀`, Root's registry is empty. -/
theorem registrationConsistentAt_init : RegistrationConsistentAt M0 (RegistryEntry Rg) (.initial 1) [] := by
  intro b d q hb hd hq
  have hb' : (if b ∈ M0.2.dom then some (ExecutorIdentity.initial b) else none) = some (ExecutorIdentity.initial 1) := hb
  split at hb'
  · cases hb'
    have h1 : (replay M0 []).2.lookup 1 = some (encR []) := by decide
    rw [h1] at hd; cases hd
    obtain ⟨st, hst, nm, hm⟩ := hq
    cases hst
    exact absurd hm List.not_mem_nil
  · cases hb'

/-- Registration consistency in every state of a run with a non-conforming executor, a
    Worker failure and a restore: every entry of Root's registry is an endpoint Root owns. -/
theorem registration_run (s : S) (hs : StateMachine.Steps ⟨RStep⟩ s0 s) :
    ∀ b d q, (identities M0 s.k.J).executor b = some creR → s.k.M.2.lookup b = some d → RegistryEntry Rg d q →
      ownerOf s.k.M q = some b :=
  registry_program_entries_owned valid_M0 decR_encR registrationConsistentAt_init hs

/-- Applied where the registry has `a`'s registration, after `b`'s violation, and after the
    restore. -/
theorem registration_used :
    ownerOf k12.M fAn = some 1 ∧ ownerOf k16.M fAn = some 1 ∧ ownerOf k18.M e1p = some 1 :=
  ⟨registration_run s26 runR26 1 _ fAn (by decide) registered.1 ⟨_, rfl, 9, List.mem_cons_self⟩,
    registration_run s35 runR35 1 (encR [(9, fAn)]) fAn (by decide) (by decide)
      ⟨_, rfl, 9, List.mem_cons_self⟩,
    registration_run s38 runR 1 _ e1p (by decide) restored.1 ⟨_, rfl, 7, List.mem_cons_self⟩⟩

/-! ## Provisioning and access for the actual requester -/

theorem canonicalNames_Pa : CanonicalNames 5 0 1 lwPa := by simp [lwPa, provisionSteps, CanonicalNames, localAllocatedName, fA, eA, gA]

/-- Provisioning (concrete programs): the requester `u` (the owner of `f⁺`) holds an end of a channel to the
    new child. -/
theorem provision_run :
    ∃ a ch creq cR, (identities M0 k7.J).executor a = some creP ∧ ch ∉ k7.M.2.dom ∧
      k8.M.2.lookup ch = some va ∧ ownerOf k7.M fn.dual = some creq ∧
      ownerOf k7.M e1n.dual = some cR ∧ ownerOf k8.M ⟨gA, .pos⟩ = some creq ∧
      ownerOf k8.M ⟨gA, Sign.pos.flip⟩ = some ch ∧ ownerOf k8.M ⟨fA, .pos⟩ = some ch ∧
      ownerOf k8.M ⟨fA, Sign.pos.flip⟩ = some cR ∧ ownerOf k8.M ⟨eA, .pos⟩ = some a ∧
      ownerOf k8.M ⟨eA, Sign.pos.flip⟩ = some ch :=
  provision_connects_child step17 canonicalNames_Pa

/-- The requester of that provisioning is `u`, and the far end of `P`'s registry connection
    is Root's. -/
theorem requester_u : ownerOf k7.M fn.dual = some 0 ∧ ownerOf k7.M e1n.dual = some 1 := by
  decide

/-- Access (concrete programs): `e₁⁺`, the far end of `P`'s registry connection, is Root's, so the child has
    a channel to Root itself. -/
theorem access_run : ∃ ch, ch ∉ k7.M.2.dom ∧ k8.M.2.lookup ch = some va ∧
    ownerOf k8.M ⟨fA, .pos⟩ = some ch ∧ ownerOf k8.M ⟨fA, Sign.pos.flip⟩ = some 1 :=
  provisioned_child_reaches_registry step17 canonicalNames_Pa (by decide)

theorem keep_other {crc : ExecutorIdentity Nat} {c : Nat} {p : Endpoint E} {s s' : S} {l : Label Nat Nat Nat E D}
    (h : CEMStep ℓ M0 s l s') (hnr : ∀ i, l ≠ .restore i)
    (hl : ∀ w x n lw, l ≠ .commit crc w x n lw) : OwnerKeepsStep ℓ M0 crc c p s s' :=
  ⟨l, h, hnr, fun w x n lw he => absurd he (hl w x n lw)⟩

theorem keep_own {crc : ExecutorIdentity Nat} {c : Nat} {p : Endpoint E} {s s' : S} {w x n : Nat}
    {lw : List (LocalStep E D)} (h : CEMStep ℓ M0 s (.commit crc w x n lw) s')
    (ho : ownerOf s'.k.M p = some c) : OwnerKeepsStep ℓ M0 crc c p s s' := by
  refine ⟨.commit crc w x n lw, h, ?_⟩
  constructor
  · intro i hi; cases hi
  · intro _ _ _ _ _; exact ho

macro "nr'" : term =>
  `(fun _ _ _ _ he => by simp [creU, creR, creP, creA, creB, creP2] at he)

/-- The provider's end does not remove the child's access: along the segment from the
    provisioning of `a` to `P`'s `terminate` (Root's and `a`'s own commits keep their ends),
    `a` and Root still hold the two ends of `a`'s access channel, with their creations,
    and `P` no longer exists. Derived from ownership (`owner_kept_along_segment`), not evaluated. -/
theorem access_kept :
    (ownerOf k14.M fAp = some 3 ∧ (identities M0 k14.J).executor 3 = some creA) ∧
      (ownerOf k14.M fAn = some 1 ∧ (identities M0 k14.J).executor 1 = some creR) ∧
      k14.M.2.lookup 2 = none :=
  ⟨owner_kept_along_segment valid_M0 run17 (
  .step (keep_other step18 (fun _ h => by cases h) nr') <|
  .step (keep_other step19 (fun _ h => by cases h) nr') <|
  .step (keep_other step20 (fun _ h => by cases h) nr') <|
  .step (keep_other step21 (fun _ h => by cases h) nr') <|
  .step (keep_own step22 (by decide)) <|
  .step (keep_other step23 (fun _ h => by cases h) nr') <|
  .step (keep_other step24 (fun _ h => by cases h) nr') <|
  .step (keep_other step25 (fun _ h => by cases h) nr') <|
  .step (keep_other step26 (fun _ h => by cases h) nr') <|
  .step (keep_other step27 (fun _ h => by cases h) nr') <|
  .step (keep_other step28 (fun _ h => by cases h) nr') <|
  .step (keep_other step29 (fun _ h => by cases h) nr') <|
  .step (keep_other step30 (fun _ h => by cases h) nr') <|
  .step (keep_other step31 (fun _ h => by cases h) nr') <|
  .single (keep_other step32 (fun _ h => by cases h) nr')) provisioned_a.1 provisioned_a.2.2.2.2.1,
   owner_kept_along_segment valid_M0 run17 (
  .step (keep_other step18 (fun _ h => by cases h) nr') <|
  .step (keep_other step19 (fun _ h => by cases h) nr') <|
  .step (keep_other step20 (fun _ h => by cases h) nr') <|
  .step (keep_other step21 (fun _ h => by cases h) nr') <|
  .step (keep_other step22 (fun _ h => by cases h) nr') <|
  .step (keep_other step23 (fun _ h => by cases h) nr') <|
  .step (keep_other step24 (fun _ h => by cases h) nr') <|
  .step (keep_own step25 (by decide)) <|
  .step (keep_own step26 (by decide)) <|
  .step (keep_other step27 (fun _ h => by cases h) nr') <|
  .step (keep_other step28 (fun _ h => by cases h) nr') <|
  .step (keep_other step29 (fun _ h => by cases h) nr') <|
  .step (keep_other step30 (fun _ h => by cases h) nr') <|
  .step (keep_other step31 (fun _ h => by cases h) nr') <|
  .single (keep_other step32 (fun _ h => by cases h) nr')) (by decide) provisioned_a.2.2.2.2.2.1,
   P_ended.1⟩

/-! ## Message provenance and freshness of prescribed names on the run -/

/-- Message provenance in the final state, at every prefix of its journal (the replayed history): message
    occurrences at `p` are those written there minus those read. `message_provenance` gives the
    same for every state of the run. -/
theorem provenance_run (n : Nat) (p : Endpoint E) (m : Msg) :
    MessageMultiset.count m (payloadAt (replay M0 (k18.J.take n)) p) + MessageMultiset.count m (journalReads p (k18.J.take n)) =
      MessageMultiset.count m (journalWrites p (k18.J.take n)) :=
  message_provenance valid_M0 payloadAt_M0 run n p m

/-- Freshness of prescribed names at the restore: every name live after it is initial or replays an
    allocation recorded in the journal; the restore allocates nothing. -/
theorem restore_replays (e : E) (he : e ∈ k18.M.1.L) :
    (∃ e0, e = .initial e0) ∨ ∃ j ∈ k17.J, ∃ t ∈ j.steps, allocatedName t = some e ∧
      ∃ y m i', e = .allocated y m i' ∧ s37.issued y :=
  restore_allocates_nothing initialNames_M0 run37 step38 he

end Entelia.CEM.Run
