/-
  Entelia-Core — A concrete typed Core run (stage C-L4, `spec/core.md` C10)

  The actual Core instance (C2) with four types: `user`, `root` (the registry program of
  C9), `prov` (the provider program of C9) and `dev` (a developer program). Data and
  payloads are the free monoid `Msgs Msg`; a state of type `τ` is the singleton
  `{⟨τ, s⟩}`, and `dec_Core(d) = (τ, s)` exactly then (`dec_iff`). Every type keeps its
  type (`kept`), and the registry and provider spawn only typed initial states (`children`).

  `M₀ = {u, r}` (C5): `u = 0` with `{user}`, Root `r = 1` with `{root []}`, one channel
  `e₀`, `e₀⁺` owned by `u` and `e₀⁻` by `r`. Both are typed initial states (`initTyped`).

  The run, every step a Core step:
  1. `u` asks Root to create a provider: it writes `create(7)` and a status request
     `data(0)` on `e₀⁺`. Root's new right sees them (interaction).
  2. Root creates and registers the provider `P` in one commit (`RegStep.create`): it reads
     `create(7)`, spawns `P` with the typed initial state `{prov e₁⁻}`, keeps `e₁⁺` and
     records `(7, e₁⁺)`. It answers `data(0)` with `ok` (`RegStep.reply`).
  3. `u` does not see `ok` in its held right; it releases, acquires a new right, reads `ok`,
     and asks for `lookup(7)` (and `create(8)`, for later).
  4. Root, in a new right, reads `lookup(7)` and connects `u` to `P` (`RegStep.connect`):
     `u` owns `f⁺`, `P` owns `f⁻` (discovery).
  5. `u`, in a new right, writes `make(1)` and `make(2)` on `f⁺`, to `P`.
  6. `P` reads `make(1)` and provisions `a` with `{dev 1}`: `u` gets an end of a channel to
     `a`, and `a` an access channel to Root (provisioning and access, for the actual
     requester). In a new right, `P` provisions `b` with `{dev 2}` the same way.
  7. `a` asks Root for `register(9)` over its access channel; Root records it
     (`RegStep.register`), then unregisters `P` (`RegStep.unregister`).
  8. `P` hands its endpoints back over `e₁`, and ends in a new activation from a closed view.
     `a`'s access channel to Root is not affected (`access_kept`).
  9. `a` writes to `u`. `b`, created typed, violates its program: it overwrites its data
     with a message no type decodes.
  10. Root creates a provider for `create(8)`; Root's Worker fails (revoke); a restore to the
     journal prefix after both provisioning commits.
  On the whole run: S-1 for the conforming executors (`typed_run`), S-2 for `a` and `b`
  (`a_typed`, `b_typed`), registration consistency (`registration_run`), discovery,
  provisioning, access (`c_discovery`, `c_provision`, `c_access`, `c_owner_kept`), G5
  (`provenance_run`) and G3 (`restore_replays`).
-/

import Entelia.Core.Programs

namespace Entelia.Core.Run

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.Core

/-! ## The instance -/

/-- Messages: the states of the four types, and the messages programs exchange. -/
inductive Msg where
  | user
  | root (es : List (Nat × Ref (CName Nat Nat)))
  | prov (q : Ref (CName Nat Nat))
  | dev (k : Nat)
  | create (n : Nat)
  | register (n : Nat)
  | lookup (n : Nat)
  | make (k : Nat)
  | ok
  | data (k : Nat)
  deriving DecidableEq

abbrev E := CName Nat Nat
abbrev D := Msgs Msg
abbrev S := DState Nat Nat Nat E D

def mk (l : List Msg) : D := Msgs.mk l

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
  | .root => List (Nat × Ref E)
  | .prov => Ref E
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
def decR (d : D) : Option (List (Nat × Ref E)) :=
  match Msgs.theOnly d with
  | some (.root es) => some es
  | _ => none

def encR (es : List (Nat × Ref E)) : D := mk [.root es]

theorem decR_encR (es : List (Nat × Ref E)) : decR (encR es) = some es := rfl

/-- The registry program of C9, with a minimal policy: providers named `7` and `8` may be
    created and looked up, and the name `9` registered. -/
def Rg : Registry Nat E D where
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
def decP (d : D) : Option (Ref E) :=
  match Msgs.theOnly d with
  | some (.prov q) => some q
  | _ => none

def encP (q : Ref E) : D := mk [.prov q]

/-- The provider's policy: on `make(k)`, a developer executor with state `k`. -/
def Prov (_ : Ref E) (v v0 : D) : Prop := ∃ k, v = mk [.make k] ∧ v0 = mk [.dev k]

/-- A developer executor's state. -/
def decD (d : D) : Option Nat :=
  match Msgs.theOnly d with
  | some (.dev k) => some k
  | _ => none

/-- The user program (C9): write messages it takes as external input on an endpoint, or
    read a message, keeping its state. -/
inductive UserStep (Λ : LView E D) : List (LStep E D) → Prop
  | send (p : Ref E) (m : D) : UserStep Λ [.comp (mk [.user] + m), .write p (mk [.user]) m]
  | recv (p : Ref E) (u v : D) : UserStep Λ [.read p u v, .comp (mk [.user])]

/-- A developer program: write a message on an endpoint, keeping its state. -/
inductive DevStep (Λ : LView E D) : List (LStep E D) → Prop
  | send (k : Nat) (p : Ref E) (m : D) :
      decD Λ.priv = some k → DevStep Λ [.comp (mk [.dev k] + m), .write p (mk [.dev k]) m]

/-- The programs, the empty execution included (S2.4). -/
def B : Ty → LView E D → List (LStep E D) → Prop
  | .user, Λ, lw => lw = [] ∨ UserStep Λ lw
  | .root, Λ, lw => lw = [] ∨ RegStep Rg Λ lw
  | .prov, Λ, lw => lw = [] ∨ ProvStep decP encP Prov id Λ lw
  | .dev, Λ, lw => lw = [] ∨ DevStep Λ lw

/-- The Core instance of this run. -/
abbrev I : Instance E D := coreInstance E Msg Ty St Init B decM

/-- `ℓ_Core`: computation is unrestricted. -/
abbrev ℓ : D → D → Prop := I.ℓ

/-- C2.3, both directions, for this instance. -/
theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = Msgs.single (enc x) :=
  coreInstance_dec_iff decM_enc enc_of_decM d x

theorem typeOf_decP {d : D} {q : Ref E} (hd : decP d = some q) : typeOf I d = some .prov := by
  unfold decP at hd
  show Option.map Sigma.fst ((Msgs.theOnly d).bind decM) = _
  cases h : Msgs.theOnly d with
  | none => rw [h] at hd; cases hd
  | some m => rw [h] at hd; cases m <;> (cases hd <;> rfl)

/-- Clause 3 for every type. -/
theorem kept : KeptFor I (fun _ => True) := by
  intro τ _ Λ Λ' w hB hlx
  have hp := lexec_priv hlx
  cases τ with
  | user =>
    change w = [] ∨ UserStep Λ w at hB
    rcases hB with rfl | h
    · exact absurd rfl hlx.1
    · cases h <;> (rw [hp]; rfl)
  | root =>
    change w = [] ∨ RegStep Rg Λ w at hB
    rcases hB with rfl | h
    · exact absurd rfl hlx.1
    · obtain ⟨st, hs⟩ := regStep_priv h
      rw [hp, hs]; rfl
  | prov =>
    change w = [] ∨ ProvStep decP encP Prov id Λ w at hB
    rcases hB with rfl | h
    · exact absurd rfl hlx.1
    · cases h with
      | provision => rw [hp]; rfl
      | handback st ps hd => rw [hp, lpriv_xfers]; exact typeOf_decP hd
      | stop st hd => rw [hp]; exact typeOf_decP hd
  | dev =>
    change w = [] ∨ DevStep Λ w at hB
    rcases hB with rfl | h
    · exact absurd rfl hlx.1
    · cases h; rw [hp]; rfl

/-- Clause 4 for every type: children are typed initial states. -/
theorem children : ChildrenFor I (fun _ => True) := by
  intro τ _ Λ w v e σ hB hs
  cases τ with
  | user =>
    change w = [] ∨ UserStep Λ w at hB
    rcases hB with rfl | h
    · cases hs
    · cases h <;> simp at hs
  | root =>
    change w = [] ∨ RegStep Rg Λ w at hB
    rcases hB with rfl | h
    · cases hs
    · obtain ⟨q, rfl⟩ := regStep_spawn h hs
      exact ⟨.prov, q, rfl, trivial⟩
  | prov =>
    change w = [] ∨ ProvStep decP encP Prov id Λ w at hB
    rcases hB with rfl | h
    · cases hs
    · obtain ⟨_, _, k, _, rfl⟩ := provStep_spawn h hs
      exact ⟨.dev, k, rfl, trivial⟩
  | dev =>
    change w = [] ∨ DevStep Λ w at hB
    rcases hB with rfl | h
    · cases hs
    · cases h; simp at hs

/-! ## The initial configuration -/

def e0 : E := .init 0
def e0p : Ref E := ⟨e0, .pos⟩
def e0n : Ref E := ⟨e0, .neg⟩

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- C5: `M₀ = {u, r}` with one channel. -/
def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 (mk [.user])).insert 1 (mk [.root []]))

def creU : Cre Nat := .gen 0
def creR : Cre Nat := .gen 1

def k0 : EState Nat E D := init M0
def s0 : S := dinit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  subst hc
  cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem initNames_M0 : InitNames M0 := by
  intro e he
  have : e = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using he
  exact ⟨0, this⟩

/-- Payloads are empty in `M₀` (the hypothesis of G5). -/
theorem pl_M0 (p : Ref E) : pl M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold pl
  by_cases hc : c = e0
  · subst hc; cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

/-- An executor with no empty record is executable. -/
theorem exec_of {k : EState Nat E D} {a : Nat} {cre : Cre Nat} (hd : a ∈ k.M.2.dom)
    (hi : (ids M0 k.J).exec a = some cre) (hl : lastDecl cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

/-- `u` and `r` are executable in `dinit(M₀)`. -/
theorem executable_init : Executable M0 k0 0 ∧ Executable M0 k0 1 :=
  ⟨exec_of (cre := creU) (by decide) (by decide) rfl,
    exec_of (cre := creR) (by decide) (by decide) rfl⟩

/-- `UpdR` with the identity renaming. -/
theorem updR_id (Λ : LView E D) : UpdR id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, rn_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, rn_id]; exact h⟩,
    fun r0 _ => by rw [rn_id]⟩

/-- The executors of the conforming set: all but `b`. -/
def creP : Cre Nat := .alloc 0 2 3
def creA : Cre Nat := .alloc 0 8 4
def creB : Cre Nat := .alloc 0 9 4
def creP2 : Cre Nat := .alloc 0 17 3

def A (c : Cre Nat) : Prop := c = creU ∨ c = creR ∨ c = creP ∨ c = creA ∨ c = creP2

/-- Typed initialization: `u` and `r` start in typed initial states. -/
theorem initTyped : InitTypedIn I (fun _ => True) M0 A := by
  intro a d hd hA
  rcases hA with h | h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (mk [.user]) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.user, (), rfl, trivial, trivial⟩
  · have h1 : M0.2.lookup 1 = some (mk [.root []]) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.root, [], rfl, trivial, rfl⟩

/-! ## 1. `u` asks Root to create a provider -/

def ΛU0 : LView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creU (some ⟨0, 0, 0, ΛU0, 0⟩),
            issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CStepL ℓ M0 s0 (.acquire creU 0 0) s1 :=
  .other (DStepL.acquire (a := 0) rfl (by decide) executable_init.1 (fun h => h))
    (fun _ _ _ _ _ h => by cases h)

def mU1 : D := mk [.create 7, .data 0]
def lwU1 : List (LStep E D) := [.comp (mk [.user] + mU1), .write e0p (mk [.user]) mU1]
def ΛU1a : LView E D := { ΛU0 with priv := mk [.user] + mU1 }
def ΛU1 : LView E D :=
  { ΛU1a with priv := mk [.user], inc := setAt ΛU1a.inc e0p.dual (ΛU1a.inc e0p.dual + mU1) }
def tU1 : List (TStep Nat E D) := [.comp 0 (mk [.user] + mU1), .write e0p (mk [.user]) mU1]
def k1 : EState Nat E D := ⟨applyPath k0.M tU1, k0.J ++ [⟨k0.η, creU, tU1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creU (some ⟨0, 0, 1, ΛU1, 0⟩) }

theorem userU1 : UserStep ΛU0 lwU1 := UserStep.send e0p mU1

theorem lexecU1 : LExecN ℓ 0 ΛU0 lwU1 (some ΛU1) :=
  ⟨⟨by simp [lwU1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, rfl⟩,
    fun h => by simp [lwU1] at h⟩

theorem execU1 : Exec ℓ k0.M 0 tU1 (applyPath k0.M tU1) :=
  ⟨by simp [tU1], ⟨⟨mk [.user], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩,
    rfl⟩

theorem step2 : CStepL ℓ M0 s1 (.commit creU 0 0 0 lwU1) s2 :=
  CStepL.commit (a := 0) (ρ := id) (t := tU1) (r := some ΛU1) rfl (by decide) lexecU1
    ⟨⟨rfl, rfl, rfl⟩, execU1⟩ ⟨creU, execU1, by decide, rfl, rfl⟩ ⟨ΛU1, updR_id _, rfl⟩
    (by simp [tU1, PNames, allocName])

/-! ## 2. Root creates and registers `P`, and answers -/

def ΛR0 : LView E D := observe k1 1
def s3 : S :=
  { s2 with right := setAt s2.right creR (some ⟨1, 1, 0, ΛR0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 1 }

theorem step3 : CStepL ℓ M0 s2 (.acquire creR 1 1) s3 :=
  .other (DStepL.acquire (a := 1) rfl (by decide) (exec_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: the request committed by `u` on `e₀` is in the view of a right of `r`
    acquired after that commit. -/
theorem interaction_req : ΛR0.inc e0n = mU1 := by decide

/-- The new channel to `P`: canonical name `(1, 0, 3)`, which is its actual name. -/
def e1 : E := .alloc 1 0 3
def e1p : Ref E := ⟨e1, .pos⟩
def e1n : Ref E := ⟨e1, .neg⟩

def lwR1 : List (LStep E D) :=
  [.read e0n (mk [.data 0]) (mk [.create 7]), .comp (encR [] + mk [.prov e1n]),
    .spawn (mk [.prov e1n]) e1 .pos, .comp (encR [(7, e1p)])]
def ΛR1a : LView E D :=
  { ΛR0 with priv := ΛR0.priv + mk [.create 7], inc := setAt ΛR0.inc e0n (mk [.data 0]) }
def ΛR1b : LView E D := { ΛR1a with priv := encR [] + mk [.prov e1n] }
def ΛR1c : LView E D :=
  { ΛR1b with owned := fun r => ΛR1b.owned r ∨ r = e1p, inc := setAt ΛR1b.inc e1p 0 }
def ΛR1 : LView E D := { ΛR1c with priv := encR [(7, e1p)] }
def tR1 : List (TStep Nat E D) :=
  [.read e0p (mk [.data 0]) (mk [.create 7]), .comp 1 (encR [] + mk [.prov e1n]),
    .spawn 1 2 (mk [.prov e1n]) e1 .pos, .comp 1 (encR [(7, e1p)])]
def k2 : EState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem regR1 : RegStep Rg ΛR0 lwR1 :=
  RegStep.create [] 7 e0n (mk [.data 0]) _ (mk [.prov e1n]) e1 .pos (by decide) (Or.inl rfl)
    ⟨e1n, rfl⟩

theorem fresh_e1 : ¬ ΛR1b.names e1 := by
  rintro ⟨s, h⟩
  cases s
  · exact absurd h (by decide : ¬ ownerOf k1.M e1p = some 1)
  · exact absurd h (by decide : ¬ ownerOf k1.M e1n = some 1)

theorem lexecR1 : LExecN ℓ 0 ΛR0 lwR1 (some ΛR1) :=
  ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨⟨encR [], rfl⟩, fresh_e1⟩, trivial, rfl⟩, fun h => by simp [lwR1] at h⟩

theorem execR1 : Exec ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, mk [.root []], by decide⟩, by decide,
    ⟨mk [.root [], .create 7], by decide, trivial⟩, rfl,
    ⟨encR [], by decide, by decide, by decide⟩, rfl,
    ⟨encR [] + mk [.prov e1n], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step4 : CStepL ℓ M0 s3 (.commit creR 1 1 0 lwR1) s4 :=
  CStepL.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) lexecR1
    ⟨⟨rfl, rfl, 2, e1, rfl, rfl, (setAt_id_self e1).symm⟩, execR1⟩
    ⟨creR, execR1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩ (by simp [tR1, PNames, allocName, e1])

/-- `P`, the executor `2`, created by Root's record `2` at step `3`, with the typed initial
    state Root chose, naming its registry connection `e₁⁻`; Root owns `e₁⁺` and has
    registered it. -/
theorem created_P :
    (ids M0 k2.J).exec 2 = some creP ∧ k2.M.2.lookup 2 = some (mk [.prov e1n]) ∧
      ownerOf k2.M e1p = some 1 ∧ ownerOf k2.M e1n = some 2 ∧
      k2.M.2.lookup 1 = some (encR [(7, e1p)]) := by decide

def lwR2 : List (LStep E D) :=
  [.read e0n 0 (mk [.data 0]), .comp (encR [(7, e1p)] + mk [.ok]),
    .write e0n (encR [(7, e1p)]) (mk [.ok])]
def ΛR2a : LView E D :=
  { ΛR1 with priv := ΛR1.priv + mk [.data 0], inc := setAt ΛR1.inc e0n 0 }
def ΛR2b : LView E D := { ΛR2a with priv := encR [(7, e1p)] + mk [.ok] }
def ΛR2 : LView E D :=
  { ΛR2b with priv := encR [(7, e1p)],
              inc := setAt ΛR2b.inc e0n.dual (ΛR2b.inc e0n.dual + mk [.ok]) }
def tR2 : List (TStep Nat E D) :=
  [.read e0p 0 (mk [.data 0]), .comp 1 (encR [(7, e1p)] + mk [.ok]),
    .write e0n (encR [(7, e1p)]) (mk [.ok])]
def k3 : EState Nat E D := ⟨applyPath k2.M tR2, k2.J ++ [⟨k2.η, creR, tR2, none⟩], k2.η⟩
def s5 : S := { s4 with k := k3, right := setAt s4.right creR (some ⟨1, 1, 2, ΛR2, 1⟩) }

theorem regR2 : RegStep Rg ΛR1 lwR2 :=
  RegStep.reply [(7, e1p)] e0n 0 (mk [.data 0]) (mk [.ok]) rfl

theorem lexecR2 : LExecN ℓ 1 ΛR1 lwR2 (some ΛR2) :=
  ⟨⟨by simp [lwR2], ⟨Or.inl (by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨Or.inl (by decide : ownerOf k1.M e0n = some 1), rfl⟩, rfl⟩, fun h => by simp [lwR2] at h⟩

theorem execR2 : Exec ℓ k2.M 1 tR2 (applyPath k2.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, encR [(7, e1p)], by decide⟩, by decide,
    ⟨encR [(7, e1p)] + mk [.data 0], by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step5 : CStepL ℓ M0 s4 (.commit creR 1 1 1 lwR2) s5 :=
  CStepL.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) lexecR2
    ⟨⟨rfl, rfl, rfl, rfl⟩, execR2⟩ ⟨creR, execR2, by decide, rfl, rfl⟩ ⟨ΛR2, updR_id _, rfl⟩
    (by simp [tR2, PNames, allocName])

/-! ## 3. `u` observes the answer and asks for a lookup -/

/-- The answer is on `e₀⁻`, and `u`'s held right does not show it (D-V2). -/
theorem reply_hidden :
    payloadOf k3.M e0n = some (mk [.ok]) ∧ ΛU1.inc e0p = 0 := ⟨by decide, by decide⟩

def s6 : S := { s5 with right := setAt s5.right creU none }

theorem step6 : CStepL ℓ M0 s5 (.release creU 0 0) s6 :=
  .other (DStepL.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛU2 : LView E D := observe k3 0
def s7 : S :=
  { s6 with right := setAt s6.right creU (some ⟨0, 2, 0, ΛU2, 3⟩),
            issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CStepL ℓ M0 s6 (.acquire creU 0 2) s7 :=
  .other (DStepL.acquire (a := 0) rfl (by decide) (exec_of (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: the answer committed by `r` is in the view of a right of `u` acquired
    after that commit. -/
theorem interaction_resp : ΛU2.inc e0p = mk [.ok] := by decide

def lwU2 : List (LStep E D) := [.read e0p 0 (mk [.ok]), .comp (mk [.user])]
def ΛU2a : LView E D := { ΛU2 with priv := ΛU2.priv + mk [.ok], inc := setAt ΛU2.inc e0p 0 }
def ΛU3 : LView E D := { ΛU2a with priv := mk [.user] }
def tU2 : List (TStep Nat E D) := [.read e0n 0 (mk [.ok]), .comp 0 (mk [.user])]
def k4 : EState Nat E D := ⟨applyPath k3.M tU2, k3.J ++ [⟨k3.η, creU, tU2, none⟩], k3.η⟩
def s8 : S := { s7 with k := k4, right := setAt s7.right creU (some ⟨0, 2, 1, ΛU3, 3⟩) }

theorem userU2 : UserStep ΛU2 lwU2 := UserStep.recv e0p 0 (mk [.ok])

theorem lexecU2 : LExecN ℓ 0 ΛU2 lwU2 (some ΛU3) :=
  ⟨⟨by simp [lwU2], ⟨(by decide : ownerOf k3.M e0p = some 0), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwU2] at h⟩

theorem execU2 : Exec ℓ k3.M 0 tU2 (applyPath k3.M tU2) :=
  ⟨by simp [tU2], ⟨⟨by decide, by decide, mk [.user], by decide⟩, by decide,
    ⟨mk [.user, .ok], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CStepL ℓ M0 s7 (.commit creU 0 2 0 lwU2) s8 :=
  CStepL.commit (a := 0) (ρ := id) (t := tU2) (r := some ΛU3) rfl (by decide) lexecU2
    ⟨⟨rfl, rfl, rfl⟩, execU2⟩ ⟨creU, execU2, by decide, rfl, rfl⟩ ⟨ΛU3, updR_id _, rfl⟩
    (by simp [tU2, PNames, allocName])

def mU2 : D := mk [.lookup 7, .create 8]
def lwU3 : List (LStep E D) := [.comp (mk [.user] + mU2), .write e0p (mk [.user]) mU2]
def ΛU4a : LView E D := { ΛU3 with priv := mk [.user] + mU2 }
def ΛU4 : LView E D :=
  { ΛU4a with priv := mk [.user], inc := setAt ΛU4a.inc e0p.dual (ΛU4a.inc e0p.dual + mU2) }
def tU3 : List (TStep Nat E D) := [.comp 0 (mk [.user] + mU2), .write e0p (mk [.user]) mU2]
def k5 : EState Nat E D := ⟨applyPath k4.M tU3, k4.J ++ [⟨k4.η, creU, tU3, none⟩], k4.η⟩
def s9 : S := { s8 with k := k5, right := setAt s8.right creU (some ⟨0, 2, 2, ΛU4, 3⟩) }

theorem userU3 : UserStep ΛU3 lwU3 := UserStep.send e0p mU2

theorem lexecU3 : LExecN ℓ 1 ΛU3 lwU3 (some ΛU4) :=
  ⟨⟨by simp [lwU3], trivial, ⟨(by decide : ownerOf k3.M e0p = some 0), rfl⟩, rfl⟩,
    fun h => by simp [lwU3] at h⟩

theorem execU3 : Exec ℓ k4.M 0 tU3 (applyPath k4.M tU3) :=
  ⟨by simp [tU3], ⟨⟨mk [.user], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩,
    rfl⟩

theorem step9 : CStepL ℓ M0 s8 (.commit creU 0 2 1 lwU3) s9 :=
  CStepL.commit (a := 0) (ρ := id) (t := tU3) (r := some ΛU4) rfl (by decide) lexecU3
    ⟨⟨rfl, rfl, rfl⟩, execU3⟩ ⟨creU, execU3, by decide, rfl, rfl⟩ ⟨ΛU4, updR_id _, rfl⟩
    (by simp [tU3, PNames, allocName])

/-! ## 4. Root connects `u` to `P` (discovery) -/

def s10 : S := { s9 with right := setAt s9.right creR none }

theorem step10 : CStepL ℓ M0 s9 (.release creR 1 1) s10 :=
  .other (DStepL.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛR3 : LView E D := observe k5 1
def s11 : S :=
  { s10 with right := setAt s10.right creR (some ⟨1, 3, 0, ΛR3, 5⟩),
             issued := fun y => s10.issued y ∨ y = 3 }

theorem step11 : CStepL ℓ M0 s10 (.acquire creR 1 3) s11 :=
  .other (DStepL.acquire (a := 1) rfl (by decide) (exec_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The new channel between `u` and `P`: canonical name `(3, 0, 2)`. -/
def f : E := .alloc 3 0 2
def fp : Ref E := ⟨f, .pos⟩
def fn : Ref E := ⟨f, .neg⟩

def lwR3 : List (LStep E D) :=
  connectSteps e0n (mk [.create 8]) (mk [.lookup 7]) e1p f .pos (encR [(7, e1p)])
def ΛR4a : LView E D :=
  { ΛR3 with priv := ΛR3.priv + mk [.lookup 7], inc := setAt ΛR3.inc e0n (mk [.create 8]) }
def ΛR4b : LView E D :=
  { ΛR4a with
    owned := fun r => (ΛR4a.owned r ∨ r = ⟨f, .pos⟩) ∨ (r = ⟨f, Sign.pos.flip⟩ ∧ ΛR4a.owned e1p.dual),
    inc := setAt (setAt ΛR4a.inc ⟨f, .pos⟩ 0) ⟨f, Sign.pos.flip⟩ 0 }
def ΛR4c : LView E D :=
  { ΛR4b with owned := fun r => ΛR4b.owned r ∧ (r ≠ ⟨f, .pos⟩ ∨ ΛR4b.owned e0n.dual) }
def ΛR4 : LView E D := { ΛR4c with priv := encR [(7, e1p)] }
def tR3 : List (TStep Nat E D) :=
  [.read e0p (mk [.create 8]) (mk [.lookup 7]), .dup 1 2 e1p f .pos, .xfer ⟨f, .pos⟩ e0n 0,
    .comp 1 (encR [(7, e1p)])]
def k6 : EState Nat E D := ⟨applyPath k5.M tR3, k5.J ++ [⟨k5.η, creR, tR3, none⟩], k5.η⟩
def s12 : S := { s11 with k := k6, right := setAt s11.right creR (some ⟨1, 3, 1, ΛR4, 5⟩) }

theorem regR3 : RegStep Rg ΛR3 lwR3 :=
  RegStep.connect [(7, e1p)] 7 e0n (mk [.create 8]) e1p f .pos (by decide) (Or.inl rfl)
    List.mem_cons_self

theorem fresh_f : ¬ ΛR4a.names f := by
  rintro ⟨s, h⟩
  cases s
  · exact absurd h (by decide : ¬ ownerOf k5.M fp = some 1)
  · exact absurd h (by decide : ¬ ownerOf k5.M fn = some 1)

theorem lexecR3 : LExecN ℓ 0 ΛR3 lwR3 (some ΛR4) :=
  ⟨⟨by simp [lwR3, connectSteps], ⟨(by decide : ownerOf k5.M e0n = some 1), by decide⟩,
    ⟨(by decide : ownerOf k5.M e1p = some 1), fresh_f⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k5.M e0n = some 1))⟩, trivial, rfl⟩,
    fun h => by simp [lwR3, connectSteps] at h⟩

theorem execR3 : Exec ℓ k5.M 1 tR3 (applyPath k5.M tR3) :=
  ⟨by simp [tR3], ⟨⟨by decide, by decide, encR [(7, e1p)], by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨encR [(7, e1p)] + mk [.lookup 7], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step12 : CStepL ℓ M0 s11 (.commit creR 1 3 0 lwR3) s12 :=
  CStepL.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR4) rfl (by decide) lexecR3
    ⟨⟨rfl, 2, f, rfl, 0, rfl, rfl, (setAt_id_self f).symm⟩, execR3⟩
    ⟨creR, execR3, by decide, rfl, rfl⟩ ⟨ΛR4, updR_id _, rfl⟩ (by simp [tR3, PNames, allocName, f])

/-- Discovery on the run (C9): the requester `u` (the owner of `e₀⁺`) holds one end of the
    new channel, and `P` (the owner of `e₁⁻`) the other. -/
theorem discovered :
    ∃ creq cq, ownerOf k5.M e0n.dual = some creq ∧ ownerOf k5.M e1p.dual = some cq ∧
      f ∉ k5.M.1.L ∧ ownerOf k6.M fp = some creq ∧ ownerOf k6.M fn = some cq :=
  c_discovery step12 (by simp [connectSteps, Canonical, lallocName, f])

theorem discovered_u_P : ownerOf k6.M fp = some 0 ∧ ownerOf k6.M fn = some 2 := by decide

/-! ## 5. `u` asks `P` for two executors -/

def s13 : S := { s12 with right := setAt s12.right creU none }

theorem step13 : CStepL ℓ M0 s12 (.release creU 0 2) s13 :=
  .other (DStepL.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛU5 : LView E D := observe k6 0
def s14 : S :=
  { s13 with right := setAt s13.right creU (some ⟨0, 4, 0, ΛU5, 6⟩),
             issued := fun y => s13.issued y ∨ y = 4 }

theorem step14 : CStepL ℓ M0 s13 (.acquire creU 0 4) s14 :=
  .other (DStepL.acquire (a := 0) rfl (by decide) (exec_of (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

def mU3 : D := mk [.make 1, .make 2]
def lwU4 : List (LStep E D) := [.comp (mk [.user] + mU3), .write fp (mk [.user]) mU3]
def ΛU6a : LView E D := { ΛU5 with priv := mk [.user] + mU3 }
def ΛU6 : LView E D :=
  { ΛU6a with priv := mk [.user], inc := setAt ΛU6a.inc fp.dual (ΛU6a.inc fp.dual + mU3) }
def tU4 : List (TStep Nat E D) := [.comp 0 (mk [.user] + mU3), .write fp (mk [.user]) mU3]
def k7 : EState Nat E D := ⟨applyPath k6.M tU4, k6.J ++ [⟨k6.η, creU, tU4, none⟩], k6.η⟩
def s15 : S := { s14 with k := k7, right := setAt s14.right creU (some ⟨0, 4, 1, ΛU6, 6⟩) }

theorem userU4 : UserStep ΛU5 lwU4 := UserStep.send fp mU3

theorem lexecU4 : LExecN ℓ 0 ΛU5 lwU4 (some ΛU6) :=
  ⟨⟨by simp [lwU4], trivial, ⟨(by decide : ownerOf k6.M fp = some 0), rfl⟩, rfl⟩,
    fun h => by simp [lwU4] at h⟩

theorem execU4 : Exec ℓ k6.M 0 tU4 (applyPath k6.M tU4) :=
  ⟨by simp [tU4], ⟨⟨mk [.user], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩,
    rfl⟩

theorem step15 : CStepL ℓ M0 s14 (.commit creU 0 4 0 lwU4) s15 :=
  CStepL.commit (a := 0) (ρ := id) (t := tU4) (r := some ΛU6) rfl (by decide) lexecU4
    ⟨⟨rfl, rfl, rfl⟩, execU4⟩ ⟨creU, execU4, by decide, rfl, rfl⟩ ⟨ΛU6, updR_id _, rfl⟩
    (by simp [tU4, PNames, allocName])

/-! ## 6. `P` provisions `a` and `b` for `u` -/

def ΛP0 : LView E D := observe k7 2
def s16 : S :=
  { s15 with right := setAt s15.right creP (some ⟨2, 5, 0, ΛP0, 7⟩),
             issued := fun y => s15.issued y ∨ y = 5 }

theorem step16 : CStepL ℓ M0 s15 (.acquire creP 2 5) s16 :=
  .other (DStepL.acquire (a := 2) rfl (by decide) (exec_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The names of `P`'s first provisioning commit, canonical for right `5`, number `0`. -/
def fA : E := .alloc 5 0 3
def eA : E := .alloc 5 0 4
def gA : E := .alloc 5 0 6
def va : D := mk [.dev 1]

def lwPa : List (LStep E D) :=
  provisionSteps fn (mk [.make 2]) (mk [.make 1]) (encP e1n + va) e1n fA .pos va eA .pos gA .pos
    (encP e1n)

abbrev Λa1 : LView E D :=
  { ΛP0 with priv := ΛP0.priv + mk [.make 1], inc := setAt ΛP0.inc fn (mk [.make 2]) }
abbrev Λa2 : LView E D := { Λa1 with priv := encP e1n + va }
abbrev Λa3 : LView E D :=
  { Λa2 with
    owned := fun r => (Λa2.owned r ∨ r = ⟨fA, .pos⟩) ∨
      (r = ⟨fA, Sign.pos.flip⟩ ∧ Λa2.owned e1n.dual),
    inc := setAt (setAt Λa2.inc ⟨fA, .pos⟩ 0) ⟨fA, Sign.pos.flip⟩ 0 }
abbrev Λa4 : LView E D :=
  { Λa3 with owned := fun r => Λa3.owned r ∨ r = ⟨eA, .pos⟩, inc := setAt Λa3.inc ⟨eA, .pos⟩ 0 }
abbrev Λa5 : LView E D :=
  { Λa4 with owned := fun r => Λa4.owned r ∧ (r ≠ ⟨fA, .pos⟩ ∨ Λa4.owned (⟨eA, .pos⟩ : Ref E).dual) }
abbrev Λa6 : LView E D :=
  { Λa5 with
    owned := fun r => (Λa5.owned r ∨ r = ⟨gA, .pos⟩) ∨
      (r = ⟨gA, Sign.pos.flip⟩ ∧ Λa5.owned (⟨eA, .pos⟩ : Ref E).dual),
    inc := setAt (setAt Λa5.inc ⟨gA, .pos⟩ 0) ⟨gA, Sign.pos.flip⟩ 0 }
abbrev Λa7 : LView E D :=
  { Λa6 with owned := fun r => Λa6.owned r ∧ (r ≠ ⟨gA, .pos⟩ ∨ Λa6.owned fn.dual) }
abbrev Λa8 : LView E D := { Λa7 with priv := encP e1n }

def tPa : List (TStep Nat E D) :=
  [.read fp (mk [.make 2]) (mk [.make 1]), .comp 2 (encP e1n + va), .dup 2 1 e1n fA .pos,
    .spawn 2 3 va eA .pos, .xfer ⟨fA, .pos⟩ ⟨eA, .pos⟩ 3, .dup 2 3 ⟨eA, .pos⟩ gA .pos,
    .xfer ⟨gA, .pos⟩ fn 0, .comp 2 (encP e1n)]
def k8 : EState Nat E D := ⟨applyPath k7.M tPa, k7.J ++ [⟨k7.η, creP, tPa, none⟩], k7.η⟩
def s17 : S := { s16 with k := k8, right := setAt s16.right creP (some ⟨2, 5, 1, Λa8, 7⟩) }

theorem provPa : ProvStep decP encP Prov id ΛP0 lwPa :=
  ProvStep.provision e1n e1n fn (mk [.make 2]) (mk [.make 1]) va fA eA gA .pos .pos .pos
    (by decide) ⟨1, rfl, rfl⟩

theorem lexecPa : LExecN ℓ 0 ΛP0 lwPa (some Λa8) := by
  refine ⟨⟨by simp [lwPa, provisionSteps], ⟨(by decide : ownerOf k7.M fn = some 2), by decide⟩,
    trivial, ⟨(by decide : ownerOf k7.M e1n = some 2), ?_⟩, ⟨⟨encP e1n, rfl⟩, ?_⟩,
    ⟨Or.inl (Or.inl (Or.inr rfl)), Or.inr rfl⟩, ⟨⟨Or.inr rfl, Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl
      (by decide : ownerOf k7.M fn = some 2))), Or.inl (by decide)⟩)⟩,
    trivial, rfl⟩, fun h => by simp [lwPa, provisionSteps] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

theorem execPa : Exec ℓ k7.M 2 tPa (applyPath k7.M tPa) :=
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

theorem step17 : CStepL ℓ M0 s16 (.commit creP 2 5 0 lwPa) s17 :=
  CStepL.commit (a := 2) (ρ := id) (t := tPa) (r := some Λa8) rfl (by decide) lexecPa
    ⟨⟨rfl, rfl, 1, fA, rfl, 3, eA, rfl, 3, rfl, 3, gA, rfl, 0, rfl, rfl, setAt3.symm⟩, execPa⟩
    ⟨creP, execPa, by decide, rfl, rfl⟩ ⟨Λa8, updR_id _, rfl⟩
    (by simp [tPa, PNames, allocName, fA, eA, gA])

/-- Provisioning and access on the run, for the actual requester `u`: `a` exists with the
    data `P` chose; `u` holds an end of a new channel to `a`; `a` holds an end of a new
    channel whose other end Root owns; `P` keeps its end of `a`'s channel. -/
theorem provisioned_a :
    (ids M0 k8.J).exec 3 = some creA ∧ k8.M.2.lookup 3 = some va ∧
      ownerOf k8.M ⟨gA, .pos⟩ = some 0 ∧ ownerOf k8.M ⟨gA, .neg⟩ = some 3 ∧
      ownerOf k8.M ⟨fA, .pos⟩ = some 3 ∧ ownerOf k8.M ⟨fA, .neg⟩ = some 1 ∧
      ownerOf k8.M ⟨eA, .pos⟩ = some 2 ∧ ownerOf k8.M ⟨eA, .neg⟩ = some 3 := by decide

def s18 : S := { s17 with right := setAt s17.right creP none }

theorem step18 : CStepL ℓ M0 s17 (.release creP 2 5) s18 :=
  .other (DStepL.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛP1 : LView E D := observe k8 2
def s19 : S :=
  { s18 with right := setAt s18.right creP (some ⟨2, 6, 0, ΛP1, 8⟩),
             issued := fun y => s18.issued y ∨ y = 6 }

theorem step19 : CStepL ℓ M0 s18 (.acquire creP 2 6) s19 :=
  .other (DStepL.acquire (a := 2) rfl (by decide) (exec_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The names of `P`'s second provisioning commit, canonical for right `6`, number `0`. -/
def fB : E := .alloc 6 0 3
def eB : E := .alloc 6 0 4
def gB : E := .alloc 6 0 6
def vb : D := mk [.dev 2]

def lwPb : List (LStep E D) :=
  provisionSteps fn 0 (mk [.make 2]) (encP e1n + vb) e1n fB .pos vb eB .pos gB .pos (encP e1n)

abbrev Λb1 : LView E D :=
  { ΛP1 with priv := ΛP1.priv + mk [.make 2], inc := setAt ΛP1.inc fn 0 }
abbrev Λb2 : LView E D := { Λb1 with priv := encP e1n + vb }
abbrev Λb3 : LView E D :=
  { Λb2 with
    owned := fun r => (Λb2.owned r ∨ r = ⟨fB, .pos⟩) ∨
      (r = ⟨fB, Sign.pos.flip⟩ ∧ Λb2.owned e1n.dual),
    inc := setAt (setAt Λb2.inc ⟨fB, .pos⟩ 0) ⟨fB, Sign.pos.flip⟩ 0 }
abbrev Λb4 : LView E D :=
  { Λb3 with owned := fun r => Λb3.owned r ∨ r = ⟨eB, .pos⟩, inc := setAt Λb3.inc ⟨eB, .pos⟩ 0 }
abbrev Λb5 : LView E D :=
  { Λb4 with owned := fun r => Λb4.owned r ∧ (r ≠ ⟨fB, .pos⟩ ∨ Λb4.owned (⟨eB, .pos⟩ : Ref E).dual) }
abbrev Λb6 : LView E D :=
  { Λb5 with
    owned := fun r => (Λb5.owned r ∨ r = ⟨gB, .pos⟩) ∨
      (r = ⟨gB, Sign.pos.flip⟩ ∧ Λb5.owned (⟨eB, .pos⟩ : Ref E).dual),
    inc := setAt (setAt Λb5.inc ⟨gB, .pos⟩ 0) ⟨gB, Sign.pos.flip⟩ 0 }
abbrev Λb7 : LView E D :=
  { Λb6 with owned := fun r => Λb6.owned r ∧ (r ≠ ⟨gB, .pos⟩ ∨ Λb6.owned fn.dual) }
abbrev Λb8 : LView E D := { Λb7 with priv := encP e1n }

def tPb : List (TStep Nat E D) :=
  [.read fp 0 (mk [.make 2]), .comp 2 (encP e1n + vb), .dup 2 1 e1n fB .pos,
    .spawn 2 4 vb eB .pos, .xfer ⟨fB, .pos⟩ ⟨eB, .pos⟩ 4, .dup 2 4 ⟨eB, .pos⟩ gB .pos,
    .xfer ⟨gB, .pos⟩ fn 0, .comp 2 (encP e1n)]
def k9 : EState Nat E D := ⟨applyPath k8.M tPb, k8.J ++ [⟨k8.η, creP, tPb, none⟩], k8.η⟩
def s20 : S := { s19 with k := k9, right := setAt s19.right creP (some ⟨2, 6, 1, Λb8, 8⟩) }

theorem provPb : ProvStep decP encP Prov id ΛP1 lwPb :=
  ProvStep.provision e1n e1n fn 0 (mk [.make 2]) vb fB eB gB .pos .pos .pos (by decide)
    ⟨2, rfl, rfl⟩

theorem lexecPb : LExecN ℓ 0 ΛP1 lwPb (some Λb8) := by
  refine ⟨⟨by simp [lwPb, provisionSteps], ⟨(by decide : ownerOf k8.M fn = some 2), by decide⟩,
    trivial, ⟨(by decide : ownerOf k8.M e1n = some 2), ?_⟩, ⟨⟨encP e1n, rfl⟩, ?_⟩,
    ⟨Or.inl (Or.inl (Or.inr rfl)), Or.inr rfl⟩, ⟨⟨Or.inr rfl, Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl
      (by decide : ownerOf k8.M fn = some 2))), Or.inl (by decide)⟩)⟩,
    trivial, rfl⟩, fun h => by simp [lwPb, provisionSteps] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP1, observe] at h <;> revert h <;> decide

theorem execPb : Exec ℓ k8.M 2 tPb (applyPath k8.M tPb) :=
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

theorem step20 : CStepL ℓ M0 s19 (.commit creP 2 6 0 lwPb) s20 :=
  CStepL.commit (a := 2) (ρ := id) (t := tPb) (r := some Λb8) rfl (by decide) lexecPb
    ⟨⟨rfl, rfl, 1, fB, rfl, 4, eB, rfl, 4, rfl, 4, gB, rfl, 0, rfl, rfl, setAt3b.symm⟩, execPb⟩
    ⟨creP, execPb, by decide, rfl, rfl⟩ ⟨Λb8, updR_id _, rfl⟩
    (by simp [tPb, PNames, allocName, fB, eB, gB])

theorem provisioned_b :
    (ids M0 k9.J).exec 4 = some creB ∧ k9.M.2.lookup 4 = some vb ∧
      ownerOf k9.M ⟨gB, .pos⟩ = some 0 ∧ ownerOf k9.M ⟨gB, .neg⟩ = some 4 ∧
      ownerOf k9.M ⟨fB, .pos⟩ = some 4 ∧ ownerOf k9.M ⟨fB, .neg⟩ = some 1 := by decide

end Entelia.Core.Run
