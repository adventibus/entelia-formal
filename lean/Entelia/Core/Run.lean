/-
  Entelia-Core — A concrete Core run (stage C-L4, `spec/core.md` C10)

  `U = X = W = ℕ`, `E₀ = ℕ`, channel names `CName ℕ ℕ`, data and payloads the free monoid
  `Msgs Msg` (C2), `ℓ_Core` unrestricted. The initial configuration `M₀ = {u, r}` (C5): the
  user executor `u = 0` with data `{user}`, Root `r = 1` with data `{root []}` (an empty
  registry), and one channel `e₀ = init 0`, `e₀⁺` owned by `u` and `e₀⁻` by `r`.

  The run, every step a Core step:
  1. Worker `0` acquires `u` and commits external input: a request `req` written on `e₀⁺`.
  2. Worker `1` acquires `r`; its view holds `req` on `e₀⁻` (interaction). Root reads it and
     replies `resp` on `e₀⁻`.
  3. `u`'s right does not show the reply. Worker `0` releases it and acquires a new right,
     whose view holds `resp`; `u` reads it.
  4. `u`'s right is revoked (a Worker fault); a new right is acquired as usual.
  5. Root creates and registers a provider `P` in one commit (`RegStep.create`): `P`'s data
     names its registry connection `e₁⁻` by the canonical name, which is its actual name.
  6. `P` provisions `a` (`provisionSteps`): Root gets an end of a channel to `a`, and `a` an
     access channel to Root. `P` releases, acquires a new right, and provisions `b`.
  7. Root unregisters `P`; Root still owns `e₁⁺`.
  8. `P` hands its endpoints back over `e₁` (`ProvStep.handback`), releases, acquires a new
     right whose view is closed (empty), and ends (`ProvStep.stop`). Its right ends with it;
     a commit from its earlier Worker is refused. `a` and `b` continue.
  9. `a` writes to Root over its access channel. `b` does not conform: it overwrites its
     data with a message no type decodes.
  10. Root creates and registers a new provider. Root's Worker fails (its right is revoked).
  11. A restore to the journal prefix after both provisioning commits: executors, channels
     and registry agree.
  Registration consistency holds in every state of the run (`registration_run`), with
  entries (`registration_end`); nothing is required of `u`, `P`, `a` or `b`.
-/

import Entelia.Core.Programs

namespace Entelia.Core.Run

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.Core

/-- Messages: the states of the programs, and the messages they exchange. -/
inductive Msg where
  | user
  | req
  | resp
  | root (es : List (Nat × Ref (CName Nat Nat)))
  | prov (q : Ref (CName Nat Nat))
  | child (k : Nat)
  deriving DecidableEq

abbrev E := CName Nat Nat
abbrev D := Msgs Msg
abbrev S := DState Nat Nat Nat E D

/-- `ℓ_Core`: computation is unrestricted. -/
def ℓ (_ _ : D) : Prop := True

def mk (l : List Msg) : D := Msgs.mk l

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

/-! ### Initial validity and executability -/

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

/-! ### 1. `u` commits external input: a request on `e₀⁺` -/

def ΛU0 : LView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creU (some ⟨0, 0, 0, ΛU0, 0⟩),
            issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CStepL ℓ M0 s0 (.acquire creU 0 0) s1 :=
  .other (DStepL.acquire (a := 0) rfl (by decide) executable_init.1 (fun h => h))
    (fun _ _ _ _ _ h => by cases h)

def lwU1 : List (LStep E D) := [.comp (mk [.user, .req]), .write e0p (mk [.user]) (mk [.req])]
def ΛU1a : LView E D := { ΛU0 with priv := mk [.user, .req] }
def ΛU1 : LView E D :=
  { ΛU1a with priv := mk [.user], inc := setAt ΛU1a.inc e0p.dual (ΛU1a.inc e0p.dual + mk [.req]) }
def tU1 : List (TStep Nat E D) := [.comp 0 (mk [.user, .req]), .write e0p (mk [.user]) (mk [.req])]
def k1 : EState Nat E D := ⟨applyPath k0.M tU1, k0.J ++ [⟨k0.η, creU, tU1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creU (some ⟨0, 0, 1, ΛU1, 0⟩) }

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

/-! ### 2. Root sees the request and replies -/

def ΛR0 : LView E D := observe k1 1
def s3 : S :=
  { s2 with right := setAt s2.right creR (some ⟨1, 1, 0, ΛR0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 1 }

theorem step3 : CStepL ℓ M0 s2 (.acquire creR 1 1) s3 :=
  .other (DStepL.acquire (a := 1) rfl (by decide) (exec_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: a request committed by `u` on `e₀` is in the view of a right of `r`
    acquired after that commit. -/
theorem interaction_req : ΛR0.inc e0n = mk [.req] := by decide

/-- Root's state: the registry, empty. -/
def decR (d : D) : Option (List (Nat × Ref E)) :=
  match Msgs.theOnly d with
  | some (.root es) => some es
  | _ => none

def encR (es : List (Nat × Ref E)) : D := mk [.root es]

theorem decR_encR (es : List (Nat × Ref E)) : decR (encR es) = some es := rfl

def lwR1 : List (LStep E D) :=
  [.read e0n 0 (mk [.req]), .comp (encR [] + mk [.resp]), .write e0n (encR []) (mk [.resp])]
def ΛR1a : LView E D := { ΛR0 with priv := ΛR0.priv + mk [.req], inc := setAt ΛR0.inc e0n 0 }
def ΛR1b : LView E D := { ΛR1a with priv := encR [] + mk [.resp] }
def ΛR1 : LView E D :=
  { ΛR1b with priv := encR [], inc := setAt ΛR1b.inc e0n.dual (ΛR1b.inc e0n.dual + mk [.resp]) }
def tR1 : List (TStep Nat E D) :=
  [.read e0p 0 (mk [.req]), .comp 1 (encR [] + mk [.resp]), .write e0n (encR []) (mk [.resp])]
def k2 : EState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem regR1 : RegStep decR encR ΛR0 lwR1 :=
  RegStep.reply [] e0n 0 (mk [.req]) (mk [.resp]) (by decide)

theorem lexecR1 : LExecN ℓ 0 ΛR0 lwR1 (some ΛR1) :=
  ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k1.M e0n = some 1), rfl⟩, rfl⟩, fun h => by simp [lwR1] at h⟩

theorem execR1 : Exec ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, mk [.root []], by decide⟩, by decide,
    ⟨mk [.root [], .req], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step4 : CStepL ℓ M0 s3 (.commit creR 1 1 0 lwR1) s4 :=
  CStepL.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) lexecR1
    ⟨⟨rfl, rfl, rfl, rfl⟩, execR1⟩ ⟨creR, execR1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩
    (by simp [tR1, PNames, allocName])

/-! ### 3. `u` releases and reacquires to see the reply -/

/-- The reply is on `e₀⁻`, and `u`'s held right does not show it (D-V2). -/
theorem reply_hidden :
    payloadOf k2.M e0n = some (mk [.resp]) ∧ ΛU1.inc e0p = 0 := ⟨by decide, by decide⟩

def s5 : S := { s4 with right := setAt s4.right creU none }

theorem step5 : CStepL ℓ M0 s4 (.release creU 0 0) s5 :=
  .other (DStepL.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛU2 : LView E D := observe k2 0
def s6 : S :=
  { s5 with right := setAt s5.right creU (some ⟨0, 2, 0, ΛU2, 2⟩),
            issued := fun y => s5.issued y ∨ y = 2 }

theorem step6 : CStepL ℓ M0 s5 (.acquire creU 0 2) s6 :=
  .other (DStepL.acquire (a := 0) rfl (by decide) (exec_of (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: the reply committed by `r` is in the view of a right of `u` acquired after
    that commit. -/
theorem interaction_resp : ΛU2.inc e0p = mk [.resp] := by decide

def lwU2 : List (LStep E D) := [.read e0p 0 (mk [.resp]), .comp (mk [.user])]
def ΛU2a : LView E D := { ΛU2 with priv := ΛU2.priv + mk [.resp], inc := setAt ΛU2.inc e0p 0 }
def ΛU3 : LView E D := { ΛU2a with priv := mk [.user] }
def tU2 : List (TStep Nat E D) := [.read e0n 0 (mk [.resp]), .comp 0 (mk [.user])]
def k3 : EState Nat E D := ⟨applyPath k2.M tU2, k2.J ++ [⟨k2.η, creU, tU2, none⟩], k2.η⟩
def s7 : S := { s6 with k := k3, right := setAt s6.right creU (some ⟨0, 2, 1, ΛU3, 2⟩) }

theorem lexecU2 : LExecN ℓ 0 ΛU2 lwU2 (some ΛU3) :=
  ⟨⟨by simp [lwU2], ⟨(by decide : ownerOf k2.M e0p = some 0), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwU2] at h⟩

theorem execU2 : Exec ℓ k2.M 0 tU2 (applyPath k2.M tU2) :=
  ⟨by simp [tU2], ⟨⟨by decide, by decide, mk [.user], by decide⟩, by decide,
    ⟨mk [.user, .resp], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step7 : CStepL ℓ M0 s6 (.commit creU 0 2 0 lwU2) s7 :=
  CStepL.commit (a := 0) (ρ := id) (t := tU2) (r := some ΛU3) rfl (by decide) lexecU2
    ⟨⟨rfl, rfl, rfl⟩, execU2⟩ ⟨creU, execU2, by decide, rfl, rfl⟩ ⟨ΛU3, updR_id _, rfl⟩
    (by simp [tU2, PNames, allocName])

/-! ### 4. A Worker fault: `u`'s right is revoked, and a new one acquired -/

def s8 : S := { s7 with right := setAt s7.right creU none }

theorem step8 : CStepL ℓ M0 s7 (.revoke creU) s8 :=
  .other DStepL.revoke (fun _ _ _ _ _ h => by cases h)

def s9 : S :=
  { s8 with right := setAt s8.right creU (some ⟨0, 3, 0, observe k3 0, 3⟩),
            issued := fun y => s8.issued y ∨ y = 3 }

theorem step9 : CStepL ℓ M0 s8 (.acquire creU 0 3) s9 :=
  .other (DStepL.acquire (a := 0) rfl (by decide) (exec_of (cre := creU) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-! ### 5. Root creates and registers a provider `P` in one commit -/

/-- The new channel: its local name is the canonical `(1, 1, 2)` (right `1`, number `1`,
    step `2`), and so is its actual name (C3.1, G4). -/
def e1 : E := .alloc 1 1 2
def e1p : Ref E := ⟨e1, .pos⟩
def e1n : Ref E := ⟨e1, .neg⟩
def nP : Nat := 7

def lwR2 : List (LStep E D) :=
  [.comp (encR [] + mk [.prov e1n]), .spawn (mk [.prov e1n]) e1 .pos, .comp (encR [(nP, e1p)])]
def ΛR2a : LView E D := { ΛR1 with priv := encR [] + mk [.prov e1n] }
def ΛR2b : LView E D :=
  { ΛR2a with owned := fun r => ΛR2a.owned r ∨ r = e1p, inc := setAt ΛR2a.inc e1p 0 }
def ΛR2 : LView E D := { ΛR2b with priv := encR [(nP, e1p)] }
def tR2 : List (TStep Nat E D) :=
  [.comp 1 (encR [] + mk [.prov e1n]), .spawn 1 2 (mk [.prov e1n]) e1 .pos,
    .comp 1 (encR [(nP, e1p)])]
def k4 : EState Nat E D := ⟨applyPath k3.M tR2, k3.J ++ [⟨k3.η, creR, tR2, none⟩], k3.η⟩
def s10 : S := { s9 with k := k4, right := setAt s9.right creR (some ⟨1, 1, 2, ΛR2, 1⟩) }

theorem regR2 : RegStep decR encR ΛR1 lwR2 :=
  RegStep.create [] nP _ (mk [.prov e1n]) e1 .pos rfl

theorem fresh_e1 : ¬ ΛR2a.names e1 := by
  rintro ⟨s, h⟩
  cases s
  · exact absurd h (by decide : ¬ ownerOf k1.M e1p = some 1)
  · exact absurd h (by decide : ¬ ownerOf k1.M e1n = some 1)

theorem lexecR2 : LExecN ℓ 1 ΛR1 lwR2 (some ΛR2) :=
  ⟨⟨by simp [lwR2], trivial, ⟨⟨encR [], rfl⟩, fresh_e1⟩, trivial, rfl⟩,
    fun h => by simp [lwR2] at h⟩

theorem execR2 : Exec ℓ k3.M 1 tR2 (applyPath k3.M tR2) :=
  ⟨by simp [tR2], ⟨⟨encR [], by decide, trivial⟩, rfl,
    ⟨encR [], by decide, by decide, by decide⟩, rfl,
    ⟨encR [] + mk [.prov e1n], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CStepL ℓ M0 s9 (.commit creR 1 1 1 lwR2) s10 :=
  CStepL.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR2) rfl (by decide) lexecR2
    ⟨⟨rfl, 2, e1, rfl, rfl, (setAt_id_self e1).symm⟩, execR2⟩ ⟨creR, execR2, by decide, rfl, rfl⟩
    ⟨ΛR2, updR_id _, rfl⟩ (by simp [tR2, PNames, allocName, e1])

/-- `P`, the executor `2`, created by Root's record `4` at step `2`. -/
def creP : Cre Nat := .alloc 0 4 2

/-- `P` exists with the data Root chose, which names its registry connection `e₁⁻` by its
    actual name; Root owns `e₁⁺` and has registered it. -/
theorem created_P :
    (ids M0 k4.J).exec 2 = some creP ∧ k4.M.2.lookup 2 = some (mk [.prov e1n]) ∧
      ownerOf k4.M e1p = some 1 ∧ ownerOf k4.M e1n = some 2 ∧
      k4.M.2.lookup 1 = some (encR [(nP, e1p)]) := by decide

/-! ### 6. `P` provisions a child `a` with an access channel to Root -/

def ΛP0 : LView E D := observe k4 2
def s11 : S :=
  { s10 with right := setAt s10.right creP (some ⟨4, 4, 0, ΛP0, 4⟩),
             issued := fun y => s10.issued y ∨ y = 4 }

theorem step11 : CStepL ℓ M0 s10 (.acquire creP 4 4) s11 :=
  .other (DStepL.acquire (a := 2) rfl (by decide) (exec_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The provider's state: its registry connection. -/
def decP (d : D) : Option (Ref E) :=
  match Msgs.theOnly d with
  | some (.prov q) => some q
  | _ => none

def encP (q : Ref E) : D := mk [.prov q]

/-- The names of `P`'s first provisioning commit, canonical for right `4`, number `0`. -/
def fA : E := .alloc 4 0 3
def eA : E := .alloc 4 0 4
def gA : E := .alloc 4 0 6
def va : D := mk [.child 1]

def lwPa : List (LStep E D) := provisionSteps e1n 0 0 (encP e1n + va) e1n fA .pos va eA .pos gA .pos (encP e1n)

abbrev Λa1 : LView E D := { ΛP0 with priv := ΛP0.priv + 0, inc := setAt ΛP0.inc e1n 0 }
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
  { Λa6 with owned := fun r => Λa6.owned r ∧ (r ≠ ⟨gA, .pos⟩ ∨ Λa6.owned e1n.dual) }
abbrev Λa8 : LView E D := { Λa7 with priv := encP e1n }

def tPa : List (TStep Nat E D) :=
  [.read e1p 0 0, .comp 2 (encP e1n + va), .dup 2 1 e1n fA .pos, .spawn 2 3 va eA .pos,
    .xfer ⟨fA, .pos⟩ ⟨eA, .pos⟩ 3, .dup 2 3 ⟨eA, .pos⟩ gA .pos, .xfer ⟨gA, .pos⟩ e1n 1,
    .comp 2 (encP e1n)]
def k5 : EState Nat E D := ⟨applyPath k4.M tPa, k4.J ++ [⟨k4.η, creP, tPa, none⟩], k4.η⟩
def s12 : S := { s11 with k := k5, right := setAt s11.right creP (some ⟨4, 4, 1, Λa8, 4⟩) }

theorem provPa : ProvStep decP encP (fun _ _ _ => True) id ΛP0 lwPa :=
  ProvStep.provision e1n e1n e1n 0 0 va fA eA gA .pos .pos .pos (by decide) trivial

theorem lexecPa : LExecN ℓ 0 ΛP0 lwPa (some Λa8) := by
  refine ⟨⟨by simp [lwPa, provisionSteps], ⟨(by decide : ownerOf k4.M e1n = some 2), by decide⟩,
    trivial, ⟨(by decide : ownerOf k4.M e1n = some 2), ?_⟩, ⟨⟨encP e1n, rfl⟩, ?_⟩,
    ⟨Or.inl (Or.inl (Or.inr rfl)), Or.inr rfl⟩, ⟨⟨Or.inr rfl, Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl
      (by decide : ownerOf k4.M e1n = some 2))), Or.inl (by decide)⟩)⟩,
    trivial, rfl⟩, fun h => by simp [lwPa, provisionSteps] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

theorem execPa : Exec ℓ k4.M 2 tPa (applyPath k4.M tPa) :=
  ⟨by simp [tPa], ⟨⟨by decide, by decide, mk [.prov e1n], by decide⟩, by decide,
    ⟨mk [.prov e1n] + 0, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨encP e1n, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨encP e1n + va, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem setAt3 : setAt (setAt (setAt id fA fA) eA eA) gA gA = id := by
  rw [setAt_id_self, setAt_id_self, setAt_id_self]

theorem step12 : CStepL ℓ M0 s11 (.commit creP 4 4 0 lwPa) s12 :=
  CStepL.commit (a := 2) (ρ := id) (t := tPa) (r := some Λa8) rfl (by decide) lexecPa
    ⟨⟨rfl, rfl, 1, fA, rfl, 3, eA, rfl, 3, rfl, 3, gA, rfl, 1, rfl, rfl, setAt3.symm⟩, execPa⟩
    ⟨creP, execPa, by decide, rfl, rfl⟩ ⟨Λa8, updR_id _, rfl⟩
    (by simp [tPa, PNames, allocName, fA, eA, gA])

/-- `a`, the executor `3`, created by `P`'s record `5` at step `4`. -/
def creA : Cre Nat := .alloc 0 5 4

/-- Provisioning and access on the run (C9): `a` exists with the data `P` chose; Root holds
    an end of a new channel to `a`; `a` holds an end of a new channel whose other end Root
    owns; `P` keeps its end of `a`'s channel. -/
theorem provisioned_a :
    (ids M0 k5.J).exec 3 = some creA ∧ k5.M.2.lookup 3 = some va ∧
      ownerOf k5.M ⟨gA, .pos⟩ = some 1 ∧ ownerOf k5.M ⟨gA, .neg⟩ = some 3 ∧
      ownerOf k5.M ⟨fA, .pos⟩ = some 3 ∧ ownerOf k5.M ⟨fA, .neg⟩ = some 1 ∧
      ownerOf k5.M ⟨eA, .pos⟩ = some 2 ∧ ownerOf k5.M ⟨eA, .neg⟩ = some 3 := by decide

/-! ### 7. `P` releases, acquires a new right, and provisions `b` -/

def s13 : S := { s12 with right := setAt s12.right creP none }

theorem step13 : CStepL ℓ M0 s12 (.release creP 4 4) s13 :=
  .other (DStepL.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛP1 : LView E D := observe k5 2
def s14 : S :=
  { s13 with right := setAt s13.right creP (some ⟨5, 5, 0, ΛP1, 5⟩),
             issued := fun y => s13.issued y ∨ y = 5 }

theorem step14 : CStepL ℓ M0 s13 (.acquire creP 5 5) s14 :=
  .other (DStepL.acquire (a := 2) rfl (by decide) (exec_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The names of `P`'s second provisioning commit, canonical for right `5`, number `0`. -/
def fB : E := .alloc 5 0 3
def eB : E := .alloc 5 0 4
def gB : E := .alloc 5 0 6
def vb : D := mk [.child 2]

def lwPb : List (LStep E D) := provisionSteps e1n 0 0 (encP e1n + vb) e1n fB .pos vb eB .pos gB .pos (encP e1n)

abbrev Λb1 : LView E D := { ΛP1 with priv := ΛP1.priv + 0, inc := setAt ΛP1.inc e1n 0 }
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
  { Λb6 with owned := fun r => Λb6.owned r ∧ (r ≠ ⟨gB, .pos⟩ ∨ Λb6.owned e1n.dual) }
abbrev Λb8 : LView E D := { Λb7 with priv := encP e1n }

def tPb : List (TStep Nat E D) :=
  [.read e1p 0 0, .comp 2 (encP e1n + vb), .dup 2 1 e1n fB .pos, .spawn 2 4 vb eB .pos,
    .xfer ⟨fB, .pos⟩ ⟨eB, .pos⟩ 4, .dup 2 4 ⟨eB, .pos⟩ gB .pos, .xfer ⟨gB, .pos⟩ e1n 1,
    .comp 2 (encP e1n)]
def k6 : EState Nat E D := ⟨applyPath k5.M tPb, k5.J ++ [⟨k5.η, creP, tPb, none⟩], k5.η⟩
def s15 : S := { s14 with k := k6, right := setAt s14.right creP (some ⟨5, 5, 1, Λb8, 5⟩) }

theorem provPb : ProvStep decP encP (fun _ _ _ => True) id ΛP1 lwPb :=
  ProvStep.provision e1n e1n e1n 0 0 vb fB eB gB .pos .pos .pos (by decide) trivial

theorem lexecPb : LExecN ℓ 0 ΛP1 lwPb (some Λb8) := by
  refine ⟨⟨by simp [lwPb, provisionSteps], ⟨(by decide : ownerOf k5.M e1n = some 2), by decide⟩,
    trivial, ⟨(by decide : ownerOf k5.M e1n = some 2), ?_⟩, ⟨⟨encP e1n, rfl⟩, ?_⟩,
    ⟨Or.inl (Or.inl (Or.inr rfl)), Or.inr rfl⟩, ⟨⟨Or.inr rfl, Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl
      (by decide : ownerOf k5.M e1n = some 2))), Or.inl (by decide)⟩)⟩,
    trivial, rfl⟩, fun h => by simp [lwPb, provisionSteps] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP1, observe] at h <;> revert h <;> decide

theorem execPb : Exec ℓ k5.M 2 tPb (applyPath k5.M tPb) :=
  ⟨by simp [tPb], ⟨⟨by decide, by decide, mk [.prov e1n], by decide⟩, by decide,
    ⟨mk [.prov e1n] + 0, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨encP e1n, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨encP e1n + vb, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem setAt3b : setAt (setAt (setAt id fB fB) eB eB) gB gB = id := by
  rw [setAt_id_self, setAt_id_self, setAt_id_self]

theorem step15 : CStepL ℓ M0 s14 (.commit creP 5 5 0 lwPb) s15 :=
  CStepL.commit (a := 2) (ρ := id) (t := tPb) (r := some Λb8) rfl (by decide) lexecPb
    ⟨⟨rfl, rfl, 1, fB, rfl, 4, eB, rfl, 4, rfl, 4, gB, rfl, 1, rfl, rfl, setAt3b.symm⟩, execPb⟩
    ⟨creP, execPb, by decide, rfl, rfl⟩ ⟨Λb8, updR_id _, rfl⟩
    (by simp [tPb, PNames, allocName, fB, eB, gB])

/-- `b`, the executor `4`, created by `P`'s record `6` at step `4`. -/
def creB : Cre Nat := .alloc 0 6 4

theorem provisioned_b :
    (ids M0 k6.J).exec 4 = some creB ∧ k6.M.2.lookup 4 = some vb ∧
      ownerOf k6.M ⟨gB, .pos⟩ = some 1 ∧ ownerOf k6.M ⟨gB, .neg⟩ = some 4 ∧
      ownerOf k6.M ⟨fB, .pos⟩ = some 4 ∧ ownerOf k6.M ⟨fB, .neg⟩ = some 1 := by decide

/-! ### 8. Root unregisters `P`; the endpoint stays Root's -/

def lwR3 : List (LStep E D) := [.comp (encR [])]
def ΛR3 : LView E D := { ΛR2 with priv := encR [] }
def tR3 : List (TStep Nat E D) := [.comp 1 (encR [])]
def k7 : EState Nat E D := ⟨applyPath k6.M tR3, k6.J ++ [⟨k6.η, creR, tR3, none⟩], k6.η⟩
def s16 : S := { s15 with k := k7, right := setAt s15.right creR (some ⟨1, 1, 3, ΛR3, 1⟩) }

theorem regR3 : RegStep decR encR ΛR2 lwR3 :=
  RegStep.unregister [(nP, e1p)] [] rfl (fun _ h => absurd h List.not_mem_nil)

theorem lexecR3 : LExecN ℓ 2 ΛR2 lwR3 (some ΛR3) :=
  ⟨⟨by simp [lwR3], trivial, rfl⟩, fun h => by simp [lwR3] at h⟩

theorem execR3 : Exec ℓ k6.M 1 tR3 (applyPath k6.M tR3) :=
  ⟨by simp [tR3], ⟨⟨encR [(nP, e1p)], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step16 : CStepL ℓ M0 s15 (.commit creR 1 1 2 lwR3) s16 :=
  CStepL.commit (a := 1) (ρ := id) (t := tR3) (r := some ΛR3) rfl (by decide) lexecR3
    ⟨⟨rfl, rfl⟩, execR3⟩ ⟨creR, execR3, by decide, rfl, rfl⟩ ⟨ΛR3, updR_id _, rfl⟩
    (by simp [tR3, PNames, allocName])

/-- Unregistering is not ending: the registry is empty, and Root still owns `e₁⁺`. -/
theorem unregistered : k7.M.2.lookup 1 = some (encR []) ∧ ownerOf k7.M e1p = some 1 ∧
    ownerOf k7.M e1n = some 2 := by decide

/-! ### 9. `P` hands its endpoints back over its registry connection -/

def s17 : S := { s16 with right := setAt s16.right creP none }

theorem step17 : CStepL ℓ M0 s16 (.release creP 5 5) s17 :=
  .other (DStepL.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛP2 : LView E D := observe k7 2
def s18 : S :=
  { s17 with right := setAt s17.right creP (some ⟨6, 6, 0, ΛP2, 7⟩),
             issued := fun y => s17.issued y ∨ y = 6 }

theorem step18 : CStepL ℓ M0 s17 (.acquire creP 6 6) s18 :=
  .other (DStepL.acquire (a := 2) rfl (by decide) (exec_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

def lwP3 : List (LStep E D) := [.xfer ⟨eA, .pos⟩ e1n, .xfer ⟨eB, .pos⟩ e1n, .xfer e1n e1n]
abbrev Λh1 : LView E D :=
  { ΛP2 with owned := fun r => ΛP2.owned r ∧ (r ≠ ⟨eA, .pos⟩ ∨ ΛP2.owned e1n.dual) }
abbrev Λh2 : LView E D :=
  { Λh1 with owned := fun r => Λh1.owned r ∧ (r ≠ ⟨eB, .pos⟩ ∨ Λh1.owned e1n.dual) }
abbrev Λh3 : LView E D :=
  { Λh2 with owned := fun r => Λh2.owned r ∧ (r ≠ e1n ∨ Λh2.owned e1n.dual) }
def tP3 : List (TStep Nat E D) := [.xfer ⟨eA, .pos⟩ e1n 1, .xfer ⟨eB, .pos⟩ e1n 1, .xfer e1n e1n 1]
def k8 : EState Nat E D := ⟨applyPath k7.M tP3, k7.J ++ [⟨k7.η, creP, tP3, none⟩], k7.η⟩
def s19 : S := { s18 with k := k8, right := setAt s18.right creP (some ⟨6, 6, 1, Λh3, 7⟩) }

theorem provP3 : ProvStep decP encP (fun _ _ _ => True) id ΛP2 lwP3 :=
  ProvStep.handback e1n [⟨eA, .pos⟩, ⟨eB, .pos⟩] (by decide)

theorem lexecP3 : LExecN ℓ 0 ΛP2 lwP3 (some Λh3) := by
  have hA : ΛP2.owned ⟨eA, .pos⟩ := (by decide : ownerOf k7.M ⟨eA, .pos⟩ = some 2)
  have hB : ΛP2.owned ⟨eB, .pos⟩ := (by decide : ownerOf k7.M ⟨eB, .pos⟩ = some 2)
  have h1 : ΛP2.owned e1n := (by decide : ownerOf k7.M e1n = some 2)
  exact ⟨⟨by simp [lwP3], ⟨hA, h1⟩, ⟨⟨hB, Or.inl (by decide)⟩, ⟨h1, Or.inl (by decide)⟩⟩,
    ⟨⟨⟨h1, Or.inl (by decide)⟩, Or.inl (by decide)⟩, ⟨⟨h1, Or.inl (by decide)⟩, Or.inl (by decide)⟩⟩,
    rfl⟩, fun h => by simp [lwP3] at h⟩

theorem execP3 : Exec ℓ k7.M 2 tP3 (applyPath k7.M tP3) :=
  ⟨by simp [tP3], ⟨⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step19 : CStepL ℓ M0 s18 (.commit creP 6 6 0 lwP3) s19 :=
  CStepL.commit (a := 2) (ρ := id) (t := tP3) (r := some Λh3) rfl (by decide) lexecP3
    ⟨⟨1, rfl, 1, rfl, 1, rfl, rfl⟩, execP3⟩ ⟨creP, execP3, by decide, rfl, rfl⟩
    ⟨Λh3, updR_id _, rfl⟩ (by simp [tP3, PNames, allocName])

/-- The channels at `k₈`. -/
theorem chan_k8 {c : E} (h : c ∈ k8.M.1.L) :
    c = e0 ∨ c = e1 ∨ c = fA ∨ c = eA ∨ c = gA ∨ c = fB ∨ c = eB ∨ c = gB := by
  have hk : k8.M = applyPath (applyPath (applyPath (applyPath (applyPath (applyPath (applyPath
      (applyPath k0.M tU1) tR1) tU2) tR2) tPa) tPb) tR3) tP3 := rfl
  rw [hk] at h
  simp only [tU1, tR1, tU2, tR2, tPa, tPb, tR3, tP3, applyPath, mem_L_apply] at h
  have h0 : c ∈ k0.M.1.L → c = e0 := fun h => by
    simpa [k0, init, M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h
  rcases h with h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (h0 h)

/-- After the handback, `P` owns no endpoint. -/
theorem none_P (r : Ref E) : ownerOf k8.M r ≠ some 2 := by
  intro h
  obtain ⟨c, sg⟩ := r
  have hc := chan_k8 (ownerOf_isSome.1 (by rw [h]; rfl))
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases sg <;> revert h <;> decide

/-- What `P` handed back is Root's; `a` and `b` keep their ends. -/
theorem handed_back :
    ownerOf k8.M e1n = some 1 ∧ ownerOf k8.M ⟨eA, .pos⟩ = some 1 ∧ ownerOf k8.M ⟨eB, .pos⟩ = some 1 ∧
      ownerOf k8.M ⟨eA, .neg⟩ = some 3 ∧ ownerOf k8.M ⟨eB, .neg⟩ = some 4 := by decide

/-! ### 10. `P` ends in a new activation, from a closed view -/

def s20 : S := { s19 with right := setAt s19.right creP none }

theorem step20 : CStepL ℓ M0 s19 (.release creP 6 6) s20 :=
  .other (DStepL.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛP3 : LView E D := observe k8 2
def s21 : S :=
  { s20 with right := setAt s20.right creP (some ⟨7, 7, 0, ΛP3, 8⟩),
             issued := fun y => s20.issued y ∨ y = 7 }

theorem step21 : CStepL ℓ M0 s20 (.acquire creP 7 7) s21 :=
  .other (DStepL.acquire (a := 2) rfl (by decide) (exec_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem closedP3 : Closed ΛP3 := fun p hp => absurd hp (none_P p)

def lwP4 : List (LStep E D) := [.term]
def tP4 : List (TStep Nat E D) := [.rede 2]
def k9 : EState Nat E D := ⟨applyPath k8.M tP4, k8.J ++ [⟨k8.η, creP, tP4, none⟩], k8.η⟩
def s22 : S := { s21 with k := k9, right := setAt s21.right creP none }

theorem provP4 : ProvStep decP encP (fun _ _ _ => True) id ΛP3 lwP4 :=
  ProvStep.stop e1n (by decide)

theorem lexecP4 : LExecN ℓ 0 ΛP3 lwP4 none :=
  ⟨⟨by simp [lwP4], fun r hr => none_P r hr, rfl, rfl⟩, fun _ => ⟨rfl, closedP3⟩⟩

theorem owns_none_P : k8.M.1.ownedRefs 2 = ∅ := by
  apply FinSet.ext
  intro p
  simp only [SharedState.mem_ownedRefs_iff, FinSet.not_mem_empty, iff_false]
  rintro ⟨hp, ho⟩
  exact none_P p (by rw [ownerOf_eq_some]; exact ⟨hp, ho⟩)

theorem execP4 : Exec ℓ k8.M 2 tP4 (applyPath k8.M tP4) :=
  ⟨by simp [tP4], ⟨⟨by decide, owns_none_P⟩, rfl, trivial⟩, rfl⟩

theorem step22 : CStepL ℓ M0 s21 (.commit creP 7 7 0 lwP4) s22 :=
  CStepL.commit (a := 2) (ρ := id) (t := tP4) (r := none) rfl (by decide) lexecP4
    ⟨⟨rfl, rfl⟩, execP4⟩ ⟨creP, execP4, by decide, rfl, rfl⟩ rfl
    (by simp [tP4, PNames, allocName])

/-- `P` has ended and its right with it; `a` and `b` continue, each with its access channel
    to Root. -/
theorem P_ended :
    k9.M.2.lookup 2 = none ∧ s22.right creP = none ∧
      k9.M.2.lookup 3 = some va ∧ k9.M.2.lookup 4 = some vb ∧
      ownerOf k9.M ⟨fA, .pos⟩ = some 3 ∧ ownerOf k9.M ⟨fA, .neg⟩ = some 1 ∧
      ownerOf k9.M ⟨fB, .pos⟩ = some 4 ∧ ownerOf k9.M ⟨fB, .neg⟩ = some 1 := by
  refine ⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A commit from `P`'s earlier Worker is refused: no right of `P` is held. -/
theorem stale_P_refused (w x n : Nat) (lw : List (LStep E D)) (s' : S) :
    ¬ CStepL ℓ M0 s22 (.commit creP w x n lw) s' := by
  intro h
  have hn : s22.right creP = none := rfl
  cases h with
  | other h _ =>
    cases h with
    | commit hR => rw [hn] at hR; cases hR
    | commitEmpty hR => rw [hn] at hR; cases hR
  | commit hR => rw [hn] at hR; cases hR

/-! ### 11. `a` and `b` continue; `b` does not conform -/

def ΛA0 : LView E D := observe k9 3
def s23 : S :=
  { s22 with right := setAt s22.right creA (some ⟨8, 8, 0, ΛA0, 9⟩),
             issued := fun y => s22.issued y ∨ y = 8 }

theorem step23 : CStepL ℓ M0 s22 (.acquire creA 8 8) s23 :=
  .other (DStepL.acquire (a := 3) rfl (by decide) (exec_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- `a` writes to Root over its access channel, after `P` has ended. -/
def lwA : List (LStep E D) := [.comp (va + mk [.req]), .write ⟨fA, .pos⟩ va (mk [.req])]
def ΛA1a : LView E D := { ΛA0 with priv := va + mk [.req] }
def ΛA1 : LView E D :=
  { ΛA1a with
    priv := va,
    inc := setAt ΛA1a.inc (⟨fA, .pos⟩ : Ref E).dual (ΛA1a.inc (⟨fA, .pos⟩ : Ref E).dual + mk [.req]) }
def tA : List (TStep Nat E D) := [.comp 3 (va + mk [.req]), .write ⟨fA, .pos⟩ va (mk [.req])]
def k10 : EState Nat E D := ⟨applyPath k9.M tA, k9.J ++ [⟨k9.η, creA, tA, none⟩], k9.η⟩
def s24 : S := { s23 with k := k10, right := setAt s23.right creA (some ⟨8, 8, 1, ΛA1, 9⟩) }

theorem lexecA : LExecN ℓ 0 ΛA0 lwA (some ΛA1) :=
  ⟨⟨by simp [lwA], trivial, ⟨(by decide : ownerOf k9.M ⟨fA, .pos⟩ = some 3), rfl⟩, rfl⟩,
    fun h => by simp [lwA] at h⟩

theorem execA : Exec ℓ k9.M 3 tA (applyPath k9.M tA) :=
  ⟨by simp [tA], ⟨⟨va, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step24 : CStepL ℓ M0 s23 (.commit creA 8 8 0 lwA) s24 :=
  CStepL.commit (a := 3) (ρ := id) (t := tA) (r := some ΛA1) rfl (by decide) lexecA
    ⟨⟨rfl, rfl, rfl⟩, execA⟩ ⟨creA, execA, by decide, rfl, rfl⟩ ⟨ΛA1, updR_id _, rfl⟩
    (by simp [tA, PNames, allocName])

/-- The message is on `a`'s access channel, for Root. -/
theorem access_used : payloadOf k10.M ⟨fA, .pos⟩ = some (mk [.req]) ∧
    ownerOf k10.M ⟨fA, .neg⟩ = some 1 := by decide

def s25 : S :=
  { s24 with right := setAt s24.right creB (some ⟨9, 9, 0, observe k10 4, 10⟩),
             issued := fun y => s24.issued y ∨ y = 9 }

theorem step25 : CStepL ℓ M0 s24 (.acquire creB 9 9) s25 :=
  .other (DStepL.acquire (a := 4) rfl (by decide) (exec_of (cre := creB) (by decide) (by decide) rfl)
    (by rintro (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- `b` does not conform: it overwrites its data with a message no type decodes. -/
def lwB : List (LStep E D) := [.comp (mk [.resp])]
def ΛB1 : LView E D := { observe k10 4 with priv := mk [.resp] }
def tB : List (TStep Nat E D) := [.comp 4 (mk [.resp])]
def k11 : EState Nat E D := ⟨applyPath k10.M tB, k10.J ++ [⟨k10.η, creB, tB, none⟩], k10.η⟩
def s26 : S := { s25 with k := k11, right := setAt s25.right creB (some ⟨9, 9, 1, ΛB1, 10⟩) }

theorem execB : Exec ℓ k10.M 4 tB (applyPath k10.M tB) :=
  ⟨by simp [tB], ⟨⟨vb, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step26 : CStepL ℓ M0 s25 (.commit creB 9 9 0 lwB) s26 :=
  CStepL.commit (a := 4) (ρ := id) (t := tB) (r := some ΛB1) rfl (by decide)
    ⟨⟨by simp [lwB], trivial, rfl⟩, fun h => by simp [lwB] at h⟩
    ⟨⟨rfl, rfl⟩, execB⟩ ⟨creB, execB, by decide, rfl, rfl⟩ ⟨ΛB1, updR_id _, rfl⟩
    (by simp [tB, PNames, allocName])

theorem b_nonconforming : k11.M.2.lookup 4 = some (mk [.resp]) ∧
    decR (mk [.resp]) = none ∧ decP (mk [.resp]) = none := ⟨by decide, rfl, rfl⟩

/-! ### 12. Root creates and registers a new provider -/

def e2 : E := .alloc 1 3 2
def e2p : Ref E := ⟨e2, .pos⟩
def e2n : Ref E := ⟨e2, .neg⟩

def lwR4 : List (LStep E D) :=
  [.comp (encR [] + mk [.prov e2n]), .spawn (mk [.prov e2n]) e2 .pos, .comp (encR [(8, e2p)])]
def ΛR4a : LView E D := { ΛR3 with priv := encR [] + mk [.prov e2n] }
def ΛR4b : LView E D :=
  { ΛR4a with owned := fun r => ΛR4a.owned r ∨ r = e2p, inc := setAt ΛR4a.inc e2p 0 }
def ΛR4 : LView E D := { ΛR4b with priv := encR [(8, e2p)] }
def tR4 : List (TStep Nat E D) :=
  [.comp 1 (encR [] + mk [.prov e2n]), .spawn 1 5 (mk [.prov e2n]) e2 .pos,
    .comp 1 (encR [(8, e2p)])]
def k12 : EState Nat E D := ⟨applyPath k11.M tR4, k11.J ++ [⟨k11.η, creR, tR4, none⟩], k11.η⟩
def s27 : S := { s26 with k := k12, right := setAt s26.right creR (some ⟨1, 1, 4, ΛR4, 1⟩) }

theorem regR4 : RegStep decR encR ΛR3 lwR4 :=
  RegStep.create [] 8 _ (mk [.prov e2n]) e2 .pos rfl

theorem fresh_e2 : ¬ ΛR4a.names e2 := by
  rintro ⟨s, h⟩
  cases s <;>
    simp only [ΛR4a, ΛR3, ΛR2, ΛR2b, ΛR2a, ΛR1, ΛR1b, ΛR1a, ΛR0, observe] at h <;>
    revert h <;> decide

theorem lexecR4 : LExecN ℓ 3 ΛR3 lwR4 (some ΛR4) :=
  ⟨⟨by simp [lwR4], trivial, ⟨⟨encR [], rfl⟩, fresh_e2⟩, trivial, rfl⟩,
    fun h => by simp [lwR4] at h⟩

theorem execR4 : Exec ℓ k11.M 1 tR4 (applyPath k11.M tR4) :=
  ⟨by simp [tR4], ⟨⟨encR [], by decide, trivial⟩, rfl,
    ⟨encR [], by decide, by decide, by decide⟩, rfl,
    ⟨encR [] + mk [.prov e2n], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step27 : CStepL ℓ M0 s26 (.commit creR 1 1 3 lwR4) s27 :=
  CStepL.commit (a := 1) (ρ := id) (t := tR4) (r := some ΛR4) rfl (by decide) lexecR4
    ⟨⟨rfl, 5, e2, rfl, rfl, (setAt_id_self e2).symm⟩, execR4⟩ ⟨creR, execR4, by decide, rfl, rfl⟩
    ⟨ΛR4, updR_id _, rfl⟩ (by simp [tR4, PNames, allocName, e2])

def creP2 : Cre Nat := .alloc 0 12 2

theorem created_P2 :
    (ids M0 k12.J).exec 5 = some creP2 ∧ k12.M.2.lookup 5 = some (mk [.prov e2n]) ∧
      ownerOf k12.M e2p = some 1 ∧ ownerOf k12.M e2n = some 5 ∧
      k12.M.2.lookup 1 = some (encR [(8, e2p)]) := by decide

/-! ### 13. A Worker failure, and a restore -/

/-- Root's Worker fails: its right is revoked; the failed Worker makes no transition. -/
def s28 : S := { s27 with right := setAt s27.right creR none }

theorem step28 : CStepL ℓ M0 s27 (.revoke creR) s28 :=
  .other DStepL.revoke (fun _ _ _ _ _ h => by cases h)

/-- A restore to the journal prefix of length `6`, after both provisioning commits. -/
def k13 : EState Nat E D := ⟨replay M0 (k12.J.take 6), k12.J.take 6, k12.η + 1⟩
def s29 : S := { k := k13, right := fun _ => none, issued := s28.issued }

theorem step29 : CStepL ℓ M0 s28 (.restore 6) s29 :=
  .other (DStepL.restore ⟨by decide, rfl⟩) (fun _ _ _ _ _ h => by cases h)

/-- After the restore, executors, channels and registry agree: the registry has the entry
    for `P`, whose endpoint Root owns; `P`, `a` and `b` are live with their data; the later
    provider does not exist; no right is held. -/
theorem restored :
    k13.M.2.lookup 1 = some (encR [(nP, e1p)]) ∧ ownerOf k13.M e1p = some 1 ∧
      ownerOf k13.M e1n = some 2 ∧ k13.M.2.lookup 2 = some (encP e1n) ∧
      k13.M.2.lookup 3 = some va ∧ k13.M.2.lookup 4 = some vb ∧ k13.M.2.lookup 5 = none ∧
      ∀ cre, s29.right cre = none :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl⟩

/-! ### The run -/

theorem run : CReach ℓ M0 s29 :=
  .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .step ⟨_, step3⟩ <| .step ⟨_, step4⟩ <|
  .step ⟨_, step5⟩ <| .step ⟨_, step6⟩ <| .step ⟨_, step7⟩ <| .step ⟨_, step8⟩ <|
  .step ⟨_, step9⟩ <| .step ⟨_, step10⟩ <| .step ⟨_, step11⟩ <| .step ⟨_, step12⟩ <|
  .step ⟨_, step13⟩ <| .step ⟨_, step14⟩ <| .step ⟨_, step15⟩ <| .step ⟨_, step16⟩ <|
  .step ⟨_, step17⟩ <| .step ⟨_, step18⟩ <| .step ⟨_, step19⟩ <| .step ⟨_, step20⟩ <|
  .step ⟨_, step21⟩ <| .step ⟨_, step22⟩ <| .step ⟨_, step23⟩ <| .step ⟨_, step24⟩ <|
  .step ⟨_, step25⟩ <| .step ⟨_, step26⟩ <| .step ⟨_, step27⟩ <| .step ⟨_, step28⟩ <|
  .single ⟨_, step29⟩

/-! ### Registration consistency on the run -/

/-- A Core step in which every commit of Root is empty or a step of the registry program,
    with canonical names. Nothing is required of any other executor. -/
def RStep (s s' : S) : Prop :=
  ∃ l, CStepL ℓ M0 s l s' ∧
    ∀ w x n lw, l = .commit (.gen 1) w x n lw → ∀ r, s.right (.gen 1) = some r →
      (lw = [] ∨ RegStep decR encR r.view lw) ∧ Canonical r.rid r.count 1 lw

theorem other_step {s s' : S} {l : Label Nat Nat Nat E D} (h : CStepL ℓ M0 s l s')
    (hl : ∀ w x n lw, l ≠ .commit (.gen 1) w x n lw) : RStep s s' :=
  ⟨l, h, fun w x n lw he => absurd he (hl w x n lw)⟩

theorem root_step {s s' : S} {w x n : Nat} {lw : List (LStep E D)} {r0 : Right Nat Nat E D}
    (h : CStepL ℓ M0 s (.commit creR w x n lw) s') (hr : s.right creR = some r0)
    (hreg : RegStep decR encR r0.view lw) (hc : Canonical r0.rid r0.count 1 lw) : RStep s s' := by
  refine ⟨_, h, fun w' x' n' lw' he r hr' => ?_⟩
  injection he with _ h2 h3 h4 h5
  subst h2 h3 h4 h5
  have : r = r0 := by
    have hr0 : s.right (.gen 1) = some r0 := hr
    rw [hr0] at hr'; exact (Option.some.inj hr').symm
  subst this
  exact ⟨Or.inr hreg, hc⟩

macro "nr" : term =>
  `(fun _ _ _ _ he => by simp [creU, creR, creP, creA, creB] at he)

theorem runR : StateMachine.Steps ⟨RStep⟩ s0 s29 :=
  .step (other_step step1 nr) <| .step (other_step step2 nr) <| .step (other_step step3 nr) <|
  .step (root_step step4 rfl regR1 (by simp [lwR1, Canonical, lallocName])) <|
  .step (other_step step5 nr) <| .step (other_step step6 nr) <| .step (other_step step7 nr) <|
  .step (other_step step8 nr) <| .step (other_step step9 nr) <|
  .step (root_step step10 rfl regR2 (by simp [lwR2, Canonical, lallocName, e1])) <|
  .step (other_step step11 nr) <| .step (other_step step12 nr) <|
  .step (other_step step13 nr) <| .step (other_step step14 nr) <| .step (other_step step15 nr) <|
  .step (root_step step16 rfl regR3 (by simp [lwR3, Canonical, lallocName])) <|
  .step (other_step step17 nr) <| .step (other_step step18 nr) <| .step (other_step step19 nr) <|
  .step (other_step step20 nr) <| .step (other_step step21 nr) <| .step (other_step step22 nr) <|
  .step (other_step step23 nr) <| .step (other_step step24 nr) <| .step (other_step step25 nr) <|
  .step (other_step step26 nr) <|
  .step (root_step step27 rfl regR4 (by simp [lwR4, Canonical, lallocName, e2])) <|
  .step (other_step step28 nr) <| .single (other_step step29 nr)

/-- In `M₀`, Root's registry is empty. -/
theorem regAt_init : RegAt M0 (RegOf decR) (.gen 1) [] := by
  intro b d q hb hd hq
  have hb' : (if b ∈ M0.2.dom then some (Cre.gen b) else none) = some (Cre.gen 1) := hb
  split at hb'
  · cases hb'
    have h1 : (replay M0 []).2.lookup 1 = some (encR []) := by decide
    rw [h1] at hd; cases hd
    obtain ⟨st, hst, nm, hm⟩ := hq
    cases hst
    exact absurd hm List.not_mem_nil
  · cases hb'

/-- Registration consistency, non-vacuously, on a run with a non-conforming executor `b`, a
    Worker failure and a restore: in every state, every entry of Root's registry is an
    endpoint Root owns. -/
theorem registration_run (s : S) (hs : StateMachine.Steps ⟨RStep⟩ s0 s) :
    ∀ b d q, (ids M0 s.k.J).exec b = some creR → s.k.M.2.lookup b = some d → RegOf decR d q →
      ownerOf s.k.M q = some b :=
  c_registration_prog valid_M0 decR_encR regAt_init hs

/-- At the end of the run, the restored registry has an entry, and the theorem applies to
    it. -/
theorem registration_end :
    RegOf decR (encR [(nP, e1p)]) e1p ∧ k13.M.2.lookup 1 = some (encR [(nP, e1p)]) ∧
      ownerOf k13.M e1p = some 1 :=
  ⟨⟨_, rfl, nP, List.mem_cons_self⟩, restored.1, registration_run s29 runR 1 _ e1p (by decide)
    restored.1 ⟨_, rfl, nP, List.mem_cons_self⟩⟩

end Entelia.Core.Run
