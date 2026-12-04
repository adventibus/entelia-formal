/-
  Entelia Engine — abstract semantics: the Engine's checks as programs over a Kernel checker
  Source: `spec/engine.md` E4.3, E10.5, E10.8 (S7).

  The contracts on `chk` and `ctx` (`ChkSound`, `ChkComplete`, `CtxSpec`, `CtxComplete`) mix two
  things: deciding whether a proposal is a Kernel commit of a state, and the Engine's own
  checks (the job's executor, its current stamp, coverage by the context, admission). This file
  separates them. Given
  - a **Kernel checker** `dec` that answers a commit of `k` exactly when `r` is a Kernel commit
    of `k` (`DecSound`, `DecComplete`),
  - a **lookup** `look` of a live executor's envelope (`LookSound`, `LookComplete`), a stamp
    function `stamp` giving the current stamp, and endpoint and window choices that are
    committed data (`EpsOK`, `WinOK`),
  - decidability of the Engine's premise (stamp, coverage, admission),
  the Engine's `chk` (`chkOf`) and `ctx` (`ctxOf`) are plain programs and keep all four
  contracts, for every Kernel state (`chkOf_sound`, `chkOf_complete`, `ctxOf_spec`,
  `ctxOf_complete`). What stays open is the Kernel checker itself, the lookup and the stamp
  function: a decision procedure for Kernel commits, which is a project of its own (E10.8).

  These are conditional theorems, not a witness: no computable Kernel checker is built here.
  `chkOf` checks neither evidence nor size. `ChkComplete`'s `evOK` and `BoundedL` only narrow
  which results must be accepted, so `chkOf_complete` does not use them; evidence checking and
  the cost bound are not established by this file (`Cost` stays an assumption).
-/

import Entelia.Engine.Semantics.Contracts

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]


section Chk
variable (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop)

/-- The Engine's premise for an attempt: the proposal is the job's executor's, the job's stamp
    is current, the context covers the proposal, and the mode admits it. -/
def EnginePremise (k : KSt Sid Auth) (A : LAtt Sid Auth WId) (r : LRes Sid Auth) (ev : Ev) : Prop :=
  r.cre = A.job.1 ∧ StampAt K k A.job.1 A.job.2 ∧ Covers K k A r ∧ adm A.ctx r ev

/-- The Kernel checker answers only Kernel commits. -/
def DecSound (dec : KSt Sid Auth → LRes Sid Auth → Option (KSt Sid Auth)) : Prop :=
  ∀ k r k', dec k r = some k' → CommitOf K k r k'

/-- The Kernel checker answers every Kernel commit. -/
def DecComplete (dec : KSt Sid Auth → LRes Sid Auth → Option (KSt Sid Auth)) : Prop :=
  ∀ k r k', CommitOf K k r k' → ∃ k'', dec k r = some k''

/-- `chk` as a program: the Engine's premise, then the Kernel checker. The Engine's own commits
    (no attempt) go to the Kernel checker directly. -/
def chkOf (dec : KSt Sid Auth → LRes Sid Auth → Option (KSt Sid Auth))
    [hP : ∀ k (A : LAtt Sid Auth WId) r ev, Decidable (EnginePremise K adm k A r ev)]
    (k : KSt Sid Auth) : Option (LAtt Sid Auth WId) → LRes Sid Auth → Ev → Option (KSt Sid Auth)
  | none, r, _ => dec k r
  | some A, r, ev => if EnginePremise K adm k A r ev then dec k r else none

variable {K adm}
variable {dec : KSt Sid Auth → LRes Sid Auth → Option (KSt Sid Auth)}
  [hP : ∀ k (A : LAtt Sid Auth WId) r ev, Decidable (EnginePremise K adm k A r ev)]

/-- `chkOf` keeps `ChkSound` for every Kernel state. -/
theorem chkOf_sound (hD : DecSound K dec) (C : Conf Sid Auth WId UId)
    (hC : C.chk = chkOf K adm dec) : ChkSound K C adm := by
  intro k oA r ev k' h hadm
  rw [hC] at h
  cases oA with
  | none => exact ⟨hD k r k' h, fun A hA => by cases hA⟩
  | some A =>
    simp only [chkOf] at h
    split at h
    · rename_i hp
      refine ⟨hD k r k' h, fun B hB => ?_⟩
      cases hB
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    · cases h

/-- `chkOf` keeps `ChkComplete` for every Kernel state, any evidence acceptance and any bound. -/
theorem chkOf_complete (hD : DecComplete K dec) (C : Conf Sid Auth WId UId)
    (hC : C.chk = chkOf K adm dec) (evOK : KSt Sid Auth → LRes Sid Auth → Ev → Prop) (B : Nat) :
    ChkComplete K C adm evOK B := by
  intro k A r ev k' hc hadm _ _ hcre hst hcov
  rw [hC]
  simp only [chkOf]
  rw [if_pos ⟨hcre, hst, hcov, hadm⟩]
  exact hD k r k' hc

end Chk

section Ctx
variable (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat)

/-- The lookup finds an envelope of the executor. -/
def LookSound (look : KSt Sid Auth → CreRef → Option (Id × Envelope Sid Auth (Bag Sid Auth))) : Prop :=
  ∀ k a u e, look k a = some (u, e) → EnvAt K k.M u e ∧ e.cre = a

/-- The lookup finds every live executor. -/
def LookComplete (look : KSt Sid Auth → CreRef → Option (Id × Envelope Sid Auth (Bag Sid Auth))) : Prop :=
  ∀ (k : KSt Sid Auth) a u, Live K k.M a u → ∃ v, look k a = some v

/-- Endpoint choices are the actor's own endpoints with their allocations. -/
def EpsOK (eps : KSt Sid Auth → Id → List (Ref Id × EventRef)) : Prop :=
  ∀ k u pc, pc ∈ eps k u → Owns k.M u pc.1 ∧ ChanAlloc k.J pc.2 pc.1.chan

/-- Window choices are present on chosen endpoints. -/
def WinOK (eps : KSt Sid Auth → Id → List (Ref Id × EventRef))
    (win : KSt Sid Auth → Id → List (Ref Id × Bag Sid Auth)) : Prop :=
  ∀ k u pw, pw ∈ win k u → (∃ χ, (pw.1, χ) ∈ eps k u) ∧ Present k.M pw.1 pw.2

/-- `ctx` as a program: look the executor up, take its current stamp, the state's token, and the
    chosen endpoints and window. -/
def ctxOf (look : KSt Sid Auth → CreRef → Option (Id × Envelope Sid Auth (Bag Sid Auth))) (stamp : KSt Sid Auth → CreRef → Stamp)
    (eps : KSt Sid Auth → Id → List (Ref Id × EventRef))
    (win : KSt Sid Auth → Id → List (Ref Id × Bag Sid Auth)) (k : KSt Sid Auth) (a : CreRef) :
    Option (Draft Sid Auth) :=
  if a = .omega then none else
  (look k a).map fun ue => ⟨(a, stamp k a), ⟨tok k, ue.2, eps k ue.1, win k ue.1⟩⟩

variable {K}
variable {look : KSt Sid Auth → CreRef → Option (Id × Envelope Sid Auth (Bag Sid Auth))} {stamp : KSt Sid Auth → CreRef → Stamp}
  {eps : KSt Sid Auth → Id → List (Ref Id × EventRef)}
  {win : KSt Sid Auth → Id → List (Ref Id × Bag Sid Auth)}

/-- `ctxOf` keeps `CtxSpec` for every Kernel state. -/
theorem ctxOf_spec (hL : LookSound K look) (hS : ∀ k a, StampAt K k a (stamp k a))
    (hE : EpsOK eps) (hW : WinOK eps win) (C : Conf Sid Auth WId UId)
    (hC : C.ctx = ctxOf look stamp eps win) : CtxSpec K C := by
  intro k a D h
  rw [hC] at h
  by_cases ho : a = .omega
  · simp [ctxOf, ho] at h
  simp only [ctxOf, ho, if_false, Option.map_eq_some_iff] at h
  obtain ⟨⟨u, e⟩, hl, rfl⟩ := h
  obtain ⟨he, hcre⟩ := hL k a u e hl
  exact ⟨rfl, hS k a, rfl, u, he, hcre, fun pc hpc => hE k u pc hpc, fun pw hpw => hW k u pw hpw⟩

/-- `ctxOf` gives `ω` no draft, as `BoundarySafe` requires: `CtxComplete` and `BoundarySafe` hold
    together. -/
theorem ctxOf_omega (k : KSt Sid Auth) : ctxOf look stamp eps win k .omega = none := by
  simp [ctxOf]

/-- `ctxOf` keeps `CtxComplete` for every Kernel state. -/
theorem ctxOf_complete (hL : LookComplete K look) (C : Conf Sid Auth WId UId)
    (hC : C.ctx = ctxOf look stamp eps win) : CtxComplete K C := by
  intro k a u ho hlive
  obtain ⟨v, hv⟩ := hL k a u hlive
  rw [hC]
  simp only [ctxOf, ho, if_false, hv, Option.map_some]
  exact ⟨_, rfl⟩

/-- No endpoints and no window are committed data, trivially. -/
theorem epsOK_nil : EpsOK (Sid := Sid) (Auth := Auth) (fun _ _ => []) := fun _ _ _ h => by cases h

theorem winOK_nil : WinOK (Sid := Sid) (Auth := Auth) (fun _ _ => []) (fun _ _ => []) :=
  fun _ _ _ h => by cases h

end Ctx

end Entelia.Engine.Semantics

