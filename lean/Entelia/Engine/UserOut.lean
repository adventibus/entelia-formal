/-
  Entelia Engine — User output isolation (`E_UserOut`)
  Source: `spec/engine.md` E6.1, E6.2.

  The Engine sends `Deliver(κ, seq, b)` to User `l` only as an entry of the outbox plan's answer,
  for an association of `l` on `κ` read in the run, on reads of the run (`DelOK`, `VJ.trace`).
  The states of the run form a history from which the outbox plan's reads came, so `OutSound`
  places each entry in the outbox of the connection's endpoint at a state the reads came from
  (`e_UserOut`).
-/

import Entelia.Engine.Main

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

section System
variable (KP : KParams Sid Auth) (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId) (cacheOK : Store Sid Auth WId UId → Prop)
  (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop)

/-- Reads restricted from Store states of a run agree with every Store state of the run. -/
theorem agreeImm_in_run (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U))
    (htr : Trace (runtime C W U) tr) (hh : tr.head? = some d) (d₀ : SysState (runtime C W U))
    (hd₀ : d₀ ∈ tr) (rs : List (Store Sid Auth WId UId))
    (hrs : ∀ ρ ∈ rs, ∃ d₁ ∈ tr, ∀ k, ρ k ≠ none → ρ k = d₁.s k) : AgreeImm d₀.s rs := by
  intro ρ hρ k hk h1 h2
  obtain ⟨d₁, hd₁, hag⟩ := hrs ρ hρ
  rw [hag k h1]
  cases hw : d₀.s k with
  | none => exact absurd hw h2
  | some w =>
    cases hw' : d₁.s k with
    | none => rw [hag k h1, hw'] at h1; exact absurd rfl h1
    | some w' => rw [imm_agree C W U tr d htr hh k hk d₀ d₁ hd₀ hd₁ w w' hw hw']

theorem assocOf_some {w : Option (Val Sid Auth WId UId)} {A : AssocRec UId} (h : assocOf w = some A) :
    w = some (.assoc A) := by
  unfold assocOf at h; split at h
  · cases h; rfl
  · cases h

/-- `E_UserOut`: User output isolation. -/
theorem e_UserOut (outbox : KState Id Id (Bag Sid Auth) Sid Auth Nat → Ref Id → List (Nat × Blob))
    (seen : KState Id Id (Bag Sid Auth) Sid Auth Nat → Ref Id → Nat → Prop) :
    E_UserOut KP C W U cacheOK adm outbox seen := by
  intro hC hB hA tr d htr hh l κ seq b hp
  obtain ⟨A, ρ, rs, hl, ⟨d₁, hd₁, hρ⟩, hassoc, hrs, hnext, hmem⟩ :=
    (VJ.trace C W U tr d htr hh).2.2.2 _ hp rfl l κ seq b rfl rfl
  have hA₁ : assocOf (d₁.s (.assoc κ)) = some A := by
    have h0 := assocOf_some hassoc
    rw [← hρ (.assoc κ) (by rw [h0]; exact fun h => by cases h), h0]
    rfl
  have hS := hist_run KP C W U cacheOK tr d htr hh (trace_valid KP C W U cacheOK adm hC hA tr htr)
  obtain ⟨s₀, ⟨d₀, hd₀, rfl⟩, k, hk, hout⟩ :=
    hB.out _ A rs hS (readFrom_run C W U tr rs hrs) hnext _ hmem
  exact ⟨d₁, hd₁, A, hA₁, hl, d₀, hd₀, k, hk, hout⟩

end System

end Entelia.Engine
