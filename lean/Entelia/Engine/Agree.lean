/-
  Entelia Engine — reads agree with later Stores on immutable keys
  Source: `spec/engine.md` E4.3 (`AgreeImm`).

  The Indexer contracts quantify over reads that agree with the current Store on the immutable
  keys still present (`AgreeImm`). This module proves that every read the Engine takes in a run
  does:
  - attempt records and tree nodes are never deleted and are written only when absent, so a
    present one never changes (`raw_mono`, `mono_head`);
  - versions and objects are deleted but never rewritten with another value (`fid_agree`);
  so all Store states of a run agree on every immutable key present in both (`imm_agree`), and a
  read restricted from a Store state of the run agrees with the run's last Store
  (`agreeImm_of_run`).
-/

import Entelia.Engine.Fresh

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-- Keys never deleted: attempt records and tree nodes. -/
def Key.mono : Key → Bool
  | .att _ | .node _ => true
  | _ => false

/-- A built transaction writes an attempt record or a tree node only where it is absent. -/
theorem mono_write_absent {T : Txn Key (Val Sid Auth WId UId)} (hT : Built T)
    {s : Store Sid Auth WId UId} (happ : T.applies s = true) {k : Key} (hk : k.mono = true)
    {v : Option (Val Sid Auth WId UId)} (hv : (k, v) ∈ T.W) : s k = none := by
  cases hT with
  | create x A rcs =>
    simp only [txCreate, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
      List.not_mem_nil] at hv
    rcases hv with (⟨rfl, -⟩ | ⟨rfl, -⟩ | h1) | ⟨_, -, h1, -⟩
    · simp only [txCreate, Txn.applies, Bool.and_eq_true, Option.isNone_iff_eq_none] at happ
      have := happ.1.1.1.1; simpa [restrict] using this
    · simp [Key.mono] at hk
    · exact absurd h1 id
    · subst h1; simp [Key.mono] at hk
  | read => simp [readTx] at hv
  | stage =>
    simp only [txStage, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hv
    rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h <;> simp_all [Key.mono]
  | stageU =>
    simp only [txStageU, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hv
    rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h <;> simp_all [Key.mono]
  | fail =>
    simp only [txFail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hv
    rcases hv with ⟨rfl, -⟩ | h <;> simp_all [Key.mono]
  | assoc =>
    simp only [txAssoc, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hv
    rcases hv with ⟨rfl, -⟩ | h <;> simp_all [Key.mono]
  | close =>
    simp only [txClose, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hv
    rcases hv with ⟨rfl, -⟩ | h <;> simp_all [Key.mono]
  | restore =>
    simp only [txRestore, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hv
    rcases hv with ⟨rfl, -⟩ | h <;> simp_all [Key.mono]
  | colObj =>
    simp only [txColObj, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hv
    rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h <;> simp_all [Key.mono]
  | colVer =>
    simp only [txColVer, List.mem_cons, List.mem_map, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, -⟩ | ⟨_, -, h1, -⟩
    · simp [Key.mono] at hk
    · subst h1; simp [Key.mono] at hk
  | colAtt =>
    simp only [txColAtt, List.mem_cons, List.mem_map, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, -⟩ | ⟨_, -, h1, -⟩
    · simp [Key.mono] at hk
    · subst h1; simp [Key.mono] at hk
  | commit o v' P =>
    simp only [txCommit, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
      List.not_mem_nil] at hv
    rcases hv with ((((⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h1) | h1) | ⟨_, -, h1, -⟩) |
        ⟨_, -, h1, -⟩) | ⟨e, he, h1, -⟩
    · simp [Key.mono] at hk
    · simp [Key.mono] at hk
    · simp [Key.mono] at hk
    · exact absurd h1 id
    · cases o <;> simp [originW] at h1; obtain ⟨rfl, -⟩ := h1; simp [Key.mono] at hk
    · subst h1; simp [Key.mono] at hk
    · subst h1; simp [Key.mono] at hk
    · subst h1
      simp only [txCommit, Txn.applies, Bool.and_eq_true, List.all_eq_true] at happ
      have := happ.2 e he
      simp only [restrict, List.mem_append, List.mem_map] at this
      rw [if_pos (.inr ⟨e, he, rfl⟩)] at this
      simpa using this

/-- A present attempt record or tree node survives every built transaction unchanged. -/
theorem raw_mono {T : Txn Key (Val Sid Auth WId UId)} (hT : Built T) {s : Store Sid Auth WId UId}
    {k : Key} (hk : k.mono = true) {w : Val Sid Auth WId UId} (h : s k = some w) :
    T.apply s k = some w := by
  unfold Txn.apply
  split
  · rename_i happ
    rw [update_not_mem]
    · exact h
    · intro v hv; rw [mono_write_absent hT happ hk hv] at h; cases h
  · exact h

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- Every state of a run is reachable. -/
theorem trace_reach : ∀ (tr : List (SysState (runtime C W U))), Trace (runtime C W U) tr →
    ∀ d ∈ tr, System.Reach (runtime C W U) d := by
  intro tr
  induction tr with
  | nil => intro h; exact absurd h id
  | cons d' rest ih =>
    intro htr d hd
    cases rest with
    | nil =>
      have h0 : d' = SysState.init (runtime C W U) := htr
      simp only [List.mem_singleton] at hd; subst hd; exact .init h0
    | cons d₀ rest' =>
      obtain ⟨hst, htr'⟩ := htr
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact .step (ih htr' d₀ (List.mem_cons_self ..)) hst
      · exact ih htr' d (by simpa using hd)

/-- A present attempt record or tree node in a state of a run is present, unchanged, in the
    run's last state. -/
theorem mono_head : ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) tr →
    tr.head? = some d → ∀ d₁ ∈ tr, ∀ k, k.mono = true → ∀ w, d₁.s k = some w → d.s k = some w := by
  intro tr
  induction tr with
  | nil => intro d h; exact absurd h id
  | cons d' rest ih =>
    intro d htr hh d₁ hd₁ k hk w hw
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst d'
    simp only [List.mem_cons] at hd₁
    rcases hd₁ with rfl | hd₁
    · exact hw
    cases rest with
    | nil => simp at hd₁
    | cons d₀ rest' =>
      obtain ⟨hst, htr'⟩ := htr
      have h0 := ih d₀ htr' rfl d₁ hd₁ k hk w hw
      rcases built_change C W U (trace_reach C W U _ htr' d₀ (List.mem_cons_self ..)) hst with
        h | ⟨T, hT, h⟩
      · rw [h]; exact h0
      · rw [h]; exact raw_mono hT hk h0

/-- All Store states of a run agree on every immutable key present in both. -/
theorem imm_agree (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U))
    (htr : Trace (runtime C W U) tr) (hh : tr.head? = some d) (k : Key) (hk : k.imm = true)
    (d₁ d₂ : SysState (runtime C W U)) (h₁ : d₁ ∈ tr) (h₂ : d₂ ∈ tr) (w w' : Val Sid Auth WId UId)
    (hw : d₁.s k = some w) (hw' : d₂.s k = some w') : w = w' := by
  cases k with
  | ver v => exact fid_agree C W U tr d htr hh _ rfl d₁ d₂ h₁ h₂ w w' hw hw'
  | obj o => exact fid_agree C W U tr d htr hh _ rfl d₁ d₂ h₁ h₂ w w' hw hw'
  | att x =>
    have a := mono_head C W U tr d htr hh d₁ h₁ _ rfl w hw
    have b := mono_head C W U tr d htr hh d₂ h₂ _ rfl w' hw'
    rw [a] at b; cases b; rfl
  | node z =>
    have a := mono_head C W U tr d htr hh d₁ h₁ _ rfl w hw
    have b := mono_head C W U tr d htr hh d₂ h₂ _ rfl w' hw'
    rw [a] at b; cases b; rfl
  | _ => simp [Key.imm] at hk

/-- Reads restricted from Store states of a run agree with the run's last Store. -/
theorem agreeImm_of_run (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U))
    (htr : Trace (runtime C W U) tr) (hh : tr.head? = some d) (rs : List (Store Sid Auth WId UId))
    (hrs : ∀ ρ ∈ rs, ∃ d₁ ∈ tr, ∀ k, ρ k ≠ none → ρ k = d₁.s k) : AgreeImm d.s rs := by
  intro ρ hρ k hk h1 h2
  obtain ⟨d₁, hd₁, hag⟩ := hrs ρ hρ
  have hd : d ∈ tr := by
    cases tr with
    | nil => cases hh
    | cons d' _ => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact List.mem_cons_self ..
  rw [hag k h1]
  cases hw : d.s k with
  | none => exact absurd hw h2
  | some w =>
    cases hw' : d₁.s k with
    | none => rw [hag k h1, hw'] at h1; exact absurd rfl h1
    | some w' => rw [imm_agree C W U tr d htr hh k hk d d₁ hd hd₁ w w' hw hw']

end System

end Entelia.Engine
