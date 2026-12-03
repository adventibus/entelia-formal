/-
  Entelia Engine — Kernel refinement and atomic commit (E-T4, E-T6)
  Source: `spec/engine.md` E4.7, E8.2.

  Under the Indexer contracts and admission, every step keeps the Store valid and projects to
  no Kernel step or to one (`e_T4`):
  - only an applied Engine transaction changes the Store (`e_T2`);
  - each comes with its provenance (`VJ.trace`): a commit with a plan answered on reads of the
    run for a sent `Result`, a restore with a target answered on reads of the run, an attempt
    creation with a draft answered on reads of the run, or a transaction that checks what it
    relies on;
  - the states of the run, all valid by induction (`trace_valid`), form a history
    (`hist_run`) from which the reads came (`readFrom_run`), so the contracts apply: a commit is a Kernel commit (`ValSound`), a restore a Kernel restore
    (`RestoreSound`), and every other transaction keeps `S_valid` and the decoded state
    (`valid_*`, with `CtxSound` for creation).
  By induction, every reachable Store is valid (`e_T6`, E-T6), and with K-A1 decodes to a valid
  Kernel state (`e_T4_valid`).
-/

import Entelia.Engine.Prov
import Entelia.Kernel.Preserve

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

section System
variable (KP : KParams Sid Auth) (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId) (cacheOK : Store Sid Auth WId UId → Prop)
  (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop)

/-- A transaction that does not apply leaves the Store unchanged. -/
theorem apply_of_not_applies {T : Txn Key (Val Sid Auth WId UId)} {s : Store Sid Auth WId UId}
    (h : ¬ T.applies s = true) : T.apply s = s := by
  unfold Txn.apply; rw [if_neg h]

/-- The Store states of run `tr`. -/
def runS (tr : List (SysState (runtime C W U))) (s : Store Sid Auth WId UId) : Prop :=
  ∃ d₁ ∈ tr, d₁.s = s

/-- The states of a run whose states are valid form a history (`Agree.imm_agree`). -/
theorem hist_run (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U))
    (htr : Trace (runtime C W U) tr) (hh : tr.head? = some d)
    (hall : ∀ d₁ ∈ tr, SValid KP.model cacheOK d₁.s) : Hist KP.model cacheOK (runS C W U tr) := by
  refine ⟨fun s ⟨d₁, hd₁, he⟩ => he ▸ hall d₁ hd₁, ?_⟩
  rintro s s' k w w' ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, rfl⟩ hk hw hw'
  exact imm_agree C W U tr d htr hh k hk d₁ d₂ hd₁ hd₂ w w' hw hw'

/-- Reads the Engine received in run `tr` come from its states (`Prov.VJ.trace`). -/
theorem readFrom_run (tr : List (SysState (runtime C W U))) (rs : List (Store Sid Auth WId UId))
    (hrs : Reads (RunRead C W U tr) rs) : ReadFrom (runS C W U tr) rs := by
  intro ρ hρ
  obtain ⟨d₁, hd₁, hag⟩ := hrs ρ hρ
  exact ⟨d₁.s, ⟨d₁, hd₁, rfl⟩, hag⟩

theorem head_mem {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (hh : tr.head? = some d) : d ∈ tr := by
  cases tr with
  | nil => cases hh
  | cons d' rest => cases Option.some.inj hh; exact List.mem_cons_self ..

/-- A transaction with its provenance, applied to a valid Store, keeps it valid and projects to
    no Kernel step or to one. -/
theorem tp_step (hC : Contracts KP.model C cacheOK adm) (tr : List (SysState (runtime C W U)))
    (d : SysState (runtime C W U)) (htr : Trace (runtime C W U) tr) (hh : tr.head? = some d)
    (hA : Admitted C W U adm) (hall : ∀ d₁ ∈ tr, SValid KP.model cacheOK d₁.s)
    (T : Txn Key (Val Sid Auth WId UId))
    (hT : TP C (RunRead C W U tr) (Sent C W U tr) T) :
    SValid KP.model cacheOK (T.apply d.s) ∧
    (decode KP.model (T.apply d.s) = decode KP.model d.s ∨
     ∃ k k' : KState Id Id (Bag Sid Auth) Sid Auth Nat, decode KP.model d.s = some k ∧ decode KP.model (T.apply d.s) = some k' ∧
       KStep KP.model k k') := by
  have hv := hall d (head_mem C W U hh)
  have hS := hist_run KP C W U cacheOK tr d htr hh hall
  have hd : runS C W U tr d.s := ⟨d, head_mem C W U hh, rfl⟩
  by_cases happ : T.applies d.s = true
  case neg => rw [apply_of_not_applies happ]; exact ⟨hv, .inl rfl⟩
  rcases hT with ⟨o, v', P, r, ev, rfl, rs, hans, hrs, ho⟩ |
    ⟨v, η, t, i, κ, l, rs, rfl, hans, hrs⟩ | ⟨x, A, rcs, rfl, a, rs, D, hans, hrs, hctx, hobjs⟩ | hP
  · have had : AdmitIn adm d.s o r ev := by
      cases o with
      | worker x k => exact hA tr d htr hh k x r ev ho
      | user => trivial
    obtain ⟨hv', k, k', rp, h1, h2, h3⟩ := hC.val _ d.s o r ev v' rs P hS hd (readFrom_run C W U tr rs hrs) had hans happ
    exact ⟨hv', .inr ⟨k, k', h1, h2, .inl ⟨rp, h3⟩⟩⟩
  · obtain ⟨hv', k, k', h1, h2, h3⟩ :=
      hC.restore _ d.s i rs v η t κ l hS hd (readFrom_run C W U tr rs hrs) hans happ
    exact ⟨hv', .inr ⟨k, k', h1, h2, .inr h3⟩⟩
  · obtain ⟨-, -, hobj⟩ := hC.ctx _ a rs D hS (readFrom_run C W U tr rs hrs) hans
    have hc : ∀ o ∈ ctxObjs d.s A.ctx, o ∈ A.objs := by
      intro o ho; rw [hobjs]; rw [hctx] at ho; exact hobj d.s hd o ho
    obtain ⟨h1, h2⟩ := valid_create KP.model cacheOK hC.frame hv x A rcs hc happ
    exact ⟨h1, .inl h2⟩
  · cases hP with
    | read ks => obtain ⟨h1, h2⟩ := valid_read KP.model cacheOK hv ks; exact ⟨h1, .inl h2⟩
    | stage x k o b =>
      obtain ⟨h1, h2⟩ := valid_stage KP.model cacheOK hC.frame hv x k o b happ; exact ⟨h1, .inl h2⟩
    | stageU κ l o b =>
      obtain ⟨h1, h2⟩ := valid_stageU KP.model cacheOK hC.frame hv κ l o b happ; exact ⟨h1, .inl h2⟩
    | fail x k =>
      obtain ⟨h1, h2⟩ := valid_fail KP.model cacheOK hC.frame hv x k happ; exact ⟨h1, .inl h2⟩
    | assoc κ A =>
      obtain ⟨h1, h2⟩ := valid_assoc KP.model cacheOK hC.frame hv κ A happ; exact ⟨h1, .inl h2⟩
    | close κ l =>
      obtain ⟨h1, h2⟩ := valid_close KP.model cacheOK hC.frame hv κ l happ; exact ⟨h1, .inl h2⟩
    | colObj o m =>
      obtain ⟨h1, h2⟩ := valid_colObj KP.model cacheOK hC.frame hv o m happ; exact ⟨h1, .inl h2⟩
    | colVer v hv' η r p rcs =>
      obtain ⟨h1, h2⟩ := valid_colVer KP.model cacheOK hC.frame hv v hv' η r p rcs happ
      exact ⟨h1, .inl h2⟩
    | colAtt x st rcs =>
      obtain ⟨h1, h2⟩ := valid_colAtt KP.model cacheOK hC.frame hv x st rcs happ; exact ⟨h1, .inl h2⟩

/-- Every state of a run is valid. -/
theorem trace_valid (hC : Contracts KP.model C cacheOK adm) (hA : Admitted C W U adm) :
    ∀ tr : List (SysState (runtime C W U)), Trace (runtime C W U) tr →
      ∀ d₁ ∈ tr, SValid KP.model cacheOK d₁.s := by
  intro tr
  induction tr with
  | nil => intro h; exact absurd h id
  | cons d' rest ih =>
    intro htr
    cases rest with
    | nil =>
      have h0 : d' = SysState.init (runtime C W U) := htr
      intro d₁ hd₁
      rw [List.mem_singleton.mp hd₁, h0]; exact hC.genesis
    | cons d rest =>
      obtain ⟨hst, htr₀⟩ := htr
      have hall := ih htr₀
      have hd' : SValid KP.model cacheOK d'.s := by
        rcases e_T2 C W U d d' hst with hs | ⟨t, T, n₁, n₂, hn, hs⟩
        · rw [hs]; exact hall d (List.mem_cons_self ..)
        have hT : TP C (RunRead C W U (d :: rest)) (Sent C W U (d :: rest)) T :=
          (VJ.trace C W U _ d htr₀ rfl).2.1 ⟨.mach .engine, .store, .req t T⟩ (by rw [hn]; simp)
            rfl t T rfl
        rw [hs]
        exact (tp_step KP C W U cacheOK adm hC _ d htr₀ rfl hA hall T hT).1
      intro d₁ hd₁
      rcases List.mem_cons.mp hd₁ with rfl | h
      · exact hd'
      · exact hall d₁ h

/-- E-T4: Kernel refinement. -/
theorem e_T4 : E_T4 KP C W U cacheOK adm := by
  intro hC hA d d' hd hst _
  obtain ⟨tr, htr, hh⟩ := reach_trace C W U d hd
  have hVJ := VJ.trace C W U tr d htr hh
  have hall := trace_valid KP C W U cacheOK adm hC hA tr htr
  rcases e_T2 C W U d d' hst with hs | ⟨t, T, n₁, n₂, hn, hs⟩
  · rw [hs]; exact ⟨hall d (head_mem C W U hh), .inl rfl⟩
  have hT : TP C (RunRead C W U tr) (Sent C W U tr) T :=
    hVJ.2.1 ⟨.mach .engine, .store, .req t T⟩ (by rw [hn]; simp) rfl t T rfl
  rw [hs]
  exact tp_step KP C W U cacheOK adm hC tr d htr hh hA hall T hT

/-- E-T6: atomic commit. Every reachable Store is valid. -/
theorem e_T6 : E_T6 KP C W U cacheOK adm := by
  intro hC hA d hd
  obtain ⟨tr, htr, hh⟩ := reach_trace C W U d hd
  exact trace_valid KP C W U cacheOK adm hC hA tr htr d (head_mem C W U hh)

/-- E-T4 with K-A1 and K-C3: every reachable Store decodes to a valid Kernel state. -/
theorem e_T4_valid : E_T4_valid KP C W U cacheOK adm := by
  intro hC hA hA1 d hd
  have hK := (k_C3 KP.model hA1.1 hA1.2.2).1
  induction hd with
  | init h =>
    subst h
    exact ⟨_, decode_genesis KP.model C.idx0 C.cache0, hA1.2.2⟩
  | @step d₀ d₁ hd' hst ih =>
    obtain ⟨k, hk, hvk⟩ := ih
    have hv := e_T6 KP C W U cacheOK adm hC hA d₀ hd'
    rcases (e_T4 KP C W U cacheOK adm hC hA _ _ hd' hst hv).2 with he | ⟨k₁, k', h1, h2, h3⟩
    · exact ⟨k, by rw [he]; exact hk, hvk⟩
    · rw [hk] at h1; cases h1
      exact ⟨k', h2, hK _ _ hvk h3⟩

end System

end Entelia.Engine
