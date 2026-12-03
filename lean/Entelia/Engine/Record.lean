/-
  Entelia Engine — committed records carry sent proposals (E-T3, content)
  Source: `spec/engine.md` E4.3, E8.2.

  A version is written only by a commit transaction (`tp_cases`). The Engine requests a commit
  for attempt `x` and Worker `k` only with a plan answered for a `Result(x, r, ev)` that `k`
  sent in the run (`Prov.VJ.trace`); `ValFaithful` makes the plan's record carry `r`; the
  commit applies only if `x` is an attempt of `k` (`commit_applies_att`), and attempt records
  never change (`att_mono`). So every version from `x` carries the proposal of a `Result(x)`
  that `x`'s Worker sent (`e_T3_record`).
-/

import Entelia.Engine.NoDup
import Entelia.Engine.Origin

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

section System
variable (KP : KParams Sid Auth) (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId) (cacheOK : Store Sid Auth WId UId → Prop)
  (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop)

/-- The record invariant at the head `d` of run `tr`. -/
def RC (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)) : Prop :=
  ∀ v r x, verOf (d.s (.ver v)) = some r → r.origin = some x →
    ∃ A rec, attOf (d.s (.att x)) = some A ∧ r.record = some rec ∧
      ∃ d₁ ∈ tr, ∃ ev, ⟨.mach (.worker A.worker), .mach .engine, .msg (.result x rec.r ev)⟩ ∈ d₁.n

theorem RC.trace (hC : Contracts KP.model C cacheOK adm) (hA : Admitted C W U adm) :
    ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) tr → tr.head? = some d →
      RC C W U tr d := by
  intro tr
  induction tr with
  | nil => intro d h; exact absurd h id
  | cons d' rest ih =>
    intro d htr hh
    have hd := Option.some.inj hh
    subst d'
    cases rest with
    | nil =>
      have h0 : d = SysState.init (runtime C W U) := htr
      subst h0
      intro v r x hr ho
      exfalso
      by_cases hv : v = genesisId
      · subst hv
        simp [SysState.init, runtime, genesisStore, update, verOf] at hr
        subst hr; simp at ho
      · have : genesisStore (WId := WId) (UId := UId) C.idx0 C.cache0 (.ver v) = none := by
          simp only [genesisStore, List.cons_append, update, reduceCtorEq, ite_false,
            Key.ver.injEq, hv, List.nil_append]
          rw [update_map_frame _ _ _ _ (by simp)]
        change verOf (genesisStore C.idx0 C.cache0 (.ver v)) = some r at hr
        rw [this] at hr; simp [verOf] at hr
    | cons d₀ rest =>
      obtain ⟨hst, htr₀⟩ := htr
      have ih₀ := ih d₀ htr₀ rfl
      have hR₀ := trace_reach C W U _ htr₀ d₀ (List.mem_cons_self ..)
      -- facts at `d₀`, kept by the longer run
      have hold : ∀ v r x, verOf (d₀.s (.ver v)) = some r → r.origin = some x →
          (∀ A, attOf (d₀.s (.att x)) = some A → attOf (d.s (.att x)) = some A) →
          ∃ A rec, attOf (d.s (.att x)) = some A ∧ r.record = some rec ∧
            ∃ d₁ ∈ d :: d₀ :: rest, ∃ ev,
              ⟨.mach (.worker A.worker), .mach .engine, .msg (.result x rec.r ev)⟩ ∈ d₁.n := by
        intro v r x hr ho hatt
        obtain ⟨A, rec, hA', hrec, d₁, hd₁, ev, hm⟩ := ih₀ v r x hr ho
        exact ⟨A, rec, hatt A hA', hrec, d₁, List.mem_cons_of_mem _ hd₁, ev, hm⟩
      have hattK : ∀ x A, attOf (d₀.s (.att x)) = some A → attOf (d.s (.att x)) = some A := by
        intro x A hA'
        rcases built_change C W U hR₀ hst with hs | ⟨T, hT, hs⟩
        · rw [hs]; exact hA'
        · rw [hs]; exact att_mono hT hA'
      intro v r x hr ho
      rcases e_T2 C W U d₀ d hst with hs | ⟨t, T, n₁, n₂, hn, hs⟩
      · rw [hs] at hr; exact hold v r x hr ho (hattK x)
      have hT : TP C (RunRead C W U (d₀ :: rest)) (Sent C W U (d₀ :: rest)) T :=
        (VJ.trace C W U _ d₀ htr₀ rfl).2.1 ⟨.mach .engine, .store, .req t T⟩ (by rw [hn]; simp)
          rfl t T rfl
      rcases tp_cases hT with ⟨o, v', P, rr, ev, rfl, rs, hans, hrs, hos⟩ | hnv
      · by_cases happ : (txCommit o v' P).applies d₀.s = true
        case neg =>
          rw [hs, apply_of_not_applies happ] at hr; exact hold v r x hr ho (hattK x)
        by_cases hvv : v = v'
        case neg =>
          rw [hs, commit_ver happ, if_neg hvv] at hr; exact hold v r x hr ho (hattK x)
        subst v
        rw [hs, commit_ver happ, if_pos rfl] at hr
        simp only [verOf, Option.some.injEq] at hr
        subst hr
        cases o with
        | user => simp [commitRec] at ho
        | worker x' k =>
          simp only [commitRec, Option.some.injEq] at ho
          subst x'
          have hall := trace_valid KP C W U cacheOK adm hC hA _ htr₀
          have hS := hist_run KP C W U cacheOK _ d₀ htr₀ rfl hall
          have hf := hC.faithful _ d₀.s (.worker x k) rr ev v' rs P hS ⟨d₀, List.mem_cons_self .., rfl⟩
            (readFrom_run C W U _ rs hrs) hans happ
          obtain ⟨A, hA', hk⟩ := commit_applies_att rfl happ
          obtain ⟨d₁, hd₁, hm⟩ := hos
          refine ⟨A, P.record, hattK x A hA', rfl, d₁, List.mem_cons_of_mem _ hd₁, ev, ?_⟩
          rw [hk, hf]; exact hm
      · rw [hs] at hr
        have hr' := keep_ver hnv v hr
        rw [hr'] at hr
        exact hold v r x hr ho (hattK x)

/-- E-T3 (content). -/
theorem e_T3_record : E_T3_record KP C W U cacheOK adm :=
  fun hC hA tr d htr hh => RC.trace KP C W U cacheOK adm hC hA tr d htr hh

end System

end Entelia.Engine
