/-
  Entelia Engine — admission in the trusted mode (E4.6, `E_Trusted`)
  Source: `spec/engine.md` E3.2, E4.6.

  A Worker that keeps its contract and conforms sends a `Result(x, r, ev)` only from a
  completed attempt, which it reached by running `x` with a context `c` it received in an
  `Execute(x, c)`, and only if `r` conforms for `c`. Every `Execute` carries the stored context of
  its attempt (`e_T3_execute`), and attempt records never change (`att_mono`, `mono_head`). So a
  `Result` sent in a run conforms for the context of its stored attempt, in every later Store
  (`e_Trusted`).
-/

import Entelia.Engine.Main
import Entelia.Engine.Worker

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

theorem attOf_some {w : Option (Val Sid Auth WId UId)} {A : AttRec Sid Auth WId} (h : attOf w = some A) :
    w = some (.att A) := by
  unfold attOf at h; split at h
  · cases h; rfl
  · cases h

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId) (conf : Ctx Sid Auth → PRes Sid Auth → Ev → Prop)
  (k : WId) (obs : (W k).X → WObs Sid Auth)

/-- Attempt `x` is stored with context `c`. -/
def AttCtx (s : Store Sid Auth WId UId) (x : Id) (c : Ctx Sid Auth) : Prop :=
  ∃ A, attOf (s (.att x)) = some A ∧ A.ctx = c

/-- The trusted invariant for Worker `k`: the attempt it runs or has completed is stored with
    the context it runs, a completed result conforms, and every `Result` it has sent to the
    Engine conforms for its stored attempt. -/
def TI (d : SysState (runtime C W U)) : Prop :=
  (∀ y : (W k).X, d.p (.worker k) = some y →
    (∀ x c, obs y = .running x c → AttCtx d.s x c) ∧
    (∀ x c r ev, obs y = .completed x c r ev → conf c r ev ∧ AttCtx d.s x c)) ∧
  (∀ x r ev, ⟨.mach (.worker k), .mach .engine, .msg (.result x r ev)⟩ ∈ d.n →
    ∃ A, attOf (d.s (.att x)) = some A ∧ conf A.ctx r ev)

theorem TI.step (hcon : WorkerContract (W k) obs) (hconf : Conforming (W k) obs conf)
    {d d' : SysState (runtime C W U)} (hd : System.Reach (runtime C W U) d)
    (h : TI C W U conf k obs d) (hst : Step (runtime C W U) d d') : TI C W U conf k obs d' := by
  have hatt : ∀ x A, attOf (d.s (.att x)) = some A → attOf (d'.s (.att x)) = some A := by
    intro x A hA
    rcases built_change C W U hd hst with hs | ⟨T, hT, hs⟩
    · rw [hs]; exact hA
    · rw [hs]; exact att_mono hT hA
  have hac : ∀ x c, AttCtx d.s x c → AttCtx d'.s x c := by
    intro x c ⟨A, hA, hc⟩; exact ⟨A, hatt x A hA, hc⟩
  have hpk : ∀ x r ev, (∃ A, attOf (d.s (.att x)) = some A ∧ conf A.ctx r ev) →
      ∃ A, attOf (d'.s (.att x)) = some A ∧ conf A.ctx r ev := by
    intro x r ev ⟨A, hA, hc⟩; exact ⟨A, hatt x A hA, hc⟩
  -- the Worker's own facts, carried to `d'.s`
  have hw : ∀ y : (W k).X, d.p (.worker k) = some y →
      (∀ x c, obs y = .running x c → AttCtx d'.s x c) ∧
      (∀ x c r ev, obs y = .completed x c r ev → conf c r ev ∧ AttCtx d'.s x c) := by
    intro y hy
    obtain ⟨h1, h2⟩ := h.1 y hy
    exact ⟨fun x c ho => hac x c (h1 x c ho),
      fun x c r ev ho => ⟨(h2 x c r ev ho).1, hac x c (h2 x c r ev ho).2⟩⟩
  have hidle : ∀ y : (W k).X, obs y = .idle →
      (∀ x c, obs y = .running x c → AttCtx d'.s x c) ∧
      (∀ x c r ev, obs y = .completed x c r ev → conf c r ev ∧ AttCtx d'.s x c) := by
    intro y hy
    exact ⟨fun x c ho => (by rw [hy] at ho; cases ho), fun x c r ev ho => (by rw [hy] at ho; cases ho)⟩
  have hsame : ∀ y y' : (W k).X, d.p (.worker k) = some y → obs y' = obs y →
      (∀ x c, obs y' = .running x c → AttCtx d'.s x c) ∧
      (∀ x c r ev, obs y' = .completed x c r ev → conf c r ev ∧ AttCtx d'.s x c) := by
    intro y y' hy he
    rw [he]; exact hw y hy
  have hn : ∀ x r ev, ⟨.mach (.worker k), .mach .engine, .msg (.result x r ev)⟩ ∈ d.n →
      ∃ A, attOf (d'.s (.att x)) = some A ∧ conf A.ctx r ev :=
    fun x r ev hm => hpk x r ev (h.2 x r ev hm)
  cases hst with
  | @«local» i x x' hx ht =>
    refine ⟨fun y hy => ?_, hn⟩
    by_cases hi : Mid.worker k = i
    · subst hi
      dsimp only at hy; rw [upd_same] at hy
      have hyx := Option.some.inj hy; subst hyx
      rcases hcon.tau x x' ht with he | ⟨x0, c0, r0, ev0, ho, ho'⟩
      · exact hsame x x' hx he
      · refine ⟨fun x1 c1 h1 => (by rw [ho'] at h1; cases h1), fun x1 c1 r1 ev1 h1 => ?_⟩
        rw [ho'] at h1; cases h1
        exact ⟨hconf x x' x0 c0 r0 ev0 ht ho', (hw x hx).1 x0 c0 ho⟩
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact hw y hy
  | @send i x x' a c hx ht =>
    by_cases hi : Mid.worker k = i
    · subst hi
      have hstate : (∀ x0 c0, obs x' = .running x0 c0 → AttCtx d.s x0 c0) ∧
          (∀ x0 c0 r ev, obs x' = .completed x0 c0 r ev → conf c0 r ev ∧ AttCtx d.s x0 c0) := by
        cases c with
        | msg m =>
          cases m with
          | result x0 r ev =>
            obtain ⟨-, c0, -, ho'⟩ := hcon.snd_result x a x0 r ev x' ht; exact hidle x' ho'
          | fail x0 =>
            obtain ⟨-, -, ho'⟩ := hcon.snd_fail x a x0 x' ht; exact hidle x' ho'
          | _ =>
            exact hsame x x' hx (hcon.snd_other x a _ x' ht (fun _ _ _ h => by cases h)
              (fun _ h => by cases h))
        | _ =>
          exact hsame x x' hx (hcon.snd_other x a _ x' ht (fun _ _ _ h => by cases h)
            (fun _ h => by cases h))
      refine ⟨fun y hy => ?_, fun x0 r ev hm => ?_⟩
      · dsimp only at hy; rw [upd_same] at hy
        have hyx := Option.some.inj hy; subst hyx; exact hstate
      · simp only [List.mem_cons] at hm
        rcases hm with hm | hm
        · simp only [Packet.mk.injEq, true_and] at hm
          obtain ⟨rfl, rfl⟩ := hm
          obtain ⟨-, c0, ho, -⟩ := hcon.snd_result x _ x0 r ev x' ht
          obtain ⟨hc, A, hA, hAc⟩ := (hw x hx).2 x0 c0 r ev ho
          exact ⟨A, hA, by rw [hAc]; exact hc⟩
        · exact hn x0 r ev hm
    · refine ⟨fun y hy => ?_, fun x0 r ev hm => ?_⟩
      · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact hw y hy
      · simp only [List.mem_cons] at hm
        rcases hm with hm | hm
        · simp only [Packet.mk.injEq] at hm
          exact absurd (Addr.mach.inj hm.1) hi
        · exact hn x0 r ev hm
  | @recv j y y' a c n₁ n₂ hnet hy ht =>
    refine ⟨fun z hz => ?_, fun x0 r ev hm => hn x0 r ev (by rw [hnet]; exact mem_of_mem_drop hm)⟩
    by_cases hj : Mid.worker k = j
    · subst hj
      dsimp only at hz; rw [upd_same] at hz
      have hzx := Option.some.inj hz; subst hzx
      rcases hcon.rcv y a c y' ht with ⟨x0, c0, rfl, rfl, -, ho'⟩ | ⟨x0, c0, -, -, -, ho'⟩ | he
      · refine ⟨fun x1 c1 h1 => ?_, fun x1 c1 r1 ev1 h1 => (by rw [ho'] at h1; cases h1)⟩
        rw [ho'] at h1; cases h1
        obtain ⟨A, hA, -, hAc⟩ := e_T3_execute C W U d hd k x0 c0 (by rw [hnet]; simp)
        exact ⟨A, hatt x0 A hA, hAc⟩
      · exact hidle y' ho'
      · exact hsame y y' hy he
    · dsimp only at hz; rw [upd_ne _ _ hj] at hz; exact hw z hz
  | @store i t T n₁ n₂ hnet ha =>
    refine ⟨fun y hy => hw y hy, fun x0 r ev hm => ?_⟩
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · simp only [Packet.mk.injEq] at hm; exact absurd hm.1 (by intro h'; cases h')
    · exact hn x0 r ev (by rw [hnet]; exact mem_of_mem_drop hm)
  | @denied i t T n₁ n₂ hnet _ =>
    refine ⟨fun y hy => hw y hy, fun x0 r ev hm => ?_⟩
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · simp only [Packet.mk.injEq] at hm; exact absurd hm.1 (by intro h'; cases h')
    · exact hn x0 r ev (by rw [hnet]; exact mem_of_mem_drop hm)
  | @loss m n₁ n₂ hnet =>
    exact ⟨fun y hy => hw y hy, fun x0 r ev hm => hn x0 r ev (by rw [hnet]; exact mem_of_mem_drop hm)⟩
  | @dup m n₁ n₂ hnet =>
    refine ⟨fun y hy => hw y hy, fun x0 r ev hm => ?_⟩
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · exact hn x0 r ev (by rw [hnet, ← hm]; simp)
    · exact hn x0 r ev hm
  | @crash i x hx =>
    refine ⟨fun y hy => ?_, hn⟩
    by_cases hi : Mid.worker k = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact hw y hy
  | @restart i hx =>
    refine ⟨fun y hy => ?_, hn⟩
    by_cases hi : Mid.worker k = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
      exact hidle _ (hcon.init _)
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact hw y hy

theorem TI.reach (hcon : WorkerContract (W k) obs) (hconf : Conforming (W k) obs conf) :
    ∀ d, System.Reach (runtime C W U) d → TI C W U conf k obs d := by
  intro d hd
  induction hd with
  | init h =>
    subst h
    refine ⟨fun y hy => ?_, fun _ _ _ hm => by cases hm⟩
    simp only [SysState.init] at hy
    have hyx := Option.some.inj hy
    have hi : obs y = .idle := by subst hyx; exact hcon.init 0
    exact ⟨fun x c ho => (by rw [hi] at ho; cases ho), fun x c r ev ho => (by rw [hi] at ho; cases ho)⟩
  | step hd' hst ih => exact ih.step C W U conf k obs hcon hconf hd' hst

end System

/-- `E_Trusted`: Workers that keep their contracts and conform make every `Result` sent in a run
    admitted for its stored attempt, in every later Store. -/
theorem e_Trusted (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
    (U : UId → RMachine Sid Auth WId UId) (conf : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) :
    E_Trusted C W U conf := by
  intro hW tr d htr hh k x r ev ⟨d₁, hd₁, hp⟩ A hA
  obtain ⟨obs, hcon, hconf⟩ := hW k
  obtain ⟨A₁, hA₁, hc⟩ :=
    (TI.reach C W U conf k obs hcon hconf d₁ (trace_reach C W U tr htr d₁ hd₁)).2 x r ev hp
  have := mono_head C W U tr d htr hh d₁ hd₁ (.att x) rfl _ (attOf_some hA₁)
  rw [this] at hA
  simp only [attOf, Option.some.injEq] at hA
  subst hA
  exact hc

end Entelia.Engine
