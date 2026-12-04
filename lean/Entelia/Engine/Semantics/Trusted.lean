/-
  Entelia Engine — abstract semantics: the trusted mode
  Source: `spec/engine.md` E3.2, E4.6, E10.5, E10.8 (S5).

  In the trusted mode `chk` does not check the specification premise: `ChkSound` holds only for
  results the mode admits (`adm`), and the refinement theorems (A-T2, A-T3, A-T7) assume that
  every result a Worker sent is admitted for its stored attempt (`Admitted`). This file
  discharges that assumption from the Worker contract, the only place the Engine relies on a
  Worker:
  - **The Worker contract** (`WorkerContract`): observed through `obs`, a Worker starts idle,
    starts running `x` with context `c` only on `Execute(x, c)` from the Engine, completes the
    attempt it runs by internal steps, and sends `Result(x, r, ev)` only from a completed
    attempt `(x, c, r, ev)` (and `Fail(x)` only while running `x`).
  - **Conformance** (`Conforming`): every result it completes is admitted for the context it
    ran with.
  Every `Execute(x, c)` carries the stored context of attempt `x` (A-T4) and attempt records
  are written once (`att_trace`). So every `Result` a conforming Worker sends is admitted for
  the stored attempt, in every state of the run (`a_Trusted`), and the refinement holds in the
  trusted mode (`a_T2_trusted`, `a_T2_valid_trusted`). In the checked modes `adm` is trivial and
  no Worker contract is needed (`admitted_checked`).
-/

import Entelia.Engine.Semantics.Atomic

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}

/-- What the Engine can observe of a Worker. -/
inductive WObs (Sid Auth : Type) where
  | idle
  | running (x : Id) (c : LCtx Sid Auth)
  | completed (x : Id) (c : LCtx Sid Auth) (r : LRes Sid Auth) (ev : Ev)

/-- E3.2: the Worker contract of machine `M` under observation `obs`. -/
structure WorkerContract (M : RMachine Sid Auth WId UId) (obs : M.X → WObs Sid Auth) : Prop where
  init : ∀ ι, obs (M.init ι) = .idle
  tau : ∀ y y', M.tau y y' →
    obs y' = obs y ∨ ∃ x c r ev, obs y = .running x c ∧ obs y' = .completed x c r ev
  rcv : ∀ y a m y', M.rcv y a m y' →
    (∃ x c, a = .mach .engine ∧ m = .msg (.execute x c) ∧ obs y = .idle ∧ obs y' = .running x c) ∨
    obs y' = obs y
  snd_result : ∀ y a x r ev y', M.snd y a (.msg (.result x r ev)) y' →
    a = .mach .engine ∧ ∃ c, obs y = .completed x c r ev ∧ obs y' = .idle
  snd_fail : ∀ y a x y', M.snd y a (.msg (.fail x)) y' →
    a = .mach .engine ∧ (∃ c, obs y = .running x c) ∧ obs y' = .idle
  snd_other : ∀ y a m y', M.snd y a m y' →
    (∀ x r ev, m ≠ .msg (.result x r ev)) → (∀ x, m ≠ .msg (.fail x)) → obs y' = obs y

/-- E4.6, trusted mode: every result the Worker completes is admitted for its context. -/
def Conforming (M : RMachine Sid Auth WId UId) (obs : M.X → WObs Sid Auth)
    (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop) : Prop :=
  ∀ y y' x c r ev, M.tau y y' → obs y' = .completed x c r ev → adm c r ev

/-- Every Worker keeps the contract and conforms, under some observation. -/
def Trusting (W : WId → RMachine Sid Auth WId UId) (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop) :
    Prop :=
  ∀ k, ∃ obs, WorkerContract (W k) obs ∧ Conforming (W k) obs adm

/-- A Worker that keeps the contract: it remembers the attempt it runs and may answer with any
    proposal. The contract is satisfiable. -/
def simpleWorker : RMachine Sid Auth WId UId where
  X := WObs Sid Auth
  init _ := .idle
  tau y y' := y' = y ∨ ∃ x c r ev, y = .running x c ∧ y' = .completed x c r ev
  snd y a m y' := match m with
    | .msg (.result x r ev) => a = .mach .engine ∧ ∃ c, y = .completed x c r ev ∧ y' = .idle
    | .msg (.fail x) => a = .mach .engine ∧ (∃ c, y = .running x c) ∧ y' = .idle
    | _ => y' = y
  rcv y a m y' := match m with
    | .msg (.execute x c) => (a = .mach .engine ∧ y = .idle ∧ y' = .running x c) ∨ y' = y
    | _ => y' = y

theorem simpleWorker_contract : WorkerContract (simpleWorker (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId)) id where
  init _ := rfl
  tau y y' h := h
  rcv y a m y' h := by
    cases m with
    | msg mm =>
      cases mm with
      | execute x c =>
        rcases h with ⟨ha, hy, hy'⟩ | h
        · exact .inl ⟨x, c, ha, rfl, hy, hy'⟩
        · exact .inr h
      | _ => exact .inr h
    | _ => exact .inr h
  snd_result y a x r ev y' h := h
  snd_fail y a x y' h := h
  snd_other y a m y' h hr hf := by
    cases m with
    | msg mm =>
      cases mm with
      | result x r ev => exact absurd rfl (hr x r ev)
      | fail x => exact absurd rfl (hf x)
      | _ => exact h
    | _ => exact h

/-- A simple Worker conforms when every result it may complete is admitted, as in the checked
    modes. -/
theorem simpleWorker_conforming : Conforming (simpleWorker (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId)) id
    (fun _ _ _ => True) := fun _ _ _ _ _ _ _ _ => trivial

variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

theorem attOf_some {w : Option (Val Sid Auth WId UId)} {A : LAtt Sid Auth WId} (h : attOf w = some A) :
    w = some (.att A) := by
  unfold attOf at h; split at h
  · cases h; rfl
  · cases h

/-- A packet still in the network after a removal was there before. -/
theorem mem_of_mem_drop {α : Type} {a b : α} {l₁ l₂ : List α} (h : a ∈ l₁ ++ l₂) :
    a ∈ l₁ ++ b :: l₂ := mem_drop_mid h

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId) (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop)
  (k : WId) (obs : (W k).X → WObs Sid Auth)

/-- Attempt `x` is stored with context `c`. -/
def AttCtx (s : AStore Sid Auth WId UId) (x : Id) (c : LCtx Sid Auth) : Prop :=
  ∃ A : LAtt Sid Auth WId, s (.att x) = some (.att A) ∧ A.ctx = c

/-- The trusted invariant for Worker `k`: the attempt it runs or has completed is stored with
    the context it runs, a completed result is admitted, and every `Result` it has sent to the
    Engine is admitted for its stored attempt. -/
def TI (d : SysState (runtime C W U)) : Prop :=
  (∀ y : (W k).X, d.p (.worker k) = some y →
    (∀ x c, obs y = .running x c → AttCtx d.s x c) ∧
    (∀ x c r ev, obs y = .completed x c r ev → adm c r ev ∧ AttCtx d.s x c)) ∧
  (∀ x r ev, ⟨.mach (.worker k), .mach .engine, .msg (.result x r ev)⟩ ∈ d.n →
    ∃ A : LAtt Sid Auth WId, d.s (.att x) = some (.att A) ∧ adm A.ctx r ev)

theorem TI.step (hcon : WorkerContract (W k) obs) (hconf : Conforming (W k) obs adm)
    {tr : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr))
    (h : TI C W U adm k obs d) (hst : Step (runtime C W U) d d') : TI C W U adm k obs d' := by
  have hatt : ∀ x v, d.s (.att x) = some v → d'.s (.att x) = some v := by
    intro x v hA
    rcases built_change C W U htr hst with hs | ⟨T, hT, hs⟩
    · rw [hs]; exact hA
    · rw [hs]; exact att_mono hT hA
  have hac : ∀ x c, AttCtx d.s x c → AttCtx d'.s x c := by
    intro x c ⟨A, hA, hc⟩; exact ⟨A, hatt x _ hA, hc⟩
  have hpk : ∀ x r ev, (∃ A : LAtt Sid Auth WId, d.s (.att x) = some (.att A) ∧ adm A.ctx r ev) →
      ∃ A : LAtt Sid Auth WId, d'.s (.att x) = some (.att A) ∧ adm A.ctx r ev := by
    intro x r ev ⟨A, hA, hc⟩; exact ⟨A, hatt x _ hA, hc⟩
  have hw : ∀ y : (W k).X, d.p (.worker k) = some y →
      (∀ x c, obs y = .running x c → AttCtx d'.s x c) ∧
      (∀ x c r ev, obs y = .completed x c r ev → adm c r ev ∧ AttCtx d'.s x c) := by
    intro y hy
    obtain ⟨h1, h2⟩ := h.1 y hy
    exact ⟨fun x c ho => hac x c (h1 x c ho),
      fun x c r ev ho => ⟨(h2 x c r ev ho).1, hac x c (h2 x c r ev ho).2⟩⟩
  have hidle : ∀ y : (W k).X, obs y = .idle →
      (∀ x c, obs y = .running x c → AttCtx d'.s x c) ∧
      (∀ x c r ev, obs y = .completed x c r ev → adm c r ev ∧ AttCtx d'.s x c) := by
    intro y hy
    exact ⟨fun x c ho => (by rw [hy] at ho; cases ho), fun x c r ev ho => (by rw [hy] at ho; cases ho)⟩
  have hsame : ∀ y y' : (W k).X, d.p (.worker k) = some y → obs y' = obs y →
      (∀ x c, obs y' = .running x c → AttCtx d'.s x c) ∧
      (∀ x c r ev, obs y' = .completed x c r ev → adm c r ev ∧ AttCtx d'.s x c) := by
    intro y y' hy he
    rw [he]; exact hw y hy
  have hn : ∀ x r ev, ⟨.mach (.worker k), .mach .engine, .msg (.result x r ev)⟩ ∈ d.n →
      ∃ A : LAtt Sid Auth WId, d'.s (.att x) = some (.att A) ∧ adm A.ctx r ev :=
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
          (∀ x0 c0 r ev, obs x' = .completed x0 c0 r ev → adm c0 r ev ∧ AttCtx d.s x0 c0) := by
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
      rcases hcon.rcv y a c y' ht with ⟨x0, c0, rfl, rfl, -, ho'⟩ | he
      · refine ⟨fun x1 c1 h1 => ?_, fun x1 c1 r1 ev1 h1 => (by rw [ho'] at h1; cases h1)⟩
        rw [ho'] at h1; cases h1
        obtain ⟨A, hA, -, hAc⟩ := a_T4_execute C W U htr (k := k) (x := x0) (c := c0) (by rw [hnet]; simp)
        exact ⟨A, hatt x0 _ hA, hAc⟩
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

theorem TI.trace (hcon : WorkerContract (W k) obs) (hconf : Conforming (W k) obs adm) :
    ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) (d :: tr) → TI C W U adm k obs d
  | [], d, h => by
    simp only [Trace] at h; subst h
    refine ⟨fun y hy => ?_, fun _ _ _ hm => by cases hm⟩
    simp only [SysState.init] at hy
    have hyx := Option.some.inj hy
    have hi : obs y = .idle := by subst hyx; exact hcon.init 0
    exact ⟨fun x c ho => (by rw [hi] at ho; cases ho), fun x c r ev ho => (by rw [hi] at ho; cases ho)⟩
  | d₁ :: tr, d, h => (TI.trace hcon hconf tr d₁ h.2).step C W U adm k obs hcon hconf h.2 h.1

end System

section Run
variable {C : Conf Sid Auth WId UId} {W : WId → RMachine Sid Auth WId UId}
  {U : UId → RMachine Sid Auth WId UId}

/-- Every state of a run ends a run. -/
theorem trace_of_mem : ∀ {tr : List (SysState (runtime C W U))} {d₁ : SysState (runtime C W U)},
    Trace (runtime C W U) tr → d₁ ∈ tr → ∃ tr', Trace (runtime C W U) (d₁ :: tr')
  | [], _, h, _ => by simp only [Trace] at h
  | [d], d₁, h, hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact ⟨[], h⟩
  | d :: d₂ :: tr, d₁, h, hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨_, h⟩
    · exact trace_of_mem h.2 (by simpa using hm)

/-- E4.6, trusted mode: when every Worker keeps the contract and conforms, every result a
    Worker sent in a run is admitted for its stored attempt, in every state of the run. -/
theorem a_Trusted {adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop} (hW : Trusting W adm) :
    ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) (d :: tr) →
      Admitted C W U adm (d :: tr) := by
  intro tr d htr d₁ hd₁ k x r ev A ⟨d₂, hd₂, hp⟩ hA
  obtain ⟨obs, hcon, hconf⟩ := hW k
  obtain ⟨tr₂, htr₂⟩ := trace_of_mem htr hd₂
  obtain ⟨A₂, hA₂, hc⟩ := (TI.trace C W U adm k obs hcon hconf tr₂ d₂ htr₂).2 x r ev hp
  have e₁ := att_trace C W U tr d htr d₁ hd₁ x _ hA
  have e₂ := att_trace C W U tr d htr d₂ hd₂ x _ hA₂
  rw [e₁] at e₂
  cases e₂
  exact hc

/-- A-T2 in the trusted mode: with conforming Workers, every step of a run keeps a Kernel state
    in the Store and projects to no Kernel step or to one. -/
theorem a_T2_trusted {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm} (hC : Contracts K C adm)
    (hW : Trusting W adm) {tr} {d d' : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d' :: d :: tr)) :
    ∃ k k', cur d.s = some k ∧ cur d'.s = some k' ∧ (k' = k ∨ KStep K k k') :=
  a_T2 hC htr (a_Trusted hW _ _ htr)

/-- A-T2 with K-A1 in the trusted mode: every state of a run holds a valid Kernel state. -/
theorem a_T2_valid_trusted {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm} (hC : Contracts K C adm)
    (hA1 : K_A1 K) (hW : Trusting W adm) (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U))
    (htr : Trace (runtime C W U) (d :: tr)) : ∃ k, cur d.s = some k ∧ Valid K k :=
  a_T2_valid hC hA1 tr d htr (a_Trusted hW _ _ htr)

end Run

end Entelia.Engine.Semantics
