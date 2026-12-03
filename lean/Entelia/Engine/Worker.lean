/-
  Entelia Engine — Worker and User contracts
  Source: `spec/engine.md` §3 (E3.1–E3.3), E6.1.

  A Worker is any machine. Its internal steps, its own APIs and its external environment are
  not interpreted. The Worker contract constrains only what the Engine observes, through an
  observation `obs : X → WObs` of the machine's states:
    `idle`, `running x c` (attempt `x` with context `c`), `completed x c r ev`.
  Internal steps keep the observation or complete the running attempt; `Execute` starts an
  attempt only from `idle` and is otherwise ignored; `Result` is sent only from `completed`
  and `Fail` only from `running`, both to the Engine only and returning to `idle`. One attempt
  runs at a time.

  The contract is not needed for safety in the checked modes (E4.6). `Conforming` is the extra
  contract of the trusted mode: every completed result satisfies the specification relation,
  a parameter here.

  A User is any machine at all: there is no User contract.

  Retry-class obligations (E3.3: repeated `Execute` is one execution; idempotent external
  effects under the job's key) concern the external environment, which is outside this model.
-/

import Entelia.Engine.Runtime

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}

/-- What the Engine can observe of a Worker. -/
inductive WObs (Sid Auth : Type) where
  | idle
  | running (x : Id) (c : Ctx Sid Auth)
  | completed (x : Id) (c : Ctx Sid Auth) (r : PRes Sid Auth) (ev : Ev)

/-- E3.2: the Worker contract of machine `M` under observation `obs`. -/
structure WorkerContract (M : RMachine Sid Auth WId UId) (obs : M.X → WObs Sid Auth) : Prop where
  init : ∀ ι, obs (M.init ι) = .idle
  tau : ∀ y y', M.tau y y' →
    obs y' = obs y ∨ ∃ x c r ev, obs y = .running x c ∧ obs y' = .completed x c r ev
  rcv : ∀ y a m y', M.rcv y a m y' →
    (∃ x c, a = .mach .engine ∧ m = .msg (.execute x c) ∧ obs y = .idle ∧ obs y' = .running x c) ∨
    (∃ x c, a = .mach .engine ∧ m = .msg (.cancel x) ∧ obs y = .running x c ∧ obs y' = .idle) ∨
    obs y' = obs y
  snd_result : ∀ y a x r ev y', M.snd y a (.msg (.result x r ev)) y' →
    a = .mach .engine ∧ ∃ c, obs y = .completed x c r ev ∧ obs y' = .idle
  snd_fail : ∀ y a x y', M.snd y a (.msg (.fail x)) y' →
    a = .mach .engine ∧ (∃ c, obs y = .running x c) ∧ obs y' = .idle
  snd_other : ∀ y a m y', M.snd y a m y' →
    (∀ x r ev, m ≠ .msg (.result x r ev)) → (∀ x, m ≠ .msg (.fail x)) → obs y' = obs y

/-- Every Worker satisfies the contract under some observation. -/
def WorkerContracts (W : WId → RMachine Sid Auth WId UId) : Prop :=
  ∀ k, ∃ obs, WorkerContract (W k) obs

/-- E4.6, trusted mode: every result a Worker completes conforms, for a conformance relation
    on context, proposal and evidence. -/
def Conforming (M : RMachine Sid Auth WId UId) (obs : M.X → WObs Sid Auth)
    (conf : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  ∀ y y' x c r ev, M.tau y y' → obs y' = .completed x c r ev → conf c r ev

/-- Internal steps, any number of them. -/
inductive TauStar (M : RMachine Sid Auth WId UId) : M.X → M.X → Prop where
  | refl (y : M.X) : TauStar M y y
  | step {y y' y'' : M.X} : M.tau y y' → TauStar M y' y'' → TauStar M y y''

/-- A Worker that, from any idle state (under observation `obs`), can take an `Execute`, run
    internally, and answer with proposal `r` and evidence `ev` (used to state realizability,
    E-T5). Idle states only: a contract-keeping Worker ignores `Execute` while busy. -/
def AnswersFrom (M : RMachine Sid Auth WId UId) (obs : M.X → WObs Sid Auth) (r : PRes Sid Auth)
    (ev : Ev) : Prop :=
  ∀ y x c, obs y = .idle → ∃ y₁ y₂ y₃, M.rcv y (.mach .engine) (.msg (.execute x c)) y₁ ∧ TauStar M y₁ y₂ ∧
    M.snd y₂ (.mach .engine) (.msg (.result x r ev)) y₃

/-- A Worker that keeps the contract: it remembers the attempt it runs and may answer with
    any proposal. Witness that the contract is satisfiable. -/
def simpleWorker [DecidableEq Sid] [DecidableEq Auth] : RMachine Sid Auth WId UId where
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

theorem simpleWorker_contract [DecidableEq Sid] [DecidableEq Auth] :
    WorkerContract (simpleWorker (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId)) id where
  init _ := rfl
  tau y y' h := by
    rcases h with h | h
    · exact .inl h
    · exact .inr h
  rcv y a m y' h := by
    cases m with
    | msg mm =>
      cases mm with
      | execute x c =>
        rcases h with ⟨ha, hy, hy'⟩ | h
        · exact .inl ⟨x, c, ha, rfl, hy, hy'⟩
        · exact .inr (.inr h)
      | _ => exact .inr (.inr h)
    | _ => exact .inr (.inr h)
  snd_result y a x r ev y' h := by
    obtain ⟨ha, c, hy, hy'⟩ := h
    exact ⟨ha, c, hy, hy'⟩
  snd_fail y a x y' h := by
    obtain ⟨ha, hy, hy'⟩ := h
    exact ⟨ha, hy, hy'⟩
  snd_other y a m y' h hr hf := by
    cases m with
    | msg mm =>
      cases mm with
      | result x r ev => exact absurd rfl (hr x r ev)
      | fail x => exact absurd rfl (hf x)
      | _ => exact h
    | _ => exact h

end Entelia.Engine
