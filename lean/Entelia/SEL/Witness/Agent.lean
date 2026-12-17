/-
  Entelia-SEL — Witness: a pure standard Agent (`spec/sel.md`: the pure standard Agent, the Agent contract
  with caller discipline)

  A loop Agent for any external semantics `𝓕_A`, call protocol and acceptance policy. It
  satisfies the Agent contract (`Agent.Contract`: advance or stutter, grounded task replies task replies
  grounded) on every history linked from data with no unconsumed read and no task, and commits
  no external input (Pu1): its program has no external input type. It accepts an environment
  (the initial environment contract, `accepts_environment`), passes capabilities by transfer, and calls
  services under program-managed keys (caller discipline, `calls_keyed`).

  The state is `(h, x)`: the work state `hw` and program data `x`, which holds the committed
  pending inputs, the reads of the current commit (`fresh`), the accepted tasks, the
  RegistryRef, the queued requests and the key counter.
  * Handlers: every read is noted in `fresh`, in order; a single call message `call(κ, q)` read
    through `c̄` and accepted by `Acc(Λ, c̄, q)` is also recorded as the task `(c̄, κ)`; from
    `Pending(h)`, `env(d)` read through `h` with `d` owned is accepted.
  * Transitions: store the commit's reads as committed pending inputs (stuttering); issue the
    first queued request as `call(keyOf n, q)` with `n` the counter, which advances, storing the
    call as a pending input so the harness learns its key (stuttering: the Agent contract allows protocol
    bookkeeping there, so advance or stutter's exact correspondence between harness outputs and writes is kept
    and harness keys are never rewritten); or take one `𝓕_A` step `(hw, (fresh, pend), hw', outs)`
    with `pend` a selection of the pending inputs, writing exactly `outs`, then transferring the
    endpoints the harness's further outputs name (never the RegistryRef's endpoint) and queueing
    its requests. An output that carries an ok-reply with key `κ` through `c̄` is allowed only for
    a recorded task `(c̄, κ)`.

  Caller discipline: a key on a channel never denotes two requests. The witness's own calls take distinct keys
  from the counter; calls the harness writes itself among its outputs keep the harness's keys
  (advance or stutter), so `calls_keyed` assumes the harness writes none (`HarnessCallFree`).

  As for the standard registry (the witnesses), a Standard Program Model translation may take in reads and
  end the commit with no transition. Advance or stutter relates an advancing commit's own reads to its `𝓕_A`
  step, so the program is restricted to local executions that end with no unconsumed read (`agentProgram`:
  the Standard Program Model translation and `Cleared`); `Cleared` reads only the steps, so the Typed
  Program Model clauses follow from program refinement.

  Choices of this witness, not SEL requirements: one `𝓕_A` step per advancing commit; one call
  issued per stuttering commit; outputs are writes and transfers (no spawn or close); tasks are
  kept once recorded.
-/

import Entelia.SEL.Agent
import Entelia.SEL.Witness.Tool
import Entelia.SEL.Registry

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg Hw Key Req Res : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

/-- The Agent witness's state: the work state, the committed pending inputs, the reads of the
    current commit, the accepted tasks `(c̄, κ)`, the RegistryRef (roles and environments), the requests the
    harness asked to call under program-managed keys, and the key counter. -/
structure AgentState (E Msg Hw Key Req : Type) where
  hw : Hw
  pendingInputs : List (Endpoint E × MessageMultiset Msg)
  fresh : List (Endpoint E × MessageMultiset Msg)
  tasks : List (Endpoint E × Key)
  registryRef : RegistryRef E
  outbox : List (Endpoint E × Req)
  nextKey : Nat

/-- The parameters of the Agent witness: the external semantics; the harness's further outputs of
    a step (`further h ι h' (tr, rq)`: endpoints to transfer, `(p, carrier)`, and requests to call
    under program-managed keys, `(c, q)`); the call protocol, the key counter's keys and the call
    messages; the acceptance policy; Core's protocol (for `env`); and the state encoding. -/
structure AgentWitness (E Msg Hw Key Req Res : Type) where
  F : Hw → List (Endpoint E × MessageMultiset Msg) × List (Endpoint E × MessageMultiset Msg) → Hw →
    List (Endpoint E × MessageMultiset Msg) → Prop
  further : Hw → List (Endpoint E × MessageMultiset Msg) × List (Endpoint E × MessageMultiset Msg) → Hw →
    List (Endpoint E × Endpoint E) × List (Endpoint E × Req) → Prop
  keyOf : Nat → Key
  callMsg : Key → Req → Msg
  π : Protocol E Msg
  protocol : Call.Protocol Msg Key Req Res
  accepts : Call.AcceptancePolicy E Msg Req
  enc : AgentState E Msg Hw Key Req → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (AgentState E Msg Hw Key Req)

namespace AgentWitness

variable (W : AgentWitness E Msg Hw Key Req Res)

/-- The Agent the witness implements: pending inputs are committed reads. -/
def agent : Agent E Msg Hw (AgentState E Msg Hw Key Req) (Endpoint E × MessageMultiset Msg) Key Req Res where
  F := W.F
  decode d := (W.decode d).map (fun x => (x.hw, x))
  pending x := x.pendingInputs
  protocol := W.protocol
  accepts := W.accepts

/-- Writing the outputs `outs` in order, the data becoming `D`. -/
def outSteps (D : C) : List (Endpoint E × C) → List (LocalStep E C)
  | [] => []
  | (p, v) :: r => .compute (D + v) :: .write p D v :: outSteps D r

/-- Transferring each endpoint `p` through its carrier `g`, in order. -/
def transferSteps : List (Endpoint E × Endpoint E) → List (LocalStep E C)
  | [] => []
  | (p, g) :: r => .transfer p g :: transferSteps r

/-- No transferred endpoint is the one the RegistryRef names. -/
def KeepsRegistry (ref : RegistryRef E) (tr : List (Endpoint E × Endpoint E)) : Prop :=
  ∀ t ∈ tr, ref ≠ .endpoint t.1 ∧ ref ≠ .pending t.1

/-- Every ok-reply among the outputs answers a recorded task through its end. -/
def RepliesTasked (tasks : List (Endpoint E × Key)) (outs : List (Endpoint E × C)) : Prop :=
  ∀ p v, (p, v) ∈ outs → ∀ μ κ r, 0 < MessageMultiset.count μ v → W.protocol.reply μ = some (κ, .ok r) → (p, κ) ∈ tasks

/-- The handlers: a read is noted; an accepted single call is also recorded as a task; from
    `Pending(h)`, an `env(d)` read through `h` with `d` owned is accepted (the initial environment
    contract). -/
def Handler (Λ : LocalView E C) (x : AgentState E Msg Hw Key Req) (e : InputEvent E C Empty)
    (x' : AgentState E Msg Hw Key Req) : Prop :=
  ∃ p m, e = .channel p m ∧
    (x' = { x with fresh := x.fresh ++ [(p, m)] } ∨
     (∃ μ κ q, m = MessageMultiset.single μ ∧ W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧
       x' = { x with fresh := x.fresh ++ [(p, m)], tasks := (p, κ) :: x.tasks }) ∨
     ∃ μ d, m = MessageMultiset.single μ ∧ x.registryRef = .pending p ∧ W.π.env μ = some d ∧ Λ.owned d ∧
       x' = { x with fresh := x.fresh ++ [(p, m)], registryRef := .endpoint d })

/-- The transitions: store the reads as pending inputs (stuttering); issue the first requested
    call under the next program-managed key, storing it with the reads as a pending input so the
    harness learns its key (stuttering, caller discipline); or one `𝓕_A` step, writing exactly its outputs,
    then transferring the endpoints its further outputs name (never the RegistryRef's) and queueing
    its requests. -/
def Transition (_ : LocalView E C) (x : AgentState E Msg Hw Key Req) (o : List (LocalStep E C))
    (x' : AgentState E Msg Hw Key Req) : Prop :=
  (o = [] ∧ x' = { x with pendingInputs := x.pendingInputs ++ x.fresh, fresh := [] }) ∨
  (∃ c q rq μ, x.outbox = (c, q) :: rq ∧ μ = W.callMsg (W.keyOf x.nextKey) q ∧
    W.protocol.call μ = some (W.keyOf x.nextKey, q) ∧ W.protocol.reply μ = none ∧
    x' = { x with fresh := [], outbox := rq, nextKey := x.nextKey + 1,
                  pendingInputs := x.pendingInputs ++ x.fresh ++ [(c, MessageMultiset.single μ)] } ∧
    o = outSteps (W.enc x') [(c, MessageMultiset.single μ)]) ∨
  (∃ pend rest hw' outs tr rq, (pend ++ rest).Perm x.pendingInputs ∧ W.F x.hw (x.fresh, pend) hw' outs ∧
    W.further x.hw (x.fresh, pend) hw' (tr, rq) ∧ W.RepliesTasked x.tasks outs ∧ KeepsRegistry x.registryRef tr ∧
    x' = { x with hw := hw', pendingInputs := rest, fresh := [], outbox := x.outbox ++ rq } ∧
    o = outSteps (W.enc x') outs ++ transferSteps tr)

/-- The pure standard Agent: the Agent as a Standard Program (the Standard Program Model) with no external
input (Pu1). -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := AgentState E Msg Hw Key Req
  Control := Unit
  control _ := ()
  Input := Empty
  dec := W.decode
  enc := W.enc
  Init x := x.fresh = [] ∧ x.tasks = []
  Admit _ _ e := ∃ p m, e = .channel p m
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

/-- A local execution ends with no unconsumed read. -/
def Cleared (w : List (LocalStep E C)) : Prop :=
  ∀ d, w.getLast? = some (.compute d) → ∀ x, W.decode d = some x → x.fresh = []

/-- The program of the Agent type: the Standard Program Model translation restricted to local executions
    that end with no unconsumed read. -/
def agentProgram (I : Instance E C) (τ : I.T) (Λ : LocalView E C) (w : List (LocalStep E C)) : Prop :=
  (W.program I τ).Translation Λ w ∧ W.Cleared w

end AgentWitness

/-! ## Steps -/

namespace AgentWitness

variable {W : AgentWitness E Msg Hw Key Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

theorem readsOf_append : ∀ (a b : List (LocalStep E C)), readsOf (a ++ b) = readsOf a ++ readsOf b
  | [], _ => rfl
  | s :: a, b => by cases s <;> simp [readsOf, readsOf_append a b]

theorem writesOf_append : ∀ (a b : List (LocalStep E C)), writesOf (a ++ b) = writesOf a ++ writesOf b
  | [], _ => rfl
  | s :: a, b => by cases s <;> simp [writesOf, writesOf_append a b]

theorem writesOf_outSteps (D : C) : ∀ outs : List (Endpoint E × C), writesOf (outSteps D outs) = outs
  | [] => rfl
  | (p, v) :: r => by simp [outSteps, writesOf, writesOf_outSteps D r]

theorem outSteps_kinds (D : C) : ∀ (outs : List (Endpoint E × C)) (s : LocalStep E C), s ∈ outSteps D outs →
    (∃ d, s = .compute d) ∨ ∃ p v, s = .write p D v ∧ (p, v) ∈ outs
  | [], _, h => absurd h List.not_mem_nil
  | (p, v) :: r, s, h => by
    simp only [outSteps, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨p, v, rfl, by simp⟩
    · rcases outSteps_kinds D r s h with h | ⟨p', v', h1, h2⟩
      · exact .inl h
      · exact .inr ⟨p', v', h1, List.mem_cons_of_mem _ h2⟩

theorem writesOf_transferSteps : ∀ tr : List (Endpoint E × Endpoint E), writesOf (transferSteps tr : List (LocalStep E C)) = []
  | [] => rfl
  | (p, g) :: r => by simp [transferSteps, writesOf, writesOf_transferSteps r]

theorem mem_transferSteps : ∀ (tr : List (Endpoint E × Endpoint E)) (s : LocalStep E C), s ∈ transferSteps tr →
    ∃ p g, s = .transfer p g ∧ (p, g) ∈ tr
  | [], _, h => absurd h List.not_mem_nil
  | (p, g) :: r, s, h => by
    simp only [transferSteps, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨p, g, rfl, by simp⟩
    · obtain ⟨p', g', h1, h2⟩ := mem_transferSteps r s h
      exact ⟨p', g', h1, List.mem_cons_of_mem _ h2⟩

/-- Steps that keep the endpoint `d` owned: reads, writes, computes, and transfers of other
    endpoints. -/
theorem owned_kept (d : Endpoint E) : ∀ (w : List (LocalStep E C)) {Λ Λ' : LocalView E C},
    (∀ s ∈ w, (∃ p u v, s = LocalStep.read p u v) ∨ (∃ d', s = LocalStep.compute d') ∨
      (∃ p d' v, s = LocalStep.write p d' v) ∨ ∃ p g, s = LocalStep.transfer p g ∧ p ≠ d) →
    viewAfterSteps Λ w = some Λ' → Λ.owned d → Λ'.owned d
  | [], _, _, _, hv, ho => by simp only [viewAfterSteps, Option.some.injEq] at hv; subst hv; exact ho
  | s :: w, Λ, Λ', hs, hv, ho => by
    have tl := fun s' (h' : s' ∈ w) => hs s' (List.mem_cons_of_mem _ h')
    rcases hs s List.mem_cons_self with ⟨p, u, v, rfl⟩ | ⟨d', rfl⟩ | ⟨p, d', v, rfl⟩ | ⟨p, g, rfl, hp⟩ <;>
      simp only [viewAfterSteps, applyLocalStep, Option.bind_some] at hv
    · exact owned_kept d w tl hv ho
    · exact owned_kept d w tl hv ho
    · exact owned_kept d w tl hv ho
    · exact owned_kept d w tl hv ⟨ho, .inl (Ne.symm hp)⟩

/-- What an intake of the witness does: reads and computes only, with the same endpoints; the
    reads noted in order; the work state, pending inputs, requests and key counter unchanged;
    the new tasks, each an accepted call read in the intake; and the RegistryRef unchanged, or
    accepted from `Pending(h)` by an `env(d)` read through `h` with `d` owned. -/
structure IntakeFacts (W : AgentWitness E Msg Hw Key Req Res) (Λ : LocalView E C) (x : AgentState E Msg Hw Key Req)
    (wi : List (LocalStep E C)) (Λk : LocalView E C) (xk : AgentState E Msg Hw Key Req) : Prop where
  view : viewAfterSteps Λ wi = some Λk
  steps : ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d
  hw : xk.hw = x.hw
  pendingInputs : xk.pendingInputs = x.pendingInputs
  outbox : xk.outbox = x.outbox
  nextKey : xk.nextKey = x.nextKey
  registryRef : xk.registryRef = x.registryRef ∨ ∃ hh d u μ, x.registryRef = .pending hh ∧
    xk.registryRef = .endpoint d ∧ W.π.env μ = some d ∧ LocalStep.read hh u (MessageMultiset.single μ) ∈ wi ∧ Λk.owned d
  fresh : xk.fresh = x.fresh ++ readsOf wi
  tasks : ∃ new, xk.tasks = new ++ x.tasks ∧ ∀ t ∈ new, ∃ (i : Nat), ∃ (u : C) (μ : Msg) (q : Req) (Λr : LocalView E C),
    i < wi.length ∧ wi[i]? = some (LocalStep.read t.1 u (MessageMultiset.single μ)) ∧
    W.protocol.call μ = some (t.2, q) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧ W.accepts Λr t.1 q

theorem intake_facts {Λ : LocalView E C} {x : AgentState E Msg Hw Key Req} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : AgentState E Msg Hw Key Req} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl, rfl, rfl, rfl, .inl rfl, by simp [readsOf],
      ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨p', m', he, hc⟩ := hh
    injection he with hp hm
    subst hp hm
    have keep : x1.hw = x.hw ∧ x1.pendingInputs = x.pendingInputs ∧ x1.fresh = x.fresh ++ [(p, m)] ∧
        x1.outbox = x.outbox ∧ x1.nextKey = x.nextKey := by
      rcases hc with rfl | ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, -, -, -, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨kh, kp, kf, ko, kn⟩ := keep
    have href : x1.registryRef = x.registryRef ∨ ∃ μ d, m = MessageMultiset.single μ ∧ x.registryRef = .pending p ∧
        W.π.env μ = some d ∧ Λ.owned d ∧ x1.registryRef = .endpoint d := by
      rcases hc with rfl | ⟨_, _, _, -, -, -, rfl⟩ | ⟨μ, d, hm, hpr, hen, hod, rfl⟩
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr ⟨μ, d, hm, hpr, hen, hod, rfl⟩
    have htake : ∀ i, viewAfterSteps Λ ((LocalStep.read p u m :: LocalStep.compute (W.enc x1) :: w).take (i + 2)) =
        viewAfterSteps { Λ with data := W.enc x1, incoming := setAt Λ.incoming p u } (w.take i) := fun i => rfl
    obtain ⟨new, hnew, hgr⟩ := ih.tasks
    have hshift : ∀ t ∈ new, ∃ (i : Nat), ∃ (u0 : C) (μ : Msg) (q : Req) (Λr : LocalView E C),
        i < (LocalStep.read p u m :: LocalStep.compute (W.enc x1) :: w).length ∧
        (LocalStep.read p u m :: LocalStep.compute (W.enc x1) :: w)[i]? =
          some (LocalStep.read t.1 u0 (MessageMultiset.single μ)) ∧
        W.protocol.call μ = some (t.2, q) ∧
        viewAfterSteps Λ ((LocalStep.read p u m :: LocalStep.compute (W.enc x1) :: w).take i) = some Λr ∧
        W.accepts Λr t.1 q := by
      intro t ht
      obtain ⟨i, u0, μ, q, Λr, hi, hs, hc', hv, ha⟩ := hgr t ht
      exact ⟨i + 2, u0, μ, q, Λr, by simp only [List.length_cons]; omega, hs, hc', by rw [htake]; exact hv, ha⟩
    refine ⟨ih.view, fun s hs => ?_, ih.hw.trans kh, ih.pendingInputs.trans kp, ih.outbox.trans ko,
      ih.nextKey.trans kn, ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact .inl ⟨_, _, _, rfl⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr ⟨_, rfl⟩
      · exact ih.steps s hs
    · rcases href with href | ⟨μ, d, rfl, hpr, hen, hod, h1⟩
      · rcases ih.registryRef with h2 | ⟨hh, d, u0, μ, h2, h3, hen, hrd, hod⟩
        · exact .inl (h2.trans href)
        · exact .inr ⟨hh, d, u0, μ, href ▸ h2, h3, hen, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrd), hod⟩
      · rcases ih.registryRef with h2 | ⟨hh, d', u0, μ', h2, h3, hen', hrd, hod'⟩
        · refine .inr ⟨p, d, u, μ, hpr, h2.trans h1, hen, List.mem_cons_self, ?_⟩
          refine owned_kept d w (fun s hs => ?_) ih.view hod
          rcases ih.steps s hs with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · rw [h1] at h2; cases h2
    · rw [ih.fresh, kf]; simp [readsOf]
    · rcases hc with rfl | ⟨μ, κ, q, rfl, hcall, ha, rfl⟩ | ⟨_, _, -, -, -, -, rfl⟩
      · exact ⟨new, hnew, hshift⟩
      · refine ⟨new ++ [(p, κ)], by rw [hnew]; simp, fun t ht => ?_⟩
        rcases List.mem_append.1 ht with ht | ht
        · exact hshift t ht
        · rw [List.mem_singleton.1 ht]
          exact ⟨0, u, μ, q, Λ, by simp, rfl, hcall, rfl, ha⟩
      · exact ⟨new, hnew, hshift⟩
  · intro _ _ _ i
    exact i.elim

/-- Pu1: no intake of the witness takes in external input. -/
theorem no_external_input {Λ : LocalView E C} {x : AgentState E Msg Hw Key Req} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : AgentState E Msg Hw Key Req} {evs : List (InputEvent E C (W.program I τ).Input)}
    (_ : (W.program I τ).Intake Λ x wi Λk xk evs) : ∀ e ∈ evs, ∃ p m, e = .channel p m := by
  intro e _
  cases e with
  | channel p m => exact ⟨p, m, rfl⟩
  | external i => exact i.elim

/-- The kinds of a transition's steps: computes, writes and transfers, a transfer never of the
    endpoint the RegistryRef names. -/
theorem transition_kinds {Λ : LocalView E C} {x x' : AgentState E Msg Hw Key Req} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') : ∀ s ∈ o, (∃ d, s = LocalStep.compute d) ∨ (∃ p D v, s = LocalStep.write p D v) ∨
      ∃ p g, s = LocalStep.transfer p g ∧ x.registryRef ≠ .endpoint p ∧ x.registryRef ≠ .pending p := by
  intro s hs
  rcases T with ⟨rfl, -⟩ | ⟨c, q, rq, μ, -, -, -, -, -, rfl⟩ | ⟨pend, rest, hw', outs, tr, rq, -, -, -, -, hk, -, rfl⟩
  · exact absurd hs List.not_mem_nil
  · rcases outSteps_kinds _ _ s hs with h | ⟨p, v, h, -⟩
    · exact .inl h
    · exact .inr (.inl ⟨p, _, v, h⟩)
  · rcases List.mem_append.1 hs with hs | hs
    · rcases outSteps_kinds _ _ s hs with h | ⟨p, v, h, -⟩
      · exact .inl h
      · exact .inr (.inl ⟨p, _, v, h⟩)
    · obtain ⟨p, g, rfl, hm⟩ := mem_transferSteps tr s hs
      exact .inr (.inr ⟨p, g, rfl, hk _ hm⟩)

/-- What a transition keeps: the tasks and the RegistryRef; it consumes the reads, and the key
    counter only grows. -/
theorem transition_state {Λ : LocalView E C} {x x' : AgentState E Msg Hw Key Req} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') : x'.fresh = [] ∧ x'.tasks = x.tasks ∧ x'.registryRef = x.registryRef ∧
      x.nextKey ≤ x'.nextKey := by
  rcases T with ⟨-, rfl⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, rfl, -⟩
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  · exact ⟨rfl, rfl, rfl, Nat.le_succ _⟩
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem transition_steps {Λ : LocalView E C} {x x' : AgentState E Msg Hw Key Req} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') : x'.fresh = [] ∧ LocalStep.terminate ∉ o ∧ (∀ p u v, LocalStep.read p u v ∉ o) ∧
      ∀ v e σ, LocalStep.spawn v e σ ∉ o := by
  refine ⟨(transition_state T).1, fun h => ?_, fun p u v h => ?_, fun v e σ h => ?_⟩ <;>
    rcases transition_kinds T _ h with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h', -⟩ <;> cases h'

theorem transition_reads {Λ : LocalView E C} {x x' : AgentState E Msg Hw Key Req} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') : readsOf o = [] := by
  have : ∀ w : List (LocalStep E C), (∀ s ∈ w, ∀ p u v, s ≠ LocalStep.read p u v) → readsOf w = [] := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons s w ih =>
      intro hs
      cases s with
      | read p u v => exact absurd rfl (hs _ List.mem_cons_self p u v)
      | _ => simp only [readsOf]; exact ih (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
  exact this o (fun s hs p u v he => (transition_steps T).2.2.1 p u v (he ▸ hs))

/-- Every non-empty commit of the Agent program: an intake from the decoded state, one
    transition, and the final Compute. -/
theorem commit_shape (hget : ∀ x, W.decode (W.enc x) = some x) {Λ : LocalView E C} {w : List (LocalStep E C)}
    (hB : W.agentProgram I τ Λ w) (hne : w ≠ []) :
    ∃ x0 wi Λk xk o x', W.decode Λ.data = some x0 ∧ W.IntakeFacts Λ x0 wi Λk xk ∧ W.Transition Λk xk o x' ∧
      w = wi ++ o ++ [.compute (W.enc x')] ∧ ∃ r, LocalExecution I.ℓ Λ w r := by
  obtain ⟨⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩, hcl⟩ := hB
  · exact absurd h0 hne
  have F := intake_facts hi
  have hf' : f = [.compute (W.enc x')] := by
    rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', ho⟩
    · rfl
    · rcases ht with ⟨rfl, -, -⟩ | ht
      · simp at ho
      · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) (transition_steps (Λ := Λk) ht).2.1
  subst hf'
  refine ⟨x0, wi, Λk, xk, o, x', hx0, F, ?_, hw, r, hl⟩
  rcases ht with ⟨rfl, rfl, hev⟩ | ht
  · -- an intake with no transition leaves reads unconsumed
    exfalso
    have hcl' := hcl _ (by rw [hw]; simp) x' (hget x')
    rw [F.fresh] at hcl'
    obtain ⟨e, evs', rfl⟩ : ∃ e evs', evs = e :: evs' := by
      cases evs with
      | nil => exact absurd rfl hev
      | cons e evs' => exact ⟨e, evs', rfl⟩
    cases hi with
    | channel _ _ _ => simp [readsOf] at hcl'
    | external ha _ _ => obtain ⟨_, _, he⟩ := ha; cases he
  · exact ht

theorem commit_not_terminate {Λ Λk : LocalView E C} {wi o : List (LocalStep E C)}
    {x0 xk x' : AgentState E Msg Hw Key Req} (F : W.IntakeFacts Λ x0 wi Λk xk) (T : W.Transition Λk xk o x')
    {r : Option (LocalView E C)} (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) r) :
    ∃ Λ', r = some Λ' := by
  cases r with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    exfalso
    have hterm := localExecutionPath_none_terminate hl.2
    rcases List.mem_append.1 hterm with hterm | hterm
    · rcases List.mem_append.1 hterm with hterm | hterm
      · rcases F.steps _ hterm with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · exact (transition_steps T).2.1 hterm
    · simp at hterm

/-- Every non-empty commit with its final view. -/
theorem step_facts (hget : ∀ x, W.decode (W.enc x) = some x) {cm : CommittedExecution E C}
    (hB : W.agentProgram I τ cm.view cm.steps) (hne : cm.steps ≠ []) :
    ∃ x0 wi Λk xk o x' Λ', W.decode cm.view.data = some x0 ∧ W.IntakeFacts cm.view x0 wi Λk xk ∧
      W.Transition Λk xk o x' ∧ cm.steps = wi ++ o ++ [.compute (W.enc x')] ∧ commitFinalView cm = some Λ' ∧
      W.decode Λ'.data = some x' := by
  obtain ⟨x0, wi, Λk, xk, o, x', hx0, F, T, hw, r, hl⟩ := commit_shape hget hB hne
  obtain ⟨Λ', rfl⟩ := commit_not_terminate F T (hw ▸ hl)
  refine ⟨x0, wi, Λk, xk, o, x', Λ', hx0, F, T, hw, ?_, ?_⟩
  · simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hl.2
  · rw [CEM.localExecution_data (hw ▸ hl), lpriv_append_compute]; exact hget x'

end AgentWitness

/-! ## The Agent contract -/

namespace AgentWitness

variable {W : AgentWitness E Msg Hw Key Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- The invariant at the start of commit `k`: no unconsumed read, and every task an accepted call
    read in an earlier commit. -/
structure Inv (W : AgentWitness E Msg Hw Key Req Res) (h : List (CommittedExecution E (MessageMultiset Msg)))
    (k : Nat) (x : AgentState E Msg Hw Key Req) : Prop where
  fresh : x.fresh = []
  tasks : ∀ t ∈ x.tasks, ∃ (ro : MessageOccurrence Msg) (q : Req), ReadOccurrence h ro t.1 ∧
    W.protocol.call ro.message = some (t.2, q) ∧ ro.step.1 < k ∧ ∃ Λ, viewAt h ro.step = some Λ ∧ W.accepts Λ t.1 q

section Commit

variable {h : List (CommittedExecution E (MessageMultiset Msg))} {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)}
  {x0 xk x' : AgentState E Msg Hw Key Req} {wi o : List (LocalStep E (MessageMultiset Msg))}
  {Λk : LocalView E (MessageMultiset Msg)}

/-- The tasks after the intake: each an accepted call read in this commit or an earlier one. -/
theorem task_read (hk : h[k]? = some cm) (F : W.IntakeFacts cm.view x0 wi Λk xk)
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) (hI : W.Inv h k x0) {t : Endpoint E × Key} (ht : t ∈ xk.tasks) :
    ∃ (ro : MessageOccurrence Msg) (q : Req), ReadOccurrence h ro t.1 ∧ W.protocol.call ro.message = some (t.2, q) ∧
      ro.step.1 ≤ k ∧ ∃ Λ, viewAt h ro.step = some Λ ∧ W.accepts Λ t.1 q := by
  obtain ⟨new, hnew, hgr⟩ := F.tasks
  rw [hnew] at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨i, u, μ, q, Λr, hi, hs, hc, hv, ha⟩ := hgr t ht
    have hs' : cm.steps[i]? = some (LocalStep.read t.1 u (MessageMultiset.single μ)) := by
      rw [hw, List.append_assoc, List.getElem?_append_left hi]; exact hs
    refine ⟨⟨(k, i), μ, 0⟩, q, ⟨u, _, ?_, by rw [count_single_self]; exact Nat.one_pos⟩, hc, Nat.le_refl _, Λr, ?_, ha⟩
    · simp only [stepAt, hk, Option.bind_some]; exact hs'
    · simp only [viewAt, hk, Option.bind_some]
      rw [hw, List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi)]; exact hv
  · obtain ⟨ro, q, h1, h2, h3, h4⟩ := hI.tasks t ht
    exact ⟨ro, q, h1, h2, Nat.le_of_lt h3, h4⟩

theorem inv_step (hk : h[k]? = some cm) (F : W.IntakeFacts cm.view x0 wi Λk xk) (T : W.Transition Λk xk o x')
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) (hI : W.Inv h k x0) : W.Inv h (k + 1) x' := by
  have htasks : x'.tasks = xk.tasks := (transition_state T).2.1
  refine ⟨(transition_steps T).1, fun t ht => ?_⟩
  rw [htasks] at ht
  obtain ⟨ro, q, h1, h2, h3, h4⟩ := task_read hk F hw hI ht
  exact ⟨ro, q, h1, h2, by omega, h4⟩

/-- The commit's reads are the reads noted by its intake. -/
theorem commit_reads (hI : W.Inv h k x0) (F : W.IntakeFacts cm.view x0 wi Λk xk) (T : W.Transition Λk xk o x')
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) : readsOf cm.steps = xk.fresh := by
  have ho : readsOf o = [] := transition_reads T
  rw [hw, readsOf_append, readsOf_append, ho, F.fresh, hI.fresh]
  simp [readsOf]

theorem intake_writes (F : W.IntakeFacts cm.view x0 wi Λk xk) : writesOf wi = [] := by
  have : ∀ w : List (LocalStep E (MessageMultiset Msg)),
      (∀ s ∈ w, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d) → writesOf w = [] := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons s w ih =>
      intro hs
      rcases hs s (List.mem_cons_self) with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
        simp only [writesOf] <;> exact ih (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
  exact this wi F.steps

end Commit

section History

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : AgentState E Msg Hw Key Req}
  (h0 : W.decode d0 = some x00) (hinit : (W.program I τ).Init x00)
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, W.agentProgram I τ c.view c.steps)
include hget h0 hinit hl hB

theorem inv_all : ∀ (k : Nat) (cm : CommittedExecution E (MessageMultiset Msg)), h[k]? = some cm →
    ∃ x, W.decode cm.view.data = some x ∧ W.Inv h k x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨x00, hd ▸ h0, hinit.1, fun _ ht => by rw [hinit.2] at ht; exact absurd ht List.not_mem_nil⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hI⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      refine ⟨x, hp ▸ hx, hI.fresh, fun t ht => ?_⟩
      obtain ⟨ro, q, h1, h2, h3, h4⟩ := hI.tasks t ht
      exact ⟨ro, q, h1, h2, by omega, h4⟩
    · obtain ⟨x0, wi, Λk, xk, o, x', Λ', hx0, F, T, hw, hv, hx'⟩ := step_facts hget (hB _ (List.getElem_mem hlt)) hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      exact ⟨x', by rw [← hp]; exact hx', inv_step hc F T hw hI⟩

/-- An advancing commit of the witness: its transition's `𝓕_A` step is the commit's. -/
theorem advancing_of_step {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)} {x0 xk x' : AgentState E Msg Hw Key Req}
    {wi : List (LocalStep E (MessageMultiset Msg))} {Λk Λ' : LocalView E (MessageMultiset Msg)}
    (hx0 : W.decode cm.view.data = some x0) (hI : W.Inv h k x0) (F : W.IntakeFacts cm.view x0 wi Λk xk)
    {pend rest : List (Endpoint E × MessageMultiset Msg)} {hw' : Hw} {outs : List (Endpoint E × MessageMultiset Msg)}
    (hperm : (pend ++ rest).Perm xk.pendingInputs) (hF : W.F xk.hw (xk.fresh, pend) hw' outs)
    {tr : List (Endpoint E × Endpoint E)} {o : List (LocalStep E (MessageMultiset Msg))}
    (T : W.Transition Λk xk o x') (hx'w : x'.hw = hw') (ho : o = outSteps (W.enc x') outs ++ transferSteps tr)
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) (hv : commitFinalView cm = some Λ')
    (hx' : W.decode Λ'.data = some x') : W.agent.Advancing cm := by
  refine ⟨x0.hw, x0, Λ', hw', x', by simp [agent, hx0], hv, by simp [agent, hx', hx'w], pend, rest, ?_, ?_⟩
  · show (pend ++ rest).Perm x0.pendingInputs
    rw [← F.pendingInputs]; exact hperm
  · show W.F x0.hw (readsOf cm.steps, pend) hw' (writesOf cm.steps)
    rw [commit_reads hI F T hw, hw, ho, writesOf_append, writesOf_append, writesOf_append, intake_writes F,
      writesOf_outSteps, writesOf_transferSteps, ← F.hw]
    simpa [writesOf] using hF

/-- **The Agent contract for the witness**, on every linked history of its commits
    from data with no unconsumed read and no task. -/
theorem satisfies_contract : W.agent.Contract h where
  advance := by
    intro cm hcm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x0, hx0, hI⟩ := inv_all hget h0 hinit hl hB k cm hk
    by_cases hne : cm.steps = []
    · exact .inr (.inl ⟨x0.hw, x0, cm.view, x0, by simp [agent, hx0], by simp [commitFinalView, hne, viewAfterSteps],
        by simp [agent, hx0]⟩)
    obtain ⟨x1, wi, Λk, xk, o, x', Λ', hx1, F, T, hw, hv, hx'⟩ := step_facts hget (hB _ hcm) hne
    rw [hx0] at hx1; injection hx1 with hx1; subst hx1
    have T' := T
    have stut : x'.hw = xk.hw → W.agent.Advancing cm ∨ W.agent.Stuttering cm ∨
        (commitFinalView cm = none ∧ ∃ st, W.agent.decode cm.view.data = some st) := fun hh =>
      .inr (.inl ⟨x0.hw, x0, Λ', x', by simp [agent, hx0], hv, by simp [agent, hx', hh, F.hw]⟩)
    rcases T with ⟨-, hx'e⟩ | ⟨_, _, _, _, -, -, -, -, hx'e, -⟩ | ⟨pend, rest, hw', outs, tr, rq, hperm, hF, -, -, -, hx'e, ho⟩
    · exact stut (by rw [hx'e])
    · exact stut (by rw [hx'e])
    · exact .inl (advancing_of_step hget h0 hinit hl hB hx0 hI F hperm hF T' (by rw [hx'e]) ho hw hv hx')
  grounded := by
    intro cb mo κ r hwo hr
    change W.protocol.reply mo.message = some (κ, .ok r) at hr
    rcases mo with ⟨⟨k, j⟩, μm, c⟩
    obtain ⟨dd, v, hs, hc⟩ := hwo
    cases hk : h[k]? with
    | none => simp [stepAt, hk] at hs
    | some cm =>
    simp only [stepAt, hk, Option.bind_some] at hs
    obtain ⟨x0, hx0, hI⟩ := inv_all hget h0 hinit hl hB k cm hk
    have hne : cm.steps ≠ [] := fun h' => by simp [h'] at hs
    obtain ⟨x1, wi, Λk, xk, o, x', Λ', hx1, F, T, hw, hv, hx'⟩ := step_facts hget (hB _ (List.mem_of_getElem? hk)) hne
    rw [hx0] at hx1; injection hx1 with hx1; subst hx1
    have hmem : LocalStep.write cb dd v ∈ o := by
      have hm : LocalStep.write cb dd v ∈ cm.steps := List.mem_of_getElem? hs
      rw [hw] at hm
      rcases List.mem_append.1 hm with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · rcases F.steps _ hm with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
        · exact hm
      · simp at hm
    have T' := T
    have hpos : 0 < MessageMultiset.count μm v := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
    rcases T with ⟨rfl, -⟩ | ⟨c', q', rq, μ, -, rfl, -, hnr, -, rfl⟩ |
      ⟨pend, rest, hw', outs, tr, rq, hperm, hF, -, hrt, -, hx'e, rfl⟩
    · exact absurd hmem List.not_mem_nil
    · rcases outSteps_kinds _ _ _ hmem with ⟨_, h'⟩ | ⟨p, v', h', hpv⟩
      · cases h'
      simp only [LocalStep.write.injEq] at h'
      obtain ⟨rfl, -, rfl⟩ := h'
      simp only [List.mem_singleton, Prod.mk.injEq] at hpv
      obtain ⟨-, rfl⟩ := hpv
      have : μm = W.callMsg (W.keyOf xk.nextKey) q' := count_single_pos hpos
      rw [this, hnr] at hr; cases hr
    rcases List.mem_append.1 hmem with hmem | hmem
    rotate_left
    · obtain ⟨_, _, h', -⟩ := mem_transferSteps tr _ hmem; cases h'
    rcases outSteps_kinds _ outs _ hmem with ⟨_, h'⟩ | ⟨p, v', h', hpv⟩
    · cases h'
    simp only [LocalStep.write.injEq] at h'
    obtain ⟨rfl, -, rfl⟩ := h'
    obtain ⟨ro, q, h1, h2, h3, h4⟩ := task_read hk F hw hI (hrt cb v hpv μm κ r hpos hr)
    refine ⟨ro, q, h1, h2, h3, h4, cm, rfl,
      advancing_of_step hget h0 hinit hl hB hx0 hI F hperm hF T' (by rw [hx'e]) rfl hw hv hx', μm, v, ?_, hr, hpos⟩
    rw [hw, writesOf_append, writesOf_append, writesOf_append, writesOf_outSteps, writesOf_transferSteps]
    simp [hpv]

end History

variable (W) in
/-- The Agent's environment representation (roles and environments): its RegistryRef; it is not a registry. -/
def environment : EnvironmentInterpretation E (MessageMultiset Msg) :=
  ⟨fun d => (W.decode d).map (·.registryRef), fun _ => False, fun _ _ => False, fun _ _ => False⟩

variable (W) in
/-- The harness writes no call message among its outputs: its calls go through the requests of
    its further outputs, under program-managed keys. -/
def HarnessCallFree : Prop :=
  ∀ hw ι hw' outs, W.F hw ι hw' outs → ∀ p v, (p, v) ∈ outs → ∀ μ, 0 < MessageMultiset.count μ v →
    W.protocol.call μ = none

/-- A write of a commit is in its transition. -/
theorem write_in_transition {cm : CommittedExecution E (MessageMultiset Msg)} {x0 xk x' : AgentState E Msg Hw Key Req}
    {wi o : List (LocalStep E (MessageMultiset Msg))} {Λk : LocalView E (MessageMultiset Msg)}
    (F : W.IntakeFacts cm.view x0 wi Λk xk) (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) {i : Nat}
    {p : Endpoint E} {d v : MessageMultiset Msg} (hs : cm.steps[i]? = some (LocalStep.write p d v)) :
    LocalStep.write p d v ∈ o := by
  have hm : LocalStep.write p d v ∈ cm.steps := List.mem_of_getElem? hs
  rw [hw] at hm
  rcases List.mem_append.1 hm with hm | hm
  · rcases List.mem_append.1 hm with hm | hm
    · rcases F.steps _ hm with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · exact hm
  · simp at hm

/-- Caller discipline on one commit: a call message the commit writes is the call issued under the key counter
    of its view, for the first queued request, and the counter advances. -/
theorem commit_calls (hfree : W.HarnessCallFree) {cm : CommittedExecution E (MessageMultiset Msg)}
    {x0 xk x' : AgentState E Msg Hw Key Req} {wi o : List (LocalStep E (MessageMultiset Msg))}
    {Λk : LocalView E (MessageMultiset Msg)} (F : W.IntakeFacts cm.view x0 wi Λk xk) (T : W.Transition Λk xk o x')
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) {c : Endpoint E} {μ : Msg} {κ : Key} {q : Req}
    (hwr : WritesMessage cm c μ) (hc : W.protocol.call μ = some (κ, q)) :
    κ = W.keyOf x0.nextKey ∧ x'.nextKey = x0.nextKey + 1 ∧ ∃ rq, xk.outbox = (c, q) :: rq := by
  obtain ⟨i, d, v, hs, hcnt⟩ := hwr
  have hmem := write_in_transition F hw hs
  rcases T with ⟨rfl, -⟩ | ⟨c', q', rq, μ', hob, rfl, hcall, -, rfl, rfl⟩ |
    ⟨pend, rest, hw', outs, tr, rq, -, hF, -, -, -, -, rfl⟩
  · exact absurd hmem List.not_mem_nil
  · rcases outSteps_kinds _ _ _ hmem with ⟨_, h'⟩ | ⟨p, v', h', hpv⟩
    · cases h'
    simp only [LocalStep.write.injEq] at h'
    obtain ⟨rfl, -, rfl⟩ := h'
    simp only [List.mem_singleton, Prod.mk.injEq] at hpv
    obtain ⟨rfl, rfl⟩ := hpv
    rw [count_single_pos hcnt, hcall] at hc
    injection hc with hc; injection hc with h1 h2; subst h1 h2
    exact ⟨by rw [F.nextKey], by simp [F.nextKey], rq, hob⟩
  · rcases List.mem_append.1 hmem with hmem | hmem
    · rcases outSteps_kinds _ outs _ hmem with ⟨_, h'⟩ | ⟨p, v', h', hpv⟩
      · cases h'
      simp only [LocalStep.write.injEq] at h'
      obtain ⟨rfl, -, rfl⟩ := h'
      rw [hfree _ _ _ _ hF c v hpv μ hcnt] at hc; cases hc
    · obtain ⟨_, _, h', -⟩ := mem_transferSteps tr _ hmem; cases h'

section Keys

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : AgentState E Msg Hw Key Req}
  (h0 : W.decode d0 = some x00) {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, W.agentProgram I τ c.view c.steps) (hfree : W.HarnessCallFree)
include hget h0 hl hB hfree

/-- Every call the history writes before commit `k` carries a key issued below the counter at
    the start of commit `k`. -/
theorem keys_below : ∀ (k : Nat) (cm : CommittedExecution E (MessageMultiset Msg)), h[k]? = some cm →
    ∃ x, W.decode cm.view.data = some x ∧ ∀ j < k, ∀ cmj c μ κ q, h[j]? = some cmj → WritesMessage cmj c μ →
      W.protocol.call μ = some (κ, q) → ∃ n, κ = W.keyOf n ∧ n < x.nextKey := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨x00, hd ▸ h0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hI⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      refine ⟨x, hp ▸ hx, fun j hj cmj c μ κ q hcj hwr hcl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hI j hj cmj c μ κ q hcj hwr hcl
      · rw [hc] at hcj; injection hcj with hcj; subst hcj
        obtain ⟨i, _, _, hs, -⟩ := hwr
        rw [hne] at hs; simp at hs
    · obtain ⟨x0, wi, Λk, xk, o, x', Λ', hx0, F, T, hw, hv, hx'⟩ := step_facts hget (hB _ (List.getElem_mem hlt)) hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hle : x.nextKey ≤ x'.nextKey := F.nextKey ▸ (transition_state T).2.2.2
      refine ⟨x', by rw [← hp]; exact hx', fun j hj cmj c μ κ q hcj hwr hcl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · obtain ⟨n, h1, h2⟩ := hI j hj cmj c μ κ q hcj hwr hcl
        exact ⟨n, h1, Nat.lt_of_lt_of_le h2 hle⟩
      · rw [hc] at hcj; injection hcj with hcj; subst hcj
        obtain ⟨h1, h2, -⟩ := commit_calls hfree F T hw hwr hcl
        exact ⟨x.nextKey, h1, by omega⟩

/-- **Caller discipline for the witness's calls**: on a linked history whose
    harness writes no call message itself, a key is written in a call by one commit only, through
    one endpoint, for one request: a key on a channel never denotes two different requests. -/
theorem calls_keyed (hinj : Function.Injective W.keyOf) {j k : Nat} {cmj cmk : CommittedExecution E (MessageMultiset Msg)}
    (hj : h[j]? = some cmj) (hk : h[k]? = some cmk) {c c' : Endpoint E} {μ μ' : Msg} {κ : Key} {q q' : Req}
    (hw1 : WritesMessage cmj c μ) (hc1 : W.protocol.call μ = some (κ, q))
    (hw2 : WritesMessage cmk c' μ') (hc2 : W.protocol.call μ' = some (κ, q')) : j = k ∧ c = c' ∧ q = q' := by
  have facts : ∀ {i : Nat} {cm : CommittedExecution E (MessageMultiset Msg)} {c : Endpoint E} {μ : Msg} {q : Req},
      h[i]? = some cm → WritesMessage cm c μ → W.protocol.call μ = some (κ, q) →
      ∃ x, W.decode cm.view.data = some x ∧ κ = W.keyOf x.nextKey ∧ ∃ (c0 : Endpoint E) (q0 : Req),
        ∀ c'' q'' μ'', WritesMessage cm c'' μ'' → W.protocol.call μ'' = some (κ, q'') → c'' = c0 ∧ q'' = q0 := by
    intro i cm c μ q hi hwr hcl
    have hne : cm.steps ≠ [] := by
      intro he; obtain ⟨_, _, _, hs, -⟩ := hwr; rw [he] at hs; simp at hs
    obtain ⟨x0, wi, Λk, xk, o, x', Λ', hx0, F, T, hw, -, -⟩ := step_facts hget (hB _ (List.mem_of_getElem? hi)) hne
    obtain ⟨h1, -, rq, hob⟩ := commit_calls hfree F T hw hwr hcl
    refine ⟨x0, hx0, h1, c, q, fun c'' q'' μ'' hw'' hc'' => ?_⟩
    obtain ⟨-, -, rq', hob'⟩ := commit_calls hfree F T hw hw'' hc''
    rw [hob] at hob'; injection hob' with e1; injection e1 with e1 e2; exact ⟨e1.symm, e2.symm⟩
  obtain ⟨xj, hxj, hκj, c0, q0, houtj⟩ := facts hj hw1 hc1
  obtain ⟨xk, hxk, hκk, -, -, -⟩ := facts hk hw2 hc2
  rcases Nat.lt_trichotomy j k with hjk | rfl | hjk
  · obtain ⟨y, hy, hb⟩ := keys_below hget h0 hl hB hfree k cmk hk
    rw [hxk] at hy; injection hy with hy; subst hy
    obtain ⟨n, hn, hlt⟩ := hb j hjk cmj c μ κ q hj hw1 hc1
    rw [hκk] at hn; have := hinj hn; rw [← this] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · rw [hj] at hk; injection hk with hk; subst hk
    obtain ⟨a1, b1⟩ := houtj c q μ hw1 hc1
    obtain ⟨a2, b2⟩ := houtj c' q' μ' hw2 hc2
    exact ⟨rfl, a1.trans a2.symm, b1.trans b2.symm⟩
  · obtain ⟨y, hy, hb⟩ := keys_below hget h0 hl hB hfree j cmj hj
    rw [hxj] at hy; injection hy with hy; subst hy
    obtain ⟨n, hn, hlt⟩ := hb k hjk cmk c' μ' κ q' hk hw2 hc2
    rw [hκj] at hn; have := hinj hn; rw [← this] at hlt; exact absurd hlt (Nat.lt_irrefl _)

end Keys

section Acceptance

variable (hget : ∀ x, W.decode (W.enc x) = some x) {h : List (CommittedExecution E (MessageMultiset Msg))}
  (hB : ∀ c ∈ h, W.agentProgram I τ c.view c.steps)
include hget hB

/-- **The initial environment contract environment acceptance for the witness**
    (`EnvironmentAcceptanceContract`, H3's conformance part): from `Pending(h)` a commit stays `Pending(h)`
    or ends in `Endpoint(d)` after reading `env(d)` through `h`, with `d` owned at its end (the commit's
    transfers never move the RegistryRef's endpoint); from `Endpoint(d)` it stays. -/
theorem accepts_environment : EnvironmentAcceptanceContract W.π W.environment h := by
  intro cm hcm Λ' hv
  have href : ∀ {d : MessageMultiset Msg} {x : AgentState E Msg Hw Key Req}, W.decode d = some x →
      W.environment.registryRef d = some x.registryRef := by
    intro d x hx; simp [environment, hx]
  by_cases hne : cm.steps = []
  · rw [hne] at hv; simp only [viewAfterSteps, Option.some.injEq] at hv; subst hv
    exact ⟨fun hh he => .inl he, fun d he _ => he⟩
  obtain ⟨x0, wi, Λk, xk, o, x', Λ'', hx0, F, T, hw, hv', hx'⟩ := step_facts hget (hB _ hcm) hne
  have hv'' : commitFinalView cm = some Λ' := hv
  rw [hv'] at hv''; injection hv'' with hv''; subst hv''
  have hre := (transition_state T).2.2.1
  rw [href hx0, href hx']
  rcases F.registryRef with h1 | ⟨hh, d, u, μ, h1, h2, hen, hrd, hod⟩
  · rw [hre, h1]; exact ⟨fun hh he => .inl he, fun d he _ => he⟩
  · rw [hre, h2, h1]
    refine ⟨fun hh' he => ?_, fun d' he _ => by cases he⟩
    injection he with he; injection he with he; subst he
    have hrest : viewAfterSteps Λk (o ++ [LocalStep.compute (W.enc x')]) = some Λ'' := by
      have h3 : viewAfterSteps cm.view cm.steps = some Λ'' := hv'
      rw [hw, List.append_assoc, viewAfterSteps_append, F.view, Option.bind_some] at h3
      exact h3
    have hown : Λ''.owned d := by
      refine owned_kept d _ (fun s hs => ?_) hrest hod
      rcases List.mem_append.1 hs with hs | hs
      · rcases transition_kinds T s hs with h' | h' | ⟨p, g, rfl, hp, -⟩
        · exact .inr (.inl h')
        · exact .inr (.inr (.inl h'))
        · refine .inr (.inr (.inr ⟨p, g, rfl, fun hpd => hp ?_⟩))
          rw [h2, hpd]
      · simp only [List.mem_singleton] at hs; subst hs; exact .inr (.inl ⟨_, rfl⟩)
    have hmem : LocalStep.read hh u (MessageMultiset.single μ) ∈ cm.steps := by
      rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ hrd)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
    refine .inr ⟨d, rfl, hown, fun h => h, fun h => absurd h id, j, u, _, hj, μ, hen, ?_⟩
    rw [count_single_self]; exact Nat.one_pos

end Acceptance

/-- The Standard Program Model validity of the Agent witness: the encoding decodes and is typed, and the
    acceptance policy is observable. Its transitions spawn nothing and read nothing. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q) :
    (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' ⟨p, m, rfl, h | ⟨μ, κ, q, hm, hc, ha, hx⟩ | ⟨μ, d, hm, hpr, hen, hod, hx⟩⟩
    · exact ⟨p, m, rfl, .inl h⟩
    · exact ⟨p, m, rfl, .inr (.inl ⟨μ, κ, q, hm, hc, hobs _ _ hA _ _ ha, hx⟩)⟩
    · exact ⟨p, m, rfl, .inr (.inr ⟨μ, d, hm, hpr, hen, (hA.owned d).1 hod, hx⟩)⟩
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed Λ x o x' v e σ T hs := absurd hs ((transition_steps (Λ := Λ) T).2.2.2 v e σ)
  no_read Λ x o x' p u v T := (transition_steps (Λ := Λ) T).2.2.1 p u v

/-- The Agent program's relation is observable: program refinement for the translation, and `Cleared` reads
    only the steps. -/
theorem agentProgram_agree_iff (hV : (W.program I τ).WellFormed) {Λ1 Λ2 : LocalView E (MessageMultiset Msg)}
    (h : Λ1.Agree Λ2) (w : List (LocalStep E (MessageMultiset Msg))) :
    W.agentProgram I τ Λ1 w ↔ W.agentProgram I τ Λ2 w := by
  unfold agentProgram
  rw [StandardProgram.translation_agree_iff hV h w]

theorem agentProgram_legal {Λ : LocalView E (MessageMultiset Msg)} {w : List (LocalStep E (MessageMultiset Msg))}
    (hB : W.agentProgram I τ Λ w) (hw : w ≠ []) : ∃ r, LocalExecution I.ℓ Λ w r :=
  StandardProgram.translation_legal hB.1 hw

theorem agentProgram_keeps_type (hV : (W.program I τ).WellFormed) {Λ Λ' : LocalView E (MessageMultiset Msg)}
    {w : List (LocalStep E (MessageMultiset Msg))} (hB : W.agentProgram I τ Λ w)
    (hl : LocalExecution I.ℓ Λ w (some Λ')) : typeOf I Λ'.data = some τ :=
  StandardProgram.translation_keeps_type hV hB.1 hl

theorem agentProgram_spawns_typed (hV : (W.program I τ).WellFormed) {Λ : LocalView E (MessageMultiset Msg)}
    {w : List (LocalStep E (MessageMultiset Msg))} {v : MessageMultiset Msg} {e : E} {σ : Sign}
    (hB : W.agentProgram I τ Λ w) (hs : LocalStep.spawn v e σ ∈ w) : TypedInitialData I v :=
  StandardProgram.translation_spawns_typed hV hB.1 hs

end AgentWitness

/-- The empty history satisfies the Agent contract. -/
theorem Agent.contract_nil {Xd Pend : Type} (A : Agent E Msg Hw Xd Pend Key Req Res) : A.Contract [] where
  advance _ h := absurd h List.not_mem_nil
  grounded _ _ _ _ hw := by obtain ⟨_, _, hst, _⟩ := hw; simp [stepAt] at hst

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The Agent contract along a Core run: an executor `cre` whose commits follow the Agent witness's
    program (conformance) and whose creation data decode with no unconsumed read and no task
    satisfies the Agent contract on its retained history at every prefix of the run, restores
    included. -/
theorem AgentWitness.satisfies_contract_throughout
    {W : AgentWitness (ChannelName E0 X) Msg Hw Key Req Res}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hget : ∀ x, W.decode (W.enc x) = some x) {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d →
      ∃ x, W.decode d = some x ∧ (W.program I τ).Init x)
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, W.agentProgram I τ c.view c.steps) cre tr) :
    SatisfiedThroughout (fun h => W.agent.Contract h) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil => exact Agent.contract_nil _
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    obtain ⟨x, hx, hix⟩ := hinit t ht _ hd
    exact AgentWitness.satisfies_contract hget hx hix (hd ▸ hl) hB'

end Run

end Witness

end Entelia.SEL
