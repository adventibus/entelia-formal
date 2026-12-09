/-
  Entelia-SEL — Witness: a pure standard Agent (revision 5 draft D7, SEL5 A1–A2; D17 stage 6)

  A loop Agent for any external semantics `𝓕_A`, call protocol and acceptance policy. It
  satisfies the Agent contract (`Agent.Contract`: A1 advance or stutter, A2 task replies
  grounded) on every history linked from data with no unconsumed read and no task, and commits
  no external input (Pu1): its program has no external input type.

  The state is `(h, x)`: the work state `hw` and program data `x`, which holds the committed
  pending inputs, the reads of the current commit (`fresh`) and the accepted tasks.
  * Handlers: every read is noted in `fresh`, in order; a single call message `call(κ, q)` read
    through `c̄` and accepted by `Acc(Λ, c̄, q)` is also recorded as the task `(c̄, κ)`.
  * Transitions: store the commit's reads as committed pending inputs (a stuttering commit), or
    take one `𝓕_A` step `(hw, (fresh, pend), hw', outs)` with `pend` a selection of the pending
    inputs, writing exactly `outs`; an output that carries an ok-reply with key `κ` through `c̄`
    is allowed only for a recorded task `(c̄, κ)`.

  As for the standard registry (D17.6), a C9 translation may take in reads and end the commit
  with no transition. A1 relates an advancing commit's own reads to its `𝓕_A` step, so the
  program is restricted to local executions that end with no unconsumed read (`agentProgram`:
  the C9 translation and `Cleared`); `Cleared` reads only the steps, so the SEM clauses follow
  from P-1.

  Choices of this witness, not SEL requirements: one `𝓕_A` step per advancing commit; outputs
  are writes only (no transfer, spawn or close); tasks are kept once recorded.
-/

import Entelia.SEL.Agent
import Entelia.SEL.Witness.Tool

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg Hw Key Req Res : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

/-- The Agent witness's state: the work state, the committed pending inputs, the reads of the
    current commit, and the accepted tasks `(c̄, κ)`. -/
structure AgentState (E Msg Hw Key : Type) where
  hw : Hw
  pendingInputs : List (Endpoint E × MessageMultiset Msg)
  fresh : List (Endpoint E × MessageMultiset Msg)
  tasks : List (Endpoint E × Key)

/-- The parameters of the Agent witness: the external semantics, the call protocol, the
    acceptance policy and the state encoding. -/
structure AgentWitness (E Msg Hw Key Req Res : Type) where
  F : Hw → List (Endpoint E × MessageMultiset Msg) × List (Endpoint E × MessageMultiset Msg) → Hw →
    List (Endpoint E × MessageMultiset Msg) → Prop
  protocol : Call.Protocol Msg Key Req Res
  accepts : Call.AcceptancePolicy E Msg Req
  enc : AgentState E Msg Hw Key → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (AgentState E Msg Hw Key)

namespace AgentWitness

variable (W : AgentWitness E Msg Hw Key Req Res)

/-- The Agent the witness implements: pending inputs are committed reads. -/
def agent : Agent E Msg Hw (AgentState E Msg Hw Key) (Endpoint E × MessageMultiset Msg) Key Req Res where
  F := W.F
  decode d := (W.decode d).map (fun x => (x.hw, x))
  pending x := x.pendingInputs
  protocol := W.protocol
  accepts := W.accepts

/-- Writing the outputs `outs` in order, the data becoming `D`. -/
def outSteps (D : C) : List (Endpoint E × C) → List (LocalStep E C)
  | [] => []
  | (p, v) :: r => .compute (D + v) :: .write p D v :: outSteps D r

/-- Every ok-reply among the outputs answers a recorded task through its end. -/
def RepliesTasked (tasks : List (Endpoint E × Key)) (outs : List (Endpoint E × C)) : Prop :=
  ∀ p v, (p, v) ∈ outs → ∀ μ κ r, 0 < MessageMultiset.count μ v → W.protocol.reply μ = some (κ, .ok r) → (p, κ) ∈ tasks

/-- The handlers: a read is noted; an accepted single call is also recorded as a task. -/
def Handler (Λ : LocalView E C) (x : AgentState E Msg Hw Key) (e : InputEvent E C Empty)
    (x' : AgentState E Msg Hw Key) : Prop :=
  ∃ p m, e = .channel p m ∧
    (x' = { x with fresh := x.fresh ++ [(p, m)] } ∨
     ∃ μ κ q, m = MessageMultiset.single μ ∧ W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧
       x' = { x with fresh := x.fresh ++ [(p, m)], tasks := (p, κ) :: x.tasks })

/-- The transitions: store the reads as pending inputs, or one `𝓕_A` step. -/
def Transition (_ : LocalView E C) (x : AgentState E Msg Hw Key) (o : List (LocalStep E C))
    (x' : AgentState E Msg Hw Key) : Prop :=
  (o = [] ∧ x' = { x with pendingInputs := x.pendingInputs ++ x.fresh, fresh := [] }) ∨
  (∃ pend rest hw' outs, (pend ++ rest).Perm x.pendingInputs ∧ W.F x.hw (x.fresh, pend) hw' outs ∧
    W.RepliesTasked x.tasks outs ∧ x' = { x with hw := hw', pendingInputs := rest, fresh := [] } ∧
    o = outSteps (W.enc x') outs)

/-- D7: the Agent as a Standard Program (C9) with no external input (Pu1). -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := AgentState E Msg Hw Key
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

/-- The program of the Agent type: the C9 translation restricted to local executions that end
    with no unconsumed read. -/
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

theorem readsOf_outSteps (D : C) : ∀ outs : List (Endpoint E × C), readsOf (outSteps D outs) = []
  | [] => rfl
  | (p, v) :: r => by simp [outSteps, readsOf, readsOf_outSteps D r]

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

/-- What an intake of the witness does: reads and computes only, with the same endpoints; the
    reads noted in order; the work state and pending inputs unchanged; and the new tasks, each an
    accepted call read in the intake. -/
structure IntakeFacts (W : AgentWitness E Msg Hw Key Req Res) (Λ : LocalView E C) (x : AgentState E Msg Hw Key)
    (wi : List (LocalStep E C)) (Λk : LocalView E C) (xk : AgentState E Msg Hw Key) : Prop where
  view : viewAfterSteps Λ wi = some Λk
  steps : ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d
  hw : xk.hw = x.hw
  pendingInputs : xk.pendingInputs = x.pendingInputs
  fresh : xk.fresh = x.fresh ++ readsOf wi
  tasks : ∃ new, xk.tasks = new ++ x.tasks ∧ ∀ t ∈ new, ∃ (i : Nat), ∃ (u : C) (μ : Msg) (q : Req) (Λr : LocalView E C),
    i < wi.length ∧ wi[i]? = some (LocalStep.read t.1 u (MessageMultiset.single μ)) ∧
    W.protocol.call μ = some (t.2, q) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧ W.accepts Λr t.1 q

theorem intake_facts {Λ : LocalView E C} {x : AgentState E Msg Hw Key} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : AgentState E Msg Hw Key} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl, rfl, by simp [readsOf],
      ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨p', m', he, hc⟩ := hh
    injection he with hp hm
    subst hp hm
    have keep : x1.hw = x.hw ∧ x1.pendingInputs = x.pendingInputs ∧ x1.fresh = x.fresh ++ [(p, m)] := by
      rcases hc with rfl | ⟨_, _, _, -, -, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨kh, kp, kf⟩ := keep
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
    refine ⟨ih.view, fun s hs => ?_, ih.hw.trans kh, ih.pendingInputs.trans kp, ?_, ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact .inl ⟨_, _, _, rfl⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr ⟨_, rfl⟩
      · exact ih.steps s hs
    · rw [ih.fresh, kf]; simp [readsOf]
    · rcases hc with rfl | ⟨μ, κ, q, rfl, hcall, ha, rfl⟩
      · exact ⟨new, hnew, hshift⟩
      · refine ⟨new ++ [(p, κ)], by rw [hnew]; simp, fun t ht => ?_⟩
        rcases List.mem_append.1 ht with ht | ht
        · exact hshift t ht
        · rw [List.mem_singleton.1 ht]
          exact ⟨0, u, μ, q, Λ, by simp, rfl, hcall, rfl, ha⟩
  · intro _ _ _ i
    exact i.elim

/-- Pu1: no intake of the witness takes in external input. -/
theorem no_external_input {Λ : LocalView E C} {x : AgentState E Msg Hw Key} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : AgentState E Msg Hw Key} {evs : List (InputEvent E C (W.program I τ).Input)}
    (_ : (W.program I τ).Intake Λ x wi Λk xk evs) : ∀ e ∈ evs, ∃ p m, e = .channel p m := by
  intro e _
  cases e with
  | channel p m => exact ⟨p, m, rfl⟩
  | external i => exact i.elim

theorem transition_steps {Λ : LocalView E C} {x x' : AgentState E Msg Hw Key} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') : x'.fresh = [] ∧ LocalStep.terminate ∉ o ∧ (∀ p u v, LocalStep.read p u v ∉ o) ∧
      ∀ v e σ, LocalStep.spawn v e σ ∉ o := by
  rcases T with ⟨rfl, rfl⟩ | ⟨pend, rest, hw', outs, -, -, -, rfl, rfl⟩
  · exact ⟨rfl, List.not_mem_nil, fun _ _ _ h => List.not_mem_nil h, fun _ _ _ h => List.not_mem_nil h⟩
  · refine ⟨rfl, fun h => ?_, fun p u v h => ?_, fun v e σ h => ?_⟩ <;>
      rcases outSteps_kinds _ outs _ h with ⟨_, h'⟩ | ⟨_, _, h', -⟩ <;> cases h'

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
    {x0 xk x' : AgentState E Msg Hw Key} (F : W.IntakeFacts Λ x0 wi Λk xk) (T : W.Transition Λk xk o x')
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
    (k : Nat) (x : AgentState E Msg Hw Key) : Prop where
  fresh : x.fresh = []
  tasks : ∀ t ∈ x.tasks, ∃ (ro : MessageOccurrence Msg) (q : Req), ReadOccurrence h ro t.1 ∧
    W.protocol.call ro.message = some (t.2, q) ∧ ro.step.1 < k ∧ ∃ Λ, viewAt h ro.step = some Λ ∧ W.accepts Λ t.1 q

section Commit

variable {h : List (CommittedExecution E (MessageMultiset Msg))} {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)}
  {x0 xk x' : AgentState E Msg Hw Key} {wi o : List (LocalStep E (MessageMultiset Msg))}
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
  have htasks : x'.tasks = xk.tasks := by
    rcases T with ⟨-, rfl⟩ | ⟨_, _, _, _, -, -, -, rfl, -⟩ <;> rfl
  refine ⟨(transition_steps T).1, fun t ht => ?_⟩
  rw [htasks] at ht
  obtain ⟨ro, q, h1, h2, h3, h4⟩ := task_read hk F hw hI ht
  exact ⟨ro, q, h1, h2, by omega, h4⟩

/-- The commit's reads are the reads noted by its intake. -/
theorem commit_reads (hI : W.Inv h k x0) (F : W.IntakeFacts cm.view x0 wi Λk xk) (T : W.Transition Λk xk o x')
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) : readsOf cm.steps = xk.fresh := by
  have ho : readsOf o = [] := by
    rcases T with ⟨rfl, -⟩ | ⟨_, _, _, outs, -, -, -, -, rfl⟩
    · rfl
    · exact readsOf_outSteps _ outs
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

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : AgentState E Msg Hw Key}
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
theorem advancing_of_step {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)} {x0 xk x' : AgentState E Msg Hw Key}
    {wi : List (LocalStep E (MessageMultiset Msg))} {Λk Λ' : LocalView E (MessageMultiset Msg)}
    (hx0 : W.decode cm.view.data = some x0) (hI : W.Inv h k x0) (F : W.IntakeFacts cm.view x0 wi Λk xk)
    {pend rest : List (Endpoint E × MessageMultiset Msg)} {hw' : Hw} {outs : List (Endpoint E × MessageMultiset Msg)}
    (hperm : (pend ++ rest).Perm xk.pendingInputs) (hF : W.F xk.hw (xk.fresh, pend) hw' outs)
    (T : W.Transition Λk xk (outSteps (W.enc x') outs) x') (hx'e : x' = { xk with hw := hw', pendingInputs := rest, fresh := [] })
    (hw : cm.steps = wi ++ outSteps (W.enc x') outs ++ [.compute (W.enc x')]) (hv : commitFinalView cm = some Λ')
    (hx' : W.decode Λ'.data = some x') : W.agent.Advancing cm := by
  refine ⟨x0.hw, x0, Λ', hw', x', by simp [agent, hx0], hv, by simp [agent, hx', hx'e], pend, rest, ?_, ?_⟩
  · show (pend ++ rest).Perm x0.pendingInputs
    rw [← F.pendingInputs]; exact hperm
  · show W.F x0.hw (readsOf cm.steps, pend) hw' (writesOf cm.steps)
    rw [commit_reads hI F T hw, hw, writesOf_append, writesOf_append, intake_writes F, writesOf_outSteps, ← F.hw]
    simpa [writesOf] using hF

/-- **SEL5 A1–A2 (the Agent contract) for the witness**, on every linked history of its commits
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
    rcases T with ⟨rfl, hx'e⟩ | ⟨pend, rest, hw', outs, hperm, hF, -, hx'e, rfl⟩
    · refine .inr (.inl ⟨x0.hw, x0, Λ', x', by simp [agent, hx0], hv, ?_⟩)
      have : x'.hw = x0.hw := by rw [hx'e]; exact F.hw
      simp [agent, hx', this]
    · exact .inl (advancing_of_step hget h0 hinit hl hB hx0 hI F hperm hF T' hx'e hw hv hx')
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
    rcases T with ⟨rfl, -⟩ | ⟨pend, rest, hw', outs, hperm, hF, hrt, hx'e, rfl⟩
    · exact absurd hmem List.not_mem_nil
    rcases outSteps_kinds _ outs _ hmem with ⟨_, h'⟩ | ⟨p, v', h', hpv⟩
    · cases h'
    simp only [LocalStep.write.injEq] at h'
    obtain ⟨rfl, -, rfl⟩ := h'
    have hpos : 0 < MessageMultiset.count μm v := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
    obtain ⟨ro, q, h1, h2, h3, h4⟩ := task_read hk F hw hI (hrt cb v hpv μm κ r hpos hr)
    refine ⟨ro, q, h1, h2, h3, h4, cm, rfl, advancing_of_step hget h0 hinit hl hB hx0 hI F hperm hF T' hx'e hw hv hx', μm, v,
      ?_, hr, hpos⟩
    rw [hw, writesOf_append, writesOf_append, writesOf_outSteps]
    simp [hpv]

end History

/-- C9 validity of the Agent witness: the encoding decodes and is typed, and the acceptance
    policy is observable. Its transitions spawn nothing and read nothing. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q) :
    (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' ⟨p, m, rfl, h | ⟨μ, κ, q, hm, hc, ha, hx⟩⟩
    · exact ⟨p, m, rfl, .inl h⟩
    · exact ⟨p, m, rfl, .inr ⟨μ, κ, q, hm, hc, hobs _ _ hA _ _ ha, hx⟩⟩
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed Λ x o x' v e σ T hs := absurd hs ((transition_steps (Λ := Λ) T).2.2.2 v e σ)
  no_read Λ x o x' p u v T := (transition_steps (Λ := Λ) T).2.2.1 p u v

/-- The Agent program's relation is observable: P-1 for the translation, and `Cleared` reads only
    the steps. -/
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

/-- SEL5 A1–A2 along a Core run: an executor `cre` whose commits follow the Agent witness's
    program (conformance, SEM S3) and whose creation data decode with no unconsumed read and no task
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
