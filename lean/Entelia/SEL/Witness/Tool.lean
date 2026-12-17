/-
  Entelia-SEL — Witness: a generic Tool (`spec/sel.md`: the Tool contract)

  A Standard Program (the Standard Program Model) that satisfies the Tool contract for any external
  semantics `𝓕_T`, effect class and acceptance policy. Choices of this witness, not SEL
  requirements:
  * one message per read step: a handler takes in a payload that is a single message; it
    queues `(c̄, κ, q)` if the message is `call(κ, q)` accepted by `Acc` on the view at that read
    (acceptance at intake), or ignores it;
  * one transition per commit, and the record changes only in transitions, never at intake:
    - drop the head of the queue;
    - record it: the head `(c̄, κ, q)` with no entry for `(c̄, κ)` becomes `intent(q)`;
    - complete an intent: `intent(q)` becomes `done(q, r)` with `(s, q, s', r) ∈ 𝓕_T`, and
      `reply(κ, ok(r))` is written through `c̄` in the same commit;
    - repeat a result: `reply(κ, ok(r))` for an entry `done(q, r)`, the record unchanged;
    - declare uncertainty: `reply(κ, uncertain)` for an entry `intent(q)`.
    An intent is therefore recorded in one commit and completed in a later one, for every
    effect class (result introduction's intent-first rule holds even where it is not required).
  * the record is a list read by its first entry for `(c̄, κ)`; an update prepends.
  The external call itself is outside the model: a completing commit records a result that
  `𝓕_T` relates to the request (`H_𝓕T` is a hypothesis about the implementation).
-/

import Entelia.SEL.Tool
import Entelia.Core.Witness.GenericProvider

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg S Key Req Res : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

/-- A standard program's translation closes no channel when its transitions close none: the
    intake only reads and computes, and the final fragment only computes. -/
theorem close_not_mem_translation {I : Instance E C} {τ : I.T} {P : StandardProgram I τ} {Λ : LocalView E C}
    {w : List (LocalStep E C)} (hB : P.Translation Λ w)
    (hT : ∀ Λk xk o x', P.T Λk xk o x' → ∀ e, LocalStep.close e ∉ o) (e : E) : LocalStep.close e ∉ w := by
  obtain ⟨x0, -, ⟨rfl, -⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, rfl, -⟩⟩ := hB
  · exact List.not_mem_nil
  · have hwi : LocalStep.close e ∉ wi := by
      refine StandardProgram.Intake.rec (motive := fun _ _ wi _ _ _ _ => LocalStep.close e ∉ wi) ?_ ?_ ?_ hi
      · intro _ _; exact List.not_mem_nil
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih
        simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih
      · intro _ _ _ _ _ _ _ _ _ _ _ ih
        simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih
    have ho : LocalStep.close e ∉ o := by
      rcases ht with ⟨rfl, -, -⟩ | ht
      · exact List.not_mem_nil
      · exact hT _ _ _ _ ht e
    have hf' : LocalStep.close e ∉ f := by
      rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp
      · exact List.not_mem_nil
    simp only [List.mem_append, not_or]; exact ⟨⟨hwi, ho⟩, hf'⟩

/-- The state of the Tool witness: the Tool state `s`, the record as a list, and the queue of
    accepted calls. -/
structure ToolState (S E Key Req Res : Type) where
  state : S
  record : List (Endpoint E × Key × Tool.Entry Req Res)
  queue : List (Endpoint E × Key × Req)

/-- The entry for `(c̄, κ)`: the first one in the list. -/
def recordOf (cb : Endpoint E) (κ : Key) : List (Endpoint E × Key × Tool.Entry Req Res) → Option (Tool.Entry Req Res)
  | [] => none
  | (p, k, e) :: r => if p = cb ∧ k = κ then some e else recordOf cb κ r

theorem recordOf_cons_self (cb : Endpoint E) (κ : Key) (e : Tool.Entry Req Res) (r : List (Endpoint E × Key × Tool.Entry Req Res)) :
    recordOf cb κ ((cb, κ, e) :: r) = some e := by
  simp [recordOf]

theorem recordOf_cons_ne {cb p : Endpoint E} {κ k : Key} (e : Tool.Entry Req Res) (r : List (Endpoint E × Key × Tool.Entry Req Res))
    (h : ¬ (p = cb ∧ k = κ)) : recordOf cb κ ((p, k, e) :: r) = recordOf cb κ r := by
  simp only [recordOf, if_neg h]

theorem recordOf_mem {cb : Endpoint E} {κ : Key} {e : Tool.Entry Req Res} :
    ∀ {r : List (Endpoint E × Key × Tool.Entry Req Res)}, recordOf cb κ r = some e → (cb, κ, e) ∈ r
  | [], h => by simp [recordOf] at h
  | (p, k, e') :: r, h => by
    by_cases hc : p = cb ∧ k = κ
    · obtain ⟨rfl, rfl⟩ := hc
      rw [recordOf_cons_self] at h
      cases h
      exact List.mem_cons_self
    · rw [recordOf_cons_ne _ _ hc] at h
      exact List.mem_cons_of_mem _ (recordOf_mem h)

/-- The value of the first entry for key `a`. -/
def findKey {α β : Type} [DecidableEq α] (a : α) : List (α × β) → Option β
  | [] => none
  | (a', b) :: r => if a' = a then some b else findKey a r

theorem findKey_cons_self {α β : Type} [DecidableEq α] (a : α) (b : β) (r : List (α × β)) :
    findKey a ((a, b) :: r) = some b := by
  simp [findKey]

theorem findKey_cons_ne {α β : Type} [DecidableEq α] {a a' : α} (b : β) (r : List (α × β)) (h : a' ≠ a) :
    findKey a ((a', b) :: r) = findKey a r := by
  simp [findKey, h]

theorem findKey_mem {α β : Type} [DecidableEq α] {a : α} {b : β} :
    ∀ {r : List (α × β)}, findKey a r = some b → (a, b) ∈ r
  | [], h => by simp [findKey] at h
  | (a', b') :: r, h => by
    by_cases hc : a' = a
    · subst hc
      rw [findKey_cons_self] at h
      cases h
      exact List.mem_cons_self
    · rw [findKey_cons_ne _ _ hc] at h
      exact List.mem_cons_of_mem _ (findKey_mem h)

/-- The parameters of the Tool witness: the external semantics, the effect class, the call
    protocol with its reply messages, the acceptance policy, and the encoding of the state. -/
structure ToolWitness (E Msg S Key Req Res : Type) where
  F : S → Req → S → Res → Prop
  effectClass : Tool.EffectClass
  protocol : Call.Protocol Msg Key Req Res
  accepts : Call.AcceptancePolicy E Msg Req
  okMessage : Key → Res → Msg
  uncertainMessage : Key → Msg
  enc : ToolState S E Key Req Res → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (ToolState S E Key Req Res)

namespace ToolWitness

variable (W : ToolWitness E Msg S Key Req Res)

/-- The Tool contract Tool state of a witness state. -/
def toState (x : ToolState S E Key Req Res) : Tool.State S E Key Req Res :=
  ⟨x.state, fun cb κ => recordOf cb κ x.record⟩

/-- The Tool the witness implements: its state is read from data by the witness's decoder. -/
def tool : Tool E Msg S Key Req Res :=
  ⟨W.F, W.effectClass, fun d => (W.decode d).map toState, W.protocol, W.accepts, fun _ _ => False,
    fun _ _ _ => False⟩

/-- The protocol's reply messages decode as such. -/
structure ProtocolReplies : Prop where
  ok : ∀ κ r, W.protocol.reply (W.okMessage κ r) = some (κ, .ok r)
  uncertain : ∀ κ, W.protocol.reply (W.uncertainMessage κ) = some (κ, .uncertain)

/-- Writing one message `μ` through `p`, the data becoming `d'`. -/
def replySteps (d' : C) (p : Endpoint E) (μ : Msg) : List (LocalStep E C) :=
  [.compute (d' + MessageMultiset.single μ), .write p d' (MessageMultiset.single μ)]

/-- The transitions (one per commit): drop the head of the queue; record it as an intent;
    complete an intent with a result of `𝓕_T` and reply; repeat a recorded result; declare
    uncertainty about an intent. -/
def Transition (_ : LocalView E C) (x : ToolState S E Key Req Res) (o : List (LocalStep E C))
    (x' : ToolState S E Key Req Res) : Prop :=
  (∃ it rest, x.queue = it :: rest ∧ o = [] ∧ x' = { x with queue := rest }) ∨
  (∃ p κ q rest, x.queue = (p, κ, q) :: rest ∧ recordOf p κ x.record = none ∧ o = [] ∧
    x' = { x with queue := rest, record := (p, κ, .intent q) :: x.record }) ∨
  (∃ p κ q s' r, recordOf p κ x.record = some (.intent q) ∧ W.F x.state q s' r ∧
    x' = { x with state := s', record := (p, κ, .done q r) :: x.record } ∧
    o = replySteps (W.enc x') p (W.okMessage κ r)) ∨
  (∃ p κ q r, recordOf p κ x.record = some (.done q r) ∧ x' = x ∧ o = replySteps (W.enc x) p (W.okMessage κ r)) ∨
  (∃ p κ q, recordOf p κ x.record = some (.intent q) ∧ x' = x ∧ o = replySteps (W.enc x) p (W.uncertainMessage κ))

/-- The Tool contract: the Tool witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := ToolState S E Key Req Res
  Control := Unit
  control _ := ()
  Input := Unit
  dec := W.decode
  enc := W.enc
  Init x := x.record = [] ∧ x.queue = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H Λ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨ ∃ κ q, W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧ x' = { x with queue := x.queue ++ [(p, κ, q)] })
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end ToolWitness

/-! ## The intake and the shape of a commit -/

namespace ToolWitness

variable {W : ToolWitness E Msg S Key Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- What an intake of the Tool witness does: it reaches its last view, writes nothing, keeps
    the Tool state and the record, and only appends calls to the queue, each from a read of a
    single `call(κ, q)` through its end, accepted on the view at that read. -/
def IntakeFacts (W : ToolWitness E Msg S Key Req Res) (Λ : LocalView E C) (x : ToolState S E Key Req Res)
    (wi : List (LocalStep E C)) (Λk : LocalView E C) (xk : ToolState S E Key Req Res) : Prop :=
  viewAfterSteps Λ wi = some Λk ∧ (∀ p d v, LocalStep.write p d v ∉ wi) ∧ xk.state = x.state ∧
  xk.record = x.record ∧
  ∃ new, xk.queue = x.queue ++ new ∧ ∀ it ∈ new, ∃ (i : Nat), ∃ u μ Λr, i < wi.length ∧
    wi[i]? = some (.read it.1 u (MessageMultiset.single μ)) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧
    W.protocol.call μ = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2

theorem intake_facts {Λ : LocalView E C} {x : ToolState S E Key Req Res} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : ToolState S E Key Req Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    refine ⟨rfl, fun _ _ _ h => absurd h List.not_mem_nil, rfl, rfl, [], (List.append_nil _).symm, ?_⟩
    intro _ h; exact absurd h List.not_mem_nil
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨h1, h2, h3, h4, new, hxk, hnew⟩ := ih
    obtain ⟨p0, μ, he, hx1⟩ := hh
    injection he with hp hm
    subst hp hm
    have hw : ∀ p0 d v, LocalStep.write p0 d v ∉
        (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w) := by
      intro p0 d v hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      · exact h2 p0 d v hm
    have shift : ∀ it ∈ new, ∃ (i : Nat), ∃ u' μ' Λr,
        i < (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).length ∧
        (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w)[i]? =
          some (.read it.1 u' (MessageMultiset.single μ')) ∧
        viewAfterSteps Λ ((LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).take i) =
          some Λr ∧ W.protocol.call μ' = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2 := by
      intro it hit
      obtain ⟨i, u', μ', Λr, hlt, hi', hv, hc, hacc⟩ := hnew it hit
      refine ⟨i + 2, u', μ', Λr, Nat.add_lt_add_right hlt 2, hi', ?_, hc, hacc⟩
      rw [List.take_succ_cons, List.take_succ_cons]
      exact hv
    rcases hx1 with rfl | ⟨κ, q, hc, hacc, rfl⟩
    · exact ⟨h1, hw, h3, h4, new, hxk, shift⟩
    · refine ⟨h1, hw, h3, h4, (p, κ, q) :: new, ?_, fun it hit => ?_⟩
      · rw [hxk]; exact List.append_assoc _ [(p, κ, q)] new
      rcases List.mem_cons.1 hit with rfl | hit
      · exact ⟨0, u, μ, Λ, Nat.zero_lt_succ _, rfl, rfl, hc, hacc⟩
      · exact shift it hit
  · intro Λ x x1 i w Λk xk evs ha _ _ _
    obtain ⟨_, _, he⟩ := ha
    cases he

/-- No transition ends the executor. -/
theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : ToolState S E Key Req Res} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ |
      ⟨_, _, _, _, _, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · simp [replySteps]
  · simp [replySteps]
  · simp [replySteps]

/-- No transition closes a channel. -/
theorem close_not_mem_transition {Λk : LocalView E C} {xk x' : ToolState S E Key Req Res} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') (e : E) : LocalStep.close e ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ |
      ⟨_, _, _, _, _, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · simp [replySteps]
  · simp [replySteps]
  · simp [replySteps]

/-- No commit of the witness closes a channel. -/
theorem close_not_mem_commit {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    (e : E) : LocalStep.close e ∉ w :=
  close_not_mem_translation hB (fun Λk xk o x' ht => close_not_mem_transition (W := W) (Λk := Λk) (xk := xk) (o := o) (x' := x') (.inr ht)) e

/-- The shape of a non-empty commit of the witness: an intake from the decoded state, then no
    transition or one, then the final Compute of the new state. -/
theorem commit_shape {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    (hne : w ≠ []) :
    ∃ x0 wi Λk xk evs o x', W.decode Λ.data = some x0 ∧ (W.program I τ).Intake Λ x0 wi Λk xk evs ∧
      ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧ w = wi ++ o ++ [.compute (W.enc x')] ∧
      ∃ r, LocalExecution I.ℓ Λ w r := by
  obtain ⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · exact absurd h0 hne
  have ht' : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x' := by
    rcases ht with ⟨h1, h2, _⟩ | ht
    · exact .inl ⟨h1, h2⟩
    · exact .inr ht
  refine ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht', ?_, r, hl⟩
  rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', ho⟩
  · exact hw
  · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) (terminate_not_mem_transition ht')

/-- The view after a non-empty commit of the witness holds the new state. -/
theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : ToolState S E Key Req Res}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

theorem intake_no_term {Λ : LocalView E C} {x : ToolState S E Key Req Res} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : ToolState S E Key Req Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : LocalStep.terminate ∉ wi := by
  refine StandardProgram.Intake.rec (motive := fun _ _ wi _ _ _ _ => LocalStep.terminate ∉ wi) ?_ ?_ ?_ hi
  · intro _ _; exact List.not_mem_nil
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih
    simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih
  · intro _ _ _ _ _ _ _ _ _ _ _ ih
    simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih

/-- The witness's commits do not end the executor. -/
theorem commit_not_terminate {Λ : LocalView E C} {wi o : List (LocalStep E C)} {Λk : LocalView E C}
    {xk x' x0 : ToolState S E Key Req Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x0 wi Λk xk evs) (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x')
    {r : Option (LocalView E C)} (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) r) :
    ∃ Λ', r = some Λ' := by
  cases r with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    exfalso
    have hterm := localExecutionPath_none_terminate hl.2
    rcases List.mem_append.1 hterm with hterm | hterm
    · rcases List.mem_append.1 hterm with hterm | hterm
      · exact intake_no_term hi hterm
      · exact terminate_not_mem_transition ht hterm
    · simp at hterm

end ToolWitness

/-! ## The history invariant (local to the witness) -/

namespace ToolWitness

variable {W : ToolWitness E Msg S Key Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- A call `call(κ, q)` read through `c̄` in a commit before `k`, accepted on the view at that
    read. -/
def ReadAccepted (W : ToolWitness E Msg S Key Req Res) (h : List (CommittedExecution E C)) (k : Nat)
    (p : Endpoint E) (κ : Key) (q : Req) : Prop :=
  ∃ ro : MessageOccurrence Msg, ro.step.1 < k ∧ ReadOccurrence h ro p ∧ W.protocol.call ro.message = some (κ, q) ∧
    ∃ Λ, viewAt h ro.step = some Λ ∧ W.accepts Λ p q

/-- Every record entry and every queued call was read and accepted before commit `k`. -/
def Grounded (W : ToolWitness E Msg S Key Req Res) (h : List (CommittedExecution E C)) (k : Nat)
    (x : ToolState S E Key Req Res) : Prop :=
  (∀ p κ e, (p, κ, e) ∈ x.record → W.ReadAccepted h k p κ e.request) ∧
  ∀ p κ q, (p, κ, q) ∈ x.queue → W.ReadAccepted h k p κ q

theorem readAccepted_mono {h : List (CommittedExecution E C)} {k k' : Nat} {p : Endpoint E} {κ : Key} {q : Req}
    (hr : W.ReadAccepted h k p κ q) (hk : k ≤ k') : W.ReadAccepted h k' p κ q := by
  obtain ⟨ro, hlt, hr⟩ := hr
  exact ⟨ro, Nat.lt_of_lt_of_le hlt hk, hr⟩

/-- The intake of commit `k` keeps the invariant, with the calls it queues read in commit `k`. -/
theorem grounded_intake {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {wi rest : List (LocalStep E C)} (hw : c.steps = wi ++ rest)
    {x : ToolState S E Key Req Res} {Λk : LocalView E C} {xk : ToolState S E Key Req Res}
    {evs : List (InputEvent E C (W.program I τ).Input)} (hi : (W.program I τ).Intake c.view x wi Λk xk evs)
    (hg : W.Grounded h k x) : W.Grounded h (k + 1) xk := by
  obtain ⟨-, -, -, hrec, new, hq, hnew⟩ := intake_facts hi
  refine ⟨fun p κ e hm => readAccepted_mono (hg.1 p κ e (hrec ▸ hm)) (Nat.le_succ k), fun p κ q hm => ?_⟩
  rw [hq] at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact readAccepted_mono (hg.2 p κ q hm) (Nat.le_succ k)
  · obtain ⟨i, u, μ, Λr, hlt, hri, hv, hc, hacc⟩ := hnew (p, κ, q) hm
    refine ⟨⟨(k, i), μ, 0⟩, Nat.lt_succ_self k, ⟨u, MessageMultiset.single μ, ?_, ?_⟩, hc, Λr, ?_, hacc⟩
    · simp only [stepAt, hk, Option.bind_some, hw]
      rw [List.getElem?_append_left hlt]; exact hri
    · show 0 < MessageMultiset.count μ (MessageMultiset.single μ)
      rw [count_single_self]; exact Nat.one_pos
    · simp only [viewAt, hk, Option.bind_some, hw]
      rw [take_append_of_le (Nat.le_of_lt hlt)]; exact hv

/-- A transition keeps the invariant: a recorded intent comes from the queue, a result from
    a recorded intent of the same request. -/
theorem grounded_transition {h : List (CommittedExecution E C)} {k : Nat} {Λk : LocalView E C}
    {xk x' : ToolState S E Key Req Res} {o : List (LocalStep E C)} (hg : W.Grounded h k xk)
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : W.Grounded h k x' := by
  rcases ht with ⟨-, rfl⟩ | ⟨it, rest, hq, -, rfl⟩ | ⟨p, κ, q, rest, hq, -, -, rfl⟩ |
      ⟨p, κ, q, s', r, hr, -, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩
  · exact hg
  · exact ⟨hg.1, fun p κ q hm => hg.2 p κ q (by rw [hq]; exact List.mem_cons_of_mem _ hm)⟩
  · refine ⟨fun p' κ' e hm => ?_, fun p' κ' q' hm => hg.2 p' κ' q' (by rw [hq]; exact List.mem_cons_of_mem _ hm)⟩
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact hg.2 p κ q (by rw [hq]; exact List.mem_cons_self)
    · exact hg.1 p' κ' e hm
  · refine ⟨fun p' κ' e hm => ?_, hg.2⟩
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact hg.1 p κ (.intent q) (recordOf_mem hr)
    · exact hg.1 p' κ' e hm
  · exact hg
  · exact hg

/-- At the start of every commit of a linked history of the witness, from an empty record and
    queue, the decoded state satisfies the invariant. -/
theorem grounded_invariant (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : ToolState S E Key Req Res}
    (h0 : W.decode d0 = some x00) (hR0 : x00.record = []) (hQ0 : x00.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    ∀ k c, h[k]? = some c → ∃ x, W.decode c.view.data = some x ∧ W.Grounded h k x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    refine ⟨x00, hd ▸ h0, fun p κ e hm => ?_, fun p κ q hm => ?_⟩
    · rw [hR0] at hm; exact absurd hm List.not_mem_nil
    · rw [hQ0] at hm; exact absurd hm List.not_mem_nil
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hg⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    have hBc := hB h[k] (List.getElem_mem hlt)
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      exact ⟨x, hp ▸ hx, fun p κ e hm => readAccepted_mono (hg.1 p κ e hm) (Nat.le_succ k),
        fun p κ q hm => readAccepted_mono (hg.2 p κ q hm) (Nat.le_succ k)⟩
    · obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_shape hBc hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      obtain ⟨Λ', rfl⟩ := commit_not_terminate hi ht (hw ▸ hlx)
      have hv : commitFinalView h[k] = some Λ' := by
        simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hlx.2
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hpr : Λ'.data = W.enc x' := final_data (hw ▸ hlx)
      refine ⟨x', by rw [← hp, hpr]; exact hget x', ?_⟩
      exact grounded_transition (grounded_intake hc (by rw [hw, List.append_assoc]) hi hg) ht

end ToolWitness

/-! ## The Tool contract from commit summaries

Any program whose state carries the Tool record as `ToolState` satisfies the Tool contract on a history if
every commit has a *summary*: each entry is unchanged, becomes an intent for a call read and
accepted up to that commit, or turns from an intent into a result related by `𝓕_T`; and every
write is a reply grounded in the record. The Tool witness below and the User Interaction
witness (`Witness/UserInteraction.lean`) prove only their summaries. -/

namespace ToolWitness

variable {W : ToolWitness E Msg S Key Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

theorem tool_viewState {cm : CommittedExecution E C} {x : ToolState S E Key Req Res}
    (hx : W.decode cm.view.data = some x) : W.tool.viewState cm = some (toState x) := by
  simp [Tool.viewState, tool, hx]

theorem tool_finalState {cm : CommittedExecution E C} {Λ' : LocalView E C} {x' : ToolState S E Key Req Res}
    (hv : commitFinalView cm = some Λ') (hx : W.decode Λ'.data = some x') : W.tool.finalState cm = some (toState x') := by
  simp [Tool.finalState, tool, hv, hx]

/-- How commit `k` changes the entry of `(c̄, κ)`, from the state `x` of its view to its final
    state `x'`: not at all; a new intent for a call read and accepted up to commit `k`; or an
    intent completed with a result related by `𝓕_T` to the commit's change of Tool state. -/
def EntryChange (W : ToolWitness E Msg S Key Req Res) (h : List (CommittedExecution E C)) (k : Nat)
    (x x' : ToolState S E Key Req Res) (cb : Endpoint E) (κ : Key) : Prop :=
  recordOf cb κ x'.record = recordOf cb κ x.record ∨
  (recordOf cb κ x.record = none ∧ ∃ q, recordOf cb κ x'.record = some (.intent q) ∧ W.ReadAccepted h (k + 1) cb κ q) ∨
  (∃ q r, recordOf cb κ x.record = some (.intent q) ∧ W.F x.state q x'.state r ∧
    recordOf cb κ x'.record = some (.done q r))

/-- A write of payload `v` through `c̄` in commit `k` is a reply: `reply(κ, ok(r))` for an entry
    `done(q, r)` of the final record whose call was read and accepted up to commit `k`, or
    `reply(κ, uncertain)` for an entry `intent(q)` of the view's record. -/
def ReplyWrite (W : ToolWitness E Msg S Key Req Res) (h : List (CommittedExecution E C)) (k : Nat)
    (x x' : ToolState S E Key Req Res) (cb : Endpoint E) (v : C) : Prop :=
  ∃ κ, (∃ q r, recordOf cb κ x'.record = some (.done q r) ∧ W.ReadAccepted h (k + 1) cb κ q ∧
      v = MessageMultiset.single (W.okMessage κ r)) ∨
    (∃ q, recordOf cb κ x.record = some (.intent q) ∧ v = MessageMultiset.single (W.uncertainMessage κ))

/-- The summary of commit `k`: its view decodes; either its final data decode, every entry
    changes as `EntryChange` allows and every write is a `ReplyWrite`, or it ends the executor
    and writes nothing. -/
def Summary (W : ToolWitness E Msg S Key Req Res) (h : List (CommittedExecution E C)) (k : Nat)
    (c : CommittedExecution E C) : Prop :=
  ∃ x, W.decode c.view.data = some x ∧
    ((∃ x' Λ', commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x' ∧ (∀ cb κ, W.EntryChange h k x x' cb κ) ∧
        ∀ (i : Nat) cb d v, c.steps[i]? = some (LocalStep.write cb d v) → W.ReplyWrite h k x x' cb v) ∨
     (commitFinalView c = none ∧ ∀ (i : Nat) cb d v, c.steps[i]? ≠ some (LocalStep.write cb d v)))

/-- **The Tool contract from commit summaries.** -/
theorem contract_of_summaries (hrep : W.ProtocolReplies) {h : List (CommittedExecution E C)}
    (hsum : ∀ k c, h[k]? = some c → W.Summary h k c)
    (hnc : ∀ c ∈ h, ∀ e, LocalStep.close e ∉ c.steps) : W.tool.Contract h where
  decode := by
    intro cm hcm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, hx, hc⟩ := hsum k cm hk
    refine ⟨⟨_, tool_viewState hx⟩, fun Λ' hv => ?_⟩
    rcases hc with ⟨x', Λ'', hv', hx', -⟩ | ⟨hn, -⟩
    · rw [hv] at hv'; cases hv'; exact ⟨toState x', by simp [tool, hx']⟩
    · rw [hv] at hn; cases hn
  monotone := by
    refine Tool.recordMonotone_of_unreleased _ (fun _ _ _ h => h) h
      (fun _ ci cb hi hcl => hnc ci (List.mem_of_getElem? hi) cb.channel hcl.mem) ?_
    intro k cm st st' hk hv hf cb κ
    obtain ⟨x, hx, hc⟩ := hsum k cm hk
    rw [tool_viewState hx] at hv; cases hv
    rcases hc with ⟨x', Λ', hv', hx', hent, -⟩ | ⟨hn, -⟩
    · rw [tool_finalState hv' hx'] at hf; cases hf
      have hx0 : (toState x).record cb κ = recordOf cb κ x.record := rfl
      have hx1 : (toState x').record cb κ = recordOf cb κ x'.record := rfl
      rw [hx0, hx1]
      rcases hent cb κ with heq | ⟨hnone, q, hnew, ro, hlt, hro, hc, -⟩ | ⟨q, r, hint, -, hdone⟩
      · rw [heq]
        refine ⟨fun _ _ h => h, fun _ h => .inl h, fun hn e he => ?_⟩
        rw [hn] at he; cases he
      · rw [hnone, hnew]
        refine ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ e he => ?_⟩
        cases he
        exact ⟨ro, hro, hc, Nat.le_of_lt_succ hlt⟩
      · rw [hint, hdone]
        refine ⟨fun _ _ h => (by cases h), fun q' h => ?_, fun h => (by cases h)⟩
        cases h
        exact .inr ⟨r, rfl⟩
    · simp [Tool.finalState, hn] at hf
  grounded := by
    intro cb mo κ r hw hr
    obtain ⟨d, v, hst, hcnt⟩ := hw
    cases hk : h[mo.step.1]? with
    | none => simp [stepAt, hk] at hst
    | some c =>
    have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
    change W.protocol.reply mo.message = some (κ, .ok r) at hr
    obtain ⟨x, -, ⟨x', Λ', hv', hx', -, hwr⟩ | ⟨-, hnw⟩⟩ := hsum _ c hk
    · obtain ⟨κ0, ⟨q, r0, hd, ⟨ro, hlt, hro, hc, Λ, hv, hacc⟩, rfl⟩ | ⟨q, -, rfl⟩⟩ := hwr _ _ _ _ hs
      · have hm : mo.message = W.okMessage κ0 r0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
        rw [hm, hrep.ok] at hr
        injection hr with hr; injection hr with h1 h2; injection h2 with h2
        subst h1 h2
        exact ⟨ro, q, hro, hc, Nat.le_of_lt_succ hlt, ⟨Λ, hv, hacc⟩, c, rfl, toState x', tool_finalState hv' hx', hd⟩
      · have hm : mo.message = W.uncertainMessage κ0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
        rw [hm, hrep.uncertain] at hr
        injection hr with hr; injection hr with _ h2; cases h2
    · exact absurd hs (hnw _ _ _ _)
  introduced := by
    intro cm hcm st st' hv hf cb κ q r hdone hnot
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, hx, ⟨x', Λ', hv', hx', hent, -⟩ | ⟨hn, -⟩⟩ := hsum k cm hk
    · rw [tool_viewState hx] at hv; cases hv
      rw [tool_finalState hv' hx'] at hf; cases hf
      change recordOf cb κ x'.record = some (.done q r) at hdone
      change ∀ q' r', recordOf cb κ x.record ≠ some (.done q' r') at hnot
      rcases hent cb κ with heq | ⟨-, q', hnew, -⟩ | ⟨q', r', hint, hF, hd⟩
      · rw [heq] at hdone; exact absurd hdone (hnot q r)
      · rw [hnew] at hdone; cases hdone
      · rw [hd] at hdone
        cases hdone
        exact ⟨hF, fun _ => hint⟩
    · simp [Tool.finalState, hn] at hf
  uncertain := by
    intro mo cb κ hw hr
    obtain ⟨d, v, hst, hcnt⟩ := hw
    cases hk : h[mo.step.1]? with
    | none => simp [stepAt, hk] at hst
    | some c =>
    have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
    change W.protocol.reply mo.message = some (κ, .uncertain) at hr
    obtain ⟨x, hx, ⟨x', Λ', -, -, -, hwr⟩ | ⟨-, hnw⟩⟩ := hsum _ c hk
    · obtain ⟨κ0, ⟨q, r0, -, -, rfl⟩ | ⟨q, hi, rfl⟩⟩ := hwr _ _ _ _ hs
      · have hm : mo.message = W.okMessage κ0 r0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
        rw [hm, hrep.ok] at hr
        injection hr with hr; injection hr with _ h2; cases h2
      · have hm : mo.message = W.uncertainMessage κ0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
        rw [hm, hrep.uncertain] at hr
        injection hr with hr; injection hr with h1 _
        subst h1
        exact ⟨c, toState x, q, rfl, tool_viewState hx, hi⟩
    · exact absurd hs (hnw _ _ _ _)

end ToolWitness

/-! ## The Tool contract for the Tool witness -/

namespace ToolWitness

variable {W : ToolWitness E Msg S Key Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

theorem mem_replySteps_write {d' : C} {p cb : Endpoint E} {μ : Msg} {d v : C}
    (h : LocalStep.write cb d v ∈ replySteps d' p μ) : cb = p ∧ v = MessageMultiset.single μ := by
  simp only [replySteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false, reduceCtorEq,
    false_or] at h
  exact ⟨h.1, h.2.2⟩

/-- A non-empty commit of a linked history of the witness: its decoded state, the state after
    the intake (grounded up to and including this commit, with the Tool state and the record
    unchanged), the transition, the final state, and where its writes are. -/
theorem commit_facts (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : ToolState S E Key Req Res}
    (h0 : W.decode d0 = some x00) (hR0 : x00.record = []) (hQ0 : x00.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) (hne : c.steps ≠ []) :
    ∃ x Λk xk o x' Λ', W.decode c.view.data = some x ∧ W.Grounded h (k + 1) xk ∧ xk.state = x.state ∧
      xk.record = x.record ∧ ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧
      (∀ (i : Nat) cb d v, c.steps[i]? = some (LocalStep.write cb d v) → LocalStep.write cb d v ∈ o) ∧
      commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x' := by
  obtain ⟨x, hx, hg⟩ := grounded_invariant hget h0 hR0 hQ0 hl hB k c hk
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_shape (hB c (List.mem_of_getElem? hk)) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  obtain ⟨Λ', rfl⟩ := commit_not_terminate hi ht (hw ▸ hlx)
  obtain ⟨-, hwi, hst, hrec, -⟩ := intake_facts hi
  refine ⟨x, Λk, xk, o, x', Λ', hx, grounded_intake hk (by rw [hw, List.append_assoc]) hi hg, hst, hrec, ht,
    fun i cb d v hs => ?_, localExecutionPath_viewAfterSteps hlx.2, ?_⟩
  · have hmem : LocalStep.write cb d v ∈ c.steps := List.mem_of_getElem? hs
    rw [hw] at hmem
    rcases List.mem_append.1 hmem with hmem | hmem
    · rcases List.mem_append.1 hmem with hmem | hmem
      · exact absurd hmem (hwi cb d v)
      · exact hmem
    · simp at hmem
  · rw [final_data (hw ▸ hlx)]; exact hget x'

/-- How a transition changes the entry of `(c̄, κ)`: not at all; a new intent from the queue;
    or an intent completed with a result of `𝓕_T`. -/
theorem transition_entry {Λk : LocalView E C} {xk x' : ToolState S E Key Req Res} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') (cb : Endpoint E) (κ : Key) :
    recordOf cb κ x'.record = recordOf cb κ xk.record ∨
    (∃ q rest, xk.queue = (cb, κ, q) :: rest ∧ recordOf cb κ xk.record = none ∧
      recordOf cb κ x'.record = some (.intent q)) ∨
    (∃ q r, recordOf cb κ xk.record = some (.intent q) ∧ W.F xk.state q x'.state r ∧
      recordOf cb κ x'.record = some (.done q r)) := by
  rcases ht with ⟨-, rfl⟩ | ⟨it, rest, hq, -, rfl⟩ | ⟨p, κ0, q, rest, hq, hnone, -, rfl⟩ |
      ⟨p, κ0, q, s', r, hr, hF, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩
  · exact .inl rfl
  · exact .inl rfl
  · by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      exact .inr (.inl ⟨q, rest, hq, hnone, recordOf_cons_self _ _ _ _⟩)
    · exact .inl (recordOf_cons_ne _ _ hc)
  · by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      exact .inr (.inr ⟨q, r, hr, hF, recordOf_cons_self _ _ _ _⟩)
    · exact .inl (recordOf_cons_ne _ _ hc)
  · exact .inl rfl
  · exact .inl rfl

/-- Every commit of a linked history of the Tool witness, from an empty record and queue, has a
    summary. -/
theorem summary (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : ToolState S E Key Req Res}
    (h0 : W.decode d0 = some x00) (hR0 : x00.record = []) (hQ0 : x00.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) : ∀ k c, h[k]? = some c → W.Summary h k c := by
  intro k c hk
  obtain ⟨x, hx, -⟩ := grounded_invariant hget h0 hR0 hQ0 hl hB k c hk
  by_cases hne : c.steps = []
  · refine ⟨x, hx, .inl ⟨x, c.view, by simp [commitFinalView, hne, viewAfterSteps], hx, fun cb κ => .inl rfl,
      fun i cb d v hs => ?_⟩⟩
    rw [hne] at hs; simp at hs
  obtain ⟨x1, Λk, xk, o, x', Λ', hx1, hgk, hst, hrec, ht, hwo, hv', hx'⟩ := commit_facts hget h0 hR0 hQ0 hl hB hk hne
  rw [hx] at hx1; injection hx1 with hx1; subst hx1
  refine ⟨x, hx, .inl ⟨x', Λ', hv', hx', fun cb κ => ?_, fun i cb d v hs => ?_⟩⟩
  · have e0 : recordOf cb κ x.record = recordOf cb κ xk.record := by rw [hrec]
    rcases transition_entry ht cb κ with heq | ⟨q, rest, hq, hnone, hnew⟩ | ⟨q, r, hint, hF, hdone⟩
    · exact .inl (heq.trans e0.symm)
    · exact .inr (.inl ⟨by rw [e0]; exact hnone, q, hnew, hgk.2 cb κ q (by rw [hq]; exact List.mem_cons_self)⟩)
    · exact .inr (.inr ⟨q, r, by rw [e0]; exact hint, by rw [← hst]; exact hF, hdone⟩)
  · have hmem := hwo _ _ _ _ hs
    rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ |
        ⟨p, κ0, q, s', r, hr, -, rfl, rfl⟩ | ⟨p, κ0, q, r, hr, rfl, rfl⟩ | ⟨p, κ0, q, hr, rfl, rfl⟩
    · cases hmem
    · cases hmem
    · cases hmem
    · obtain ⟨rfl, rfl⟩ := mem_replySteps_write hmem
      exact ⟨κ0, .inl ⟨q, r, recordOf_cons_self _ _ _ _, hgk.1 cb κ0 (.intent q) (recordOf_mem hr), rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := mem_replySteps_write hmem
      exact ⟨κ0, .inl ⟨q, r, hr, hgk.1 cb κ0 (.done q r) (recordOf_mem hr), rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := mem_replySteps_write hmem
      exact ⟨κ0, .inr ⟨q, by rw [← hrec]; exact hr, rfl⟩⟩

/-- **The Tool contract for the Tool witness**, on a linked history of its commits from a state
    with an empty record and queue. -/
theorem satisfies_contract (hrep : W.ProtocolReplies) (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C}
    {x00 : ToolState S E Key Req Res} (h0 : W.decode d0 = some x00) (hR0 : x00.record = []) (hQ0 : x00.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) : W.tool.Contract h :=
  contract_of_summaries hrep (summary hget h0 hR0 hQ0 hl hB) (fun c hc => close_not_mem_commit (hB c hc))

end ToolWitness

/-! ## Validity and the run -/

namespace ToolWitness

variable {W : ToolWitness E Msg S Key Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- The acceptance policy reads only what a Worker observes (`LocalView.Agree`). -/
def Observable (W : ToolWitness E Msg S Key Req Res) : Prop :=
  ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q

/-- The Standard Program Model validity of the Tool witness: the encoding decodes and is typed, and the
    acceptance policy is observable. Its transitions spawn nothing and read nothing. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : W.Observable) : (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' ⟨p, μ, rfl, h | ⟨κ, q, hc, ha, hx⟩⟩
    · exact ⟨p, μ, rfl, .inl h⟩
    · exact ⟨p, μ, rfl, .inr ⟨κ, q, hc, hobs _ _ hA _ _ ha, hx⟩⟩
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v e σ (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ | ⟨_, _, _, _, _, -, -, -, rfl⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · exact absurd hs List.not_mem_nil
    all_goals simp [replySteps] at hs
  no_read := by
    rintro Λ x o x' p u v (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ | ⟨_, _, _, _, _, -, -, -, rfl⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · exact absurd hs List.not_mem_nil
    all_goals simp [replySteps] at hs

/-- The empty history satisfies the Tool contract. -/
theorem contract_nil (T : Tool E Msg S Key Req Res) : T.Contract [] where
  decode _ h := absurd h List.not_mem_nil
  monotone _ _ _ _ h := by simp at h
  grounded _ _ _ _ hw := by obtain ⟨_, _, hst, _⟩ := hw; simp [stepAt] at hst
  introduced _ h := absurd h List.not_mem_nil
  uncertain _ _ _ hw := by obtain ⟨_, _, hst, _⟩ := hw; simp [stepAt] at hst

end ToolWitness

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The Tool contract along a Core run: an executor `cre` whose commits follow the Tool witness
    (conformance, a Worker contract, conformance) and whose creation data decode to an empty record
    and queue satisfies the Tool contract on its retained history at every prefix of the run, restores
    included. -/
theorem ToolWitness.satisfies_contract_throughout {W : ToolWitness (ChannelName E0 X) Msg S Key Req Res}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hrep : W.ProtocolReplies) (hget : ∀ x, W.decode (W.enc x) = some x)
    {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d →
      ∃ x, W.decode d = some x ∧ x.record = [] ∧ x.queue = [])
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) cre tr) :
    SatisfiedThroughout (fun h => W.tool.Contract h) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil => exact ToolWitness.contract_nil _
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    obtain ⟨x, hx, hR, hQ⟩ := hinit t ht _ hd
    exact ToolWitness.satisfies_contract hrep hget hx hR hQ (hd ▸ hl) hB'

end Run

end Witness

end Entelia.SEL
