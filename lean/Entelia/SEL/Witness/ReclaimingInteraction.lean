/-
  Entelia-SEL — Witness: a User Interaction service that reclaims its questions
  (`spec/sel.md`: the User Interaction contract, the Tool contract)

  A Standard Program (the Standard Program Model) that satisfies the User Interaction contract over the
  whole life of a question: asked, answered, told to its observers, replied, released by the asker, removed
  together with its identity, responder and stored response; and, at the end, of the executor itself.
  Choices of this witness, not SEL requirements:
  * a result is owed to the asker and to every observer its question allows (`owed`), and is removed
    only when nothing is owed. So a result is recorded whenever it is told (`announced`), and no
    commit both completes and removes one;
  * one message per read step. At intake a call is queued, a release raises the bound of its end, and
    a delegated response (through a delegation end) or an authorized external response completes the
    intent recorded under its identity; anything else is ignored;
  * one transition per commit: drop the head of the queue; record it as an intent with a new
    identity, the name of a channel allocated by a `duplicate` of an owned end; tell an observer
    of a pending question; pay what is owed (the reply, or a notice to an observer); repeat a
    recorded result; remove a released result to which nothing is owed; close a channel with no
    intent and nothing owed on its ends; hand an end to its peer; end the executor.

  `satisfies_contract` holds for every linked history of its commits in which no view after a close
  holds an end of the closed channel, which every Concrete Execution Model run from initial names provides
  (`closed_not_held_run`). An intent is never removed. A question nobody answers ends by an answer
  of a principal its question allows, as any other, or with its executor: `end` is open to an executor
  that holds no end, whatever its record.
-/

import Entelia.SEL.Witness.ReleasingRecord
import Entelia.SEL.Witness.UserInteraction
import Entelia.SEL.CompositionStatements
import Entelia.SEL.Proofs.InteractionCorrectness

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg Qn Usr Ans Inp K Cl Q : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg
local notation "Key" => Endpoint E × Nat

/-- The Tool state `s` of the witness: per call its identity, responder and stored direct response;
    the delegation ends; the observers with their ends; and what is still owed for a result: the
    reply (`none`) or a notice through an observer's end. -/
structure ReclaimingCore (E Usr Inp : Type) where
  requestIdentities : List ((Endpoint E × Nat) × E)
  responders : List ((Endpoint E × Nat) × Usr)
  directResponses : List ((Endpoint E × Nat) × Inp)
  delegationEnds : List (Endpoint E)
  observers : List (Endpoint E × Usr)
  owed : List ((Endpoint E × Nat) × Option (Endpoint E))

/-- The state: the record, bounds and queue of `ReleasingState` over the core. -/
abbrev ReclaimingState (E Qn Usr Ans Inp : Type) := ReleasingState (ReclaimingCore E Usr Inp) E Qn Ans

/-- The core without the calls outside `P`. -/
def ReclaimingCore.keep (P : Endpoint E → Nat → Bool) (s : ReclaimingCore E Usr Inp) : ReclaimingCore E Usr Inp :=
  { s with requestIdentities := s.requestIdentities.filter (fun y => P y.1.1 y.1.2)
           responders := s.responders.filter (fun y => P y.1.1 y.1.2)
           directResponses := s.directResponses.filter (fun y => P y.1.1 y.1.2) }

theorem findKey_filter {β : Type} (P : Endpoint E → Nat → Bool) {a : Endpoint E × Nat} (ha : P a.1 a.2 = true) :
    ∀ l : List ((Endpoint E × Nat) × β), findKey a (l.filter (fun y => P y.1.1 y.1.2)) = findKey a l
  | [] => rfl
  | (b, v) :: l => by
    have ih := findKey_filter P ha l
    by_cases hb : b = a
    · subst hb
      simp only [List.filter_cons, ha, ↓reduceIte, findKey_cons_self]
    · cases hP : P b.1 b.2
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, findKey_cons_ne _ _ hb]; exact ih
      · simp only [List.filter_cons, hP, ↓reduceIte, findKey_cons_ne _ _ hb]; exact ih

/-- The parameters of the witness: the call protocol, its replies and releases; the acceptance policy;
    who may answer and who may observe a question; the notices; the delegated response messages and
    the response an external input submits; the external authorization; and the state encoding. -/
structure ReclaimingInteractionWitness (E Msg Qn Usr Ans Inp K Cl Q : Type) where
  protocol : Call.Protocol Msg Nat Qn Ans
  accepts : Call.AcceptancePolicy E Msg Qn
  releaseBelow : Msg → Option Nat
  okMessage : Nat → Ans → Msg
  uncertainMessage : Nat → Msg
  notice : UserInteractionService.Observation E Qn Usr Ans → Msg
  mayRespond : Qn → Usr → Prop
  mayObserve : Qn → Usr → Bool
  response : Msg → Option (E × Usr × Ans)
  responseOf : Inp → Option (E × Ans)
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  respond : E → Q
  enc : ReclaimingState E Qn Usr Ans Inp → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (ReclaimingState E Qn Usr Ans Inp)

namespace ReclaimingInteractionWitness

variable (W : ReclaimingInteractionWitness E Msg Qn Usr Ans Inp K Cl Q)

/-- The record part: every answer is in the external semantics (which one is admitted is the User
    Interaction contract's response clause), the non-repeatable class. -/
def toolView : ReleasingToolWitness E Msg (ReclaimingCore E Usr Inp) Qn Ans :=
  ⟨fun _ _ _ _ => True, .nonRepeatable, W.protocol, W.accepts, W.releaseBelow, W.okMessage, W.uncertainMessage, W.enc,
    W.decode⟩

/-- The User Interaction service the witness implements (the User Interaction contract). -/
def service : UserInteractionService E Msg (ReclaimingCore E Usr Inp) Nat Qn Usr Ans Inp K Cl Q where
  tool := W.toolView.tool
  mayRespond := W.mayRespond
  mayObserve q u := W.mayObserve q u = true
  identity s cb κ := findKey (cb, κ) s.requestIdentities
  responder s cb κ := findKey (cb, κ) s.responders
  evidence s cb κ := findKey (cb, κ) s.directResponses
  responseOf := W.responseOf
  authorization := W.authorization
  cred := W.cred
  respond := W.respond
  delegationEnd d p := ∃ x, W.decode d = some x ∧ p ∈ x.state.delegationEnds
  response := W.response

/-- A response `(ι, u, r)` can be admitted for the call `(c̄, κ)`: `ι` is its identity, its entry is
    `intent(q)`, and `q` lets `u` answer. -/
def Resolvable (x : ReclaimingState E Qn Usr Ans Inp) (ι : E) (u : Usr) (cb : Endpoint E) (κ : Nat) (q : Qn) : Prop :=
  findKey (cb, κ) x.state.requestIdentities = some ι ∧ recordOf cb κ x.record = some (.intent q) ∧ W.mayRespond q u

/-- What is owed for the result of `(c̄, κ)`: the reply, and a notice to every observer `q` allows. -/
def owes (x : ReclaimingState E Qn Usr Ans Inp) (cb : Endpoint E) (κ : Nat) (q : Qn) :
    List ((Endpoint E × Nat) × Option (Endpoint E)) :=
  ((cb, κ), none) :: (x.state.observers.filter (fun o => W.mayObserve q o.2)).map (fun o => ((cb, κ), some o.1))

/-- Complete the entry of `(c̄, κ)` with `r`, answered by `u`; `ev` is the new list of stored direct
    responses. -/
def resolve (x : ReclaimingState E Qn Usr Ans Inp) (cb : Endpoint E) (κ : Nat) (q : Qn) (u : Usr) (r : Ans)
    (ev : List ((Endpoint E × Nat) × Inp)) : ReclaimingState E Qn Usr Ans Inp :=
  { x with record := (cb, κ, .done q r) :: x.record
           state := { x.state with responders := ((cb, κ), u) :: x.state.responders, directResponses := ev
                                   owed := W.owes x cb κ q ++ x.state.owed } }

/-- The state with `t` no longer owed. -/
def pay (x : ReclaimingState E Qn Usr Ans Inp) (t : (Endpoint E × Nat) × Option (Endpoint E)) :
    ReclaimingState E Qn Usr Ans Inp :=
  { x with state := { x.state with owed := x.state.owed.filter (fun y => !decide (y = t)) } }

/-- The intake handlers. -/
def Handler (Λ : LocalView E C) (x : ReclaimingState E Qn Usr Ans Inp) (e : InputEvent E C Inp)
    (x' : ReclaimingState E Qn Usr Ans Inp) : Prop :=
  x' = x ∨
  (∃ p μ κ q, e = .channel p (MessageMultiset.single μ) ∧ W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧
    x' = { x with queue := x.queue ++ [(p, κ, q)] }) ∨
  (∃ p μ n, e = .channel p (MessageMultiset.single μ) ∧ W.releaseBelow μ = some n ∧
    x' = { x with low := setLow p (max (lowOf p x.low) n) x.low }) ∨
  (∃ p μ ι u r cb κ q, e = .channel p (MessageMultiset.single μ) ∧ p ∈ x.state.delegationEnds ∧
    W.response μ = some (ι, u, r) ∧ W.Resolvable x ι u cb κ q ∧ x' = W.resolve x cb κ q u r x.state.directResponses) ∨
  (∃ m ι u r c cb κ q, e = .external m ∧ W.responseOf m = some (ι, r) ∧ W.authorization.auth (W.cred m) = some (u, c) ∧
    W.authorization.allow u c (W.respond ι) ∧ W.Resolvable x ι u cb κ q ∧
    x' = W.resolve x cb κ q u r (((cb, κ), m) :: x.state.directResponses))

/-- The transitions (one per commit). -/
inductive Transition (Λ : LocalView E C) (x : ReclaimingState E Qn Usr Ans Inp) :
    List (LocalStep E C) → ReclaimingState E Qn Usr Ans Inp → Prop where
  | drop {it rest} : x.queue = it :: rest → Transition Λ x [] { x with queue := rest }
  | ask {p κ q rest ι p0 σ} : x.queue = (p, κ, q) :: rest → recordOf p κ x.record = none → lowOf p x.low ≤ κ →
      Λ.owned p → (∀ e ∈ x.state.requestIdentities, e.2 ≠ ι) → Λ.owned p0 →
      Transition Λ x [.duplicate p0 ι σ]
        { x with queue := rest, record := (p, κ, .intent q) :: x.record
                 state := { x.state with requestIdentities := ((p, κ), ι) :: x.state.requestIdentities } }
  | prompt {p κ q ι p' u'} : recordOf p κ x.record = some (.intent q) →
      findKey (p, κ) x.state.requestIdentities = some ι → (p', u') ∈ x.state.observers → W.mayObserve q u' = true →
      Transition Λ x (ToolWitness.replySteps (W.enc x) p' (W.notice (.pending ι q))) x
  | reply {p κ q r} : recordOf p κ x.record = some (.done q r) → ((p, κ), none) ∈ x.state.owed →
      Transition Λ x (ToolWitness.replySteps (W.enc (pay x ((p, κ), none))) p (W.okMessage κ r)) (pay x ((p, κ), none))
  | tell {p κ q r ι u p' u'} : recordOf p κ x.record = some (.done q r) → ((p, κ), some p') ∈ x.state.owed →
      findKey (p, κ) x.state.requestIdentities = some ι → findKey (p, κ) x.state.responders = some u →
      (p', u') ∈ x.state.observers → W.mayObserve q u' = true →
      Transition Λ x (ToolWitness.replySteps (W.enc (pay x ((p, κ), some p'))) p' (W.notice (.resolved ι q u r)))
        (pay x ((p, κ), some p'))
  | repeat {p κ q r} : recordOf p κ x.record = some (.done q r) →
      Transition Λ x (ToolWitness.replySteps (W.enc x) p (W.okMessage κ r)) x
  | remove {p κ q r} : recordOf p κ x.record = some (.done q r) → κ < lowOf p x.low →
      (∀ t, ((p, κ), t) ∉ x.state.owed) →
      Transition Λ x [] { x with record := eraseKey p κ x.record
                                 state := x.state.keep (fun a b => !decide (a = p ∧ b = κ)) }
  | close {e} : (∀ p κ, p.channel = e → isIntent (recordOf p κ x.record) = false) →
      (∀ t ∈ x.state.owed, t.1.1.channel ≠ e) →
      Transition Λ x [.close e] { x with record := closeRecord e x.record, low := closeLow e x.low
                                         state := x.state.keep (fun a _ => !decide (a.channel = e)) }
  | handBack {p} : Λ.owned p → Transition Λ x [.transfer p p] x
  | finish : Transition Λ x [.terminate] x

/-- The User Interaction contract: the reclaiming User Interaction witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := ReclaimingState E Qn Usr Ans Inp
  Control := Unit
  control _ := ()
  Input := Inp
  dec := W.decode
  enc := W.enc
  Init x := x.record = [] ∧ x.queue = [] ∧ x.low = [] ∧ x.state.requestIdentities = [] ∧ x.state.owed = []
  Admit _ _ e := (∃ p μ, e = .channel p (MessageMultiset.single μ)) ∨ ∃ m, e = .external m
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

variable {W} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-! ## The answers of an intake -/

/-- A response `(ι, u, r)` to `(c̄, κ)` is admitted by the events `evs` from state `x` to `x'`:
    directly, by the call's stored input at `x'`; or delegated, by a response message taken in
    through a delegation end of `x`. -/
def Admitted (W : ReclaimingInteractionWitness E Msg Qn Usr Ans Inp K Cl Q) (x : ReclaimingState E Qn Usr Ans Inp)
    (evs : List (InputEvent E C Inp)) (x' : ReclaimingState E Qn Usr Ans Inp) (cb : Endpoint E) (κ : Nat) (ι : E) (u : Usr)
    (r : Ans) : Prop :=
  (∃ m c, findKey (cb, κ) x'.state.directResponses = some m ∧ W.responseOf m = some (ι, r) ∧
     W.authorization.auth (W.cred m) = some (u, c) ∧ W.authorization.allow u c (W.respond ι)) ∨
  ∃ p μ, p ∈ x.state.delegationEnds ∧ InputEvent.channel p (MessageMultiset.single μ) ∈ evs ∧ W.response μ = some (ι, u, r)

/-- What the events `evs` do: the identities, delegation ends and observers are kept, nothing owed is
    dropped, and an entry is kept with its responder and stored response, or an admitted answer
    completes its intent and is owed to the asker. -/
structure Answers (W : ReclaimingInteractionWitness E Msg Qn Usr Ans Inp K Cl Q) (x : ReclaimingState E Qn Usr Ans Inp)
    (evs : List (InputEvent E C Inp)) (x' : ReclaimingState E Qn Usr Ans Inp) : Prop where
  identities : x'.state.requestIdentities = x.state.requestIdentities
  delegationEnds : x'.state.delegationEnds = x.state.delegationEnds
  observers : x'.state.observers = x.state.observers
  owed : ∀ t ∈ x.state.owed, t ∈ x'.state.owed
  entry : ∀ cb κ,
    (recordOf cb κ x'.record = recordOf cb κ x.record ∧
      findKey (cb, κ) x'.state.responders = findKey (cb, κ) x.state.responders ∧
      findKey (cb, κ) x'.state.directResponses = findKey (cb, κ) x.state.directResponses) ∨
    ∃ q r ι u, recordOf cb κ x.record = some (.intent q) ∧ recordOf cb κ x'.record = some (.done q r) ∧
      findKey (cb, κ) x.state.requestIdentities = some ι ∧ findKey (cb, κ) x'.state.responders = some u ∧
      W.mayRespond q u ∧ W.Admitted x evs x' cb κ ι u r ∧ ((cb, κ), none) ∈ x'.state.owed

theorem Answers.keep {x x' : ReclaimingState E Qn Usr Ans Inp} {evs : List (InputEvent E C Inp)} (h1 : x'.record = x.record)
    (h2 : x'.state = x.state) : W.Answers x evs x' :=
  ⟨by rw [h2], by rw [h2], by rw [h2], fun _ h => h2 ▸ h, fun _ _ => .inl ⟨by rw [h1], by rw [h2], by rw [h2]⟩⟩

theorem Answers.trans {x x1 x2 : ReclaimingState E Qn Usr Ans Inp} {e1 e2 : List (InputEvent E C Inp)}
    (h1 : W.Answers x e1 x1) (h2 : W.Answers x1 e2 x2) : W.Answers x (e1 ++ e2) x2 where
  identities := h2.identities.trans h1.identities
  delegationEnds := h2.delegationEnds.trans h1.delegationEnds
  observers := h2.observers.trans h1.observers
  owed t h := h2.owed t (h1.owed t h)
  entry cb κ := by
    rcases h1.entry cb κ with ⟨a1, a2, a3⟩ | ⟨q, r, ι, u, hi, hd, hid, hres, hu, hadm, how⟩ <;>
      rcases h2.entry cb κ with ⟨b1, b2, b3⟩ | ⟨q', r', ι', u', hi', hd', hid', hres', hu', hadm', how'⟩
    · exact .inl ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
    · refine .inr ⟨q', r', ι', u', a1 ▸ hi', hd', h1.identities ▸ hid', hres', hu', ?_, how'⟩
      rcases hadm' with h | ⟨p, μ, hp, hm, hr⟩
      · exact .inl h
      · exact .inr ⟨p, μ, h1.delegationEnds ▸ hp, List.mem_append_right _ hm, hr⟩
    · refine .inr ⟨q, r, ι, u, hi, b1.trans hd, hid, b2.trans hres, hu, ?_, h2.owed _ how⟩
      rcases hadm with ⟨m, c, hm, hrest⟩ | ⟨p, μ, hp, hm, hr⟩
      · exact .inl ⟨m, c, b3.trans hm, hrest⟩
      · exact .inr ⟨p, μ, hp, List.mem_append_left _ hm, hr⟩
    · rw [hd] at hi'; cases hi'

/-- The record after an answer. -/
theorem resolve_record (x : ReclaimingState E Qn Usr Ans Inp) (cb : Endpoint E) (κ : Nat) (q : Qn) (u : Usr) (r : Ans)
    (ev : List ((Endpoint E × Nat) × Inp)) (cb' : Endpoint E) (κ' : Nat) :
    recordOf cb' κ' (W.resolve x cb κ q u r ev).record =
      if cb = cb' ∧ κ = κ' then some (.done q r) else recordOf cb' κ' x.record := by
  simp only [resolve, recordOf]

theorem answers_resolve {x : ReclaimingState E Qn Usr Ans Inp} {e : InputEvent E C Inp} {cb0 : Endpoint E} {κ0 : Nat}
    {q0 : Qn} {ι0 : E} {u0 : Usr} {r0 : Ans} {ev : List ((Endpoint E × Nat) × Inp)} (hres : W.Resolvable x ι0 u0 cb0 κ0 q0)
    (hev : ∀ a, a ≠ (cb0, κ0) → findKey a ev = findKey a x.state.directResponses)
    (hadm : W.Admitted x [e] (W.resolve x cb0 κ0 q0 u0 r0 ev) cb0 κ0 ι0 u0 r0) :
    W.Answers x [e] (W.resolve x cb0 κ0 q0 u0 r0 ev) where
  identities := rfl
  delegationEnds := rfl
  observers := rfl
  owed _ h := List.mem_append_right _ h
  entry cb κ := by
    by_cases hk : cb0 = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hk
      exact .inr ⟨q0, r0, ι0, u0, hres.2.1, by rw [resolve_record, ite_eq_left ⟨rfl, rfl⟩], hres.1, findKey_cons_self _ _ _, hres.2.2,
        hadm, List.mem_append_left _ List.mem_cons_self⟩
    · have hne : (cb0, κ0) ≠ (cb, κ) := fun he => hk (by cases he; exact ⟨rfl, rfl⟩)
      exact .inl ⟨by rw [resolve_record, ite_eq_right hk], findKey_cons_ne _ _ hne, hev _ (Ne.symm hne)⟩

theorem answers_handler {Λ : LocalView E C} {x x' : ReclaimingState E Qn Usr Ans Inp} {e : InputEvent E C Inp}
    (h : W.Handler Λ x e x') : W.Answers x [e] x' := by
  rcases h with rfl | ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ | ⟨p, μ, ι, u, r, cb, κ, q, rfl, hp, hr, hres, rfl⟩ |
    ⟨m, ι, u, r, c, cb, κ, q, rfl, hr, ha, hw, hres, rfl⟩
  · exact Answers.keep rfl rfl
  · exact Answers.keep rfl rfl
  · exact Answers.keep rfl rfl
  · exact answers_resolve hres (fun _ _ => rfl) (.inr ⟨p, μ, hp, List.mem_singleton_self _, hr⟩)
  · exact answers_resolve hres (fun a ha => findKey_cons_ne _ _ (Ne.symm ha)) (.inl ⟨m, c, findKey_cons_self _ _ _, hr, ha, hw⟩)

/-- The answers of every intake; a message taken in was read. -/
theorem answers_intake {Λ : LocalView E C} {x : ReclaimingState E Qn Usr Ans Inp} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : ReclaimingState E Qn Usr Ans Inp} {evs : List (InputEvent E C Inp)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) :
    W.Answers x evs xk ∧ ∀ p m, InputEvent.channel p m ∈ evs → ∃ u, LocalStep.read p u m ∈ wi := by
  refine StandardProgram.Intake.rec (motive := fun _ x wi _ xk evs _ => W.Answers x evs xk ∧
    ∀ p m, InputEvent.channel p m ∈ evs → ∃ u, LocalStep.read p u m ∈ wi) ?_ ?_ ?_ hi
  · intro Λ x
    exact ⟨Answers.keep rfl rfl, fun _ _ h => absurd h List.not_mem_nil⟩
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    refine ⟨(answers_handler hh).trans ih.1, fun p' m' hm => ?_⟩
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact ⟨u, List.mem_cons_self⟩
    · obtain ⟨u', hu⟩ := ih.2 p' m' hm
      exact ⟨u', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)⟩
  · intro Λ x x1 i w Λk xk evs _ hh _ ih
    refine ⟨(answers_handler hh).trans ih.1, fun p' m' hm => ?_⟩
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm
    · obtain ⟨u', hu⟩ := ih.2 p' m' hm
      exact ⟨u', List.mem_cons_of_mem _ hu⟩

/-! ## The Tool contract -/

/-- The notices are no replies. -/
structure Messages (W : ReclaimingInteractionWitness E Msg Qn Usr Ans Inp K Cl Q) : Prop where
  replies : W.toolView.ProtocolReplies
  notice : ∀ item, W.protocol.reply (W.notice item) = none

theorem handler_effect {Λ : LocalView E C} {x x' : ReclaimingState E Qn Usr Ans Inp} {e : InputEvent E C Inp}
    (h : W.Handler Λ x e x') : W.toolView.HandlerEffect Λ x e x' := by
  have res : ∀ {cb0 : Endpoint E} {κ0 : Nat} {q0 : Qn} {ι0 : E} {u0 : Usr} {r0 : Ans} {ev : List ((Endpoint E × Nat) × Inp)},
      W.Resolvable x ι0 u0 cb0 κ0 q0 → W.toolView.HandlerEffect Λ x e (W.resolve x cb0 κ0 q0 u0 r0 ev) := by
    intro cb0 κ0 q0 ι0 u0 r0 ev hres
    refine ⟨fun cb κ => ?_, fun p κ t ht => ?_, .inl rfl, .inl rfl⟩
    · by_cases hk : cb0 = cb ∧ κ0 = κ
      · obtain ⟨rfl, rfl⟩ := hk
        exact .inr ⟨q0, r0, hres.2.1, by rw [resolve_record, ite_eq_left ⟨rfl, rfl⟩]⟩
      · exact .inl (by rw [resolve_record, ite_eq_right hk])
    · rcases List.mem_cons.1 ht with ht | ht
      · cases ht; exact .inr ⟨q0, r0, rfl, recordOf_mem hres.2.1⟩
      · exact .inl ht
  rcases h with rfl | ⟨p, μ, κ, q, rfl, hc, ha, rfl⟩ | ⟨p, μ, n, rfl, hn, rfl⟩ | ⟨p, μ, ι, u, r, cb, κ, q, -, -, -, hres, rfl⟩ |
    ⟨m, ι, u, r, c, cb, κ, q, -, -, -, -, hres, rfl⟩
  · exact .keep _ rfl rfl rfl
  · exact ⟨fun _ _ => .inl rfl, fun _ _ _ h => .inl h, .inr ⟨p, μ, κ, q, rfl, hc, ha, rfl⟩, .inl rfl⟩
  · exact ⟨fun _ _ => .inl rfl, fun _ _ _ h => .inl h, .inl rfl, .inr ⟨p, μ, n, rfl, hn, rfl⟩⟩
  · exact res hres
  · exact res hres

theorem no_write_nil {o : List (LocalStep E C)} (ho : ∀ s ∈ o, ∀ p d v, s ≠ LocalStep.write p d v) {P : Prop} {cb : Endpoint E}
    {d v : C} (h : LocalStep.write cb d v ∈ o) : P := absurd rfl (ho _ h cb d v)

theorem transition_effect (hM : W.Messages) {Λ : LocalView E C} {x x' : ReclaimingState E Qn Usr Ans Inp}
    {o : List (LocalStep E C)} (h : W.Transition Λ x o x') : W.toolView.TransitionEffect Λ x o x' := by
  cases h with
  | drop hq =>
    exact .keep _ rfl (fun it h => by rw [hq]; exact List.mem_cons_of_mem _ h) rfl (fun _ _ _ h => absurd h List.not_mem_nil)
  | @ask p κ q rest ι p0 σ hq hn hlow hp _ _ =>
    refine ⟨fun cb κ' => ?_, fun _ => .inl rfl, fun p' κ' t ht => ?_, fun it h => by rw [hq]; exact List.mem_cons_of_mem _ h,
      fun _ _ _ h => no_write_nil (by simp) h⟩
    · by_cases hk : p = cb ∧ κ = κ'
      · obtain ⟨rfl, rfl⟩ := hk
        exact .inr (.inl ⟨q, rest, hq, hn, hlow, hp, rfl, recordOf_cons_self _ _ _ _⟩)
      · exact .inl (recordOf_cons_ne _ _ hk)
    · rcases List.mem_cons.1 ht with ht | ht
      · cases ht; exact .inr (.inr ⟨q, rfl, by rw [hq]; exact List.mem_cons_self⟩)
      · exact .inl ht
  | prompt =>
    refine .keep _ rfl (fun _ h => h) rfl (fun cb d v h => ?_)
    obtain ⟨-, rfl⟩ := ToolWitness.mem_replySteps_write h
    exact ⟨_, rfl, .inr (.inr (hM.notice _))⟩
  | @reply p κ q r hd _ =>
    refine .keep _ rfl (fun _ h => h) rfl (fun cb d v h => ?_)
    obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write h
    exact ⟨_, rfl, .inl ⟨κ, q, r, hd, rfl⟩⟩
  | tell =>
    refine .keep _ rfl (fun _ h => h) rfl (fun cb d v h => ?_)
    obtain ⟨-, rfl⟩ := ToolWitness.mem_replySteps_write h
    exact ⟨_, rfl, .inr (.inr (hM.notice _))⟩
  | @«repeat» p κ q r hd =>
    refine .keep _ rfl (fun _ h => h) rfl (fun cb d v h => ?_)
    obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write h
    exact ⟨_, rfl, .inl ⟨κ, q, r, hd, rfl⟩⟩
  | @remove p κ q r hd hlt _ =>
    refine ⟨fun cb κ' => ?_, fun _ => .inl rfl, fun _ _ _ ht => .inl (List.mem_filter.1 ht).1, fun _ h => h,
      fun _ _ _ h => absurd h List.not_mem_nil⟩
    by_cases hk : cb = p ∧ κ' = κ
    · obtain ⟨rfl, rfl⟩ := hk
      exact .inr (.inr (.inr (.inl ⟨q, r, hd, hlt, rfl, by rw [recordOf_eraseKey, ite_eq_left ⟨rfl, rfl⟩]⟩)))
    · exact .inl (by rw [recordOf_eraseKey, ite_eq_right hk])
  | @close e hi _ =>
    refine ⟨fun cb κ' => ?_, fun p => ?_, fun _ _ _ ht => .inl (List.mem_filter.1 ht).1, fun _ h => h,
      fun _ _ _ h => no_write_nil (by simp) h⟩
    · by_cases hk : cb.channel = e
      · subst hk
        exact .inr (.inr (.inr (.inr ⟨rfl, hi cb κ' rfl, by rw [recordOf_closeRecord, ite_eq_left rfl]⟩)))
      · exact .inl (by rw [recordOf_closeRecord, ite_eq_right hk])
    · by_cases hk : p.channel = e
      · subst hk; exact .inr ⟨rfl, by rw [lowOf_closeLow, ite_eq_left rfl]⟩
      · exact .inl (by rw [lowOf_closeLow, ite_eq_right hk])
  | handBack => exact .keep _ rfl (fun _ h => h) rfl (fun _ _ _ h => no_write_nil (by simp) h)
  | finish => exact .keep _ rfl (fun _ h => h) rfl (fun _ _ _ h => no_write_nil (by simp) h)

/-- A result still owed is kept by every transition. -/
theorem transition_owed {Λ : LocalView E C} {x x' : ReclaimingState E Qn Usr Ans Inp} {o : List (LocalStep E C)}
    (h : W.Transition Λ x o x') {cb : Endpoint E} {κ : Nat} (how : ((cb, κ), none) ∈ x.state.owed) {q : Qn} {r : Ans}
    (hd : recordOf cb κ x.record = some (.done q r)) : recordOf cb κ x'.record = some (.done q r) := by
  cases h with
  | @ask p κ' _ _ _ _ _ _ hn =>
    by_cases hk : p = cb ∧ κ' = κ
    · obtain ⟨rfl, rfl⟩ := hk; rw [hn] at hd; cases hd
    · exact (recordOf_cons_ne _ _ hk).trans hd
  | @remove p κ' _ _ _ _ hno =>
    by_cases hk : cb = p ∧ κ = κ'
    · obtain ⟨rfl, rfl⟩ := hk; exact absurd how (hno none)
    · exact (by rw [recordOf_eraseKey, ite_eq_right hk] : recordOf cb κ (eraseKey p κ' x.record) = _).trans hd
  | @close e _ hno =>
    exact (by rw [recordOf_closeRecord, ite_eq_right (hno _ how)] : recordOf cb κ (closeRecord e x.record) = _).trans hd
  | _ => exact hd

theorem implements (hM : W.Messages) (hdec : ∀ x, W.decode (W.enc x) = some x) :
    W.toolView.Implements (W.program I τ) (fun x => x) where
  dec_enc := hdec
  decode d := by show W.decode d = (W.decode d).map _; cases W.decode d <;> rfl
  handler _ _ _ _ h := handler_effect h
  transition _ _ _ _ h := transition_effect hM h
  external _ _ _ _ _ _ _ _ _ _ _ := trivial
  completed Λ x wi Λk xk evs o x' hi ht cb κ q r h1 h2 := by
    refine ⟨trivial, ?_⟩
    rcases (answers_intake hi).1.entry cb κ with ⟨h, -⟩ | ⟨_, _, _, _, -, -, -, -, -, -, how⟩
    · rw [h, h1] at h2; cases h2
    · rcases ht with ⟨-, rfl⟩ | ht
      · intro h; rw [h2] at h; cases h
      · intro h; rw [transition_owed ht how h2] at h; cases h
  ending _ _ _ _ h hterm p d v := by
    cases h with
    | finish => simp
    | _ => simp [ToolWitness.replySteps] at hterm

/-! ## The User Interaction contract -/

/-- Distinct recorded identities belong to distinct calls. -/
def IdentitiesDistinct (x : ReclaimingState E Qn Usr Ans Inp) : Prop :=
  ∀ a ∈ x.state.requestIdentities, ∀ b ∈ x.state.requestIdentities, a.2 = b.2 → a.1 = b.1

theorem identitiesDistinct_transition {Λ : LocalView E C} {x x' : ReclaimingState E Qn Usr Ans Inp}
    {o : List (LocalStep E C)} (h : W.Transition Λ x o x') (hx : IdentitiesDistinct x) : IdentitiesDistinct x' := by
  have filt : ∀ P, IdentitiesDistinct { x with state := x.state.keep P } := fun P a ha b hb =>
    hx a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1
  cases h with
  | @ask p κ q rest ι p0 σ _ _ _ _ hfr _ =>
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
    · rfl
    · exact absurd hab.symm (hfr b hb)
    · exact absurd hab (hfr a ha)
    · exact hx a ha b hb hab
  | remove => exact filt _
  | close => exact filt _
  | _ => exact hx

/-- How a transition changes a call: not recorded after it; asked by it; or kept with its
    identity, responder and stored response. -/
theorem transition_call {Λ : LocalView E C} {x x' : ReclaimingState E Qn Usr Ans Inp} {o : List (LocalStep E C)}
    (h : W.Transition Λ x o x') (cb : Endpoint E) (κ : Nat) :
    recordOf cb κ x'.record = none ∨
    (recordOf cb κ x.record = none ∧ (∃ q, recordOf cb κ x'.record = some (.intent q)) ∧
      ∃ ι p0 σ, findKey (cb, κ) x'.state.requestIdentities = some ι ∧ o = [.duplicate p0 ι σ]) ∨
    (recordOf cb κ x'.record = recordOf cb κ x.record ∧
      findKey (cb, κ) x'.state.requestIdentities = findKey (cb, κ) x.state.requestIdentities ∧
      findKey (cb, κ) x'.state.responders = findKey (cb, κ) x.state.responders ∧
      findKey (cb, κ) x'.state.directResponses = findKey (cb, κ) x.state.directResponses) := by
  cases h with
  | @ask p κ' q rest ι p0 σ _ hn =>
    by_cases hk : p = cb ∧ κ' = κ
    · obtain ⟨rfl, rfl⟩ := hk
      exact .inr (.inl ⟨hn, ⟨q, recordOf_cons_self _ _ _ _⟩, ι, p0, σ, findKey_cons_self _ _ _, rfl⟩)
    · exact .inr (.inr ⟨recordOf_cons_ne _ _ hk, findKey_cons_ne _ _ (fun he => hk (by cases he; exact ⟨rfl, rfl⟩)), rfl, rfl⟩)
  | @remove p κ' =>
    by_cases hk : cb = p ∧ κ = κ'
    · exact .inl (by rw [recordOf_eraseKey, ite_eq_left hk])
    · have hP : (fun (a : Endpoint E) (b : Nat) => !decide (a = p ∧ b = κ')) cb κ = true := by simp [hk]
      exact .inr (.inr ⟨by rw [recordOf_eraseKey, ite_eq_right hk], findKey_filter (fun a b => !decide (a = p ∧ b = κ')) (a := (cb, κ)) hP _,
        findKey_filter (fun a b => !decide (a = p ∧ b = κ')) (a := (cb, κ)) hP _, findKey_filter (fun a b => !decide (a = p ∧ b = κ')) (a := (cb, κ)) hP _⟩)
  | @close e =>
    by_cases hk : cb.channel = e
    · exact .inl (by rw [recordOf_closeRecord, ite_eq_left hk])
    · have hP : (fun (a : Endpoint E) (_ : Nat) => !decide (a.channel = e)) cb κ = true := by simp [hk]
      exact .inr (.inr ⟨by rw [recordOf_closeRecord, ite_eq_right hk], findKey_filter (fun a _ => !decide (a.channel = e)) (a := (cb, κ)) hP _,
        findKey_filter (fun a _ => !decide (a.channel = e)) (a := (cb, κ)) hP _, findKey_filter (fun a _ => !decide (a.channel = e)) (a := (cb, κ)) hP _⟩)
  | _ => exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)

section History

variable (hM : W.Messages) (hdec : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg}
  {x00 : ReclaimingState E Qn Usr Ans Inp} (h0 : W.decode d0 = some x00) (hI0 : (W.program I τ).Init x00)
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)

include hdec h0 hI0 hl hB in
/-- The parts of every commit that does not end the executor, with distinct identities before and
    after it. -/
theorem commit_facts {c : CommittedExecution E C} (hc : c ∈ h) {st st' : Tool.State (ReclaimingCore E Usr Inp) E Nat Qn Ans}
    (hv : W.service.tool.viewState c = some st) (hf : W.service.tool.finalState c = some st') :
    ∃ x wi Λk xk evs o d x', CommitParts (W.program I τ) c x wi Λk xk evs o d x' ∧ W.decode c.view.data = some x ∧
      st = ReleasingToolWitness.toState x ∧ st' = ReleasingToolWitness.toState x' ∧ W.Answers x evs xk ∧
      (∀ p m, InputEvent.channel p m ∈ evs → ∃ u, LocalStep.read p u m ∈ wi) ∧ IdentitiesDistinct x' := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hc
  have hstep : ∀ {c : CommittedExecution E C} {x wi Λk xk evs o d x'}, CommitParts (W.program I τ) c x wi Λk xk evs o d x' →
      IdentitiesDistinct x → IdentitiesDistinct x' := by
    intro c x wi Λk xk evs o d x' hp hx
    have hxk : IdentitiesDistinct xk := by
      intro a ha b hb
      rw [(answers_intake hp.intake).1.identities] at ha hb
      exact hx a ha b hb
    rcases hp.transition with ⟨-, rfl⟩ | ht
    · exact hxk
    · exact identitiesDistinct_transition ht hxk
  obtain ⟨y, hy, hdist⟩ := commit_invariant (P := W.program I τ) hdec (Inv := fun _ x => IdentitiesDistinct x) h0
    (fun a ha => by rw [hI0.2.2.2.1] at ha; exact absurd ha List.not_mem_nil) hl hB
    (fun _ _ _ _ _ _ _ _ _ _ _ hp hx => hstep hp hx) k c hk
  obtain ⟨x, hx, ⟨wi, Λk, xk, evs, o, d, x', hp⟩ | ⟨hn, -⟩⟩ := commit_parts (P := W.program I τ) hdec (hB c hc)
  · rw [hx] at hy; cases hy
    obtain ⟨Λ', hv', hx'⟩ := hp.final
    have e1 := ReleasingToolWitness.tool_viewState (W := W.toolView) hx
    have e2 := ReleasingToolWitness.tool_finalState (W := W.toolView) hv' hx'
    rw [show W.service.tool = W.toolView.tool from rfl] at hv hf
    rw [e1] at hv; rw [e2] at hf; cases hv; cases hf
    obtain ⟨hA, hread⟩ := answers_intake hp.intake
    exact ⟨_, wi, Λk, xk, evs, o, d, x', hp, hx, rfl, rfl, hA, hread, hstep hp hdist⟩
  · exact absurd hf (by simp [Tool.finalState, hn])

include hM hdec h0 hI0 hl hB in
/-- **The User Interaction contract for the reclaiming User Interaction witness**, on every linked history
    of its commits from an initial state in which no view after a close holds an end of the closed channel. -/
theorem satisfies_contract (hcl : ReleasingToolWitness.ClosedNotHeld h) : W.service.Contract h where
  tool := (implements (I := I) (τ := τ) hM hdec).contract hM.replies h0 hI0.1 hI0.2.1 hl hB hcl
  nonRepeatable := rfl
  allocated := by
    intro c hc st st' hv hf cb κ q hn hi
    obtain ⟨x, wi, Λk, xk, evs, o, d, x', hp, -, rfl, rfl, hA, -, -⟩ := commit_facts hdec h0 hI0 hl hB hc hv hf
    change recordOf cb κ x.record = none at hn
    change recordOf cb κ x'.record = _ at hi
    have hnk : recordOf cb κ xk.record = none := by
      rcases hA.entry cb κ with ⟨h, -⟩ | ⟨_, _, _, _, h, -⟩
      · exact h.trans hn
      · rw [hn] at h; cases h
    rcases hp.transition with ⟨-, rfl⟩ | ht
    · rw [hnk] at hi; cases hi
    rcases transition_call ht cb κ with h | ⟨-, -, ι, p0, σ, hid, rfl⟩ | ⟨h, -⟩
    · rw [h] at hi; cases hi
    · exact ⟨ι, hid, wi.length, .inl ⟨p0, σ, by rw [hp.steps]; simp⟩⟩
    · rw [h, hnk] at hi; cases hi
  injective := by
    intro c hc st' hf cb κ cb' κ' ι _ _ h1 h2
    have hv : ∃ st, W.service.tool.viewState c = some st := by
      obtain ⟨x, hx, -⟩ := commit_parts (P := W.program I τ) hdec (hB c hc)
      exact ⟨_, ReleasingToolWitness.tool_viewState (W := W.toolView) hx⟩
    obtain ⟨st, hv⟩ := hv
    obtain ⟨x, wi, Λk, xk, evs, o, d, x', -, -, -, rfl, -, -, hdist⟩ := commit_facts hdec h0 hI0 hl hB hc hv hf
    have := hdist _ (findKey_mem h1) _ (findKey_mem h2) rfl
    cases this
    exact ⟨rfl, rfl⟩
  kept := by
    intro c hc st st' hv hf cb κ hne
    obtain ⟨x, wi, Λk, xk, evs, o, d, x', hp, -, rfl, rfl, hA, -, -⟩ := commit_facts hdec h0 hI0 hl hB hc hv hf
    change recordOf cb κ x'.record ≠ none at hne
    have hT : (recordOf cb κ x.record ≠ none → findKey (cb, κ) x'.state.requestIdentities =
          findKey (cb, κ) xk.state.requestIdentities) ∧
        (recordOf cb κ x.record ≠ none → findKey (cb, κ) x'.state.responders = findKey (cb, κ) xk.state.responders) := by
      have hxk : recordOf cb κ x.record ≠ none → recordOf cb κ xk.record ≠ none := by
        intro h h'
        rcases hA.entry cb κ with ⟨h1, -⟩ | ⟨_, _, _, _, -, h1, -⟩
        · exact h (h1.symm.trans h')
        · rw [h1] at h'; cases h'
      rcases hp.transition with ⟨-, rfl⟩ | ht
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      rcases transition_call ht cb κ with h | ⟨hn, -⟩ | ⟨-, h1, h2, -⟩
      · exact absurd h hne
      · exact ⟨fun h => absurd hn (hxk h), fun h => absurd hn (hxk h)⟩
      · exact ⟨fun _ => h1, fun _ => h2⟩
    refine ⟨fun h => ?_, fun q r hd => ?_⟩
    · show findKey _ _ = findKey _ _
      exact (hT.1 h).trans (congrArg _ hA.identities)
    · change recordOf cb κ x.record = _ at hd
      show findKey _ _ = findKey _ _
      refine (hT.2 (by rw [hd]; exact fun h => by cases h)).trans ?_
      rcases hA.entry cb κ with ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩
      · exact h
      · rw [hd] at h; cases h
  admitted := by
    intro c hc st st' hv hf cb κ q r hd hnd
    obtain ⟨x, wi, Λk, xk, evs, o, d, x', hp, hx, rfl, rfl, hA, hread, -⟩ := commit_facts hdec h0 hI0 hl hB hc hv hf
    change recordOf cb κ x'.record = _ at hd
    change ∀ q' r', recordOf cb κ x.record ≠ _ at hnd
    have hT : recordOf cb κ xk.record = some (.done q r) ∧
        findKey (cb, κ) x'.state.responders = findKey (cb, κ) xk.state.responders ∧
        findKey (cb, κ) x'.state.directResponses = findKey (cb, κ) xk.state.directResponses := by
      rcases hp.transition with ⟨-, rfl⟩ | ht
      · exact ⟨hd, rfl, rfl⟩
      rcases transition_call ht cb κ with h | ⟨-, ⟨_, h⟩, -⟩ | ⟨h, -, h2, h3⟩
      · rw [h] at hd; cases hd
      · rw [h] at hd; cases hd
      · exact ⟨h ▸ hd, h2, h3⟩
    rcases hA.entry cb κ with ⟨h, -⟩ | ⟨q', r', ι, u, -, hd', hid, hres, hu, hadm, -⟩
    · exact absurd (h ▸ hT.1) (hnd q r)
    rw [hT.1] at hd'; cases hd'
    refine ⟨ι, u, hid, hT.2.1.trans hres, hu, ?_⟩
    rcases hadm with ⟨m, a, hm, hrest⟩ | ⟨p, μ, hpd, hm, hr⟩
    · exact .inl ⟨m, a, hT.2.2.trans hm, hrest⟩
    · obtain ⟨u0, hu0⟩ := hread _ _ hm
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu0
      refine .inr ⟨p, μ, ⟨x, hx, hpd⟩, ⟨i, u0, MessageMultiset.single μ, ?_, ?_⟩, hr⟩
      · rw [hp.steps, List.getElem?_append_left (lt_length_of_getElem?_eq_some hi)]; exact hi
      · rw [count_single_self]; exact Nat.one_pos

/-! ## What the service tells -/

/-- The item a message tells: a notice tells its item, and a reply tells none. -/
structure Announces (W : ReclaimingInteractionWitness E Msg Qn Usr Ans Inp K Cl Q)
    (announce : Endpoint E → Msg → Option (UserInteractionService.Observation E Qn Usr Ans)) : Prop where
  notice : ∀ p item item', announce p (W.notice item) = some item' → item' = item
  reply : ∀ p κ r, announce p (W.okMessage κ r) = none

include hdec hB in
/-- **Every notice is recorded when it is told, and goes to an observer its question allows.** -/
theorem told {announce : Endpoint E → Msg → Option (UserInteractionService.Observation E Qn Usr Ans)}
    (ha : W.Announces announce) {c : CommittedExecution E C} (hc : c ∈ h) {p : Endpoint E} {μ : Msg}
    {item : UserInteractionService.Observation E Qn Usr Ans} (hp : announce p μ = some item)
    (hw : WritesMessage c p.dual μ) :
    (∃ Λ', commitFinalView c = some Λ' ∧ W.service.Records Λ'.data item) ∧ ∃ x u, W.decode c.view.data = some x ∧ (p.dual, u) ∈ x.state.observers ∧
      W.service.mayObserve item.question u := by
  obtain ⟨i, d0, v, hs, hcnt⟩ := hw
  have hm := List.mem_of_getElem? hs
  obtain ⟨x, hx, ⟨wi, Λk, xk, evs, o, d, x', hpt⟩ | ⟨-, wi, Λk, xk, evs, o, x', hi, ht, hterm, hst⟩⟩ :=
    commit_parts (P := W.program I τ) hdec (hB c hc)
  · rw [hpt.steps] at hm
    have hmo := ReleasingToolWitness.contract_of_effects.write_in_transition (intake_reads hpt.intake) hpt.computes hm
    obtain ⟨Λ', hv', hx'⟩ := hpt.final
    have hobs := (answers_intake hpt.intake).1.observers
    have finish : ∀ {it : UserInteractionService.Observation E Qn Usr Ans} {u' : Usr}, v = MessageMultiset.single (W.notice it) →
        W.service.Records Λ'.data it → (p.dual, u') ∈ xk.state.observers → W.mayObserve it.question u' = true →
        (∃ Λ', commitFinalView c = some Λ' ∧ W.service.Records Λ'.data item) ∧ ∃ x u, W.decode c.view.data = some x ∧ (p.dual, u) ∈ x.state.observers ∧
          W.service.mayObserve item.question u := by
      intro it u' hv hrec hob hmay
      subst hv
      have := count_single_pos hcnt
      subst this
      have := ha.notice _ _ _ hp
      subst this
      exact ⟨⟨Λ', hv', hrec⟩, x, u', hx, hobs ▸ hob, hmay⟩
    have reply : ∀ {κ : Nat} {r : Ans}, v ≠ MessageMultiset.single (W.okMessage κ r) := by
      intro κ r hv
      subst hv
      have := count_single_pos hcnt
      subst this
      rw [ha.reply] at hp; cases hp
    have hdx : W.service.tool.decode Λ'.data = some (ReleasingToolWitness.toState x') := by
      show (W.decode Λ'.data).map _ = _
      rw [show W.decode Λ'.data = some x' from hx']; rfl
    rcases hpt.transition with ⟨rfl, -⟩ | ht
    · cases hmo
    cases ht with
    | @prompt p1 κ q ι p' u' hi hid hob hmay =>
      obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmo
      exact finish rfl ⟨_, p1, κ, hdx, hid, hi⟩ hob hmay
    | @tell p1 κ q r ι u p' u' hd _ hid hres hob hmay =>
      obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmo
      exact finish rfl ⟨_, p1, κ, hdx, hid, hd, hres⟩ hob hmay
    | reply => exact absurd (ToolWitness.mem_replySteps_write hmo).2 reply
    | «repeat» => exact absurd (ToolWitness.mem_replySteps_write hmo).2 reply
    | _ => simp at hmo
  · rw [hst] at hm
    rcases List.mem_append.1 hm with hm | hm
    · rcases intake_reads hi _ hm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
    · cases ht with
      | finish => simp at hm
      | _ => simp [ToolWitness.replySteps] at hterm

end History

/-- The writer's side of an observation (`Announced`) holds for the witness. -/
theorem announced {E0 X : Type} [DecidableEq E0] [DecidableEq X]
    {W : ReclaimingInteractionWitness (ChannelName E0 X) Msg Qn Usr Ans Inp K Cl Q}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T} (hdec : ∀ x, W.decode (W.enc x) = some x)
    {h : List (CommittedExecution (ChannelName E0 X) (MessageMultiset Msg))}
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
    {announce : Endpoint (ChannelName E0 X) → Msg → Option (UserInteractionService.Observation (ChannelName E0 X) Qn Usr Ans)}
    (ha : W.Announces announce) : Announced announce W.service.RecordsIn h :=
  fun _ hc _ _ _ hp hw => .inr (told hdec hB ha hc hp hw).1

/-! ## Validity -/

/-- The Standard Program Model validity of the witness: the encoding decodes and is typed, and the
    acceptance policy is observable. Its transitions spawn nothing and read nothing. -/
theorem wellFormed (hdec : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q) :
    (W.program I τ).WellFormed where
  dec_enc := hdec
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' (h | ⟨p, μ, κ, q, he, hc, ha, hx⟩ | h | h | h)
    · exact .inl h
    · exact .inr (.inl ⟨p, μ, κ, q, he, hc, hobs _ _ hA _ _ ha, hx⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  t_agree := by
    intro Λ1 Λ2 hA x o x' h
    cases h with
    | drop a => exact .drop a
    | ask a b c d e f => exact .ask a b c ((hA.owned _).1 d) e ((hA.owned _).1 f)
    | prompt a b c d => exact .prompt a b c d
    | reply a b => exact .reply a b
    | tell a b c d e f => exact .tell a b c d e f
    | «repeat» a => exact .repeat a
    | remove a b c => exact .remove a b c
    | close a b => exact .close a b
    | handBack a => exact .handBack ((hA.owned _).1 a)
    | finish => exact .finish
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    intro Λ x o x' v e σ h hs
    cases h <;> simp [ToolWitness.replySteps] at hs
  no_read := by
    intro Λ x o x' p u v h hs
    cases h <;> simp [ToolWitness.replySteps] at hs

end ReclaimingInteractionWitness

end Witness

end Entelia.SEL
