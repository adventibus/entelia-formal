/-
  Entelia-SEL — Witness: User Interaction (`spec/sel.md`: the User Interaction contract)

  A Standard Program (the Standard Program Model) built on the Tool record of `Witness/Tool.lean` that
  satisfies the User Interaction contract: Tool contract (from commit summaries, `contract_of_summaries`,
  with no second copy of the record semantics) and the identity and response clauses of the User Interaction
  contract, for any acceptance policy, question reading, response decoders and external authorization.

  Choices of this witness, not SEL requirements:
  * the Tool state `s` holds the identity, the responder and the stored direct response of each
    call, and the delegation ends, as lists read by their first entry for a key; whether a
    question is pending or resolved is read from the Tool record alone; the delegation ends
    never change (they come with the creation data);
  * one message per read step; at intake a call `call(κ, q)` accepted by `Acc` on the view
    at that read is queued, as in the Tool witness;
  * a response is taken in at intake, in the commit that reads it: a delegated response
    `(ι, u, r)` read through a delegation end, or an external input that submits `(ι, r)` with
    a credential verifying to `u`, allowed the response to `ι`; it is admitted only for an `ι`
    recorded for a call `(c̄, κ)` whose entry is `intent(q)` with `u` allowed by `q`, and it
    makes the entry `done(q, r)` and records `u` together (an inadmissible input is ignored). A
    delegated response must be read in the commit that resolves (the User Interaction contract), so
    resolution cannot wait for a later transition;
  * one transition per commit: drop the head of the queue; record the head as `intent(q)`
    and allocate its identity `ι` in the same commit by a `duplicate` step of an owned end
    (`ι` new to the state); repeat a recorded result; declare uncertainty about an intent.
    There is no completion by `𝓕_T` at execution: every result comes from an admitted
    response. A pending question therefore stays open across activations (`H_NR` is vacuous
    for this Tool: the human decision is an input, not an invocation);
  * no call is ever released and no channel closed, so every entry is kept. Reclamation is shown
    by `Runs/InteractionRelease.lean`.
-/

import Entelia.SEL.Witness.Tool
import Entelia.SEL.UserInteraction

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg Key Qn Usr Ans Inp K Cl Q : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

/-- The Tool state `s` of the User Interaction witness: the identity, the responder and the stored
    direct response of each call, and the delegation ends. -/
structure InteractionCore (E Key Usr Inp : Type) where
  requestIdentities : List ((Endpoint E × Key) × E)
  responders : List ((Endpoint E × Key) × Usr)
  directResponses : List ((Endpoint E × Key) × Inp)
  delegationEnds : List (Endpoint E)

/-- The state of the witness: the Tool record and queue over the core. -/
abbrev InteractionState (E Key Qn Usr Ans Inp : Type) :=
  ToolState (InteractionCore E Key Usr Inp) E Key Qn Ans

/-- The parameters of the User Interaction witness: the call protocol and its reply messages,
    the acceptance policy, who may answer and observe a question, the delegated response messages, the response an external input
    submits, the external authorization with the credential of an input and the response
    decision, and the encoding of the state. -/
structure UserInteractionWitness (E Msg Key Qn Usr Ans Inp K Cl Q : Type) where
  protocol : Call.Protocol Msg Key Qn Ans
  accepts : Call.AcceptancePolicy E Msg Qn
  okMessage : Key → Ans → Msg
  uncertainMessage : Key → Msg
  mayRespond : Qn → Usr → Prop
  mayObserve : Qn → Usr → Prop
  response : Msg → Option (E × Usr × Ans)
  responseOf : Inp → Option (E × Ans)
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  respond : E → Q
  enc : InteractionState E Key Qn Usr Ans Inp → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (InteractionState E Key Qn Usr Ans Inp)

namespace UserInteractionWitness

variable (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q)

/-- The Tool part of the witness (`Witness.ToolWitness`, for its record semantics and the Tool contract):
    every answer is in the external semantics (which one is admitted is the User Interaction contract's
    response clause), the non-repeatable class. -/
def toolWitness : ToolWitness E Msg (InteractionCore E Key Usr Inp) Key Qn Ans :=
  ⟨fun _ _ _ _ => True, .nonRepeatable, W.protocol, W.accepts, W.okMessage, W.uncertainMessage, W.enc, W.decode⟩

/-- The User Interaction service the witness implements (the User Interaction contract). -/
def service : UserInteractionService E Msg (InteractionCore E Key Usr Inp) Key Qn Usr Ans Inp K Cl Q where
  tool := W.toolWitness.tool
  mayRespond := W.mayRespond
  mayObserve := W.mayObserve
  identity s cb κ := findKey (cb, κ) s.requestIdentities
  responder s cb κ := findKey (cb, κ) s.responders
  evidence s cb κ := findKey (cb, κ) s.directResponses
  responseOf := W.responseOf
  authorization := W.authorization
  cred := W.cred
  respond := W.respond
  delegationEnd d p := ∃ x, W.decode d = some x ∧ p ∈ x.state.delegationEnds
  response := W.response

/-- A response `(ι, u, r)` can be admitted in state `x` for the call `(c̄, κ)`: `ι` is that call's
    identity, the call's entry is `intent(q)`, and `q` lets `u` answer. -/
def Resolvable (x : InteractionState E Key Qn Usr Ans Inp) (ι : E) (u : Usr) (cb : Endpoint E) (κ : Key)
    (q : Qn) : Prop :=
  findKey (cb, κ) x.state.requestIdentities = some ι ∧ recordOf cb κ x.record = some (.intent q) ∧ W.mayRespond q u

/-- Complete the entry of `(c̄, κ)` with `r`, answered by `u`; `ev` is the new list of stored direct
    responses. -/
def resolve (x : InteractionState E Key Qn Usr Ans Inp) (cb : Endpoint E) (κ : Key) (q : Qn)
    (u : Usr) (r : Ans) (ev : List ((Endpoint E × Key) × Inp)) : InteractionState E Key Qn Usr Ans Inp :=
  { x with record := (cb, κ, .done q r) :: x.record,
           state := { x.state with responders := ((cb, κ), u) :: x.state.responders, directResponses := ev } }

/-- Record the call `(p, κ, q)` as an intent with the new identity `ι`. -/
def allocate (x : InteractionState E Key Qn Usr Ans Inp) (p : Endpoint E) (κ : Key) (q : Qn)
    (ι : E) (rest : List (Endpoint E × Key × Qn)) : InteractionState E Key Qn Usr Ans Inp :=
  { x with queue := rest, record := (p, κ, .intent q) :: x.record,
           state := { x.state with requestIdentities := ((p, κ), ι) :: x.state.requestIdentities } }

/-- The intake handlers: a call is queued (or ignored); a delegated response read through a
    delegation end, or an authorized external response, completes the entry of the call
    recorded under its identity (or is ignored). -/
def Handler (Λ : LocalView E C) (x : InteractionState E Key Qn Usr Ans Inp) (e : InputEvent E C Inp)
    (x' : InteractionState E Key Qn Usr Ans Inp) : Prop :=
  (∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨
     (∃ κ q, W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧ x' = { x with queue := x.queue ++ [(p, κ, q)] }) ∨
     (∃ ι u r cb κ q, p ∈ x.state.delegationEnds ∧ W.response μ = some (ι, u, r) ∧ W.Resolvable x ι u cb κ q ∧
        x' = resolve x cb κ q u r x.state.directResponses))) ∨
  (∃ m, e = .external m ∧
    (x' = x ∨
     ∃ ι u r c cb κ q, W.responseOf m = some (ι, r) ∧ W.authorization.auth (W.cred m) = some (u, c) ∧
       W.authorization.allow u c (W.respond ι) ∧ W.Resolvable x ι u cb κ q ∧
       x' = resolve x cb κ q u r (((cb, κ), m) :: x.state.directResponses)))

/-- The transitions (one per commit): drop the head of the queue; record it as an intent with
    a new identity allocated by a `duplicate` of an owned end; repeat a recorded result;
    declare uncertainty about an intent. -/
def Transition (Λ : LocalView E C) (x : InteractionState E Key Qn Usr Ans Inp) (o : List (LocalStep E C))
    (x' : InteractionState E Key Qn Usr Ans Inp) : Prop :=
  (∃ it rest, x.queue = it :: rest ∧ o = [] ∧ x' = { x with queue := rest }) ∨
  (∃ p κ q rest ι p0 σ, x.queue = (p, κ, q) :: rest ∧ recordOf p κ x.record = none ∧
    (∀ e ∈ x.state.requestIdentities, e.2 ≠ ι) ∧
    Λ.owned p0 ∧ o = [.duplicate p0 ι σ] ∧ x' = allocate x p κ q ι rest) ∨
  (∃ p κ q r, recordOf p κ x.record = some (.done q r) ∧ x' = x ∧
    o = ToolWitness.replySteps (W.enc x) p (W.okMessage κ r)) ∨
  (∃ p κ q, recordOf p κ x.record = some (.intent q) ∧ x' = x ∧
    o = ToolWitness.replySteps (W.enc x) p (W.uncertainMessage κ))

/-- The User Interaction contract: the User Interaction witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := InteractionState E Key Qn Usr Ans Inp
  Control := Unit
  control _ := ()
  Input := Inp
  dec := W.decode
  enc := W.enc
  Init x := x.record = [] ∧ x.queue = [] ∧ x.state.requestIdentities = []
  Admit _ _ e := (∃ p μ, e = .channel p (MessageMultiset.single μ)) ∨ ∃ m, e = .external m
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end UserInteractionWitness

/-! ## The intake -/

namespace UserInteractionWitness

variable {W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- A response `(ι, u, r)` to the call `(c̄, κ)` is admitted in an intake `wi` from state `x` to
    `xk`: the stored direct response of the call at `xk` submitted `(ι, r)` with a credential
    verifying to `u`, allowed the response to `ι`; or `wi` reads a response `(ι, u, r)` through a
    delegation end of `x`. -/
def Admitted (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q) (x : InteractionState E Key Qn Usr Ans Inp)
    (wi : List (LocalStep E C)) (xk : InteractionState E Key Qn Usr Ans Inp) (cb : Endpoint E) (κ : Key)
    (ι : E) (u : Usr) (r : Ans) : Prop :=
  (∃ m c, findKey (cb, κ) xk.state.directResponses = some m ∧ W.responseOf m = some (ι, r) ∧
     W.authorization.auth (W.cred m) = some (u, c) ∧ W.authorization.allow u c (W.respond ι)) ∨
  ∃ p μ u0, p ∈ x.state.delegationEnds ∧ LocalStep.read p u0 (MessageMultiset.single μ) ∈ wi ∧ W.response μ = some (ι, u, r)

/-- The entry of `(c̄, κ)`, with its responder and stored response, is the same at `x` and `xk`. -/
def SameEntry (x xk : InteractionState E Key Qn Usr Ans Inp) (cb : Endpoint E) (κ : Key) : Prop :=
  recordOf cb κ xk.record = recordOf cb κ x.record ∧
  findKey (cb, κ) xk.state.responders = findKey (cb, κ) x.state.responders ∧
  findKey (cb, κ) xk.state.directResponses = findKey (cb, κ) x.state.directResponses

/-- The entry of `(c̄, κ)` turns from `intent(q)` at `x` into `done(q, r)` at `xk`, by a response to
    the call's identity from a responder `q` allows, admitted in `wi`. -/
def Answered (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q) (x : InteractionState E Key Qn Usr Ans Inp)
    (wi : List (LocalStep E C)) (xk : InteractionState E Key Qn Usr Ans Inp) (cb : Endpoint E) (κ : Key) : Prop :=
  ∃ q r ι u, recordOf cb κ x.record = some (.intent q) ∧ recordOf cb κ xk.record = some (.done q r) ∧
    findKey (cb, κ) x.state.requestIdentities = some ι ∧ findKey (cb, κ) xk.state.responders = some u ∧
    W.mayRespond q u ∧ W.Admitted x wi xk cb κ ι u r

/-- What an intake does: it writes nothing and does not end the executor; it keeps the
    identities and the delegation ends; it appends to the queue calls read and accepted in
    it; an entry, with its responder and stored response, changes only by an admitted answer;
    every entry of the record at its end was there or completes an intent that was. -/
structure IntakeFacts (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q) (Λ : LocalView E C)
    (x : InteractionState E Key Qn Usr Ans Inp) (wi : List (LocalStep E C)) (xk : InteractionState E Key Qn Usr Ans Inp) :
    Prop where
  noWrite : ∀ p d v, LocalStep.write p d v ∉ wi
  noTerm : LocalStep.terminate ∉ wi
  requestIdentities : xk.state.requestIdentities = x.state.requestIdentities
  delegationEnds : xk.state.delegationEnds = x.state.delegationEnds
  queue : ∃ new, xk.queue = x.queue ++ new ∧ ∀ it ∈ new, ∃ (i : Nat), ∃ u μ Λr, i < wi.length ∧
    wi[i]? = some (.read it.1 u (MessageMultiset.single μ)) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧
    W.protocol.call μ = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2
  entry : ∀ cb κ, SameEntry x xk cb κ ∨ W.Answered x wi xk cb κ
  members : ∀ e ∈ xk.record, e ∈ x.record ∨ ∃ cb κ q r, e = (cb, κ, .done q r) ∧ (cb, κ, .intent q) ∈ x.record

/-- The facts of the empty intake. -/
theorem facts_nil (Λ : LocalView E C) (x : InteractionState E Key Qn Usr Ans Inp) : W.IntakeFacts Λ x [] x where
  noWrite _ _ _ h := absurd h List.not_mem_nil
  noTerm h := absurd h List.not_mem_nil
  requestIdentities := rfl
  delegationEnds := rfl
  queue := ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩
  entry _ _ := .inl ⟨rfl, rfl, rfl⟩
  members _ h := .inl h

/-- A handler that keeps the record and the core and appends `add` to the queue. -/
theorem facts_simple {Λ Λ1 : LocalView E C} {x x1 xk : InteractionState E Key Qn Usr Ans Inp}
    {pre w : List (LocalStep E C)} {add : List (Endpoint E × Key × Qn)}
    (hrec : x1.record = x.record) (hst : x1.state = x.state) (hq : x1.queue = x.queue ++ add)
    (hpw : ∀ p d v, LocalStep.write p d v ∉ pre) (hpt : LocalStep.terminate ∉ pre)
    (hview : ∀ i, viewAfterSteps Λ ((pre ++ w).take (pre.length + i)) = viewAfterSteps Λ1 (w.take i))
    (hadd : ∀ it ∈ add, ∃ (i : Nat), ∃ u μ Λr, i < (pre ++ w).length ∧
      (pre ++ w)[i]? = some (.read it.1 u (MessageMultiset.single μ)) ∧ viewAfterSteps Λ ((pre ++ w).take i) = some Λr ∧
      W.protocol.call μ = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2)
    (F : W.IntakeFacts Λ1 x1 w xk) : W.IntakeFacts Λ x (pre ++ w) xk where
  noWrite p d v hm := by
    rcases List.mem_append.1 hm with hm | hm
    · exact hpw p d v hm
    · exact F.noWrite p d v hm
  noTerm hm := by
    rcases List.mem_append.1 hm with hm | hm
    · exact hpt hm
    · exact F.noTerm hm
  requestIdentities := by rw [F.requestIdentities, hst]
  delegationEnds := by rw [F.delegationEnds, hst]
  queue := by
    obtain ⟨new, hk, hnew⟩ := F.queue
    refine ⟨add ++ new, by rw [hk, hq, List.append_assoc], fun it hit => ?_⟩
    rcases List.mem_append.1 hit with hit | hit
    · exact hadd it hit
    · obtain ⟨i, u, μ, Λr, hlt, hi, hv, hc, ha⟩ := hnew it hit
      refine ⟨pre.length + i, u, μ, Λr, by simp only [List.length_append]; omega, ?_, by rw [hview]; exact hv, hc, ha⟩
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
  entry cb κ := by
    rcases F.entry cb κ with ⟨h1, h2, h3⟩ | ⟨q, r, ι, u, hi, hd, hid, hres, hu, hadm⟩
    · exact .inl ⟨by rw [h1, hrec], by rw [h2, hst], by rw [h3, hst]⟩
    · refine .inr ⟨q, r, ι, u, by rw [← hrec]; exact hi, hd, by rw [← hst]; exact hid, hres, hu, ?_⟩
      rcases hadm with h | ⟨p, μ, u0, hp', hm, hr⟩
      · exact .inl h
      · exact .inr ⟨p, μ, u0, by rw [← hst]; exact hp', List.mem_append_right _ hm, hr⟩
  members e he := by
    rcases F.members e he with h | ⟨cb, κ, q, r, rfl, h⟩
    · exact .inl (hrec ▸ h)
    · exact .inr ⟨cb, κ, q, r, rfl, hrec ▸ h⟩

theorem resolve_record (x : InteractionState E Key Qn Usr Ans Inp) (cb : Endpoint E) (κ : Key) (q : Qn)
    (u : Usr) (r : Ans) (ev : List ((Endpoint E × Key) × Inp)) (cb' : Endpoint E) (κ' : Key) :
    recordOf cb' κ' (resolve x cb κ q u r ev).record =
      if cb = cb' ∧ κ = κ' then some (.done q r) else recordOf cb' κ' x.record := by
  simp only [resolve, recordOf]

/-- A handler that answers the call `(cb0, κ0)`, recorded under `ι0`, with `(u0, r0)`. -/
theorem facts_resolve {Λ Λ1 : LocalView E C} {x xk : InteractionState E Key Qn Usr Ans Inp}
    {pre w : List (LocalStep E C)} {cb0 : Endpoint E} {κ0 : Key} {q0 : Qn} {ι0 : E}
    {u0 : Usr} {r0 : Ans} {ev : List ((Endpoint E × Key) × Inp)}
    (hres : W.Resolvable x ι0 u0 cb0 κ0 q0)
    (hev : ∀ a, a ≠ (cb0, κ0) → findKey a ev = findKey a x.state.directResponses)
    (hpw : ∀ p d v, LocalStep.write p d v ∉ pre) (hpt : LocalStep.terminate ∉ pre)
    (hview : ∀ i, viewAfterSteps Λ ((pre ++ w).take (pre.length + i)) = viewAfterSteps Λ1 (w.take i))
    (hadm : ∀ xk' : InteractionState E Key Qn Usr Ans Inp,
      findKey (cb0, κ0) xk'.state.directResponses = findKey (cb0, κ0) ev → W.Admitted x (pre ++ w) xk' cb0 κ0 ι0 u0 r0)
    (F : W.IntakeFacts Λ1 (resolve x cb0 κ0 q0 u0 r0 ev) w xk) : W.IntakeFacts Λ x (pre ++ w) xk := by
  obtain ⟨hid0, hi0, hu0⟩ := hres
  have hrec0 : recordOf cb0 κ0 (resolve x cb0 κ0 q0 u0 r0 ev).record = some (.done q0 r0) := by
    rw [resolve_record, if_pos ⟨rfl, rfl⟩]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p d v hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hpw p d v hm
    · exact F.noWrite p d v hm
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hpt hm
    · exact F.noTerm hm
  · rw [F.requestIdentities]; rfl
  · rw [F.delegationEnds]; rfl
  · obtain ⟨new, hk, hnew⟩ := F.queue
    refine ⟨new, hk, fun it hit => ?_⟩
    obtain ⟨i, u, μ, Λr, hlt, hi, hv, hc, ha⟩ := hnew it hit
    refine ⟨pre.length + i, u, μ, Λr, by simp only [List.length_append]; omega, ?_, by rw [hview]; exact hv, hc, ha⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
  · intro cb κ
    by_cases hk : cb0 = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hk
      rcases F.entry cb0 κ0 with ⟨h1, h2, h3⟩ | ⟨_, _, _, _, hi, -⟩
      · exact .inr ⟨q0, r0, ι0, u0, hi0, h1.trans hrec0, hid0, h2.trans (findKey_cons_self _ _ _), hu0, hadm xk h3⟩
      · rw [hrec0] at hi; cases hi
    · have hne : (cb, κ) ≠ (cb0, κ0) := fun he => hk (by cases he; exact ⟨rfl, rfl⟩)
      have hr1 : recordOf cb κ (resolve x cb0 κ0 q0 u0 r0 ev).record = recordOf cb κ x.record := by
        rw [resolve_record, if_neg hk]
      rcases F.entry cb κ with ⟨h1, h2, h3⟩ | ⟨q, r, ι, u, hi, hd, hid, hres, hu, hadm'⟩
      · exact .inl ⟨h1.trans hr1, h2.trans (findKey_cons_ne _ _ (Ne.symm hne)), h3.trans (hev _ hne)⟩
      · refine .inr ⟨q, r, ι, u, by rw [← hr1]; exact hi, hd, hid, hres, hu, ?_⟩
        rcases hadm' with h | ⟨p, μ, u1, hp', hm, hr⟩
        · exact .inl h
        · exact .inr ⟨p, μ, u1, hp', List.mem_append_right _ hm, hr⟩
  · intro e he
    rcases F.members e he with h | ⟨cb, κ, q, r, rfl, h⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨cb0, κ0, q0, r0, rfl, recordOf_mem hi0⟩
      · exact .inl h
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · exact .inr ⟨cb, κ, q, r, rfl, h⟩

/-- The facts of every intake of the witness. -/
theorem intake_facts {Λ : LocalView E C} {x : InteractionState E Key Qn Usr Ans Inp} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : InteractionState E Key Qn Usr Ans Inp} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi xk) ?_ ?_ ?_ hi
  · intro Λ x
    exact facts_nil Λ x
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    show W.IntakeFacts Λ x ([LocalStep.read p u m, LocalStep.compute (W.enc x1)] ++ w) xk
    have hpw : ∀ p' d v, LocalStep.write p' d v ∉ [LocalStep.read p u m, LocalStep.compute (W.enc x1)] := by
      intro p' d v hm; simp at hm
    have hpt : LocalStep.terminate ∉ [LocalStep.read p u m, LocalStep.compute (W.enc x1)] := by simp
    have hview : ∀ i, viewAfterSteps Λ (([LocalStep.read p u m, LocalStep.compute (W.enc x1)] ++ w).take (2 + i)) =
        viewAfterSteps { Λ with data := W.enc x1, incoming := setAt Λ.incoming p u } (w.take i) := by
      intro i
      rw [show 2 + i = i + 1 + 1 by omega]
      rfl
    rcases hh with ⟨p', μ, he, h | ⟨κ, q, hc, ha, rfl⟩ | ⟨ι, u0, r, cb, κ, q, hd, hr, hres, rfl⟩⟩ | ⟨_, he, _⟩
    · injection he with hp hm
      subst hp hm h
      exact facts_simple (add := []) rfl rfl (List.append_nil _).symm hpw hpt hview
        (fun _ h => absurd h List.not_mem_nil) ih
    · injection he with hp hm
      subst hp hm
      refine facts_simple (x1 := { x with queue := x.queue ++ [(p, κ, q)] }) rfl rfl rfl hpw hpt hview
        (fun it hit => ?_) ih
      rcases List.mem_singleton.1 hit with rfl
      exact ⟨0, u, μ, Λ, by simp, rfl, rfl, hc, ha⟩
    · injection he with hp hm
      subst hp hm
      exact facts_resolve hres (fun _ _ => rfl) hpw hpt hview
        (fun _ _ => .inr ⟨p, μ, u, hd, by simp, hr⟩) ih
    · cases he
  · intro Λ x x1 i w Λk xk evs _ hh _ ih
    show W.IntakeFacts Λ x ([LocalStep.compute (W.enc x1)] ++ w) xk
    have hpw : ∀ (p' : Endpoint E) d v, LocalStep.write p' d v ∉ [LocalStep.compute (W.enc x1)] := by
      intro p' d v hm; simp at hm
    have hpt : (LocalStep.terminate : LocalStep E C) ∉ [LocalStep.compute (W.enc x1)] := by simp
    have hview : ∀ j, viewAfterSteps Λ (([LocalStep.compute (W.enc x1)] ++ w).take (1 + j)) =
        viewAfterSteps { Λ with data := W.enc x1 } (w.take j) := by
      intro j
      rw [show 1 + j = j + 1 by omega]
      rfl
    rcases hh with ⟨_, _, he, _⟩ | ⟨m, he, h | ⟨ι, u, r, c, cb, κ, q, hro, ha, hal, hres, rfl⟩⟩
    · cases he
    · injection he with hm
      subst hm h
      exact facts_simple (add := []) rfl rfl (List.append_nil _).symm hpw hpt hview
        (fun _ h => absurd h List.not_mem_nil) ih
    · injection he with hm
      subst hm
      refine facts_resolve hres (fun ι' h => findKey_cons_ne _ _ (Ne.symm h)) hpw hpt hview
        (fun xk' hk => .inl ⟨i, c, ?_, hro, ha, hal⟩) ih
      rw [hk]; exact findKey_cons_self _ _ _

end UserInteractionWitness

/-! ## The transition and one commit -/

namespace UserInteractionWitness

variable {W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

theorem allocate_record (x : InteractionState E Key Qn Usr Ans Inp) (p : Endpoint E) (κ : Key)
    (q : Qn) (ι : E) (rest : List (Endpoint E × Key × Qn))
    (cb : Endpoint E) (κ' : Key) :
    recordOf cb κ' (allocate x p κ q ι rest).record =
      if p = cb ∧ κ = κ' then some (.intent q) else recordOf cb κ' x.record := by
  simp only [allocate, recordOf]

theorem allocate_requestIdentities (x : InteractionState E Key Qn Usr Ans Inp) (p : Endpoint E) (κ : Key)
    (q : Qn) (ι : E) (rest : List (Endpoint E × Key × Qn))
    (a : Endpoint E × Key) :
    findKey a (allocate x p κ q ι rest).state.requestIdentities = if (p, κ) = a then some ι else findKey a x.state.requestIdentities := by
  simp only [allocate, findKey]

/-- What a transition (or none) does: it keeps the record and the core, keeps only calls of
    the queue and writes only replies grounded in the record; or it records the head of the
    queue as an intent with a new identity allocated by a `duplicate`. -/
def TransitionFacts (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q) (xk : InteractionState E Key Qn Usr Ans Inp)
    (o : List (LocalStep E C)) (x' : InteractionState E Key Qn Usr Ans Inp) : Prop :=
  (x'.record = xk.record ∧ x'.state = xk.state ∧ (∀ it ∈ x'.queue, it ∈ xk.queue) ∧
    ∀ cb d v, LocalStep.write cb d v ∈ o → ∃ κ,
      (∃ q r, recordOf cb κ xk.record = some (.done q r) ∧ v = MessageMultiset.single (W.okMessage κ r)) ∨
      (∃ q, recordOf cb κ xk.record = some (.intent q) ∧ v = MessageMultiset.single (W.uncertainMessage κ))) ∨
  (∃ p κ q rest ι p0 σ, xk.queue = (p, κ, q) :: rest ∧ recordOf p κ xk.record = none ∧
    (∀ e ∈ xk.state.requestIdentities, e.2 ≠ ι) ∧
    o = [.duplicate p0 ι σ] ∧ x' = allocate xk p κ q ι rest)

theorem transitionFacts {Λk : LocalView E C} {xk x' : InteractionState E Key Qn Usr Ans Inp} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : W.TransitionFacts xk o x' := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨it, rest, hq, rfl, rfl⟩ | ⟨p, κ, q, rest, ι, p0, σ, hq, hr, hfr, -, rfl, rfl⟩ |
      ⟨p, κ, q, r, hr, rfl, rfl⟩ | ⟨p, κ, q, hr, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, fun _ h => h, fun _ _ _ h => absurd h List.not_mem_nil⟩
  · exact .inl ⟨rfl, rfl, fun i h => by rw [hq]; exact List.mem_cons_of_mem _ h,
      fun _ _ _ h => absurd h List.not_mem_nil⟩
  · exact .inr ⟨p, κ, q, rest, ι, p0, σ, hq, hr, hfr, rfl, rfl⟩
  · refine .inl ⟨rfl, rfl, fun _ h => h, fun cb d v hm => ?_⟩
    obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hm
    exact ⟨κ, .inl ⟨q, r, hr, rfl⟩⟩
  · refine .inl ⟨rfl, rfl, fun _ h => h, fun cb d v hm => ?_⟩
    obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hm
    exact ⟨κ, .inr ⟨q, hr, rfl⟩⟩

theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : InteractionState E Key Qn Usr Ans Inp}
    {o : List (LocalStep E C)} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, rfl, -⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · simp
  · simp [ToolWitness.replySteps]
  · simp [ToolWitness.replySteps]

/-- No transition closes a channel. -/
theorem close_not_mem_transition {Λk : LocalView E C} {xk x' : InteractionState E Key Qn Usr Ans Inp}
    {o : List (LocalStep E C)} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') (e : E) : LocalStep.close e ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, rfl, -⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · simp
  · simp [ToolWitness.replySteps]
  · simp [ToolWitness.replySteps]

/-- The shape of a non-empty commit of the witness. -/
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

/-- No identity is the identity of two calls. -/
def RequestIdentitiesInjective (x : InteractionState E Key Qn Usr Ans Inp) : Prop :=
  ∀ a b ι, findKey a x.state.requestIdentities = some ι → findKey b x.state.requestIdentities = some ι → a = b

/-- The invariant at the start of commit `k`: the record and queue are grounded in accepted
    reads before `k` (`Witness.ToolWitness.Grounded`), and identities are injective. -/
def Invariant (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q) (h : List (CommittedExecution E C)) (k : Nat)
    (x : InteractionState E Key Qn Usr Ans Inp) : Prop :=
  W.toolWitness.Grounded h k x ∧ RequestIdentitiesInjective x

theorem invariant_intake {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {wi rest : List (LocalStep E C)} (hw : c.steps = wi ++ rest)
    {x xk : InteractionState E Key Qn Usr Ans Inp} (F : W.IntakeFacts c.view x wi xk) (hinv : W.Invariant h k x) :
    W.Invariant h (k + 1) xk := by
  obtain ⟨hg, hinj⟩ := hinv
  refine ⟨⟨fun p κ e hm => ?_, fun p κ q hm => ?_⟩, fun a b ι ha hb => hinj a b ι (F.requestIdentities ▸ ha) (F.requestIdentities ▸ hb)⟩
  · rcases F.members _ hm with hm0 | ⟨cb, κ', q, r, he, hmi⟩
    · exact ToolWitness.readAccepted_mono (hg.1 p κ e hm0) (Nat.le_succ k)
    · injection he with h1 h2; injection h2 with h2 h3
      subst h1 h2 h3
      exact ToolWitness.readAccepted_mono (hg.1 _ _ (.intent q) hmi) (Nat.le_succ k)
  · obtain ⟨new, hq, hnew⟩ := F.queue
    rw [hq] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact ToolWitness.readAccepted_mono (hg.2 p κ q hm) (Nat.le_succ k)
    · obtain ⟨i, u, μ, Λr, hlt, hri, hv, hc, hacc⟩ := hnew (p, κ, q) hm
      refine ⟨⟨(k, i), μ, 0⟩, Nat.lt_succ_self k, ⟨u, MessageMultiset.single μ, ?_, ?_⟩, hc, Λr, ?_, hacc⟩
      · simp only [stepAt, hk, Option.bind_some, hw]
        rw [List.getElem?_append_left hlt]; exact hri
      · show 0 < MessageMultiset.count μ (MessageMultiset.single μ)
        rw [count_single_self]; exact Nat.one_pos
      · simp only [viewAt, hk, Option.bind_some, hw]
        rw [take_append_of_le (Nat.le_of_lt hlt)]; exact hv

theorem requestIdentitiesInjective_allocate {xk : InteractionState E Key Qn Usr Ans Inp} {p : Endpoint E} {κ : Key}
    {q : Qn} {ι : E} {rest : List (Endpoint E × Key × Qn)}
    (hinj : RequestIdentitiesInjective xk) (hfr : ∀ e ∈ xk.state.requestIdentities, e.2 ≠ ι) : RequestIdentitiesInjective (allocate xk p κ q ι rest) := by
  intro a b ι' ha hb
  rw [allocate_requestIdentities] at ha hb
  by_cases hpa : (p, κ) = a <;> by_cases hpb : (p, κ) = b
  · exact hpa.symm.trans hpb
  · rw [if_pos hpa] at ha; rw [if_neg hpb] at hb
    cases ha
    exact absurd rfl (hfr _ (findKey_mem hb))
  · rw [if_neg hpa] at ha; rw [if_pos hpb] at hb
    cases hb
    exact absurd rfl (hfr _ (findKey_mem ha))
  · rw [if_neg hpa] at ha; rw [if_neg hpb] at hb
    exact hinj a b ι' ha hb

theorem invariant_transition {h : List (CommittedExecution E C)} {k : Nat} {xk x' : InteractionState E Key Qn Usr Ans Inp}
    {o : List (LocalStep E C)} (T : W.TransitionFacts xk o x') (hinv : W.Invariant h k xk) : W.Invariant h k x' := by
  obtain ⟨hg, hinj⟩ := hinv
  rcases T with ⟨hrec, hst, hq, -⟩ | ⟨p, κ, q, rest, ι, p0, σ, hq, -, hfr, -, rfl⟩
  · refine ⟨⟨fun p κ e hm => hg.1 p κ e (hrec ▸ hm), fun p κ q hm => hg.2 p κ q (hq _ hm)⟩, ?_⟩
    intro a b ι ha hb
    rw [hst] at ha hb
    exact hinj a b ι ha hb
  · refine ⟨⟨fun p' κ' e hm => ?_, fun p' κ' q' hm => hg.2 p' κ' q' (by rw [hq]; exact List.mem_cons_of_mem _ hm)⟩,
      requestIdentitiesInjective_allocate hinj hfr⟩
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact hg.2 p κ q (by rw [hq]; exact List.mem_cons_self)
    · exact hg.1 p' κ' e hm

theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : InteractionState E Key Qn Usr Ans Inp}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

/-- A non-empty commit whose view state satisfies the invariant: its intake and transition,
    its final state, and the invariant after the intake and at its end. -/
theorem step_facts (hget : ∀ x, W.decode (W.enc x) = some x) {h : List (CommittedExecution E C)}
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) (hne : c.steps ≠ []) {x : InteractionState E Key Qn Usr Ans Inp}
    (hx : W.decode c.view.data = some x) (hinv : W.Invariant h k x) :
    ∃ wi xk o x' Λ', W.IntakeFacts c.view x wi xk ∧ W.TransitionFacts xk o x' ∧
      c.steps = wi ++ o ++ [.compute (W.enc x')] ∧ commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x' ∧
      W.Invariant h (k + 1) xk ∧ W.Invariant h (k + 1) x' := by
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hl⟩ := commit_shape (hB c (List.mem_of_getElem? hk)) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  have F := intake_facts hi
  have T := transitionFacts ht
  have hr : ∃ Λ', r = some Λ' := by
    cases r with
    | some Λ' => exact ⟨Λ', rfl⟩
    | none =>
      exfalso
      have hterm := localExecutionPath_none_terminate (hw ▸ hl).2
      rcases List.mem_append.1 hterm with hterm | hterm
      · rcases List.mem_append.1 hterm with hterm | hterm
        · exact F.noTerm hterm
        · exact terminate_not_mem_transition ht hterm
      · simp at hterm
  obtain ⟨Λ', rfl⟩ := hr
  have hik := invariant_intake hk (by rw [hw, List.append_assoc]) F hinv
  refine ⟨wi, xk, o, x', Λ', F, T, hw, localExecutionPath_viewAfterSteps hl.2, ?_, hik, invariant_transition T hik⟩
  rw [final_data (hw ▸ hl)]; exact hget x'

/-- The invariant at the start of every commit of a linked history of the witness from a
    state with an empty record, queue and identity list. -/
theorem invariant (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : InteractionState E Key Qn Usr Ans Inp}
    (h0 : W.decode d0 = some x00) (hR0 : x00.record = []) (hQ0 : x00.queue = []) (hI0 : x00.state.requestIdentities = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    ∀ k c, h[k]? = some c → ∃ x, W.decode c.view.data = some x ∧ W.Invariant h k x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    refine ⟨x00, hd ▸ h0, ⟨fun p κ e hm => ?_, fun p κ q hm => ?_⟩, fun a b ι ha _ => ?_⟩
    · rw [hR0] at hm; exact absurd hm List.not_mem_nil
    · rw [hQ0] at hm; exact absurd hm List.not_mem_nil
    · rw [hI0] at ha; simp [findKey] at ha
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hinv⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      obtain ⟨hg, hinj⟩ := hinv
      exact ⟨x, hp ▸ hx, ⟨fun p κ e hm => ToolWitness.readAccepted_mono (hg.1 p κ e hm) (Nat.le_succ k),
        fun p κ q hm => ToolWitness.readAccepted_mono (hg.2 p κ q hm) (Nat.le_succ k)⟩, hinj⟩
    · obtain ⟨wi, xk, o, x', Λ', -, -, -, hv, hx', -, hinv'⟩ := step_facts hget hB hc hne hx hinv
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      exact ⟨x', by rw [← hp]; exact hx', hinv'⟩

end UserInteractionWitness

/-! ## Commit summaries and the User Interaction clauses, one commit at a time -/

namespace UserInteractionWitness

variable {W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

section OneCommit

variable {Λ : LocalView E (MessageMultiset Msg)} {x xk x' : InteractionState E Key Qn Usr Ans Inp}
  {wi o : List (LocalStep E (MessageMultiset Msg))}

theorem record_none_of_intake (F : W.IntakeFacts Λ x wi xk) {cb : Endpoint E} {κ : Key}
    (h : recordOf cb κ xk.record = none) : recordOf cb κ x.record = none := by
  rcases F.entry cb κ with ⟨he, -⟩ | ⟨_, _, _, _, _, hd, _⟩
  · rw [← he]; exact h
  · rw [hd] at h; cases h

/-- The transition and one entry: unchanged with its identity, or a new intent with a new
    identity allocated by a `duplicate` of the transition. -/
theorem transition_record (T : W.TransitionFacts xk o x') (cb : Endpoint E) (κ : Key) :
    (recordOf cb κ x'.record = recordOf cb κ xk.record ∧
      findKey (cb, κ) x'.state.requestIdentities = findKey (cb, κ) xk.state.requestIdentities) ∨
    (recordOf cb κ xk.record = none ∧ ∃ q ι, recordOf cb κ x'.record = some (.intent q) ∧
      findKey (cb, κ) x'.state.requestIdentities = some ι ∧ ∃ p σ, LocalStep.duplicate p ι σ ∈ o) := by
  rcases T with ⟨hrec, hst, -, -⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, -, hr0, -, rfl, rfl⟩
  · exact .inl ⟨by rw [hrec], by rw [hst]⟩
  · by_cases hk : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hk
      exact .inr ⟨hr0, q0, ι0, by rw [allocate_record, if_pos ⟨rfl, rfl⟩], by rw [allocate_requestIdentities, if_pos rfl],
        p0, σ, List.mem_singleton_self _⟩
    · have hne : (p, κ0) ≠ (cb, κ) := fun he => hk (by cases he; exact ⟨rfl, rfl⟩)
      exact .inl ⟨by rw [allocate_record, if_neg hk], by rw [allocate_requestIdentities, if_neg hne]⟩

/-- A transition keeps the responders and the stored responses. -/
theorem transition_responses (T : W.TransitionFacts xk o x') :
    x'.state.responders = xk.state.responders ∧ x'.state.directResponses = xk.state.directResponses := by
  rcases T with ⟨-, hst, -, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, rfl⟩
  · rw [hst]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The summary of a commit (for the Tool contract through `contract_of_summaries`). -/
theorem step_summary {h : List (CommittedExecution E C)} {k : Nat} (F : W.IntakeFacts Λ x wi xk)
    (T : W.TransitionFacts xk o x') (hik : W.Invariant h (k + 1) xk) :
    (∀ cb κ, W.toolWitness.EntryChange h k x x' cb κ) ∧
    ∀ cb d v, LocalStep.write cb d v ∈ o → W.toolWitness.ReplyWrite h k x x' cb v := by
  refine ⟨fun cb κ => ?_, fun cb d v hm => ?_⟩
  · rcases transition_record T cb κ with ⟨e1, -⟩ | ⟨hn, q, ι, hi', -, -⟩
    · rcases F.entry cb κ with ⟨he, -⟩ | ⟨q, r, ι, u, hi, hd, -⟩
      · exact .inl (e1.trans he)
      · exact .inr (.inr ⟨q, r, hi, trivial, e1.trans hd⟩)
    · rcases T with ⟨hrec, -, -, -⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, hq, -, -, -, rfl⟩
      · rw [hrec, hn] at hi'; cases hi'
      · by_cases hk : p = cb ∧ κ0 = κ
        · obtain ⟨rfl, rfl⟩ := hk
          refine .inr (.inl ⟨record_none_of_intake F hn, q0, by rw [allocate_record, if_pos ⟨rfl, rfl⟩], ?_⟩)
          exact hik.1.2 p κ0 q0 (by rw [hq]; exact List.mem_cons_self)
        · rw [allocate_record, if_neg hk, hn] at hi'; cases hi'
  · rcases T with ⟨hrec, -, -, hw⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, -, -, -, ho, -⟩
    · obtain ⟨κ, ⟨q, r, hd, rfl⟩ | ⟨q, hi, rfl⟩⟩ := hw cb d v hm
      · exact ⟨κ, .inl ⟨q, r, by rw [hrec]; exact hd, hik.1.1 cb κ (.done q r) (recordOf_mem hd), rfl⟩⟩
      · refine ⟨κ, .inr ⟨q, ?_, rfl⟩⟩
        rcases F.entry cb κ with ⟨he, -⟩ | ⟨_, _, _, _, _, hd, _⟩
        · rw [← he]; exact hi
        · rw [hi] at hd; cases hd
    · rw [ho] at hm; simp at hm

/-- The User Interaction contract identity allocation, for one commit. -/
theorem step_allocated (F : W.IntakeFacts Λ x wi xk) (T : W.TransitionFacts xk o x') {cb : Endpoint E} {κ : Key}
    {q : Qn} (hn : recordOf cb κ x.record = none) (hi : recordOf cb κ x'.record = some (.intent q)) :
    ∃ ι, findKey (cb, κ) x'.state.requestIdentities = some ι ∧ ∃ p σ, LocalStep.duplicate p ι σ ∈ o := by
  rcases transition_record T cb κ with ⟨e1, -⟩ | ⟨-, q', ι, -, hid, hdup⟩
  · rcases F.entry cb κ with ⟨he, -⟩ | ⟨_, _, _, _, _, hd, _⟩
    · rw [e1, he, hn] at hi; cases hi
    · rw [e1, hd] at hi; cases hi
  · exact ⟨ι, hid, hdup⟩

/-- The User Interaction contract identity and responder kept with the entry, for one commit. -/
theorem step_kept (F : W.IntakeFacts Λ x wi xk) (T : W.TransitionFacts xk o x') (cb : Endpoint E) (κ : Key) :
    (recordOf cb κ x.record ≠ none →
      findKey (cb, κ) x'.state.requestIdentities = findKey (cb, κ) x.state.requestIdentities) ∧
    ∀ q r, recordOf cb κ x.record = some (.done q r) →
      findKey (cb, κ) x'.state.responders = findKey (cb, κ) x.state.responders := by
  refine ⟨fun hne => ?_, fun q r hd => ?_⟩
  · rcases transition_record T cb κ with ⟨-, e2⟩ | ⟨hn, -⟩
    · rw [e2, F.requestIdentities]
    · exact absurd (record_none_of_intake F hn) hne
  · rcases F.entry cb κ with ⟨-, he, -⟩ | ⟨_, _, _, _, hi, -⟩
    · rw [(transition_responses T).1, he]
    · rw [hd] at hi; cases hi

/-- The User Interaction contract response admission, for one commit. -/
theorem step_admitted (F : W.IntakeFacts Λ x wi xk) (T : W.TransitionFacts xk o x') {cb : Endpoint E} {κ : Key}
    {q : Qn} {r : Ans} (hd' : recordOf cb κ x'.record = some (.done q r))
    (hnd : ∀ q' r', recordOf cb κ x.record ≠ some (.done q' r')) :
    ∃ ι u, findKey (cb, κ) x.state.requestIdentities = some ι ∧ findKey (cb, κ) x'.state.responders = some u ∧
      W.mayRespond q u ∧ W.Admitted x wi x' cb κ ι u r := by
  obtain ⟨hR, hD⟩ := transition_responses T
  rcases transition_record T cb κ with ⟨e1, -⟩ | ⟨-, q', ι, hi', -⟩
  · rcases F.entry cb κ with ⟨he, -⟩ | ⟨q1, r1, ι, u, -, hd, hid, hres, hu, hadm⟩
    · rw [e1, he] at hd'; exact absurd hd' (hnd q r)
    · rw [e1, hd] at hd'; cases hd'
      refine ⟨ι, u, hid, by rw [hR]; exact hres, hu, ?_⟩
      rcases hadm with ⟨m, c, hm, h2⟩ | h
      · exact .inl ⟨m, c, by rw [hD]; exact hm, h2⟩
      · exact .inr h
  · rw [hi'] at hd'; cases hd'

end OneCommit

end UserInteractionWitness

/-! ## The User Interaction contract -/

namespace UserInteractionWitness

variable {W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

section History

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : InteractionState E Key Qn Usr Ans Inp}
  (h0 : W.decode d0 = some x00) (hR0 : x00.record = []) (hQ0 : x00.queue = []) (hI0 : x00.state.requestIdentities = [])
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
include hget h0 hR0 hQ0 hI0 hl hB

/-- Every commit of a linked history of the witness: an empty commit, or an intake and a
    transition, with the invariant. -/
theorem commit_states {k : Nat} {cm : CommittedExecution E C} (hk : h[k]? = some cm) :
    ∃ x, W.decode cm.view.data = some x ∧ W.Invariant h k x ∧
      ((cm.steps = [] ∧ commitFinalView cm = some cm.view) ∨
       ∃ wi xk o x' Λ', W.IntakeFacts cm.view x wi xk ∧ W.TransitionFacts xk o x' ∧
         cm.steps = wi ++ o ++ [.compute (W.enc x')] ∧ commitFinalView cm = some Λ' ∧ W.decode Λ'.data = some x' ∧
         W.Invariant h (k + 1) xk ∧ W.Invariant h (k + 1) x') := by
  obtain ⟨x, hx, hinv⟩ := invariant hget h0 hR0 hQ0 hI0 hl hB k cm hk
  refine ⟨x, hx, hinv, ?_⟩
  by_cases hne : cm.steps = []
  · exact .inl ⟨hne, by simp [commitFinalView, hne, viewAfterSteps]⟩
  · exact .inr (step_facts hget hB hk hne hx hinv)

/-- Every commit of a linked history of the witness has a summary. -/
theorem summary : ∀ k c, h[k]? = some c → W.toolWitness.Summary h k c := by
  intro k c hk
  obtain ⟨x, hx, -, ⟨hne, hv⟩ | ⟨wi, xk, o, x', Λ', F, T, hw, hv, hx', hik, -⟩⟩ :=
    commit_states hget h0 hR0 hQ0 hI0 hl hB hk
  · refine ⟨x, hx, .inl ⟨x, c.view, hv, hx, fun _ _ => .inl rfl, fun i cb d v hs => ?_⟩⟩
    rw [hne] at hs; simp at hs
  · refine ⟨x, hx, .inl ⟨x', Λ', hv, hx', (step_summary F T hik).1, fun i cb d v hs => ?_⟩⟩
    have hmem : LocalStep.write cb d v ∈ c.steps := List.mem_of_getElem? hs
    rw [hw] at hmem
    rcases List.mem_append.1 hmem with hmem | hmem
    · rcases List.mem_append.1 hmem with hmem | hmem
      · exact absurd hmem (F.noWrite cb d v)
      · exact (step_summary F T hik).2 cb d v hmem
    · simp at hmem

/-- A commit with a final Tool state: its view and final states, and an empty commit or an
    intake and a transition. -/
theorem final_states {k : Nat} {cm : CommittedExecution E C} (hk : h[k]? = some cm)
    {st' : Tool.State (InteractionCore E Key Usr Inp) E Key Qn Ans}
    (hf : W.service.tool.finalState cm = some st') :
    ∃ x x', W.decode cm.view.data = some x ∧ st' = ToolWitness.toState x' ∧ RequestIdentitiesInjective x' ∧
      ((x = x' ∧ cm.steps = []) ∨
       ∃ wi xk o, W.IntakeFacts cm.view x wi xk ∧ W.TransitionFacts xk o x' ∧ cm.steps = wi ++ o ++ [.compute (W.enc x')]) := by
  change W.toolWitness.tool.finalState cm = some st' at hf
  obtain ⟨x, hx, hinv, ⟨hne, hv⟩ | ⟨wi, xk, o, x', Λ', F, T, hw, hv, hx', -, hinv'⟩⟩ :=
    commit_states hget h0 hR0 hQ0 hI0 hl hB hk
  · rw [ToolWitness.tool_finalState (W := W.toolWitness) hv hx] at hf
    cases hf
    exact ⟨x, x, hx, rfl, hinv.2, .inl ⟨rfl, hne⟩⟩
  · rw [ToolWitness.tool_finalState (W := W.toolWitness) hv hx'] at hf
    cases hf
    exact ⟨x, x', hx, rfl, hinv'.2, .inr ⟨wi, xk, o, F, T, hw⟩⟩

theorem view_state {cm : CommittedExecution E C} {x : InteractionState E Key Qn Usr Ans Inp}
    (hx : W.decode cm.view.data = some x)
    {st : Tool.State (InteractionCore E Key Usr Inp) E Key Qn Ans}
    (hv : W.service.tool.viewState cm = some st) : st = ToolWitness.toState x := by
  change W.toolWitness.tool.viewState cm = some st at hv
  rw [ToolWitness.tool_viewState (W := W.toolWitness) hx] at hv
  cases hv; rfl

/-- **The User Interaction contract for the witness**, on a linked history of its
    commits from a state with an empty record, queue and identity list: the Tool contract, identity
    allocation, injective identities and responders kept with the entry, and
    admitted responses. -/
theorem satisfies_contract (hrep : W.toolWitness.ProtocolReplies) : W.service.Contract h where
  tool := ToolWitness.contract_of_summaries hrep (summary hget h0 hR0 hQ0 hI0 hl hB)
    (fun c hc => close_not_mem_translation (hB c hc) (fun Λk xk o x' ht => close_not_mem_transition (W := W) (Λk := Λk) (xk := xk) (o := o) (x' := x') (.inr ht)))
  nonRepeatable := rfl
  allocated := by
    intro cm hcm st st' hv hf cb κ q hn hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', hx, rfl, -, ⟨rfl, -⟩ | ⟨wi, xk, o, F, T, hw⟩⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      change recordOf cb κ x.record = none at hn
      change recordOf cb κ x.record = some (.intent q) at hi
      rw [hn] at hi; cases hi
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      obtain ⟨ι, hid, p, σ, hdup⟩ := step_allocated F T hn hi
      have hmem : LocalStep.duplicate p ι σ ∈ cm.steps := by rw [hw]; simp [hdup]
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      exact ⟨ι, hid, j, .inl ⟨p, σ, hj⟩⟩
  injective := by
    intro cm hcm st' hf cb κ cb' κ' ι _ _ h1 h2
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', -, rfl, hinj, -⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    have := hinj (cb, κ) (cb', κ') ι h1 h2
    injection this with h3 h4
    exact ⟨h3, h4⟩
  kept := by
    intro cm hcm st st' hv hf cb κ _
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', hx, rfl, -, ⟨rfl, -⟩ | ⟨wi, xk, o, F, T, hw⟩⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      exact step_kept F T cb κ
  admitted := by
    intro cm hcm st st' hv hf cb κ q r hd hnd
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', hx, rfl, -, ⟨rfl, -⟩ | ⟨wi, xk, o, F, T, hw⟩⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      exact absurd hd (hnd q r)
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      obtain ⟨ι, u, hid, hres, hu, hadm⟩ := step_admitted F T hd hnd
      refine ⟨ι, u, hid, hres, hu, ?_⟩
      rcases hadm with h | ⟨p, μ, u0, hp', hm, hr⟩
      · exact .inl h
      · have hmem : LocalStep.read p u0 (MessageMultiset.single μ) ∈ cm.steps := by
          rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ hm)
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
        refine .inr ⟨p, μ, ⟨x, hx, hp'⟩, ⟨j, u0, MessageMultiset.single μ, hj, ?_⟩, hr⟩
        rw [count_single_self]; exact Nat.one_pos

end History

/-- The acceptance policy reads only what a Worker observes (`LocalView.Agree`). -/
def Observable (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q) : Prop :=
  ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q

/-- The Standard Program Model validity of the User Interaction witness: the encoding decodes and is typed,
    and the acceptance policy is observable. Its transitions spawn nothing and read nothing. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : W.Observable) : (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' (⟨p, μ, he, h | ⟨κ, q, hc, ha, hx⟩ | h⟩ | h)
    · exact .inl ⟨p, μ, he, .inl h⟩
    · exact .inl ⟨p, μ, he, .inr (.inl ⟨κ, q, hc, hobs _ _ hA _ _ ha, hx⟩)⟩
    · exact .inl ⟨p, μ, he, .inr (.inr h)⟩
    · exact .inr h
  t_agree := by
    rintro Λ1 Λ2 hA x o x' (h | ⟨p, κ, q, rest, ι, p0, σ, hq, hr, hfr, ho, hos, hx⟩ | h | h)
    · exact .inl h
    · exact .inr (.inl ⟨p, κ, q, rest, ι, p0, σ, hq, hr, hfr, (hA.owned p0).1 ho, hos, hx⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v e σ (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, rfl, -⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · simp at hs
    all_goals simp [ToolWitness.replySteps] at hs
  no_read := by
    rintro Λ x o x' p u v (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, rfl, -⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · simp at hs
    all_goals simp [ToolWitness.replySteps] at hs

/-- The empty history satisfies the User Interaction contract. -/
theorem contract_nil : W.service.Contract [] where
  tool := ToolWitness.contract_nil _
  nonRepeatable := rfl
  allocated _ h := absurd h List.not_mem_nil
  injective _ h := absurd h List.not_mem_nil
  kept _ h := absurd h List.not_mem_nil
  admitted _ h := absurd h List.not_mem_nil

end UserInteractionWitness

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The User Interaction contract along a Core run: an executor `cre` whose commits follow the User
    Interaction witness (conformance) and whose creation data decode to an empty record, queue and
    identity list satisfies the User Interaction contract on its retained history at every
    prefix of the run, restores included. -/
theorem UserInteractionWitness.satisfies_contract_throughout
    {W : UserInteractionWitness (ChannelName E0 X) Msg Key Qn Usr Ans Inp K Cl Q}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hrep : W.toolWitness.ProtocolReplies)
    (hget : ∀ x, W.decode (W.enc x) = some x) {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d →
      ∃ x, W.decode d = some x ∧ x.record = [] ∧ x.queue = [] ∧ x.state.requestIdentities = [])
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) cre tr) :
    SatisfiedThroughout (fun h => W.service.Contract h) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil => exact UserInteractionWitness.contract_nil
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    obtain ⟨x, hx, hR, hQ, hI⟩ := hinit t ht _ hd
    exact UserInteractionWitness.satisfies_contract hget hx hR hQ hI (hd ▸ hl) hB' hrep

end Run

end Witness

end Entelia.SEL
