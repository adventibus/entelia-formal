/-
  Entelia-SEL — Witness: User Interaction (revision 5 draft D6; D17 stage 2)

  A Standard Program (Core C9) built on the Tool record of `Witness/Tool.lean` that satisfies
  the User Interaction contract: T0–T3 (from commit summaries, `contract_of_summaries`, with no
  second copy of the record semantics) and the identity, result, status and response clauses
  of D6, for any acceptance policy, response decoders and external authorization.

  Choices of this witness, not SEL requirements:
  * the Tool state `s` holds the identities of calls, the statuses of identities, the stored
    direct responses and the delegation ends, as lists read by their first entry for a key;
    the delegation ends never change (they come with the creation data);
  * one message per read step; at intake a call `call(κ, ask)` accepted by `Acc` on the view
    at that read is queued, as in the Tool witness;
  * a response is taken in at intake, in the commit that reads it: a delegated response
    `(ι, u, r)` read through a delegation end, or an external input that submits `(ι, r)` with
    a credential verifying to `u`, allowed the response to `ι`; it is admitted only for a
    pending `ι` recorded for a call `(c̄, κ)` whose entry is `intent(ask)` with `u ∈ A`, and it
    resolves `ι` and makes the entry `done(ask, r)` together (an inadmissible input is
    ignored). A delegated response must be read in the commit that resolves (D6), so
    resolution cannot wait for a later transition;
  * one transition per commit: drop the head of the queue; record the head as `intent(ask)`
    and allocate its identity `ι` in the same commit by a `duplicate` step of an owned end
    (`ι` new to the state); repeat a recorded result; declare uncertainty about an intent.
    There is no completion by `𝓕_T` at execution: every result comes from an admitted
    response. A pending question therefore stays open across activations (`H_NR` is vacuous
    for this Tool: the human decision is an input, not an invocation).
  Observation through the External API (`Obs`) is an interface condition of D6 with no
  definition in the contract; this witness does not implement it.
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

/-- The Tool state `s` of the User Interaction witness: the identity of each call, the status
    of each identity, the stored direct response of each identity, and the delegation ends. -/
structure InteractionCore (E Key Usr Ans Inp : Type) where
  requestIdentities : List ((Endpoint E × Key) × E)
  statuses : List (E × UserInteraction.Status Usr Ans)
  directResponses : List (E × Inp)
  delegationEnds : List (Endpoint E)

/-- The state of the witness: the Tool record and queue over the core. -/
abbrev InteractionState (E Key Qn Usr Ans Inp : Type) :=
  ToolState (InteractionCore E Key Usr Ans Inp) E Key (UserInteraction.Ask Qn Usr) Ans

/-- The parameters of the User Interaction witness: the call protocol and its reply messages,
    the acceptance policy, the delegated response messages, the response an external input
    submits, the external authorization with the credential of an input and the response
    decision, and the encoding of the state. -/
structure UserInteractionWitness (E Msg Key Qn Usr Ans Inp K Cl Q : Type) where
  protocol : Call.Protocol Msg Key (UserInteraction.Ask Qn Usr) Ans
  accepts : Call.AcceptancePolicy E Msg (UserInteraction.Ask Qn Usr)
  okMessage : Key → Ans → Msg
  uncertainMessage : Key → Msg
  response : Msg → Option (E × Usr × Ans)
  responseOf : Inp → Option (E × Ans)
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  respond : E → Q
  enc : InteractionState E Key Qn Usr Ans Inp → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (InteractionState E Key Qn Usr Ans Inp)

namespace UserInteractionWitness

variable (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q)

/-- D6 `𝓕_UI` on the core: some identity is pending before and `resolved(u, r)` after, `u ∈ A`. -/
def resolvesPending (s : InteractionCore E Key Usr Ans Inp) (q : UserInteraction.Ask Qn Usr)
    (s' : InteractionCore E Key Usr Ans Inp) (r : Ans) : Prop :=
  ∃ ι u, findKey ι s.statuses = some .pending ∧ findKey ι s'.statuses = some (.resolved u r) ∧ u ∈ q.responders

/-- The Tool part of the witness (`Witness.ToolWitness`, for its record semantics and T0–T3):
    external semantics `𝓕_UI`, the non-repeatable class. -/
def toolWitness : ToolWitness E Msg (InteractionCore E Key Usr Ans Inp) Key (UserInteraction.Ask Qn Usr) Ans :=
  ⟨resolvesPending, .nonRepeatable, W.protocol, W.accepts, W.okMessage, W.uncertainMessage, W.enc, W.decode⟩

/-- The User Interaction service the witness implements (D6). -/
def service : UserInteractionService E Msg (InteractionCore E Key Usr Ans Inp) Key Qn Usr Ans Inp K Cl Q where
  tool := W.toolWitness.tool
  identity s cb κ := findKey (cb, κ) s.requestIdentities
  status s ι := findKey ι s.statuses
  evidence s ι := findKey ι s.directResponses
  responseOf := W.responseOf
  authorization := W.authorization
  cred := W.cred
  respond := W.respond
  delegationEnd d p := ∃ x, W.decode d = some x ∧ p ∈ x.state.delegationEnds
  response := W.response

/-- A response `(ι, u, r)` can be admitted in state `x` for the call `(c̄, κ)`: `ι` is that call's
    identity and pending, the call's entry is `intent(q)`, and `u ∈ A`. -/
def Resolvable (x : InteractionState E Key Qn Usr Ans Inp) (ι : E) (u : Usr) (cb : Endpoint E) (κ : Key)
    (q : UserInteraction.Ask Qn Usr) : Prop :=
  findKey (cb, κ) x.state.requestIdentities = some ι ∧ findKey ι x.state.statuses = some .pending ∧
    recordOf cb κ x.record = some (.intent q) ∧ u ∈ q.responders

/-- Resolve `ι` with `(u, r)` and complete the entry of `(c̄, κ)`; `ev` is the new list of stored
    direct responses. -/
def resolve (x : InteractionState E Key Qn Usr Ans Inp) (cb : Endpoint E) (κ : Key) (q : UserInteraction.Ask Qn Usr)
    (ι : E) (u : Usr) (r : Ans) (ev : List (E × Inp)) : InteractionState E Key Qn Usr Ans Inp :=
  { x with record := (cb, κ, .done q r) :: x.record,
           state := { x.state with statuses := (ι, .resolved u r) :: x.state.statuses, directResponses := ev } }

/-- Record the call `(p, κ, q)` as an intent with the new identity `ι`, pending. -/
def allocate (x : InteractionState E Key Qn Usr Ans Inp) (p : Endpoint E) (κ : Key) (q : UserInteraction.Ask Qn Usr)
    (ι : E) (rest : List (Endpoint E × Key × UserInteraction.Ask Qn Usr)) : InteractionState E Key Qn Usr Ans Inp :=
  { x with queue := rest, record := (p, κ, .intent q) :: x.record,
           state := { x.state with requestIdentities := ((p, κ), ι) :: x.state.requestIdentities, statuses := (ι, .pending) :: x.state.statuses } }

/-- The intake handlers: a call is queued (or ignored); a delegated response read through a
    delegation end, or an authorized external response, resolves its pending identity and
    completes its call's entry (or is ignored). -/
def Handler (Λ : LocalView E C) (x : InteractionState E Key Qn Usr Ans Inp) (e : InputEvent E C Inp)
    (x' : InteractionState E Key Qn Usr Ans Inp) : Prop :=
  (∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨
     (∃ κ q, W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧ x' = { x with queue := x.queue ++ [(p, κ, q)] }) ∨
     (∃ ι u r cb κ q, p ∈ x.state.delegationEnds ∧ W.response μ = some (ι, u, r) ∧ Resolvable x ι u cb κ q ∧
        x' = resolve x cb κ q ι u r x.state.directResponses))) ∨
  (∃ m, e = .external m ∧
    (x' = x ∨
     ∃ ι u r c cb κ q, W.responseOf m = some (ι, r) ∧ W.authorization.auth (W.cred m) = some (u, c) ∧
       W.authorization.allow u c (W.respond ι) ∧ Resolvable x ι u cb κ q ∧
       x' = resolve x cb κ q ι u r ((ι, m) :: x.state.directResponses)))

/-- The transitions (one per commit): drop the head of the queue; record it as an intent with
    a new identity allocated by a `duplicate` of an owned end; repeat a recorded result;
    declare uncertainty about an intent. -/
def Transition (Λ : LocalView E C) (x : InteractionState E Key Qn Usr Ans Inp) (o : List (LocalStep E C))
    (x' : InteractionState E Key Qn Usr Ans Inp) : Prop :=
  (∃ it rest, x.queue = it :: rest ∧ o = [] ∧ x' = { x with queue := rest }) ∨
  (∃ p κ q rest ι p0 σ, x.queue = (p, κ, q) :: rest ∧ recordOf p κ x.record = none ∧
    findKey (p, κ) x.state.requestIdentities = none ∧ findKey ι x.state.statuses = none ∧ (∀ e ∈ x.state.requestIdentities, e.2 ≠ ι) ∧
    Λ.owned p0 ∧ o = [.duplicate p0 ι σ] ∧ x' = allocate x p κ q ι rest) ∨
  (∃ p κ q r, recordOf p κ x.record = some (.done q r) ∧ x' = x ∧
    o = ToolWitness.replySteps (W.enc x) p (W.okMessage κ r)) ∨
  (∃ p κ q, recordOf p κ x.record = some (.intent q) ∧ x' = x ∧
    o = ToolWitness.replySteps (W.enc x) p (W.uncertainMessage κ))

/-- D6: the User Interaction witness for type `τ` of instance `I`. -/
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

/-- A resolution of `ι` with `(u, r)` is admitted in an intake `wi` from state `x` to `xk`: the
    stored direct response of `ι` at `xk` submitted `(ι, r)` with a credential verifying to `u`,
    allowed the response to `ι`; or `wi` reads a response `(ι, u, r)` through a delegation end
    of `x`. -/
def Admitted (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q) (x : InteractionState E Key Qn Usr Ans Inp)
    (wi : List (LocalStep E C)) (xk : InteractionState E Key Qn Usr Ans Inp) (ι : E) (u : Usr) (r : Ans) : Prop :=
  (∃ m c, findKey ι xk.state.directResponses = some m ∧ W.responseOf m = some (ι, r) ∧
     W.authorization.auth (W.cred m) = some (u, c) ∧ W.authorization.allow u c (W.respond ι)) ∨
  ∃ p μ u0, p ∈ x.state.delegationEnds ∧ LocalStep.read p u0 (MessageMultiset.single μ) ∈ wi ∧ W.response μ = some (ι, u, r)

/-- `ι` is pending at `x` and `resolved(u, r)` at `xk`, together with the call it is recorded
    for at `x`, whose entry `intent(q)` becomes `done(q, r)`, `u ∈ A`. -/
def Resolved (x xk : InteractionState E Key Qn Usr Ans Inp) (ι : E) (u : Usr) (r : Ans) : Prop :=
  findKey ι x.state.statuses = some .pending ∧ findKey ι xk.state.statuses = some (.resolved u r) ∧
  ∃ cb κ q, findKey (cb, κ) x.state.requestIdentities = some ι ∧ recordOf cb κ x.record = some (.intent q) ∧
    recordOf cb κ xk.record = some (.done q r) ∧ u ∈ q.responders

/-- What an intake does: it writes nothing and does not end the executor; it keeps the
    identities and the delegation ends; it appends to the queue calls read and accepted in
    it; an entry changes only from `intent(q)` to `done(q, r)` with its identity resolved;
    a status and a stored response change only by an admitted resolution; every entry of
    the record at its end was there or completes an intent that was. -/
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
  entry : ∀ cb κ, recordOf cb κ xk.record = recordOf cb κ x.record ∨
    ∃ q r ι u, recordOf cb κ x.record = some (.intent q) ∧ recordOf cb κ xk.record = some (.done q r) ∧
      findKey (cb, κ) x.state.requestIdentities = some ι ∧ findKey ι x.state.statuses = some .pending ∧
      findKey ι xk.state.statuses = some (.resolved u r) ∧ u ∈ q.responders
  status : ∀ ι, (findKey ι xk.state.statuses = findKey ι x.state.statuses ∧ findKey ι xk.state.directResponses = findKey ι x.state.directResponses) ∨
    ∃ u r, Resolved x xk ι u r ∧ W.Admitted x wi xk ι u r
  members : ∀ e ∈ xk.record, e ∈ x.record ∨ ∃ cb κ q r, e = (cb, κ, .done q r) ∧ (cb, κ, .intent q) ∈ x.record

/-- The facts of the empty intake. -/
theorem facts_nil (Λ : LocalView E C) (x : InteractionState E Key Qn Usr Ans Inp) : W.IntakeFacts Λ x [] x where
  noWrite _ _ _ h := absurd h List.not_mem_nil
  noTerm h := absurd h List.not_mem_nil
  requestIdentities := rfl
  delegationEnds := rfl
  queue := ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩
  entry _ _ := .inl rfl
  status _ := .inl ⟨rfl, rfl⟩
  members _ h := .inl h

/-- A handler that keeps the record and the core and appends `add` to the queue. -/
theorem facts_simple {Λ Λ1 : LocalView E C} {x x1 xk : InteractionState E Key Qn Usr Ans Inp}
    {pre w : List (LocalStep E C)} {add : List (Endpoint E × Key × UserInteraction.Ask Qn Usr)}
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
    have := F.entry cb κ
    rw [hrec, hst] at this
    exact this
  status ι := by
    rcases F.status ι with ⟨h1, h2⟩ | ⟨u, r, ⟨hp, hres, cb, κ, q, hid, hi, hd, hu⟩, hadm⟩
    · exact .inl ⟨by rw [h1, hst], by rw [h2, hst]⟩
    · refine .inr ⟨u, r, ⟨by rw [← hst]; exact hp, hres, cb, κ, q, by rw [← hst]; exact hid,
        by rw [← hrec]; exact hi, hd, hu⟩, ?_⟩
      rcases hadm with h | ⟨p, μ, u0, hp', hm, hr⟩
      · exact .inl h
      · exact .inr ⟨p, μ, u0, by rw [← hst]; exact hp', List.mem_append_right _ hm, hr⟩
  members e he := by
    rcases F.members e he with h | ⟨cb, κ, q, r, rfl, h⟩
    · exact .inl (hrec ▸ h)
    · exact .inr ⟨cb, κ, q, r, rfl, hrec ▸ h⟩

theorem resolve_record (x : InteractionState E Key Qn Usr Ans Inp) (cb : Endpoint E) (κ : Key) (q : UserInteraction.Ask Qn Usr)
    (ι : E) (u : Usr) (r : Ans) (ev : List (E × Inp)) (cb' : Endpoint E) (κ' : Key) :
    recordOf cb' κ' (resolve x cb κ q ι u r ev).record =
      if cb = cb' ∧ κ = κ' then some (.done q r) else recordOf cb' κ' x.record := by
  simp only [resolve, recordOf]

/-- A handler that resolves `ι0` with `(u0, r0)` for the call `(cb0, κ0)`. -/
theorem facts_resolve {Λ Λ1 : LocalView E C} {x xk : InteractionState E Key Qn Usr Ans Inp}
    {pre w : List (LocalStep E C)} {cb0 : Endpoint E} {κ0 : Key} {q0 : UserInteraction.Ask Qn Usr} {ι0 : E}
    {u0 : Usr} {r0 : Ans} {ev : List (E × Inp)}
    (hres : Resolvable x ι0 u0 cb0 κ0 q0) (hev : ∀ ι, ι ≠ ι0 → findKey ι ev = findKey ι x.state.directResponses)
    (hpw : ∀ p d v, LocalStep.write p d v ∉ pre) (hpt : LocalStep.terminate ∉ pre)
    (hview : ∀ i, viewAfterSteps Λ ((pre ++ w).take (pre.length + i)) = viewAfterSteps Λ1 (w.take i))
    (hadm : ∀ xk' : InteractionState E Key Qn Usr Ans Inp, findKey ι0 xk'.state.directResponses = findKey ι0 ev →
      W.Admitted x (pre ++ w) xk' ι0 u0 r0)
    (F : W.IntakeFacts Λ1 (resolve x cb0 κ0 q0 ι0 u0 r0 ev) w xk) : W.IntakeFacts Λ x (pre ++ w) xk := by
  obtain ⟨hid0, hp0, hi0, hu0⟩ := hres
  have hst1 : findKey ι0 (resolve x cb0 κ0 q0 ι0 u0 r0 ev).state.statuses = some (.resolved u0 r0) :=
    findKey_cons_self _ _ _
  have hstne : ∀ ι, ι ≠ ι0 → findKey ι (resolve x cb0 κ0 q0 ι0 u0 r0 ev).state.statuses = findKey ι x.state.statuses :=
    fun ι h => findKey_cons_ne _ _ (Ne.symm h)
  have hrec1 : ∀ cb κ, ¬ (cb0 = cb ∧ κ0 = κ) →
      recordOf cb κ (resolve x cb0 κ0 q0 ι0 u0 r0 ev).record = recordOf cb κ x.record := by
    intro cb κ h; rw [resolve_record, if_neg h]
  have hrec0 : recordOf cb0 κ0 (resolve x cb0 κ0 q0 ι0 u0 r0 ev).record = some (.done q0 r0) := by
    rw [resolve_record, if_pos ⟨rfl, rfl⟩]
  -- the status of ι0 at the end of the intake
  have hk0 : findKey ι0 xk.state.statuses = some (.resolved u0 r0) ∧ findKey ι0 xk.state.directResponses = findKey ι0 ev := by
    rcases F.status ι0 with ⟨h1, h2⟩ | ⟨u, r, ⟨hp, -⟩, -⟩
    · exact ⟨by rw [h1]; exact hst1, h2⟩
    · rw [hst1] at hp; cases hp
  have hd0 : recordOf cb0 κ0 xk.record = some (.done q0 r0) := by
    rcases F.entry cb0 κ0 with h | ⟨q, r, -, -, hi, -⟩
    · rw [h]; exact hrec0
    · rw [hrec0] at hi; cases hi
  -- an identity resolved in the rest of the intake is not ι0
  have hne_of_pending : ∀ ι, findKey ι (resolve x cb0 κ0 q0 ι0 u0 r0 ev).state.statuses = some .pending → ι ≠ ι0 := by
    rintro ι hp rfl; rw [hst1] at hp; cases hp
  -- an entry that is an intent after the resolution is not the resolved call's
  have hkey_of_intent : ∀ cb κ q, recordOf cb κ (resolve x cb0 κ0 q0 ι0 u0 r0 ev).record = some (.intent q) →
      ¬ (cb0 = cb ∧ κ0 = κ) := by
    rintro cb κ q hi ⟨rfl, rfl⟩; rw [hrec0] at hi; cases hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      exact .inr ⟨q0, r0, ι0, u0, hi0, hd0, hid0, hp0, hk0.1, hu0⟩
    · rcases F.entry cb κ with h | ⟨q, r, ι, u, hi, hd, hid, hp, hres, hu⟩
      · exact .inl (h.trans (hrec1 cb κ hk))
      · exact .inr ⟨q, r, ι, u, by rw [← hrec1 cb κ hk]; exact hi, hd, hid, by
          rw [← hstne ι (hne_of_pending ι hp)]; exact hp, hres, hu⟩
  · intro ι
    by_cases hι : ι = ι0
    · subst hι
      exact .inr ⟨u0, r0, ⟨hp0, hk0.1, cb0, κ0, q0, hid0, hi0, hd0, hu0⟩, hadm xk hk0.2⟩
    · rcases F.status ι with ⟨h1, h2⟩ | ⟨u, r, ⟨hp, hres, cb, κ, q, hid, hi, hd, hu⟩, hadm'⟩
      · exact .inl ⟨by rw [h1]; exact hstne ι hι, by rw [h2]; exact hev ι hι⟩
      · refine .inr ⟨u, r, ⟨by rw [← hstne ι hι]; exact hp, hres, cb, κ, q, hid,
          by rw [← hrec1 cb κ (hkey_of_intent cb κ q hi)]; exact hi, hd, hu⟩, ?_⟩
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
    (q : UserInteraction.Ask Qn Usr) (ι : E) (rest : List (Endpoint E × Key × UserInteraction.Ask Qn Usr))
    (cb : Endpoint E) (κ' : Key) :
    recordOf cb κ' (allocate x p κ q ι rest).record =
      if p = cb ∧ κ = κ' then some (.intent q) else recordOf cb κ' x.record := by
  simp only [allocate, recordOf]

theorem allocate_requestIdentities (x : InteractionState E Key Qn Usr Ans Inp) (p : Endpoint E) (κ : Key)
    (q : UserInteraction.Ask Qn Usr) (ι : E) (rest : List (Endpoint E × Key × UserInteraction.Ask Qn Usr))
    (a : Endpoint E × Key) :
    findKey a (allocate x p κ q ι rest).state.requestIdentities = if (p, κ) = a then some ι else findKey a x.state.requestIdentities := by
  simp only [allocate, findKey]

theorem allocate_statuses (x : InteractionState E Key Qn Usr Ans Inp) (p : Endpoint E) (κ : Key)
    (q : UserInteraction.Ask Qn Usr) (ι : E) (rest : List (Endpoint E × Key × UserInteraction.Ask Qn Usr)) (ι' : E) :
    findKey ι' (allocate x p κ q ι rest).state.statuses = if ι = ι' then some .pending else findKey ι' x.state.statuses := by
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
    findKey (p, κ) xk.state.requestIdentities = none ∧ findKey ι xk.state.statuses = none ∧ (∀ e ∈ xk.state.requestIdentities, e.2 ≠ ι) ∧
    o = [.duplicate p0 ι σ] ∧ x' = allocate xk p κ q ι rest)

theorem transitionFacts {Λk : LocalView E C} {xk x' : InteractionState E Key Qn Usr Ans Inp} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : W.TransitionFacts xk o x' := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨it, rest, hq, rfl, rfl⟩ | ⟨p, κ, q, rest, ι, p0, σ, hq, hr, hid, hs, hfr, -, rfl, rfl⟩ |
      ⟨p, κ, q, r, hr, rfl, rfl⟩ | ⟨p, κ, q, hr, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, fun _ h => h, fun _ _ _ h => absurd h List.not_mem_nil⟩
  · exact .inl ⟨rfl, rfl, fun i h => by rw [hq]; exact List.mem_cons_of_mem _ h,
      fun _ _ _ h => absurd h List.not_mem_nil⟩
  · exact .inr ⟨p, κ, q, rest, ι, p0, σ, hq, hr, hid, hs, hfr, rfl, rfl⟩
  · refine .inl ⟨rfl, rfl, fun _ h => h, fun cb d v hm => ?_⟩
    obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hm
    exact ⟨κ, .inl ⟨q, r, hr, rfl⟩⟩
  · refine .inl ⟨rfl, rfl, fun _ h => h, fun cb d v hm => ?_⟩
    obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hm
    exact ⟨κ, .inr ⟨q, hr, rfl⟩⟩

theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : InteractionState E Key Qn Usr Ans Inp}
    {o : List (LocalStep E C)} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, rfl, -⟩ |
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
    {q : UserInteraction.Ask Qn Usr} {ι : E} {rest : List (Endpoint E × Key × UserInteraction.Ask Qn Usr)}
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
  rcases T with ⟨hrec, hst, hq, -⟩ | ⟨p, κ, q, rest, ι, p0, σ, hq, -, -, -, hfr, -, rfl⟩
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

theorem status_none_of_intake (F : W.IntakeFacts Λ x wi xk) {ι : E} (h : findKey ι xk.state.statuses = none) :
    findKey ι x.state.statuses = none := by
  rcases F.status ι with ⟨h1, -⟩ | ⟨u, r, ⟨-, hres, -⟩, -⟩
  · rw [← h1]; exact h
  · rw [hres] at h; cases h

theorem record_none_of_intake (F : W.IntakeFacts Λ x wi xk) {cb : Endpoint E} {κ : Key}
    (h : recordOf cb κ xk.record = none) : recordOf cb κ x.record = none := by
  rcases F.entry cb κ with he | ⟨q, r, _, _, _, hd, _⟩
  · rw [← he]; exact h
  · rw [hd] at h; cases h

/-- The transition and one entry: unchanged, or a new intent with a new pending identity
    allocated by a `duplicate` of the transition. -/
theorem transition_record (T : W.TransitionFacts xk o x') (cb : Endpoint E) (κ : Key) :
    recordOf cb κ x'.record = recordOf cb κ xk.record ∨
    (recordOf cb κ xk.record = none ∧ ∃ q ι, recordOf cb κ x'.record = some (.intent q) ∧
      findKey (cb, κ) x'.state.requestIdentities = some ι ∧ findKey ι xk.state.statuses = none ∧
      findKey ι x'.state.statuses = some .pending ∧ ∃ p σ, LocalStep.duplicate p ι σ ∈ o) := by
  rcases T with ⟨hrec, -, -, -⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, -, hr0, -, hs0, -, rfl, rfl⟩
  · exact .inl (by rw [hrec])
  · by_cases hk : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hk
      exact .inr ⟨hr0, q0, ι0, by rw [allocate_record, if_pos ⟨rfl, rfl⟩], by rw [allocate_requestIdentities, if_pos rfl],
        hs0, by rw [allocate_statuses, if_pos rfl], p0, σ, List.mem_singleton_self _⟩
    · exact .inl (by rw [allocate_record, if_neg hk])

theorem transition_statuses (T : W.TransitionFacts xk o x') {ι : E} (h : findKey ι xk.state.statuses ≠ none) :
    findKey ι x'.state.statuses = findKey ι xk.state.statuses := by
  rcases T with ⟨-, hst, -, -⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, -, -, -, hs0, -, -, rfl⟩
  · rw [hst]
  · have hne : ι0 ≠ ι := by rintro rfl; exact h hs0
    rw [allocate_statuses, if_neg hne]

theorem transition_requestIdentities (T : W.TransitionFacts xk o x') {a : Endpoint E × Key} {ι : E}
    (h : findKey a xk.state.requestIdentities = some ι) : findKey a x'.state.requestIdentities = some ι := by
  rcases T with ⟨-, hst, -, -⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, -, -, hid0, -, -, -, rfl⟩
  · rw [hst]; exact h
  · have hne : (p, κ0) ≠ a := by rintro rfl; rw [hid0] at h; cases h
    rw [allocate_requestIdentities, if_neg hne]; exact h

theorem transition_directResponses (T : W.TransitionFacts xk o x') : x'.state.directResponses = xk.state.directResponses := by
  rcases T with ⟨-, hst, -, -⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, -, -, -, -, -, -, rfl⟩
  · rw [hst]
  · rfl

/-- The summary of a commit (for T0–T3 through `contract_of_summaries`). -/
theorem step_summary {h : List (CommittedExecution E C)} {k : Nat} (F : W.IntakeFacts Λ x wi xk)
    (T : W.TransitionFacts xk o x') (hik : W.Invariant h (k + 1) xk) :
    (∀ cb κ, W.toolWitness.EntryChange h k x x' cb κ) ∧
    ∀ cb d v, LocalStep.write cb d v ∈ o → W.toolWitness.ReplyWrite h k x x' cb v := by
  refine ⟨fun cb κ => ?_, fun cb d v hm => ?_⟩
  · rcases transition_record T cb κ with e1 | ⟨hn, q, ι, hi', -, -, -, -⟩
    · rcases F.entry cb κ with he | ⟨q, r, ι, u, hi, hd, -, hp, hres, hu⟩
      · exact .inl (e1.trans he)
      · refine .inr (.inr ⟨q, r, hi, ⟨ι, u, hp, ?_, hu⟩, e1.trans hd⟩)
        rw [transition_statuses T (by rw [hres]; exact Option.some_ne_none _)]; exact hres
    · rcases T with ⟨hrec, -, -, -⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, hq, -, -, -, -, -, rfl⟩
      · rw [hrec, hn] at hi'; cases hi'
      · by_cases hk : p = cb ∧ κ0 = κ
        · obtain ⟨rfl, rfl⟩ := hk
          refine .inr (.inl ⟨record_none_of_intake F hn, q0, by rw [allocate_record, if_pos ⟨rfl, rfl⟩], ?_⟩)
          exact hik.1.2 p κ0 q0 (by rw [hq]; exact List.mem_cons_self)
        · rw [allocate_record, if_neg hk, hn] at hi'; cases hi'
  · rcases T with ⟨hrec, -, -, hw⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, -, -, -, -, -, ho, -⟩
    · obtain ⟨κ, ⟨q, r, hd, rfl⟩ | ⟨q, hi, rfl⟩⟩ := hw cb d v hm
      · exact ⟨κ, .inl ⟨q, r, by rw [hrec]; exact hd, hik.1.1 cb κ (.done q r) (recordOf_mem hd), rfl⟩⟩
      · refine ⟨κ, .inr ⟨q, ?_, rfl⟩⟩
        rcases F.entry cb κ with he | ⟨_, _, _, _, _, hd, _⟩
        · rw [← he]; exact hi
        · rw [hi] at hd; cases hd
    · rw [ho] at hm; simp at hm

/-- D6 identity allocation, for one commit. -/
theorem step_allocated (F : W.IntakeFacts Λ x wi xk) (T : W.TransitionFacts xk o x') {cb : Endpoint E} {κ : Key}
    {q : UserInteraction.Ask Qn Usr} (hn : recordOf cb κ x.record = none)
    (hi : recordOf cb κ x'.record = some (.intent q)) :
    ∃ ι, findKey (cb, κ) x'.state.requestIdentities = some ι ∧ findKey ι x.state.statuses = none ∧
      findKey ι x'.state.statuses = some .pending ∧ ∃ p σ, LocalStep.duplicate p ι σ ∈ o := by
  rcases transition_record T cb κ with e1 | ⟨-, q', ι, -, hid, hs, hs', hdup⟩
  · rcases F.entry cb κ with he | ⟨_, _, _, _, _, hd, _⟩
    · rw [e1, he, hn] at hi; cases hi
    · rw [e1, hd] at hi; cases hi
  · exact ⟨ι, hid, status_none_of_intake F hs, hs', hdup⟩

/-- D6 result from identity, for one commit. -/
theorem step_result (F : W.IntakeFacts Λ x wi xk) (T : W.TransitionFacts xk o x') {cb : Endpoint E} {κ : Key}
    {q : UserInteraction.Ask Qn Usr} {r : Ans} (hd' : recordOf cb κ x'.record = some (.done q r))
    (hnd : ∀ q' r', recordOf cb κ x.record ≠ some (.done q' r')) :
    ∃ ι u, findKey (cb, κ) x.state.requestIdentities = some ι ∧ findKey ι x.state.statuses = some .pending ∧
      findKey ι x'.state.statuses = some (.resolved u r) ∧ u ∈ q.responders := by
  rcases transition_record T cb κ with e1 | ⟨-, q', ι, hi', -⟩
  · rcases F.entry cb κ with he | ⟨q1, r1, ι, u, hi, hd, hid, hp, hres, hu⟩
    · rw [e1, he] at hd'; exact absurd hd' (hnd q r)
    · rw [e1, hd] at hd'; cases hd'
      refine ⟨ι, u, hid, hp, ?_, hu⟩
      rw [transition_statuses T (by rw [hres]; exact Option.some_ne_none _)]; exact hres
  · rw [hi'] at hd'; cases hd'

/-- D6 status from record, for one commit. -/
theorem step_status (F : W.IntakeFacts Λ x wi xk) (T : W.TransitionFacts xk o x') (ι : E) :
    (∀ s', findKey ι x.state.statuses = none → findKey ι x'.state.statuses = some s' →
      s' = .pending ∧ ∃ cb κ q, recordOf cb κ x.record = none ∧ recordOf cb κ x'.record = some (.intent q) ∧
        findKey (cb, κ) x'.state.requestIdentities = some ι) ∧
    ∀ u r, findKey ι x.state.statuses = some .pending → findKey ι x'.state.statuses = some (.resolved u r) →
      ∃ cb κ q, findKey (cb, κ) x.state.requestIdentities = some ι ∧ recordOf cb κ x.record = some (.intent q) ∧
        recordOf cb κ x'.record = some (.done q r) ∧ u ∈ q.responders := by
  refine ⟨fun s' hn hs' => ?_, fun u r hp hs' => ?_⟩
  · have hk : findKey ι xk.state.statuses = none := by
      rcases F.status ι with ⟨h1, -⟩ | ⟨u, r, ⟨hp, -⟩, -⟩
      · rw [h1]; exact hn
      · rw [hn] at hp; cases hp
    rcases T with ⟨-, hst, -, -⟩ | ⟨p, κ0, q0, rest, ι0, p0, σ, -, hr0, -, -, -, -, rfl⟩
    · rw [hst, hk] at hs'; cases hs'
    · by_cases he : ι0 = ι
      · subst he
        rw [allocate_statuses, if_pos rfl] at hs'
        cases hs'
        exact ⟨rfl, p, κ0, q0, record_none_of_intake F hr0, by rw [allocate_record, if_pos ⟨rfl, rfl⟩],
          by rw [allocate_requestIdentities, if_pos rfl]⟩
      · rw [allocate_statuses, if_neg he, hk] at hs'; cases hs'
  · rcases F.status ι with ⟨h1, -⟩ | ⟨u', r', ⟨-, hres, cb, κ, q, hid, hi, hd, hu⟩, -⟩
    · rw [transition_statuses T (by rw [h1, hp]; exact Option.some_ne_none _), h1, hp] at hs'; cases hs'
    · rw [transition_statuses T (by rw [hres]; exact Option.some_ne_none _), hres] at hs'
      cases hs'
      refine ⟨cb, κ, q, hid, hi, ?_, hu⟩
      rcases transition_record T cb κ with e1 | ⟨hn, -⟩
      · rw [e1]; exact hd
      · rw [hd] at hn; cases hn

/-- D6 identity kept, for one commit. -/
theorem step_kept (F : W.IntakeFacts Λ x wi xk) (T : W.TransitionFacts xk o x') {a : Endpoint E × Key} {ι : E}
    (h : findKey a x.state.requestIdentities = some ι) : findKey a x'.state.requestIdentities = some ι :=
  transition_requestIdentities T (by rw [F.requestIdentities]; exact h)

/-- D6 response admission, for one commit. -/
theorem step_admitted (F : W.IntakeFacts Λ x wi xk) (T : W.TransitionFacts xk o x') (ι : E) :
    (∀ u r, findKey ι x.state.statuses = some (.resolved u r) → findKey ι x'.state.statuses = some (.resolved u r)) ∧
    ∀ u r, findKey ι x.state.statuses = some .pending → findKey ι x'.state.statuses = some (.resolved u r) →
      (∃ m c, findKey ι x'.state.directResponses = some m ∧ W.responseOf m = some (ι, r) ∧
          W.authorization.auth (W.cred m) = some (u, c) ∧ W.authorization.allow u c (W.respond ι)) ∨
        ∃ p μ u0, p ∈ x.state.delegationEnds ∧ LocalStep.read p u0 (MessageMultiset.single μ) ∈ wi ∧
          W.response μ = some (ι, u, r) := by
  refine ⟨fun u r hres => ?_, fun u r hp hs' => ?_⟩
  · rcases F.status ι with ⟨h1, -⟩ | ⟨u', r', ⟨hp, -⟩, -⟩
    · rw [transition_statuses T (by rw [h1, hres]; exact Option.some_ne_none _), h1, hres]
    · rw [hres] at hp; cases hp
  · rcases F.status ι with ⟨h1, -⟩ | ⟨u', r', ⟨-, hres, -⟩, hadm⟩
    · rw [transition_statuses T (by rw [h1, hp]; exact Option.some_ne_none _), h1, hp] at hs'; cases hs'
    · rw [transition_statuses T (by rw [hres]; exact Option.some_ne_none _), hres] at hs'
      cases hs'
      rcases hadm with ⟨m, c, hm, h2⟩ | h
      · exact .inl ⟨m, c, by rw [transition_directResponses T]; exact hm, h2⟩
      · exact .inr h

end OneCommit

end UserInteractionWitness

/-! ## The User Interaction contract -/

namespace UserInteractionWitness

variable {W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- D6 `ToolFits` holds by construction. -/
theorem service_toolFits : W.service.ToolFits :=
  ⟨fun _ _ _ _ h => h, rfl⟩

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
    {st' : Tool.State (InteractionCore E Key Usr Ans Inp) E Key (UserInteraction.Ask Qn Usr) Ans}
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
    {st : Tool.State (InteractionCore E Key Usr Ans Inp) E Key (UserInteraction.Ask Qn Usr) Ans}
    (hv : W.service.tool.viewState cm = some st) : st = ToolWitness.toState x := by
  change W.toolWitness.tool.viewState cm = some st at hv
  rw [ToolWitness.tool_viewState (W := W.toolWitness) hx] at hv
  cases hv; rfl

/-- **D6 (the User Interaction contract) for the witness**, on a linked history of its
    commits from a state with an empty record, queue and identity list: T0–T3, identity
    allocation, injective and kept identities, results from identities, statuses from the
    record, and admitted responses. -/
theorem satisfies_contract (hrep : W.toolWitness.ProtocolReplies) : W.service.Contract h where
  tool := ToolWitness.contract_of_summaries hrep (summary hget h0 hR0 hQ0 hI0 hl hB)
  allocated := by
    intro cm hcm st st' hv hf cb κ q hn hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', hx, rfl, -, ⟨rfl, -⟩ | ⟨wi, xk, o, F, T, hw⟩⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      change recordOf cb κ x.record = none at hn
      change recordOf cb κ x.record = some (.intent q) at hi
      rw [hn] at hi; cases hi
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      obtain ⟨ι, hid, hs, hs', p, σ, hdup⟩ := step_allocated F T hn hi
      have hmem : LocalStep.duplicate p ι σ ∈ cm.steps := by rw [hw]; simp [hdup]
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      exact ⟨ι, hid, hs, hs', j, .inl ⟨p, σ, hj⟩⟩
  injective := by
    intro cm hcm st' hf cb κ cb' κ' ι h1 h2
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', -, rfl, hinj, -⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    have := hinj (cb, κ) (cb', κ') ι h1 h2
    injection this with h3 h4
    exact ⟨h3, h4⟩
  result := by
    intro cm hcm st st' hv hf cb κ q r hd hnd
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', hx, rfl, -, ⟨rfl, -⟩ | ⟨wi, xk, o, F, T, hw⟩⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      exact absurd hd (hnd q r)
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      exact step_result F T hd hnd
  status := by
    intro cm hcm st st' hv hf ι
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', hx, rfl, -, ⟨rfl, -⟩ | ⟨wi, xk, o, F, T, hw⟩⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      refine ⟨fun s' hn hs => ?_, fun u r hp hs => ?_⟩
      · change findKey ι x.state.statuses = none at hn
        change findKey ι x.state.statuses = some s' at hs
        rw [hn] at hs; cases hs
      · change findKey ι x.state.statuses = some .pending at hp
        change findKey ι x.state.statuses = some (.resolved u r) at hs
        rw [hp] at hs; cases hs
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      exact step_status F T ι
  kept := by
    intro cm hcm st st' hv hf cb κ ι hid
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', hx, rfl, -, ⟨rfl, -⟩ | ⟨wi, xk, o, F, T, hw⟩⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      exact hid
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      exact step_kept F T hid
  admitted := by
    intro cm hcm st st' hv hf ι
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, x', hx, rfl, -, ⟨rfl, -⟩ | ⟨wi, xk, o, F, T, hw⟩⟩ := final_states hget h0 hR0 hQ0 hI0 hl hB hk hf
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      refine ⟨fun u r hres => hres, fun u r hp hs => ?_⟩
      change findKey ι x.state.statuses = some .pending at hp
      change findKey ι x.state.statuses = some (.resolved u r) at hs
      rw [hp] at hs; cases hs
    · cases view_state hget h0 hR0 hQ0 hI0 hl hB hx hv
      obtain ⟨h1, h2⟩ := step_admitted F T ι
      refine ⟨h1, fun u r hp hs => ?_⟩
      rcases h2 u r hp hs with hd | ⟨p, μ, u0, hp', hm, hr⟩
      · exact .inl hd
      · have hmem : LocalStep.read p u0 (MessageMultiset.single μ) ∈ cm.steps := by
          rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ hm)
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
        refine .inr ⟨p, μ, ⟨x, hx, hp'⟩, ⟨j, u0, MessageMultiset.single μ, hj, ?_⟩, hr⟩
        rw [count_single_self]; exact Nat.one_pos

end History

/-- The acceptance policy reads only what a Worker observes (`LocalView.Agree`). -/
def Observable (W : UserInteractionWitness E Msg Key Qn Usr Ans Inp K Cl Q) : Prop :=
  ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q

/-- C9 validity of the User Interaction witness: the encoding decodes and is typed, and the
    acceptance policy is observable. Its transitions spawn nothing and read nothing. -/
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
    rintro Λ1 Λ2 hA x o x' (h | ⟨p, κ, q, rest, ι, p0, σ, hq, hr, hid, hs, hfr, ho, hos, hx⟩ | h | h)
    · exact .inl h
    · exact .inr (.inl ⟨p, κ, q, rest, ι, p0, σ, hq, hr, hid, hs, hfr, (hA.owned p0).1 ho, hos, hx⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v e σ (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, rfl, -⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · simp at hs
    all_goals simp [ToolWitness.replySteps] at hs
  no_read := by
    rintro Λ x o x' p u v (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, rfl, -⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · simp at hs
    all_goals simp [ToolWitness.replySteps] at hs

/-- The empty history satisfies the User Interaction contract. -/
theorem contract_nil : W.service.Contract [] where
  tool := ToolWitness.contract_nil _
  allocated _ h := absurd h List.not_mem_nil
  injective _ h := absurd h List.not_mem_nil
  result _ h := absurd h List.not_mem_nil
  status _ h := absurd h List.not_mem_nil
  kept _ h := absurd h List.not_mem_nil
  admitted _ h := absurd h List.not_mem_nil

end UserInteractionWitness

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- D6 along a Core run: an executor `cre` whose commits follow the User Interaction witness
    (conformance, SEM S3) and whose creation data decode to an empty record, queue and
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
