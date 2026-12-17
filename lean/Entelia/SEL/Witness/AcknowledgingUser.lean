/-
  Entelia-SEL — Witness: a User executor with acknowledged retirement (`spec/sel.md`: the User Executor
  contract's key retention clause)

  A Standard Program (the Standard Program Model) that satisfies the User executor contract (the User
  Executor contract: `RecordMonotone`, `DispatchFromAcceptance`, `PrincipalStable`, `DelegationsGranted`,
  `RoutesFromBindings`) and retires keys: an acknowledgement input of the principal retires the
  keys it acknowledges, removing their entries, accepted (cancellation) or dispatched. It follows
  the User executor witness (`Witness/UserExecutor.lean`) for admission, binding calls, routes
  and dispatch.

  Choices of this witness, not SEL requirements:
  * the principal, the delegations and the registry end come with the creation data and never
    change; an input is admitted against them, so it is authorized for the principal and
    delegations of the commit's view, as key retention requires;
  * the state records the last admitted acknowledgement input (the executor's recorded
    acknowledgements are this one, at most); a key is retired when that input
    acknowledges it. An input acknowledges keys when `ackOf` decodes it to a key test (with
    `Nat` keys and "every key below `n`", a watermark);
  * at intake:
    - an external input that is not an acknowledgement, with a key not in the record and not
      retired, is admitted if `BoundAuthorized` (recorded `accepted(m)`);
    - an acknowledgement input is admitted if `BoundAuthorized` and it acknowledges every key
      the recorded one acknowledges (so a retired key stays retired); it becomes the recorded
      acknowledgement, and the entries of the keys it acknowledges are removed;
    - a binding answer `(κ, g)` read through the registry end for an outstanding call `κ` made
      for target `t` adds the route `(t, g)`, not yet settled;
    - anything else is ignored;
  * one transition per commit:
    - settle the routes;
    - make a binding call (`lookupMessage κ t`, a new key) through the registry end;
    - dispatch an accepted input with a key not retired through a settled route of its target,
      recording `dispatched(m, r)`.
  * a binding call is not a dispatch (checked by the transition).
-/

import Entelia.SEL.Witness.UserExecutor

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg K Usr Cl Q Key Inp Rcpt Act Tgt : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

/-- The state of the acknowledging User executor witness: its principal and delegations, the
    ingress record, the last admitted acknowledgement input, the routes (each with whether it is
    settled), the outstanding binding calls and the registry end. -/
structure AckState (E Usr Q Key Inp Rcpt Tgt : Type) where
  principal : Usr
  delegations : List (Usr × Q)
  record : List (Key × Ingress.Entry Inp Rcpt)
  ack : Option Inp
  routes : List (Tgt × Endpoint E × Bool)
  lookups : List (Key × Tgt)
  registry : Endpoint E

/-- The parameters of the acknowledging User executor witness: the external authorization and
    the decoders of an input (`ackOf m = some R`: `m` is an acknowledgement input that
    acknowledges the keys `κ` with `R κ = true`), the delegation decision, the binding answers
    and dispatches, the messages it writes, and the encoding of its state. -/
structure AcknowledgingUserWitness (E Msg K Usr Cl Q Key Inp Rcpt Act Tgt : Type) where
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  dec : Inp → Q
  action : Inp → Act
  target : Inp → Tgt
  key : Inp → Key
  delegate : Usr → Q → Q
  ackOf : Inp → Option (Key → Bool)
  binding : Msg → Option (Key × Endpoint E)
  dispatch : Msg → Option (Key × Act)
  dispatchMessage : Key → Inp → Msg
  lookupMessage : Key → Tgt → Msg
  enc : AckState E Usr Q Key Inp Rcpt Tgt → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (AckState E Usr Q Key Inp Rcpt Tgt)

namespace AcknowledgingUserWitness

variable (W : AcknowledgingUserWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt)

/-- Input `m` acknowledges key `κ`. -/
def Acknowledges (m : Inp) (κ : Key) : Prop := ∃ R, W.ackOf m = some R ∧ R κ = true

/-- The keys retired by a recorded acknowledgement: those it acknowledges. -/
def retires (a : Option Inp) (κ : Key) : Bool := (a.bind W.ackOf).any fun R => R κ

/-- Acknowledgement `a'` retires every key `a` retires. -/
def Covers (a' a : Option Inp) : Prop := ∀ κ, W.retires a κ = true → W.retires a' κ = true

/-- The record without the entries of the keys `a` retires. -/
def purge (a : Option Inp) (r : List (Key × Ingress.Entry Inp Rcpt)) : List (Key × Ingress.Entry Inp Rcpt) :=
  r.filter fun e => !W.retires a e.1

/-- The User executor the witness implements (the User Executor contract), read from its data. -/
def executor : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt where
  authorization := W.authorization
  cred := W.cred
  dec := W.dec
  action := W.action
  target := W.target
  principal d := (W.decode d).map (·.principal)
  delegations d u q := ∃ x, W.decode d = some x ∧ (u, q) ∈ x.delegations
  delegate := W.delegate
  record d κ := (W.decode d).bind fun x => findKey κ x.record
  retired d κ := ∃ x, W.decode d = some x ∧ W.retires x.ack κ = true
  acknowledged d m := ∃ x, W.decode d = some x ∧ x.ack = some m
  acknowledges := W.Acknowledges
  route d t p := ∃ x, W.decode d = some x ∧ ∃ b, (t, p, b) ∈ x.routes
  lookups d κ := (W.decode d).bind fun x => findKey κ x.lookups
  binding := W.binding
  dispatch := W.dispatch

/-- An input `m` is admitted in state `x`: authorized for its principal with its delegations. -/
def Admits (x : AckState E Usr Q Key Inp Rcpt Tgt) (m : Inp) : Prop :=
  BoundAuthorized W.authorization W.cred W.dec x.principal (fun u q => (u, q) ∈ x.delegations) m

/-- The intake handlers: a binding answer for an outstanding call, read through the registry
    end, adds an unsettled route; an external input that is not an acknowledgement, with a new
    key not retired, is admitted if authorized; an authorized acknowledgement input that covers
    the recorded one becomes the recorded acknowledgement and removes the entries of the keys it
    acknowledges; anything else is ignored. -/
def Handler (_ : LocalView E C) (x : AckState E Usr Q Key Inp Rcpt Tgt) (e : InputEvent E C Inp)
    (x' : AckState E Usr Q Key Inp Rcpt Tgt) : Prop :=
  (∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨
     ∃ κ g t, p = x.registry ∧ W.binding μ = some (κ, g) ∧ findKey κ x.lookups = some t ∧
       x' = { x with routes := (t, g, false) :: x.routes })) ∨
  (∃ m, e = .external m ∧
    (x' = x ∨
     (W.ackOf m = none ∧ findKey (W.key m) x.record = none ∧ W.retires x.ack (W.key m) = false ∧ W.Admits x m ∧
       x' = { x with record := (W.key m, .accepted m) :: x.record }) ∨
     (∃ R, W.ackOf m = some R ∧ W.Admits x m ∧ W.Covers (some m) x.ack ∧
       x' = { x with ack := some m, record := W.purge (some m) x.record })))

/-- Settle every route. -/
def settle (x : AckState E Usr Q Key Inp Rcpt Tgt) : AckState E Usr Q Key Inp Rcpt Tgt :=
  { x with routes := x.routes.map fun r => (r.1, r.2.1, true) }

/-- The transitions (one per commit): settle the routes; make a binding call for a target;
    dispatch an accepted input with a key not retired through a settled route of its target. -/
def Transition (_ : LocalView E C) (x : AckState E Usr Q Key Inp Rcpt Tgt) (o : List (LocalStep E C))
    (x' : AckState E Usr Q Key Inp Rcpt Tgt) : Prop :=
  (o = [] ∧ x' = settle x) ∨
  (∃ κ t, findKey κ x.lookups = none ∧ W.dispatch (W.lookupMessage κ t) = none ∧
    x' = { x with lookups := (κ, t) :: x.lookups } ∧
    o = ToolWitness.replySteps (W.enc x') x.registry (W.lookupMessage κ t)) ∨
  (∃ κ m p r, findKey κ x.record = some (.accepted m) ∧ W.retires x.ack κ = false ∧ (W.target m, p, true) ∈ x.routes ∧
    W.dispatch (W.dispatchMessage κ m) = some (κ, W.action m) ∧
    x' = { x with record := (κ, .dispatched m r) :: x.record } ∧
    o = ToolWitness.replySteps (W.enc x') p (W.dispatchMessage κ m))

/-- The User Executor contract: the acknowledging User executor witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := AckState E Usr Q Key Inp Rcpt Tgt
  Control := Unit
  control _ := ()
  Input := Inp
  dec := W.decode
  enc := W.enc
  Init x := x.record = [] ∧ x.ack = none
  Admit _ _ e := (∃ p μ, e = .channel p (MessageMultiset.single μ)) ∨ ∃ m, e = .external m
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

/-! ## Retirement -/

theorem retires_some_iff (m : Inp) (κ : Key) : W.retires (some m) κ = true ↔ W.Acknowledges m κ := by
  show (W.ackOf m).any (fun R => R κ) = true ↔ ∃ R, W.ackOf m = some R ∧ R κ = true
  cases W.ackOf m with
  | none => exact ⟨fun h => (by cases h), fun ⟨_, hR, _⟩ => (by cases hR)⟩
  | some R => exact ⟨fun h => ⟨R, rfl, h⟩, fun ⟨R', hR, h⟩ => by injection hR with hR; subst hR; exact h⟩

theorem retires_contra {a : Option Inp} {κ : Key} (h1 : W.retires a κ = true) (h2 : W.retires a κ = false) : False := by
  rw [h1] at h2; cases h2

theorem findKey_purge_retired {a : Option Inp} {κ : Key} (h : W.retires a κ = true) :
    ∀ r : List (Key × Ingress.Entry Inp Rcpt), findKey κ (W.purge a r) = none
  | [] => rfl
  | (κ', e) :: r => by
    unfold purge
    rw [List.filter_cons]
    by_cases hk : κ' = κ
    · subst hk
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact findKey_purge_retired h r
    · split
      · rw [findKey_cons_ne _ _ hk]; exact findKey_purge_retired h r
      · exact findKey_purge_retired h r

theorem findKey_purge_kept {a : Option Inp} {κ : Key} (h : W.retires a κ = false) :
    ∀ r : List (Key × Ingress.Entry Inp Rcpt), findKey κ (W.purge a r) = findKey κ r
  | [] => rfl
  | (κ', e) :: r => by
    unfold purge
    rw [List.filter_cons]
    by_cases hk : κ' = κ
    · subst hk
      simp only [h, Bool.not_false, ↓reduceIte]
      rw [findKey_cons_self, findKey_cons_self]
    · split
      · rw [findKey_cons_ne _ _ hk, findKey_cons_ne _ _ hk]; exact findKey_purge_kept h r
      · rw [findKey_cons_ne _ _ hk]; exact findKey_purge_kept h r

theorem admits_congr {x y : AckState E Usr Q Key Inp Rcpt Tgt} (hp : y.principal = x.principal)
    (hd : y.delegations = x.delegations) {m : Inp} (h : W.Admits y m) : W.Admits x m := by
  unfold Admits at h ⊢; rw [hp, hd] at h; exact h

/-- An admitted acknowledgement input that covers the recorded one is taken in at intake: it
    becomes the recorded acknowledgement, and no key it acknowledges keeps an entry. -/
theorem acknowledgement_retires (Λ : LocalView E C) (x : AckState E Usr Q Key Inp Rcpt Tgt) {m : Inp}
    {R : Key → Bool} (hR : W.ackOf m = some R) (ha : W.Admits x m) (hc : W.Covers (some m) x.ack) :
    ∃ x', W.Handler Λ x (.external m) x' ∧ x'.ack = some m ∧
      ∀ κ, W.Acknowledges m κ → findKey κ x'.record = none :=
  ⟨_, .inr ⟨m, rfl, .inr (.inr ⟨R, hR, ha, hc, rfl⟩)⟩, rfl,
    fun κ hκ => W.findKey_purge_retired ((W.retires_some_iff m κ).2 hκ) x.record⟩

end AcknowledgingUserWitness

/-! ## The intake -/

namespace AcknowledgingUserWitness

variable {W : AcknowledgingUserWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- What an intake does: it writes nothing and does not end the executor; it keeps the
    principal, the delegations, the outstanding calls and the registry end; its recorded
    acknowledgement is the view's or an input admitted at its start, and covers the view's; a
    record entry is the view's, or is `accepted(m)` with `m` admitted and its key not retired
    where the view has none, or is removed with its key retired; a newly retired key has no
    entry; a route at its end was there or is unsettled and comes from a binding answer read in
    it through the registry end for an outstanding call made for the route's target. -/
structure IntakeFacts (W : AcknowledgingUserWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt)
    (x : AckState E Usr Q Key Inp Rcpt Tgt) (wi : List (LocalStep E C)) (xk : AckState E Usr Q Key Inp Rcpt Tgt) :
    Prop where
  noWrite : ∀ p d v, LocalStep.write p d v ∉ wi
  noTerm : LocalStep.terminate ∉ wi
  principal : xk.principal = x.principal
  delegations : xk.delegations = x.delegations
  lookups : xk.lookups = x.lookups
  registry : xk.registry = x.registry
  ack : xk.ack = x.ack ∨ ∃ m, xk.ack = some m ∧ W.Admits x m
  covers : W.Covers xk.ack x.ack
  record : ∀ κ, findKey κ xk.record = findKey κ x.record ∨
    (findKey κ x.record = none ∧ ∃ m, findKey κ xk.record = some (.accepted m) ∧ W.Admits x m ∧
      W.retires xk.ack κ = false) ∨
    (findKey κ xk.record = none ∧ W.retires xk.ack κ = true)
  purged : ∀ κ, W.retires xk.ack κ = true → W.retires x.ack κ = false → findKey κ xk.record = none
  routes : ∀ t g b, (t, g, b) ∈ xk.routes → (t, g, b) ∈ x.routes ∨
    (b = false ∧ ∃ κ u μ, findKey κ x.lookups = some t ∧ W.binding μ = some (κ, g) ∧
      LocalStep.read x.registry u (MessageMultiset.single μ) ∈ wi)

/-- Steps that change nothing. -/
theorem facts_refl {x : AckState E Usr Q Key Inp Rcpt Tgt} {pre : List (LocalStep E C)}
    (hpw : ∀ p d v, LocalStep.write p d v ∉ pre) (hpt : LocalStep.terminate ∉ pre) : W.IntakeFacts x pre x :=
  ⟨hpw, hpt, rfl, rfl, rfl, rfl, .inl rfl, fun _ h => h, fun _ => .inl rfl,
    fun _ h1 h2 => (W.retires_contra h1 h2).elim, fun _ _ _ h => .inl h⟩

/-- Intake facts compose. -/
theorem facts_trans {x x1 xk : AckState E Usr Q Key Inp Rcpt Tgt} {pre w : List (LocalStep E C)}
    (F1 : W.IntakeFacts x pre x1) (F2 : W.IntakeFacts x1 w xk) : W.IntakeFacts x (pre ++ w) xk := by
  have hadm : ∀ m, W.Admits x1 m → W.Admits x m := fun m => W.admits_congr F1.principal F1.delegations
  refine ⟨?_, ?_, F2.principal.trans F1.principal, F2.delegations.trans F1.delegations,
    F2.lookups.trans F1.lookups, F2.registry.trans F1.registry, ?_, fun κ h => F2.covers κ (F1.covers κ h),
    fun κ => ?_, fun κ hk hx => ?_, fun t g b hm => ?_⟩
  · intro p d v hm
    rcases List.mem_append.1 hm with hm | hm
    · exact F1.noWrite p d v hm
    · exact F2.noWrite p d v hm
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact F1.noTerm hm
    · exact F2.noTerm hm
  · rcases F2.ack with h | ⟨m, h, ha⟩
    · rw [h]
      rcases F1.ack with h1 | ⟨m, h1, ha1⟩
      · exact .inl h1
      · exact .inr ⟨m, h1, ha1⟩
    · exact .inr ⟨m, h, hadm m ha⟩
  · rcases F2.record κ with e2 | ⟨n1, m, hm, ha, hr⟩ | ⟨nk, hr⟩
    · rcases F1.record κ with e1 | ⟨n0, m, hm, ha, hr1⟩ | ⟨n1, hr1⟩
      · exact .inl (e2.trans e1)
      · refine .inr (.inl ⟨n0, m, e2.trans hm, ha, ?_⟩)
        cases hk : W.retires xk.ack κ
        · rfl
        · have := F2.purged κ hk hr1
          rw [e2, hm] at this; cases this
      · exact .inr (.inr ⟨e2.trans n1, F2.covers κ hr1⟩)
    · rcases F1.record κ with e1 | ⟨-, m', hm', -, -⟩ | ⟨-, hr1⟩
      · exact .inr (.inl ⟨by rw [← e1]; exact n1, m, hm, hadm m ha, hr⟩)
      · rw [hm'] at n1; cases n1
      · rw [F2.covers κ hr1] at hr; cases hr
    · exact .inr (.inr ⟨nk, hr⟩)
  · cases h1 : W.retires x1.ack κ
    · exact F2.purged κ hk h1
    · have n1 := F1.purged κ h1 hx
      rcases F2.record κ with e2 | ⟨-, m, -, -, hr⟩ | ⟨nk, -⟩
      · rw [e2]; exact n1
      · exact (W.retires_contra hk hr).elim
      · exact nk
  · rcases F2.routes t g b hm with h1 | ⟨hb, κ, u, μ, hl, hbd, hrd⟩
    · rcases F1.routes t g b h1 with h2 | ⟨hb, κ, u, μ, hl, hbd, hrd⟩
      · exact .inl h2
      · exact .inr ⟨hb, κ, u, μ, hl, hbd, List.mem_append_left _ hrd⟩
    · refine .inr ⟨hb, κ, u, μ, by rw [← F1.lookups]; exact hl, hbd, ?_⟩
      rw [← F1.registry]; exact List.mem_append_right _ hrd

/-- The facts of every intake of the witness. -/
theorem intake_facts {Λ : LocalView E C} {x : AckState E Usr Q Key Inp Rcpt Tgt} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : AckState E Usr Q Key Inp Rcpt Tgt} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts x wi xk := by
  refine StandardProgram.Intake.rec
    (motive := fun _ x wi _ xk _ _ => W.IntakeFacts x wi xk) ?_ ?_ ?_ hi
  · intro _ x
    exact facts_refl (fun _ _ _ h => absurd h List.not_mem_nil) List.not_mem_nil
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    show W.IntakeFacts x ([LocalStep.read p u m, LocalStep.compute (W.enc x1)] ++ w) xk
    refine facts_trans ?_ ih
    have hpw : ∀ (p' : Endpoint E) d v, LocalStep.write p' d v ∉ [LocalStep.read p u m, LocalStep.compute (W.enc x1)] := by
      intro p' d v hm; simp at hm
    have hpt : (LocalStep.terminate : LocalStep E C) ∉ [LocalStep.read p u m, LocalStep.compute (W.enc x1)] := by simp
    rcases hh with ⟨p', μ, he, h | ⟨κ, g, t, hpr, hb, hl, rfl⟩⟩ | ⟨_, he, _⟩
    · subst h
      exact facts_refl hpw hpt
    · injection he with hp hm
      subst hp hm hpr
      refine ⟨hpw, hpt, rfl, rfl, rfl, rfl, .inl rfl, fun _ h => h, fun _ => .inl rfl,
        fun _ h1 h2 => (W.retires_contra h1 h2).elim, fun t' g' b' hm => ?_⟩
      rcases List.mem_cons.1 hm with h | h
      · injection h with h1 h2; injection h2 with h2 h3
        subst h1 h2 h3
        exact .inr ⟨rfl, κ, u, μ, hl, hb, List.mem_cons_self⟩
      · exact .inl h
    · cases he
  · intro Λ x x1 i w Λk xk evs _ hh _ ih
    show W.IntakeFacts x ([LocalStep.compute (W.enc x1)] ++ w) xk
    refine facts_trans ?_ ih
    have hpw : ∀ (p' : Endpoint E) d v, LocalStep.write p' d v ∉ [LocalStep.compute (W.enc x1)] := by
      intro p' d v hm; simp at hm
    have hpt : (LocalStep.terminate : LocalStep E C) ∉ [LocalStep.compute (W.enc x1)] := by simp
    rcases hh with ⟨_, _, he, _⟩ | ⟨m, he, h | ⟨-, hn, hnr, ha, rfl⟩ | ⟨R, -, ha, hc, rfl⟩⟩
    · cases he
    · subst h
      exact facts_refl hpw hpt
    · injection he with hm
      subst hm
      refine ⟨hpw, hpt, rfl, rfl, rfl, rfl, .inl rfl, fun _ h => h, fun κ => ?_,
        fun _ h1 h2 => (W.retires_contra h1 h2).elim, fun _ _ _ h => .inl h⟩
      by_cases hk : W.key i = κ
      · subst hk
        exact .inr (.inl ⟨hn, i, findKey_cons_self _ _ _, ha, hnr⟩)
      · exact .inl (findKey_cons_ne _ _ hk)
    · injection he with hm
      subst hm
      refine ⟨hpw, hpt, rfl, rfl, rfl, rfl, .inr ⟨i, rfl, ha⟩, hc, fun κ => ?_,
        fun κ hk _ => W.findKey_purge_retired hk x.record, fun _ _ _ h => .inl h⟩
      cases hk : W.retires (some i) κ
      · exact .inl (W.findKey_purge_kept hk x.record)
      · exact .inr (.inr ⟨W.findKey_purge_retired hk x.record, rfl⟩)

end AcknowledgingUserWitness

/-! ## The transition and one commit -/

namespace AcknowledgingUserWitness

variable {W : AcknowledgingUserWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- What a transition (or none) does: it keeps the record, principal, delegations and
    acknowledgement, keeps or settles the routes, and writes only messages that are not
    dispatches; or it dispatches an accepted input with a key not retired through a settled
    route of its target. -/
def TransitionFacts (W : AcknowledgingUserWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt)
    (xk : AckState E Usr Q Key Inp Rcpt Tgt) (o : List (LocalStep E C)) (x' : AckState E Usr Q Key Inp Rcpt Tgt) : Prop :=
  (x'.record = xk.record ∧ x'.principal = xk.principal ∧ x'.delegations = xk.delegations ∧ x'.ack = xk.ack ∧
    (∀ t g b, (t, g, b) ∈ x'.routes → ∃ b', (t, g, b') ∈ xk.routes) ∧
    (∀ cb d v, LocalStep.write cb d v ∈ o → ∃ μ, v = MessageMultiset.single μ ∧ W.dispatch μ = none)) ∨
  (∃ κ m p r, findKey κ xk.record = some (.accepted m) ∧ W.retires xk.ack κ = false ∧
    (W.target m, p, true) ∈ xk.routes ∧ W.dispatch (W.dispatchMessage κ m) = some (κ, W.action m) ∧
    x' = { xk with record := (κ, .dispatched m r) :: xk.record } ∧
    o = ToolWitness.replySteps (W.enc x') p (W.dispatchMessage κ m))

theorem transitionFacts {Λk : LocalView E C} {xk x' : AckState E Usr Q Key Inp Rcpt Tgt} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : W.TransitionFacts xk o x' := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨κ, t, -, hd, rfl, rfl⟩ | ⟨κ, m, p, r, ha, hnr, hp, hd, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl, rfl, fun t g b h => ⟨b, h⟩, fun _ _ _ h => absurd h List.not_mem_nil⟩
  · refine .inl ⟨rfl, rfl, rfl, rfl, fun t g b h => ?_, fun _ _ _ h => absurd h List.not_mem_nil⟩
    obtain ⟨r, hr, he⟩ := List.mem_map.1 h
    injection he with h1 h2; injection h2 with h2 _
    subst h1 h2
    exact ⟨r.2.2, hr⟩
  · refine .inl ⟨rfl, rfl, rfl, rfl, fun t g b h => ⟨b, h⟩, fun cb d v hm => ?_⟩
    obtain ⟨-, rfl⟩ := ToolWitness.mem_replySteps_write hm
    exact ⟨_, rfl, hd⟩
  · exact .inr ⟨κ, m, p, r, ha, hnr, hp, hd, rfl, rfl⟩

theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : AckState E Usr Q Key Inp Rcpt Tgt}
    {o : List (LocalStep E C)} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, rfl⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · simp [ToolWitness.replySteps]
  · simp [ToolWitness.replySteps]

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

theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : AckState E Usr Q Key Inp Rcpt Tgt}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

/-- A non-empty commit whose view decodes: its intake and transition and its final state. -/
theorem step_facts (hget : ∀ x, W.decode (W.enc x) = some x) {h : List (CommittedExecution E C)}
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) {c : CommittedExecution E C} (hc : c ∈ h)
    (hne : c.steps ≠ []) {x : AckState E Usr Q Key Inp Rcpt Tgt} (hx : W.decode c.view.data = some x) :
    ∃ wi xk o x' Λ', W.IntakeFacts x wi xk ∧ W.TransitionFacts xk o x' ∧
      c.steps = wi ++ o ++ [.compute (W.enc x')] ∧ commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x' := by
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hl⟩ := commit_shape (hB c hc) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  have F := intake_facts hi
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
  refine ⟨wi, xk, o, x', Λ', F, transitionFacts ht, hw, localExecutionPath_viewAfterSteps hl.2, ?_⟩
  rw [final_data (hw ▸ hl)]; exact hget x'

/-- The view of every commit of a linked history of the witness decodes. -/
theorem view_decodes (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : AckState E Usr Q Key Inp Rcpt Tgt}
    (h0 : W.decode d0 = some x00) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    ∀ (k : Nat) (c : CommittedExecution E C), h[k]? = some c → ∃ x, W.decode c.view.data = some x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨x00, hd ▸ h0⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      exact ⟨x, hp ▸ hx⟩
    · obtain ⟨wi, xk, o, x', Λ', -, -, -, hv, hx'⟩ := step_facts hget hB (List.getElem_mem hlt) hne hx
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      exact ⟨x', by rw [← hp]; exact hx'⟩

theorem transition_ack {xk x' : AckState E Usr Q Key Inp Rcpt Tgt} {o : List (LocalStep E C)}
    (T : W.TransitionFacts xk o x') : x'.ack = xk.ack := by
  rcases T with ⟨-, -, -, ha, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩
  · exact ha
  · rfl

theorem transition_record {xk x' : AckState E Usr Q Key Inp Rcpt Tgt} {o : List (LocalStep E C)}
    (T : W.TransitionFacts xk o x') (κ : Key) :
    findKey κ x'.record = findKey κ xk.record ∨
      ∃ m r, findKey κ xk.record = some (.accepted m) ∧ findKey κ x'.record = some (.dispatched m r) ∧
        W.retires xk.ack κ = false := by
  rcases T with ⟨hrec, -⟩ | ⟨κ0, m, p, r, ha, hnr, -, -, rfl, -⟩
  · exact .inl (by rw [hrec])
  · by_cases hk : κ0 = κ
    · subst hk; exact .inr ⟨m, r, ha, findKey_cons_self _ _ _, hnr⟩
    · exact .inl (findKey_cons_ne _ _ hk)

/-- How one commit changes the record entry of `κ`, from the view's state `x` to the final
    state `x'`: a dispatched entry is kept or removed with its key retired; an accepted one is
    kept, dispatched with its key not retired, or removed with its key retired; a new entry is
    for a key not retired and an input admitted in the view's state. -/
theorem record_step {x xk x' : AckState E Usr Q Key Inp Rcpt Tgt} {wi o : List (LocalStep E C)}
    (F : W.IntakeFacts x wi xk) (T : W.TransitionFacts xk o x') (κ : Key) :
    (∀ m r, findKey κ x.record = some (.dispatched m r) →
      findKey κ x'.record = some (.dispatched m r) ∨ (findKey κ x'.record = none ∧ W.retires x'.ack κ = true)) ∧
    (∀ m, findKey κ x.record = some (.accepted m) →
      findKey κ x'.record = some (.accepted m) ∨
      (∃ r, findKey κ x'.record = some (.dispatched m r) ∧ W.retires x'.ack κ = false) ∨
      (findKey κ x'.record = none ∧ W.retires x'.ack κ = true)) ∧
    (findKey κ x.record = none → ∀ e, findKey κ x'.record = some e →
      W.retires x'.ack κ = false ∧ W.Admits x e.input) := by
  rw [transition_ack T]
  rcases transition_record T κ with e | ⟨m', r', hk, hd, hnr⟩ <;>
    rcases F.record κ with e0 | ⟨n0, m, hm, ha, hr⟩ | ⟨nk, hr⟩
  · rw [e, e0]
    exact ⟨fun _ _ h => .inl h, fun _ h => .inl h, fun hn e he => (by rw [hn] at he; cases he)⟩
  · rw [e, hm, n0]
    exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ e he => (by cases he; exact ⟨hr, ha⟩)⟩
  · rw [e, nk]
    exact ⟨fun _ _ _ => .inr ⟨rfl, hr⟩, fun _ _ => .inr (.inr ⟨rfl, hr⟩), fun _ e he => (by cases he)⟩
  · rw [hd, ← e0, hk]
    refine ⟨fun _ _ h => (by cases h), fun m h => ?_, fun h => (by cases h)⟩
    cases h; exact .inr (.inl ⟨r', rfl, hnr⟩)
  · rw [hm] at hk; cases hk
    rw [hd, n0]
    exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ e he => (by cases he; exact ⟨hnr, ha⟩)⟩
  · rw [nk] at hk; cases hk

end AcknowledgingUserWitness

/-! ## The User executor contract -/

namespace AcknowledgingUserWitness

variable {W : AcknowledgingUserWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

section Fields

variable {d : MessageMultiset Msg} {x : AckState E Usr Q Key Inp Rcpt Tgt} (hx : W.decode d = some x)
include hx

theorem record_of (κ : Key) : W.executor.record d κ = findKey κ x.record := by
  simp [executor, hx]

theorem principal_of : W.executor.principal d = some x.principal := by
  simp [executor, hx]

theorem lookups_of (κ : Key) : W.executor.lookups d κ = findKey κ x.lookups := by
  simp [executor, hx]

theorem acknowledged_iff (m : Inp) : W.executor.acknowledged d m ↔ x.ack = some m := by
  constructor
  · rintro ⟨y, hy, hm⟩; rw [hx] at hy; cases hy; exact hm
  · intro hm; exact ⟨x, hx, hm⟩

theorem retired_iff (κ : Key) : W.executor.retired d κ ↔ W.retires x.ack κ = true := by
  constructor
  · rintro ⟨y, hy, hr⟩; rw [hx] at hy; cases hy; exact hr
  · intro hr; exact ⟨x, hx, hr⟩

theorem route_iff (t : Tgt) (p : Endpoint E) : W.executor.route d t p ↔ ∃ b, (t, p, b) ∈ x.routes := by
  simp [executor, hx]

theorem delegations_iff (u : Usr) (q : Q) : W.executor.delegations d u q ↔ (u, q) ∈ x.delegations := by
  simp [executor, hx]

/-- An input admitted in the view's state is `BoundAuthorized` for the principal and
    delegations the executor reads from the view's data. -/
theorem admits_bound {m : Inp} (h : W.Admits x m) :
    ∃ u₀, W.executor.principal d = some u₀ ∧
      BoundAuthorized W.executor.authorization W.executor.cred W.executor.dec u₀ (W.executor.delegations d) m := by
  obtain ⟨u, c, ha, hal, hdel⟩ := h
  refine ⟨x.principal, principal_of hx, u, c, ha, hal, ?_⟩
  rcases hdel with h | h
  · exact .inl h
  · exact .inr ((delegations_iff hx u (W.dec m)).2 h)

end Fields

section History

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : AckState E Usr Q Key Inp Rcpt Tgt}
  (h0 : W.decode d0 = some x00) {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
include hget h0 hl hB

/-- Every commit of a linked history of the witness: an empty commit, or an intake and a
    transition. -/
theorem commit_states {cm : CommittedExecution E (MessageMultiset Msg)} (hcm : cm ∈ h) :
    ∃ x, W.decode cm.view.data = some x ∧
      ((cm.steps = [] ∧ commitFinalView cm = some cm.view) ∨
       ∃ wi xk o x' Λ', W.IntakeFacts x wi xk ∧ W.TransitionFacts xk o x' ∧
         cm.steps = wi ++ o ++ [.compute (W.enc x')] ∧ commitFinalView cm = some Λ' ∧ W.decode Λ'.data = some x') := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
  obtain ⟨x, hx⟩ := view_decodes hget h0 hl hB k cm hk
  refine ⟨x, hx, ?_⟩
  by_cases hne : cm.steps = []
  · exact .inl ⟨hne, by simp [commitFinalView, hne, viewAfterSteps]⟩
  · exact .inr (step_facts hget hB hcm hne hx)

/-- A write of a commit is in its transition. -/
theorem write_in_transition {cm : CommittedExecution E (MessageMultiset Msg)} {x xk x' : AckState E Usr Q Key Inp Rcpt Tgt}
    {wi o : List (LocalStep E (MessageMultiset Msg))} (F : W.IntakeFacts x wi xk)
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) {i : Nat} {p : Endpoint E} {d v : MessageMultiset Msg}
    (hs : cm.steps[i]? = some (LocalStep.write p d v)) : LocalStep.write p d v ∈ o := by
  have hmem : LocalStep.write p d v ∈ cm.steps := List.mem_of_getElem? hs
  rw [hw] at hmem
  rcases List.mem_append.1 hmem with hmem | hmem
  · rcases List.mem_append.1 hmem with hmem | hmem
    · exact absurd hmem (F.noWrite p d v)
    · exact hmem
  · simp at hmem

/-- **The User Executor contract for the acknowledging witness**, on every
    linked history of its commits from data that decode: keys are retired only by an admitted
    acknowledgement input recorded in the commit that retires them, and their entries are
    removed. -/
theorem satisfies_contract : W.executor.Contract h where
  monotone := by
    intro cm hcm Λ' hv κ
    obtain ⟨x, hx, ⟨-, hv0⟩ | ⟨wi, xk, o, x', Λ'', F, T, hw, hv', hx'⟩⟩ := commit_states hget h0 hl hB hcm
    · rw [hv0] at hv; cases hv
      exact ⟨fun _ _ h => .inl h, fun _ h => .inl h, fun hn e he => (by rw [hn] at he; cases he), fun h => h,
        fun h hn => absurd h hn⟩
    · rw [hv'] at hv; cases hv
      rw [record_of hx, record_of hx', retired_iff hx, retired_iff hx']
      obtain ⟨h1, h2, h3⟩ := record_step F T κ
      have hack := transition_ack T
      refine ⟨h1, fun m h => ?_, fun hn e he => ?_, fun h => ?_, fun h hn => ?_⟩
      · rcases h2 m h with h | ⟨r, h, hr⟩ | h
        · exact .inl h
        · exact .inr (.inl ⟨r, h, by rw [hr]; exact Bool.false_ne_true⟩)
        · exact .inr (.inr h)
      · obtain ⟨hr, ha⟩ := h3 hn e he
        exact ⟨by rw [hr]; exact Bool.false_ne_true, admits_bound hx ha⟩
      · rw [hack]; exact F.covers κ h
      · rw [hack] at h
        rcases F.ack with e | ⟨m, hm, ha⟩
        · rw [e] at h; exact absurd h hn
        · refine ⟨m, ?_, ?_, ?_, admits_bound hx ha⟩
          · rw [acknowledged_iff hx', hack, hm]
          · rw [acknowledged_iff hx]
            intro he
            rw [he, ← hm] at hn
            exact hn h
          · rw [hm] at h; exact (W.retires_some_iff m κ).1 h
  dispatch := by
    intro cm hcm κ
    obtain ⟨x, hx, ⟨hne, hv0⟩ | ⟨wi, xk, o, x', Λ', F, T, hw, hv', hx'⟩⟩ := commit_states hget h0 hl hB hcm
    · refine ⟨fun mo p a ⟨⟨h1, d, v, hst, _⟩, _⟩ => ?_, fun Λ' m r hv hd hnd => ?_⟩
      · simp [stepAt, h1, hne] at hst
      · rw [hv0] at hv; cases hv; exact absurd hd hnd
    · refine ⟨fun mo p a hdi => ?_, fun Λ'' m r hv hd hnd => ?_⟩
      · obtain ⟨⟨h1, d, v, hst, hcnt⟩, hdec⟩ := hdi
        have hs : cm.steps[mo.step.2]? = some (LocalStep.write p d v) := by
          simpa [stepAt, h1] using hst
        have hmem := write_in_transition hget h0 hl hB F hw hs
        change W.dispatch mo.message = some (κ, a) at hdec
        rcases T with ⟨-, -, -, -, -, hwr⟩ | ⟨κ0, m, p0, r0, ha, -, hrt, hdm, rfl, rfl⟩
        · obtain ⟨μ, rfl, hdn⟩ := hwr p d v hmem
          rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hdn] at hdec; cases hdec
        · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
          have hm : mo.message = W.dispatchMessage κ0 m := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
          rw [hm, hdm] at hdec
          injection hdec with hdec; injection hdec with hk ha'
          subst hk ha'
          refine ⟨m, ?_, rfl, ?_, ⟨Λ', hv', r0, by rw [record_of hx']; exact findKey_cons_self _ _ _⟩, ?_⟩
          · rw [record_of hx]
            rcases F.record κ0 with e | ⟨hn, -⟩ | ⟨nk, -⟩
            · exact .inl (by rw [← e]; exact ha)
            · exact .inr hn
            · rw [nk] at ha; cases ha
          · rcases F.routes _ _ _ hrt with hin | ⟨hb, -⟩
            · exact (route_iff hx _ _).2 ⟨true, hin⟩
            · cases hb
          · intro mo' p' a' hdi'
            obtain ⟨⟨h1', d', v', hst', hcnt'⟩, -⟩ := hdi'
            have hs' : cm.steps[mo'.step.2]? = some (LocalStep.write p' d' v') := by
              simpa [stepAt, h1'] using hst'
            rw [hw] at hs hs'
            obtain ⟨hj, -, -⟩ := UserExecutorWitness.write_index F.noWrite hs
            obtain ⟨hj', -, hvv'⟩ := UserExecutorWitness.write_index F.noWrite hs'
            subst hvv'
            have hm' : mo'.message = W.dispatchMessage κ0 m :=
              count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt')
            have hc : mo.copy = 0 := by
              have := hcnt; rw [hm, count_single_self] at this; omega
            have hc' : mo'.copy = 0 := by
              have := hcnt'; rw [hm', count_single_self] at this; omega
            obtain ⟨⟨s1, s2⟩, msg, cp⟩ := mo
            obtain ⟨⟨s1', s2'⟩, msg', cp'⟩ := mo'
            simp only at h1 h1' hj hj' hm hm' hc hc'
            subst h1 h1' hj hj' hm hm' hc hc'
            rfl
      · rw [hv'] at hv; cases hv
        rw [record_of hx'] at hd
        rw [record_of hx] at hnd
        rcases T with ⟨hrec, -⟩ | ⟨κ0, m0, p0, r0, ha, -, -, hdm, rfl, rfl⟩
        · rw [hrec] at hd
          rcases F.record κ with e | ⟨-, m', hm', -⟩ | ⟨nk, -⟩
          · rw [e] at hd; exact absurd hd hnd
          · rw [hm'] at hd; cases hd
          · rw [nk] at hd; cases hd
        · by_cases hk : κ0 = κ
          · subst hk
            refine ⟨⟨(0, wi.length + 1), W.dispatchMessage κ0 m0, 0⟩, p0, W.action m0,
              ⟨rfl, W.enc { xk with record := (κ0, .dispatched m0 r0) :: xk.record },
                MessageMultiset.single (W.dispatchMessage κ0 m0), ?_, ?_⟩, hdm⟩
            · simp [stepAt, hw, ToolWitness.replySteps]
            · show 0 < MessageMultiset.count _ (MessageMultiset.single _)
              rw [count_single_self]; exact Nat.one_pos
          · change findKey κ ((κ0, Ingress.Entry.dispatched m0 r0) :: xk.record) = _ at hd
            rw [findKey_cons_ne _ _ hk] at hd
            rcases F.record κ with e | ⟨-, m', hm', -⟩ | ⟨nk, -⟩
            · rw [e] at hd; exact absurd hd hnd
            · rw [hm'] at hd; cases hd
            · rw [nk] at hd; cases hd
  principal := by
    intro cm hcm Λ' hv
    obtain ⟨x, hx, ⟨-, hv0⟩ | ⟨wi, xk, o, x', Λ'', F, T, hw, hv', hx'⟩⟩ := commit_states hget h0 hl hB hcm
    · rw [hv0] at hv; cases hv; rfl
    · rw [hv'] at hv; cases hv
      rw [principal_of hx, principal_of hx', ← F.principal]
      rcases T with ⟨-, hp, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩
      · rw [hp]
      · rfl
  delegation := by
    intro cm hcm Λ' hv u q hd hnd
    obtain ⟨x, hx, ⟨-, hv0⟩ | ⟨wi, xk, o, x', Λ'', F, T, hw, hv', hx'⟩⟩ := commit_states hget h0 hl hB hcm
    · rw [hv0] at hv; cases hv; exact absurd hd hnd
    · rw [hv'] at hv; cases hv
      rw [delegations_iff hx'] at hd
      rw [delegations_iff hx] at hnd
      have : x'.delegations = x.delegations := by
        rw [← F.delegations]
        rcases T with ⟨-, -, hd', -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩
        · exact hd'
        · rfl
      rw [this] at hd; exact absurd hd hnd
  routes := by
    intro cm hcm Λ' hv t p hr hnr
    obtain ⟨x, hx, ⟨-, hv0⟩ | ⟨wi, xk, o, x', Λ'', F, T, hw, hv', hx'⟩⟩ := commit_states hget h0 hl hB hcm
    · rw [hv0] at hv; cases hv; exact absurd hr hnr
    · rw [hv'] at hv; cases hv
      obtain ⟨b, hb⟩ := (route_iff hx' t p).1 hr
      have hk : ∃ b', (t, p, b') ∈ xk.routes := by
        rcases T with ⟨-, -, -, -, hrt, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩
        · exact hrt t p b hb
        · exact ⟨b, hb⟩
      obtain ⟨b', hb'⟩ := hk
      rcases F.routes t p b' hb' with hin | ⟨-, κ, u, μ, hlk, hbd, hrd⟩
      · exact absurd ((route_iff hx t p).2 ⟨b', hin⟩) hnr
      · have hmem : LocalStep.read x.registry u (MessageMultiset.single μ) ∈ cm.steps := by
          rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ hrd)
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
        refine ⟨κ, x.registry, μ, by rw [lookups_of hx]; exact hlk, hbd, j, u, _, hj, ?_⟩
        rw [count_single_self]; exact Nat.one_pos

/-- The retired keys of the witness only grow along a linked history of its commits. -/
theorem retired_grows {cm : CommittedExecution E (MessageMultiset Msg)} (hcm : cm ∈ h)
    {Λ' : LocalView E (MessageMultiset Msg)} (hv : commitFinalView cm = some Λ') {κ : Key}
    (hr : W.executor.retired cm.view.data κ) : W.executor.retired Λ'.data κ :=
  ((satisfies_contract hget h0 hl hB).monotone cm hcm Λ' hv κ).2.2.2.1 hr

end History

/-- The Standard Program Model validity of the acknowledging User executor witness: the encoding decodes and
    is typed. Its handlers and transitions read nothing from the view; they spawn nothing and read
    nothing. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ) :
    (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v e σ (⟨rfl, -⟩ | ⟨_, _, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    all_goals simp [ToolWitness.replySteps] at hs
  no_read := by
    rintro Λ x o x' p u v (⟨rfl, -⟩ | ⟨_, _, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    all_goals simp [ToolWitness.replySteps] at hs

/-- The empty history satisfies the User executor contract. -/
theorem contract_nil : W.executor.Contract [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

end AcknowledgingUserWitness

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The User Executor contract along a Core run: an executor `cre` whose commits follow the acknowledging User
    executor witness (conformance) and whose creation data decode satisfies the User
    executor contract on its retained history at every prefix of the run, restores included. -/
theorem AcknowledgingUserWitness.satisfies_contract_throughout
    {W : AcknowledgingUserWitness (ChannelName E0 X) Msg K Usr Cl Q Key Inp Rcpt Act Tgt}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hget : ∀ x, W.decode (W.enc x) = some x) {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d → ∃ x, W.decode d = some x)
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) cre tr) :
    SatisfiedThroughout (fun h => W.executor.Contract h) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil => exact AcknowledgingUserWitness.contract_nil
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    obtain ⟨x, hx⟩ := hinit t ht _ hd
    exact AcknowledgingUserWitness.satisfies_contract hget hx (hd ▸ hl) hB'

end Run

end Witness

end Entelia.SEL
