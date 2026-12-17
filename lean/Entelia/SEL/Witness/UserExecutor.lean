/-
  Entelia-SEL — Witness: the User executor (`spec/sel.md`: the User Executor contract)

  A Standard Program (the Standard Program Model) that satisfies the User executor contract (the User
  Executor contract: `RecordMonotone`, `DispatchFromAcceptance`, `PrincipalStable`, `DelegationsGranted`,
  `RoutesFromBindings`) and `ResponsesAuthorized` (the delegated responses of the User Interaction
  contract), for any external authorization, input decoders and message decoders.

  Choices of this witness, not SEL requirements:
  * the principal, the delegations and the registry end come with the creation data and never
    change (the realization runs need no delegation grant; `DelegationsGranted` then holds with
    no grant). An input is admitted against them, so it is authorized for the principal and
    delegations of the commit's view, as key retention requires;
  * at intake: an external input with a key not in the record is admitted if `BoundAuthorized`
    (recorded `accepted(m)`), otherwise ignored, so a retry or a conflict writes nothing
    (retries); a binding answer `(κ, g)` read for an outstanding call `κ` made for target `t` adds the
    route `(t, g)`, not yet settled, only if read through the registry end; anything else is
    ignored;
  * one transition per commit:
    - settle the routes;
    - make a binding call (`lookupMessage κ t`, a new key) through the registry end;
    - dispatch an accepted input through a settled route of its target, recording
      `dispatched(m, r)`.
    A dispatch therefore uses a route recorded in its commit's view, as dispatch from acceptance requires,
    and a route is learned in the commit that reads its binding answer, as stable principal and delegations
    requires;
  * guards on the messages, checked by the transition rather than assumed: a binding call is
    neither a dispatch nor a response; a dispatch decodes as `(κ, action m)`; a dispatch that
    decodes as a User Interaction response `(ι, u, r)` is written only for an input that
    submitted `(ι, r)`, decides `respond ι`, and whose credential verifies to `u`, allowed
    `respond ι`. A response to a User Interaction service is thus an ordinary dispatch.
  Receipts are chosen at dispatch. Exposure of the recorded status (egress) is an interface
  matter with no definition in the contract.
-/

import Entelia.SEL.Witness.Tool
import Entelia.SEL.Session

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

/-- The state of the User executor witness: its principal and delegations, the ingress record,
    the routes (each with whether it is settled), the outstanding binding calls, and its
    RegistryRef (roles and environments): `Pending(h)` until it accepts `env(d)` read through `h`, then
    `Endpoint(d)`. -/
structure UserState (E Usr Q Key Inp Rcpt Tgt Res : Type) where
  principal : Usr
  delegations : List (Usr × Q)
  record : List (Key × Ingress.Entry Inp Rcpt)
  routes : List (Tgt × Endpoint E × Bool)
  lookups : List (Key × Tgt)
  registryRef : RegistryRef E
  sent : List (Key × Endpoint E)
  results : List (Key × Res)

/-- The parameters of the User executor witness: the external authorization and the decoders
    of an input, the delegation decision, the binding answers and dispatches, the User
    Interaction responses with the response an input submits and the response decision, the
    messages it writes, and the encoding of its state. -/
structure UserExecutorWitness (E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res : Type) where
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  dec : Inp → Q
  action : Inp → Act
  target : Inp → Tgt
  key : Inp → Key
  delegate : Usr → Q → Q
  binding : Msg → Option (Key × Endpoint E)
  dispatch : Msg → Option (Key × Act)
  response : Msg → Option (Id × Usr × Ans)
  responseOf : Inp → Option (Id × Ans)
  respond : Id → Q
  dispatchMessage : Key → Inp → Msg
  lookupMessage : Key → Tgt → Msg
  taskReply : Msg → Option (Key × Res)
  π : Protocol E Msg
  enc : UserState E Usr Q Key Inp Rcpt Tgt Res → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (UserState E Usr Q Key Inp Rcpt Tgt Res)

namespace UserExecutorWitness

variable (W : UserExecutorWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res)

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
  retired _ _ := False
  acknowledged _ _ := False
  acknowledges _ _ := False
  route d t p := ∃ x, W.decode d = some x ∧ ∃ b, (t, p, b) ∈ x.routes
  lookups d κ := (W.decode d).bind fun x => findKey κ x.lookups
  binding := W.binding
  dispatch := W.dispatch

/-- The User executor's environment representation (roles and environments): its RegistryRef; it is not a
    registry. -/
def environment : EnvironmentInterpretation E C :=
  ⟨fun d => (W.decode d).map (·.registryRef), fun _ => False, fun _ _ => False, fun _ _ => False⟩

/-- An input `m` is admitted in state `x`: authorized for its principal with its delegations. -/
def Admits (x : UserState E Usr Q Key Inp Rcpt Tgt Res) (m : Inp) : Prop :=
  BoundAuthorized W.authorization W.cred W.dec x.principal (fun u q => (u, q) ∈ x.delegations) m

/-- A message `μ` written for input `m` is a User Interaction response only for a response `m`
    submitted, decided and authorized. -/
def ResponseGuard (m : Inp) (μ : Msg) : Prop :=
  ∀ ι u r, W.response μ = some (ι, u, r) →
    W.responseOf m = some (ι, r) ∧ W.dec m = W.respond ι ∧
      ∃ c, W.authorization.auth (W.cred m) = some (u, c) ∧ W.authorization.allow u c (W.respond ι)

/-- The intake handlers: a binding answer for an outstanding call, read through the accepted
    registry endpoint, adds an unsettled route; from `Pending(h)`, an `env(d)` read through `h`
    with `d` owned is accepted (the initial environment contract, `AcceptsEnvironment`); an external input
    with a new key is admitted if authorized; anything else is ignored. -/
def Handler (Λ : LocalView E C) (x : UserState E Usr Q Key Inp Rcpt Tgt Res) (e : InputEvent E C Inp)
    (x' : UserState E Usr Q Key Inp Rcpt Tgt Res) : Prop :=
  (∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨
     (∃ κ g t, x.registryRef = .endpoint p ∧ W.binding μ = some (κ, g) ∧ findKey κ x.lookups = some t ∧
       x' = { x with routes := (t, g, false) :: x.routes }) ∨
     (∃ d, x.registryRef = .pending p ∧ W.π.env μ = some d ∧ Λ.owned d ∧ x' = { x with registryRef := .endpoint d }) ∨
     (∃ κ r, W.taskReply μ = some (κ, r) ∧ findKey κ x.sent = some p ∧ findKey κ x.results = none ∧
       x' = { x with results := (κ, r) :: x.results }))) ∨
  (∃ m, e = .external m ∧
    (x' = x ∨ (findKey (W.key m) x.record = none ∧ W.Admits x m ∧
      x' = { x with record := (W.key m, .accepted m) :: x.record })))

/-- Settle every route. -/
def settle (x : UserState E Usr Q Key Inp Rcpt Tgt Res) : UserState E Usr Q Key Inp Rcpt Tgt Res :=
  { x with routes := x.routes.map fun r => (r.1, r.2.1, true) }

/-- The transitions (one per commit): settle the routes; make a binding call for a target;
    dispatch an accepted input through a settled route of its target. -/
def Transition (_ : LocalView E C) (x : UserState E Usr Q Key Inp Rcpt Tgt Res) (o : List (LocalStep E C))
    (x' : UserState E Usr Q Key Inp Rcpt Tgt Res) : Prop :=
  (o = [] ∧ x' = settle x) ∨
  (∃ κ t ρ, x.registryRef = .endpoint ρ ∧ findKey κ x.lookups = none ∧ W.dispatch (W.lookupMessage κ t) = none ∧
    (∀ ι u r, W.response (W.lookupMessage κ t) ≠ some (ι, u, r)) ∧
    x' = { x with lookups := (κ, t) :: x.lookups } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.lookupMessage κ t)) ∨
  (∃ κ m p r, findKey κ x.record = some (.accepted m) ∧ (W.target m, p, true) ∈ x.routes ∧
    W.dispatch (W.dispatchMessage κ m) = some (κ, W.action m) ∧ W.ResponseGuard m (W.dispatchMessage κ m) ∧
    x' = { x with record := (κ, .dispatched m r) :: x.record, sent := (κ, p) :: x.sent } ∧
    o = ToolWitness.replySteps (W.enc x') p (W.dispatchMessage κ m))

/-- The User Executor contract: the User executor witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := UserState E Usr Q Key Inp Rcpt Tgt Res
  Control := Unit
  control _ := ()
  Input := Inp
  dec := W.decode
  enc := W.enc
  Init x := x.record = []
  Admit _ _ e := (∃ p μ, e = .channel p (MessageMultiset.single μ)) ∨ ∃ m, e = .external m
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end UserExecutorWitness

/-! ## The intake -/

namespace UserExecutorWitness

variable {W : UserExecutorWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- What an intake does: it writes nothing and does not end the executor; it keeps the
    principal, the delegations, the outstanding calls and the registry end; a record entry
    changes only from none to `accepted(m)` with `m` admitted at its start; a route at its end
    was there or is unsettled and comes from a binding answer read in it for an outstanding
    call made for the route's target. -/
structure IntakeFacts (W : UserExecutorWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res) (Λ : LocalView E C)
    (x : UserState E Usr Q Key Inp Rcpt Tgt Res) (wi : List (LocalStep E C)) (xk : UserState E Usr Q Key Inp Rcpt Tgt Res) :
    Prop where
  steps : ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d
  noWrite : ∀ p d v, LocalStep.write p d v ∉ wi
  noTerm : LocalStep.terminate ∉ wi
  principal : xk.principal = x.principal
  delegations : xk.delegations = x.delegations
  lookups : xk.lookups = x.lookups
  registryRef : xk.registryRef = x.registryRef ∨ ∃ hh d u μ, x.registryRef = .pending hh ∧
    xk.registryRef = .endpoint d ∧ W.π.env μ = some d ∧ LocalStep.read hh u (MessageMultiset.single μ) ∈ wi ∧
    Λ.owned d
  record : ∀ κ, findKey κ xk.record = findKey κ x.record ∨
    (findKey κ x.record = none ∧ ∃ m, findKey κ xk.record = some (.accepted m) ∧ W.Admits x m)
  routes : ∀ t g b, (t, g, b) ∈ xk.routes → (t, g, b) ∈ x.routes ∨
    (b = false ∧ ∃ κ u μ ρ, findKey κ x.lookups = some t ∧ W.binding μ = some (κ, g) ∧
      xk.registryRef = .endpoint ρ ∧ LocalStep.read ρ u (MessageMultiset.single μ) ∈ wi)

theorem facts_nil (Λ : LocalView E C) (x : UserState E Usr Q Key Inp Rcpt Tgt Res) : W.IntakeFacts Λ x [] x where
  steps _ h := absurd h List.not_mem_nil
  noWrite _ _ _ h := absurd h List.not_mem_nil
  noTerm h := absurd h List.not_mem_nil
  principal := rfl
  delegations := rfl
  lookups := rfl
  registryRef := .inl rfl
  record _ := .inl rfl
  routes _ _ _ h := .inl h

/-- Composition with a handler before: the handler's change from `x` to `x1`, described by
    its effect on the record and the routes, then the rest of the intake. -/
theorem facts_cons {Λ Λ1 : LocalView E C} {x x1 xk : UserState E Usr Q Key Inp Rcpt Tgt Res} {pre w : List (LocalStep E C)}
    (hown : Λ1.owned = Λ.owned)
    (hps : ∀ s ∈ pre, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d)
    (hpw : ∀ p d v, LocalStep.write p d v ∉ pre) (hpt : LocalStep.terminate ∉ pre)
    (hp : x1.principal = x.principal) (hd : x1.delegations = x.delegations) (hlk : x1.lookups = x.lookups)
    (hre : x1.registryRef = x.registryRef ∨ ∃ hh d u μ, x.registryRef = .pending hh ∧
      x1.registryRef = .endpoint d ∧ W.π.env μ = some d ∧ LocalStep.read hh u (MessageMultiset.single μ) ∈ pre ∧
      Λ.owned d)
    (hrec : ∀ κ, findKey κ x1.record = findKey κ x.record ∨
      (findKey κ x.record = none ∧ ∃ m, findKey κ x1.record = some (.accepted m) ∧ W.Admits x m))
    (hrt : ∀ t g b, (t, g, b) ∈ x1.routes → (t, g, b) ∈ x.routes ∨
      (b = false ∧ ∃ κ u μ ρ, findKey κ x.lookups = some t ∧ W.binding μ = some (κ, g) ∧
        x1.registryRef = .endpoint ρ ∧ LocalStep.read ρ u (MessageMultiset.single μ) ∈ pre))
    (F : W.IntakeFacts Λ1 x1 w xk) : W.IntakeFacts Λ x (pre ++ w) xk := by
  have hadm : ∀ m, W.Admits x1 m → W.Admits x m := by
    intro m h; unfold Admits at h ⊢; rw [hp, hd] at h; exact h
  -- once `Endpoint(ρ)`, the RegistryRef stays
  have hkeep : ∀ ρ, x1.registryRef = .endpoint ρ → xk.registryRef = .endpoint ρ := by
    intro ρ h1
    rcases F.registryRef with h | ⟨hh, _, _, _, h2, -⟩
    · rw [h, h1]
    · rw [h1] at h2; cases h2
  refine ⟨?_, ?_, ?_, F.principal.trans hp, F.delegations.trans hd, F.lookups.trans hlk, ?_,
    fun κ => ?_, fun t g b hm => ?_⟩
  · intro s hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hps s hm
    · exact F.steps s hm
  · intro p d v hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hpw p d v hm
    · exact F.noWrite p d v hm
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hpt hm
    · exact F.noTerm hm
  · rcases F.registryRef with h1 | ⟨hh, d, u, μ, h1, h2, he, hr, ho⟩
    · rcases hre with h0 | ⟨hh, d, u, μ, h0, h1', he, hr, ho⟩
      · exact .inl (h1.trans h0)
      · exact .inr ⟨hh, d, u, μ, h0, h1.trans h1', he, List.mem_append_left _ hr, ho⟩
    · rcases hre with h0 | ⟨hh', d', _, _, -, h1', -⟩
      · exact .inr ⟨hh, d, u, μ, h0 ▸ h1, h2, he, List.mem_append_right _ hr, hown ▸ ho⟩
      · rw [h1'] at h1; cases h1
  · rcases F.record κ with h1 | ⟨hn, m, ha, hadm1⟩
    · rcases hrec κ with h2 | h2
      · exact .inl (h1.trans h2)
      · rw [← h1] at h2; exact .inr h2
    · rcases hrec κ with h2 | ⟨_, m', h3, _⟩
      · exact .inr ⟨by rw [← h2]; exact hn, m, ha, hadm m hadm1⟩
      · rw [h3] at hn; cases hn
  · rcases F.routes t g b hm with h1 | ⟨hb, κ, u, μ, ρ, hl, hbd, hρ, hr⟩
    · rcases hrt t g b h1 with h2 | ⟨hb, κ, u, μ, ρ, hl, hbd, hρ, hr⟩
      · exact .inl h2
      · exact .inr ⟨hb, κ, u, μ, ρ, hl, hbd, hkeep ρ hρ, List.mem_append_left _ hr⟩
    · exact .inr ⟨hb, κ, u, μ, ρ, by rw [← hlk]; exact hl, hbd, hρ, List.mem_append_right _ hr⟩

/-- The facts of every intake of the witness. -/
theorem intake_facts {Λ : LocalView E C} {x : UserState E Usr Q Key Inp Rcpt Tgt Res} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : UserState E Usr Q Key Inp Rcpt Tgt Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi _ xk _ _ => W.IntakeFacts Λ x wi xk) ?_ ?_ ?_ hi
  · intro Λ x
    exact facts_nil Λ x
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    show W.IntakeFacts Λ x ([LocalStep.read p u m, LocalStep.compute (W.enc x1)] ++ w) xk
    have hps : ∀ s ∈ [LocalStep.read p u m, LocalStep.compute (W.enc x1)],
        (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d := by
      intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl
      · exact .inl ⟨_, _, _, rfl⟩
      · exact .inr ⟨_, rfl⟩
    have hpw : ∀ (p' : Endpoint E) d v, LocalStep.write p' d v ∉ [LocalStep.read p u m, LocalStep.compute (W.enc x1)] := by
      intro p' d v hm; simp at hm
    have hpt : (LocalStep.terminate : LocalStep E C) ∉ [LocalStep.read p u m, LocalStep.compute (W.enc x1)] := by simp
    rcases hh with ⟨p', μ, he, h | ⟨κ, g, t, hpr, hb, hl, rfl⟩ | ⟨d, hpr, hen, hod, rfl⟩ | ⟨κ, r, -, -, -, rfl⟩⟩ |
      ⟨_, he, _⟩
    · subst h
      exact facts_cons (by exact rfl) hps hpw hpt rfl rfl rfl (.inl rfl) (fun _ => .inl rfl) (fun _ _ _ h => .inl h) ih
    · injection he with hp hm
      subst hp hm
      refine facts_cons (x1 := { x with routes := (t, g, false) :: x.routes }) (by exact rfl) hps hpw hpt rfl rfl rfl (.inl rfl)
        (fun _ => .inl rfl) (fun t' g' b' hm => ?_) ih
      rcases List.mem_cons.1 hm with h | h
      · injection h with h1 h2; injection h2 with h2 h3
        subst h1 h2 h3
        exact .inr ⟨rfl, κ, u, μ, p, hl, hb, hpr, by simp⟩
      · exact .inl h
    · injection he with hp hm
      subst hp hm
      exact facts_cons (x1 := { x with registryRef := .endpoint d }) (by exact rfl) hps hpw hpt rfl rfl rfl
        (.inr ⟨p, d, u, μ, hpr, rfl, hen, by simp, hod⟩) (fun _ => .inl rfl) (fun _ _ _ h => .inl h) ih
    · exact facts_cons (x1 := { x with results := (κ, r) :: x.results }) (by exact rfl) hps hpw hpt rfl rfl rfl (.inl rfl)
        (fun _ => .inl rfl) (fun _ _ _ h => .inl h) ih
    · cases he
  · intro Λ x x1 i w Λk xk evs _ hh _ ih
    show W.IntakeFacts Λ x ([LocalStep.compute (W.enc x1)] ++ w) xk
    have hps : ∀ s ∈ [LocalStep.compute (W.enc x1)],
        (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = (LocalStep.compute d : LocalStep E C) := by
      intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      subst hs; exact .inr ⟨_, rfl⟩
    have hpw : ∀ (p' : Endpoint E) d v, LocalStep.write p' d v ∉ [LocalStep.compute (W.enc x1)] := by
      intro p' d v hm; simp at hm
    have hpt : (LocalStep.terminate : LocalStep E C) ∉ [LocalStep.compute (W.enc x1)] := by simp
    rcases hh with ⟨_, _, he, _⟩ | ⟨m, he, h | ⟨hn, ha, rfl⟩⟩
    · cases he
    · subst h
      exact facts_cons (by exact rfl) hps hpw hpt rfl rfl rfl (.inl rfl) (fun _ => .inl rfl) (fun _ _ _ h => .inl h) ih
    · injection he with hm
      subst hm
      refine facts_cons (x1 := { x with record := (W.key i, .accepted i) :: x.record }) (by exact rfl) hps hpw hpt rfl rfl rfl
        (.inl rfl) (fun κ => ?_) (fun _ _ _ h => .inl h) ih
      by_cases hk : W.key i = κ
      · subst hk
        exact .inr ⟨hn, i, findKey_cons_self _ _ _, ha⟩
      · exact .inl (findKey_cons_ne _ _ hk)

end UserExecutorWitness

/-! ## The transition and one commit -/

namespace UserExecutorWitness

variable {W : UserExecutorWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- What a transition (or none) does: it keeps the record, principal and delegations, keeps
    or settles the routes, and writes only messages that are neither dispatches nor responses;
    or it dispatches an accepted input through a settled route of its target. -/
def TransitionFacts (W : UserExecutorWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res)
    (xk : UserState E Usr Q Key Inp Rcpt Tgt Res) (o : List (LocalStep E C)) (x' : UserState E Usr Q Key Inp Rcpt Tgt Res) : Prop :=
  (x'.record = xk.record ∧ x'.principal = xk.principal ∧ x'.delegations = xk.delegations ∧
    (∀ t g b, (t, g, b) ∈ x'.routes → ∃ b', (t, g, b') ∈ xk.routes) ∧
    (∀ cb d v, LocalStep.write cb d v ∈ o → ∃ μ, v = MessageMultiset.single μ ∧ W.dispatch μ = none ∧
      ∀ ι u r, W.response μ ≠ some (ι, u, r)) ∧ x'.registryRef = xk.registryRef ∧
    (∀ s ∈ o, (∃ d, s = LocalStep.compute d) ∨ ∃ p d v, s = LocalStep.write p d v) ∧
    x'.sent = xk.sent ∧ x'.results = xk.results) ∨
  (∃ κ m p r, findKey κ xk.record = some (.accepted m) ∧ (W.target m, p, true) ∈ xk.routes ∧
    W.dispatch (W.dispatchMessage κ m) = some (κ, W.action m) ∧ W.ResponseGuard m (W.dispatchMessage κ m) ∧
    x' = { xk with record := (κ, .dispatched m r) :: xk.record, sent := (κ, p) :: xk.sent } ∧
    o = ToolWitness.replySteps (W.enc x') p (W.dispatchMessage κ m))

theorem transitionFacts {Λk : LocalView E C} {xk x' : UserState E Usr Q Key Inp Rcpt Tgt Res} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : W.TransitionFacts xk o x' := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨κ, t, ρ, -, -, hd, hr, rfl, rfl⟩ | ⟨κ, m, p, r, ha, hp, hd, hg, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl, fun t g b h => ⟨b, h⟩, fun _ _ _ h => absurd h List.not_mem_nil, rfl,
      fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
  · refine .inl ⟨rfl, rfl, rfl, fun t g b h => ?_, fun _ _ _ h => absurd h List.not_mem_nil, rfl,
      fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
    obtain ⟨r, hr, he⟩ := List.mem_map.1 h
    injection he with h1 h2; injection h2 with h2 _
    subst h1 h2
    exact ⟨r.2.2, hr⟩
  · refine .inl ⟨rfl, rfl, rfl, fun t g b h => ⟨b, h⟩, fun cb d v hm => ?_, rfl, fun s hs => ?_, rfl, rfl⟩
    · obtain ⟨-, rfl⟩ := ToolWitness.mem_replySteps_write hm
      exact ⟨_, rfl, hd, hr⟩
    · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, _, _, rfl⟩
  · exact .inr ⟨κ, m, p, r, ha, hp, hd, hg, rfl, rfl⟩

theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : UserState E Usr Q Key Inp Rcpt Tgt Res}
    {o : List (LocalStep E C)} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, rfl⟩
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

theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : UserState E Usr Q Key Inp Rcpt Tgt Res}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

/-- A non-empty commit whose view decodes: its intake and transition and its final state. -/
theorem step_facts (hget : ∀ x, W.decode (W.enc x) = some x) {h : List (CommittedExecution E C)}
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) {c : CommittedExecution E C} (hc : c ∈ h)
    (hne : c.steps ≠ []) {x : UserState E Usr Q Key Inp Rcpt Tgt Res} (hx : W.decode c.view.data = some x) :
    ∃ wi xk o x' Λ', W.IntakeFacts c.view x wi xk ∧ W.TransitionFacts xk o x' ∧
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
theorem view_decodes (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : UserState E Usr Q Key Inp Rcpt Tgt Res}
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

/-- How one commit changes the record entry of `κ`, from the view's state `x` to the final
    state `x'`: the dispatched entries are kept, an accepted one is kept or dispatched, and a new
    entry is for an input admitted in the view's state. -/
theorem record_step {Λ : LocalView E C} {x xk x' : UserState E Usr Q Key Inp Rcpt Tgt Res} {wi : List (LocalStep E C)} (F : W.IntakeFacts Λ x wi xk)
    {κ : Key} (hfin : findKey κ x'.record = findKey κ xk.record ∨
      ∃ m r, findKey κ xk.record = some (.accepted m) ∧ findKey κ x'.record = some (.dispatched m r)) :
    (∀ m r, findKey κ x.record = some (.dispatched m r) → findKey κ x'.record = some (.dispatched m r)) ∧
    (∀ m, findKey κ x.record = some (.accepted m) →
      findKey κ x'.record = some (.accepted m) ∨ ∃ r, findKey κ x'.record = some (.dispatched m r)) ∧
    (findKey κ x.record = none → ∀ e, findKey κ x'.record = some e → W.Admits x e.input) := by
  rcases hfin with e1 | ⟨m', r', ha, hd⟩ <;> rcases F.record κ with h1 | ⟨hn, m, hm, hadm⟩
  · rw [e1, h1]
    exact ⟨fun _ _ h => h, fun _ h => .inl h, fun hn e he => by rw [hn] at he; cases he⟩
  · rw [e1, hm, hn]
    refine ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ e he => ?_⟩
    cases he; exact hadm
  · rw [hd, ← h1, ha]
    refine ⟨fun _ _ h => (by cases h), fun m h => ?_, fun h => (by cases h)⟩
    cases h; exact .inr ⟨r', rfl⟩
  · rw [hm] at ha; cases ha
    rw [hd, hn]
    refine ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ e he => ?_⟩
    cases he; exact hadm

theorem transition_record {xk x' : UserState E Usr Q Key Inp Rcpt Tgt Res} {o : List (LocalStep E C)}
    (T : W.TransitionFacts xk o x') (κ : Key) :
    findKey κ x'.record = findKey κ xk.record ∨
      ∃ m r, findKey κ xk.record = some (.accepted m) ∧ findKey κ x'.record = some (.dispatched m r) := by
  rcases T with ⟨hrec, -⟩ | ⟨κ0, m, p, r, ha, -, -, -, rfl, -⟩
  · exact .inl (by rw [hrec])
  · by_cases hk : κ0 = κ
    · subst hk; exact .inr ⟨m, r, ha, findKey_cons_self _ _ _⟩
    · exact .inl (findKey_cons_ne _ _ hk)

/-- The only write of a dispatching commit is at index `|wi| + 1`. -/
theorem write_index {wi : List (LocalStep E C)} (hwi : ∀ p d v, LocalStep.write p d v ∉ wi) {a b d0 : C}
    {p0 : Endpoint E} {v0 : C} {j : Nat} {p : Endpoint E} {d v : C}
    (hs : (wi ++ [LocalStep.compute a, LocalStep.write p0 d0 v0] ++ [LocalStep.compute b])[j]? =
      some (LocalStep.write p d v)) :
    j = wi.length + 1 ∧ p = p0 ∧ v = v0 := by
  by_cases hj : j < wi.length
  · rw [List.append_assoc, List.getElem?_append_left hj] at hs
    exact absurd (List.mem_of_getElem? hs) (hwi p d v)
  · obtain ⟨i, rfl⟩ : ∃ i, j = wi.length + i := ⟨j - wi.length, by omega⟩
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hs
    rcases i with _ | _ | _ | i
    · simp at hs
    · simp at hs
      obtain ⟨rfl, -, rfl⟩ := hs
      exact ⟨rfl, rfl, rfl⟩
    · simp at hs
    · simp at hs

end UserExecutorWitness

/-! ## The User executor contract -/

namespace UserExecutorWitness

variable {W : UserExecutorWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

section Fields

variable {d : MessageMultiset Msg} {x : UserState E Usr Q Key Inp Rcpt Tgt Res} (hx : W.decode d = some x)
include hx

theorem record_of (κ : Key) : W.executor.record d κ = findKey κ x.record := by
  simp [executor, hx]

theorem principal_of : W.executor.principal d = some x.principal := by
  simp [executor, hx]

theorem lookups_of (κ : Key) : W.executor.lookups d κ = findKey κ x.lookups := by
  simp [executor, hx]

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

/-- Reads, computes and writes keep the endpoints of a view. -/
theorem viewAfterSteps_owned_eq :
    ∀ (w : List (LocalStep E (MessageMultiset Msg))) {Λ Λ' : LocalView E (MessageMultiset Msg)},
      (∀ s ∈ w, (∃ p u v, s = LocalStep.read p u v) ∨ (∃ d, s = LocalStep.compute d) ∨
        ∃ p d v, s = LocalStep.write p d v) →
      viewAfterSteps Λ w = some Λ' → Λ'.owned = Λ.owned
  | [], _, _, _, hv => by simp only [viewAfterSteps, Option.some.injEq] at hv; subst hv; rfl
  | s :: w, Λ, Λ', hs, hv => by
    have hw : ∀ s ∈ w, (∃ p u v, s = LocalStep.read p u v) ∨ (∃ d, s = LocalStep.compute d) ∨
        ∃ p d v, s = LocalStep.write p d v := fun s' h => hs s' (List.mem_cons_of_mem _ h)
    rcases hs s List.mem_cons_self with ⟨p, u, v, rfl⟩ | ⟨d, rfl⟩ | ⟨p, d, v, rfl⟩ <;>
      simp only [viewAfterSteps, applyLocalStep, Option.bind_some] at hv <;>
      exact (have h1 := viewAfterSteps_owned_eq w hw hv; h1)

section History

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : UserState E Usr Q Key Inp Rcpt Tgt Res}
  (h0 : W.decode d0 = some x00) {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
include hget h0 hl hB

/-- Every commit of a linked history of the witness: an empty commit, or an intake and a
    transition. -/
theorem commit_states {cm : CommittedExecution E (MessageMultiset Msg)} (hcm : cm ∈ h) :
    ∃ x, W.decode cm.view.data = some x ∧
      ((cm.steps = [] ∧ commitFinalView cm = some cm.view) ∨
       ∃ wi xk o x' Λ', W.IntakeFacts cm.view x wi xk ∧ W.TransitionFacts xk o x' ∧
         cm.steps = wi ++ o ++ [.compute (W.enc x')] ∧ commitFinalView cm = some Λ' ∧ W.decode Λ'.data = some x') := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
  obtain ⟨x, hx⟩ := view_decodes hget h0 hl hB k cm hk
  refine ⟨x, hx, ?_⟩
  by_cases hne : cm.steps = []
  · exact .inl ⟨hne, by simp [commitFinalView, hne, viewAfterSteps]⟩
  · exact .inr (step_facts hget hB hcm hne hx)

/-- A write of a commit is in its transition. -/
theorem write_in_transition {cm : CommittedExecution E (MessageMultiset Msg)} {x xk x' : UserState E Usr Q Key Inp Rcpt Tgt Res}
    {wi o : List (LocalStep E (MessageMultiset Msg))} (F : W.IntakeFacts cm.view x wi xk)
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) {i : Nat} {p : Endpoint E} {d v : MessageMultiset Msg}
    (hs : cm.steps[i]? = some (LocalStep.write p d v)) : LocalStep.write p d v ∈ o := by
  have hmem : LocalStep.write p d v ∈ cm.steps := List.mem_of_getElem? hs
  rw [hw] at hmem
  rcases List.mem_append.1 hmem with hmem | hmem
  · rcases List.mem_append.1 hmem with hmem | hmem
    · exact absurd hmem (F.noWrite p d v)
    · exact hmem
  · simp at hmem

/-- **The User Executor contract for the witness**, on every linked history of
    its commits from data that decode. -/
theorem satisfies_contract : W.executor.Contract h where
  monotone := by
    intro cm hcm Λ' hv κ
    obtain ⟨x, hx, ⟨-, hv0⟩ | ⟨wi, xk, o, x', Λ'', F, T, hw, hv', hx'⟩⟩ := commit_states hget h0 hl hB hcm
    · rw [hv0] at hv; cases hv
      rw [record_of hx]
      exact ⟨fun _ _ h => .inl h, fun _ h => .inl h, fun hn e he => (by rw [hn] at he; cases he), fun h => h,
        fun h => h.elim⟩
    · rw [hv'] at hv; cases hv
      rw [record_of hx, record_of hx']
      obtain ⟨h1, h2, h3⟩ := record_step F (transition_record T κ)
      refine ⟨fun m r h => .inl (h1 m r h), fun m h => ?_, fun hn e he => ⟨fun h => h, admits_bound hx (h3 hn e he)⟩,
        fun h => h, fun h => h.elim⟩
      rcases h2 m h with h | ⟨r, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨r, h, fun h => h⟩)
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
        rcases T with ⟨-, -, -, -, hwr, -⟩ | ⟨κ0, m, p0, r0, ha, hrt, hdm, -, rfl, rfl⟩
        · obtain ⟨μ, rfl, hdn, -⟩ := hwr p d v hmem
          rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hdn] at hdec; cases hdec
        · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
          have hm : mo.message = W.dispatchMessage κ0 m := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
          rw [hm, hdm] at hdec
          injection hdec with hdec; injection hdec with hk ha'
          subst hk ha'
          refine ⟨m, ?_, rfl, ?_, ⟨Λ', hv', r0, by rw [record_of hx']; exact findKey_cons_self _ _ _⟩, ?_⟩
          · rw [record_of hx]
            rcases F.record κ0 with e | ⟨hn, -⟩
            · exact .inl (e ▸ ha)
            · exact .inr hn
          · rcases F.routes _ _ _ hrt with hin | ⟨hb, -⟩
            · exact (route_iff hx _ _).2 ⟨true, hin⟩
            · cases hb
          · intro mo' p' a' hdi'
            obtain ⟨⟨h1', d', v', hst', hcnt'⟩, -⟩ := hdi'
            have hs' : cm.steps[mo'.step.2]? = some (LocalStep.write p' d' v') := by
              simpa [stepAt, h1'] using hst'
            rw [hw] at hs hs'
            obtain ⟨hj, -, -⟩ := write_index F.noWrite hs
            obtain ⟨hj', -, hvv'⟩ := write_index F.noWrite hs'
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
        rcases T with ⟨hrec, -⟩ | ⟨κ0, m0, p0, r0, ha, -, hdm, -, rfl, rfl⟩
        · rw [hrec] at hd
          rcases F.record κ with e | ⟨-, m', hm', -⟩
          · rw [e] at hd; exact absurd hd hnd
          · rw [hm'] at hd; cases hd
        · by_cases hk : κ0 = κ
          · subst hk
            refine ⟨⟨(0, wi.length + 1), W.dispatchMessage κ0 m0, 0⟩, p0, W.action m0,
              ⟨rfl, W.enc { xk with record := (κ0, .dispatched m0 r0) :: xk.record, sent := (κ0, p0) :: xk.sent },
                MessageMultiset.single (W.dispatchMessage κ0 m0), ?_, ?_⟩, hdm⟩
            · simp [stepAt, hw, ToolWitness.replySteps]
            · show 0 < MessageMultiset.count _ (MessageMultiset.single _)
              rw [count_single_self]; exact Nat.one_pos
          · change findKey κ ((κ0, Ingress.Entry.dispatched m0 r0) :: xk.record) = _ at hd
            rw [findKey_cons_ne _ _ hk] at hd
            rcases F.record κ with e | ⟨-, m', hm', -⟩
            · rw [e] at hd; exact absurd hd hnd
            · rw [hm'] at hd; cases hd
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
        rcases T with ⟨-, -, -, hrt, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩
        · exact hrt t p b hb
        · exact ⟨b, hb⟩
      obtain ⟨b', hb'⟩ := hk
      rcases F.routes t p b' hb' with hin | ⟨-, κ, u, μ, ρ, hlk, hbd, -, hrd⟩
      · exact absurd ((route_iff hx t p).2 ⟨b', hin⟩) hnr
      · have hmem : LocalStep.read ρ u (MessageMultiset.single μ) ∈ cm.steps := by
          rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ hrd)
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
        refine ⟨κ, ρ, μ, by rw [lookups_of hx]; exact hlk, hbd, j, u, _, hj, ?_⟩
        rw [count_single_self]; exact Nat.one_pos

/-- **The User Interaction contract delegated responses for the witness**: it writes a User Interaction
    response `(ι, u, r)` only for an input of its record that submitted `(ι, r)`, decides `respond ι`,
    and whose credential verifies to `u`, allowed `respond ι` (`ResponsesAuthorized`). -/
theorem responses_authorized : W.executor.ResponsesAuthorized W.response W.responseOf W.respond h := by
  intro cm hcm p μ ι u r hresp hwm
  obtain ⟨i, d, v, hs, hcnt⟩ := hwm
  obtain ⟨x, hx, ⟨hne, -⟩ | ⟨wi, xk, o, x', Λ', F, T, hw, hv', hx'⟩⟩ := commit_states hget h0 hl hB hcm
  · rw [hne] at hs; simp at hs
  · have hmem := write_in_transition hget h0 hl hB F hw hs
    rcases T with ⟨-, -, -, -, hwr, -⟩ | ⟨κ0, m, p0, r0, ha, -, -, hg, rfl, rfl⟩
    · obtain ⟨μ', rfl, -, hnr⟩ := hwr p d v hmem
      rw [count_single_pos hcnt] at hresp
      exact absurd hresp (hnr ι u r)
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
      rw [count_single_pos hcnt] at hresp
      obtain ⟨hro, hdec, c, hau, hal⟩ := hg ι u r hresp
      exact ⟨κ0, .dispatched m r0, .inr ⟨Λ', hv', by rw [record_of hx']; exact findKey_cons_self _ _ _⟩,
        hro, hdec, c, hau, hal⟩

/-- **The initial environment contract environment acceptance for the witness**
    (`EnvironmentAcceptanceContract`, H3's conformance part): from `Pending(h)` a commit stays `Pending(h)`
    or ends in `Endpoint(d)` after reading `env(d)` through `h`, with `d` owned at its end; from
    `Endpoint(d)` it stays. -/
theorem accepts_environment : EnvironmentAcceptanceContract W.π W.environment h := by
  intro cm hcm Λ' hv
  have hv' : commitFinalView cm = some Λ' := hv
  have href : ∀ {d : MessageMultiset Msg} {x : UserState E Usr Q Key Inp Rcpt Tgt Res}, W.decode d = some x →
      W.environment.registryRef d = some x.registryRef := by
    intro d x hx; simp [environment, hx]
  obtain ⟨x, hx, ⟨-, hv0⟩ | ⟨wi, xk, o, x', Λ'', F, T, hw, hv'', hx'⟩⟩ := commit_states hget h0 hl hB hcm
  · rw [hv0] at hv'; injection hv' with hv'; subst hv'
    exact ⟨fun hh he => .inl he, fun d he _ => he⟩
  · rw [hv''] at hv'; injection hv' with hv'; subst hv'
    obtain ⟨hre, hos⟩ : x'.registryRef = xk.registryRef ∧
        ∀ s ∈ o, (∃ d, s = LocalStep.compute d) ∨ ∃ p d v, s = LocalStep.write p d v := by
      rcases T with ⟨-, -, -, -, -, hre, hos, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, rfl⟩
      · exact ⟨hre, hos⟩
      · refine ⟨rfl, fun s hs => ?_⟩
        simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false] at hs
        rcases hs with rfl | rfl
        · exact .inl ⟨_, rfl⟩
        · exact .inr ⟨_, _, _, rfl⟩
    have hown : Λ''.owned = cm.view.owned := by
      refine viewAfterSteps_owned_eq cm.steps (fun s hs => ?_) hv''
      rw [hw] at hs
      rcases List.mem_append.1 hs with hs | hs
      · rcases List.mem_append.1 hs with hs | hs
        · rcases F.steps s hs with h1 | h1
          · exact .inl h1
          · exact .inr (.inl h1)
        · rcases hos s hs with h1 | h1
          · exact .inr (.inl h1)
          · exact .inr (.inr h1)
      · simp only [List.mem_singleton] at hs; subst hs; exact .inr (.inl ⟨_, rfl⟩)
    rw [href hx, href hx']
    rcases F.registryRef with h1 | ⟨hh, d, u, μ, h1, h2, hen, hrd, hod⟩
    · rw [hre, h1]
      exact ⟨fun hh he => .inl he, fun d he _ => he⟩
    · rw [hre, h2, h1]
      refine ⟨fun hh' he => ?_, fun d' he _ => by cases he⟩
      injection he with he; injection he with he; subst he
      have hmem : LocalStep.read hh u (MessageMultiset.single μ) ∈ cm.steps := by
        rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ hrd)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      refine .inr ⟨d, rfl, by rw [hown]; exact hod, fun h => h, fun h => absurd h id, j, u, _, hj,
        μ, hen, ?_⟩
      rw [count_single_self]; exact Nat.one_pos

/-- Witness routing (beyond `RoutesFromBindings`): a route new in a commit comes from a binding
    answer, for an outstanding call of the view made for the route's target, read through the
    registry endpoint the commit ends with; a commit changes the RegistryRef only from
    `Pending` to `Endpoint`. -/
theorem routes_from_registry {cm : CommittedExecution E (MessageMultiset Msg)} (hcm : cm ∈ h)
    {Λ' : LocalView E (MessageMultiset Msg)} (hv : commitFinalView cm = some Λ') :
    ∃ x x', W.decode cm.view.data = some x ∧ W.decode Λ'.data = some x' ∧
      (x'.registryRef = x.registryRef ∨ ∃ hh d, x.registryRef = .pending hh ∧ x'.registryRef = .endpoint d) ∧
      ∀ t p, W.executor.route Λ'.data t p → ¬ W.executor.route cm.view.data t p →
        ∃ κ μ ρ, findKey κ x.lookups = some t ∧ W.binding μ = some (κ, p) ∧ x'.registryRef = .endpoint ρ ∧
          ReadsMessage cm ρ μ := by
  obtain ⟨x, hx, ⟨-, hv0⟩ | ⟨wi, xk, o, x', Λ'', F, T, hw, hv', hx'⟩⟩ := commit_states hget h0 hl hB hcm
  · rw [hv0] at hv; cases hv
    exact ⟨x, x, hx, hx, .inl rfl, fun t p hr hnr => absurd hr hnr⟩
  · rw [hv'] at hv; cases hv
    have hrt : x'.registryRef = xk.registryRef ∧ ∀ t p b, (t, p, b) ∈ x'.routes → ∃ b', (t, p, b') ∈ xk.routes := by
      rcases T with ⟨-, -, -, hrt, -, hre, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩
      · exact ⟨hre, hrt⟩
      · exact ⟨rfl, fun t p b h => ⟨b, h⟩⟩
    refine ⟨x, x', hx, hx', ?_, fun t p hr hnr => ?_⟩
    · rcases F.registryRef with h1 | ⟨hh, d, -, -, h1, h2, -⟩
      · exact .inl (hrt.1.trans h1)
      · exact .inr ⟨hh, d, h1, hrt.1.trans h2⟩
    obtain ⟨b, hb⟩ := (route_iff hx' t p).1 hr
    obtain ⟨b', hb'⟩ := hrt.2 t p b hb
    rcases F.routes t p b' hb' with hin | ⟨-, κ, u, μ, ρ, hlk, hbd, hρ, hrd⟩
    · exact absurd ((route_iff hx t p).2 ⟨b', hin⟩) hnr
    · have hmem : LocalStep.read ρ u (MessageMultiset.single μ) ∈ cm.steps := by
        rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ hrd)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      refine ⟨κ, μ, ρ, hlk, hbd, hrt.1.trans hρ, j, u, _, hj, ?_⟩
      rw [count_single_self]; exact Nat.one_pos

end History

/-- The Standard Program Model validity of the User executor witness: the encoding decodes and is typed. Its
    handlers read only the view's endpoints, its transitions nothing from the view; they spawn nothing
    and read nothing. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ) :
    (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' (⟨p, μ, rfl, h | h | ⟨d, hpr, hen, hod, rfl⟩ | h⟩ | h)
    · exact .inl ⟨p, μ, rfl, .inl h⟩
    · exact .inl ⟨p, μ, rfl, .inr (.inl h)⟩
    · exact .inl ⟨p, μ, rfl, .inr (.inr (.inl ⟨d, hpr, hen, (hA.owned d).1 hod, rfl⟩))⟩
    · exact .inl ⟨p, μ, rfl, .inr (.inr (.inr h))⟩
    · exact .inr h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v e σ (⟨rfl, -⟩ | ⟨_, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    all_goals simp [ToolWitness.replySteps] at hs
  no_read := by
    rintro Λ x o x' p u v (⟨rfl, -⟩ | ⟨_, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    all_goals simp [ToolWitness.replySteps] at hs

/-- The empty history satisfies the User executor contract and `ResponsesAuthorized`. -/
theorem contract_nil : W.executor.Contract [] ∧ W.executor.ResponsesAuthorized W.response W.responseOf W.respond [] :=
  ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩, fun _ h => absurd h List.not_mem_nil⟩


/-! ## Task results (the User Executor contract) -/

variable (W) in
/-- The task results of the witness, read from its data. -/
def taskResults : UserExecutor.TaskResults Msg Key Res := ⟨fun d κ => (W.decode d).bind fun x => findKey κ x.results, W.taskReply⟩

/-- An intake keeps the endpoints dispatches were sent through and the recorded results, and a
    result new at its end comes from a reply for its key read in it through the endpoint the
    dispatch for that key was sent through. -/
theorem intake_results {Λ : LocalView E C} {x : UserState E Usr Q Key Inp Rcpt Tgt Res} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : UserState E Usr Q Key Inp Rcpt Tgt Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) :
    xk.sent = x.sent ∧ (∀ κ r, findKey κ x.results = some r → findKey κ xk.results = some r) ∧
    ∀ κ r, findKey κ xk.results = some r → findKey κ x.results = some r ∨
      ∃ p μ u, findKey κ x.sent = some p ∧ W.taskReply μ = some (κ, r) ∧
        LocalStep.read p u (MessageMultiset.single μ) ∈ wi := by
  refine StandardProgram.Intake.rec (P := W.program I τ) (motive := fun _ x wi _ xk _ _ =>
    xk.sent = x.sent ∧ (∀ κ r, findKey κ x.results = some r → findKey κ xk.results = some r) ∧
    ∀ κ r, findKey κ xk.results = some r → findKey κ x.results = some r ∨
      ∃ p μ u, findKey κ x.sent = some p ∧ W.taskReply μ = some (κ, r) ∧
        LocalStep.read p u (MessageMultiset.single μ) ∈ wi) ?_ ?_ ?_ hi
  · intro _ _
    exact ⟨rfl, fun _ _ h => h, fun _ _ h => .inl h⟩
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨hs, hk, hn⟩ := ih
    have tail : ∀ κ r, (findKey κ x1.results = some r ∨ ∃ p' μ u', findKey κ x1.sent = some p' ∧
        W.taskReply μ = some (κ, r) ∧ LocalStep.read p' u' (MessageMultiset.single μ) ∈ w) →
        x1.sent = x.sent → (findKey κ x1.results = some r → findKey κ x.results = some r ∨
          ∃ p' μ u', findKey κ x.sent = some p' ∧ W.taskReply μ = some (κ, r) ∧
            LocalStep.read p' u' (MessageMultiset.single μ) ∈ (LocalStep.read p u m :: LocalStep.compute (W.enc x1) :: w)) →
        findKey κ x.results = some r ∨ ∃ p' μ u', findKey κ x.sent = some p' ∧ W.taskReply μ = some (κ, r) ∧
          LocalStep.read p' u' (MessageMultiset.single μ) ∈ (LocalStep.read p u m :: LocalStep.compute (W.enc x1) :: w) := by
      intro κ r h hsent h1
      rcases h with h | ⟨p', μ, u', h1', h2, h3⟩
      · exact h1 h
      · exact .inr ⟨p', μ, u', hsent ▸ h1', h2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)⟩
    rcases hh with ⟨p', μ, he, rfl | ⟨κ, g, t, -, -, -, rfl⟩ | ⟨d, -, -, -, rfl⟩ | ⟨κ0, r0, hrep, hsnt, hnone, rfl⟩⟩ |
      ⟨_, he, _⟩
    · exact ⟨hs, hk, fun κ r h => tail κ r (hn κ r h) rfl .inl⟩
    · exact ⟨hs, hk, fun κ r h => tail κ r (hn κ r h) rfl .inl⟩
    · exact ⟨hs, hk, fun κ r h => tail κ r (hn κ r h) rfl .inl⟩
    · injection he with hp hm
      subst hp hm
      have hadd : ∀ κ r, findKey κ ((κ0, r0) :: x.results) = some r → findKey κ x.results = some r ∨
          ∃ p' μ' u', findKey κ x.sent = some p' ∧ W.taskReply μ' = some (κ, r) ∧
            LocalStep.read p' u' (MessageMultiset.single μ') ∈
              (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute (W.enc { x with results := (κ0, r0) :: x.results }) :: w) := by
        intro κ r h
        by_cases hk0 : κ0 = κ
        · subst hk0
          rw [findKey_cons_self] at h; cases h
          exact .inr ⟨p, μ, u, hsnt, hrep, List.mem_cons_self⟩
        · rw [findKey_cons_ne _ _ hk0] at h; exact .inl h
      refine ⟨hs, fun κ r h => hk κ r ?_, fun κ r h => tail κ r (hn κ r h) rfl (hadd κ r)⟩
      by_cases hk0 : κ0 = κ
      · subst hk0; rw [hnone] at h; cases h
      · show findKey κ ((κ0, r0) :: x.results) = some r
        rw [findKey_cons_ne _ _ hk0]; exact h
    · cases he
  · intro Λ x x1 i w Λk xk evs _ hh _ ih
    obtain ⟨hs, hk, hn⟩ := ih
    rcases hh with ⟨_, _, he, _⟩ | ⟨m, he, rfl | ⟨-, -, rfl⟩⟩
    · cases he
    all_goals
      refine ⟨hs, hk, fun κ r h => ?_⟩
      rcases hn κ r h with h | ⟨p', μ, u', h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨p', μ, u', h1, h2, List.mem_cons_of_mem _ h3⟩

/-- Every endpoint the state records a dispatch for key `κ` as sent through is the endpoint of a
    dispatch for `κ` written in an earlier commit. -/
def SentDispatched (W : UserExecutorWitness E Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res)
    (h : List (CommittedExecution E C)) (k : Nat) (x : UserState E Usr Q Key Inp Rcpt Tgt Res) : Prop :=
  ∀ κ p, (κ, p) ∈ x.sent → ∃ j < k, ∃ cm mo a, h[j]? = some cm ∧ W.executor.DispatchIn cm κ mo p a

theorem sent_invariant (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : UserState E Usr Q Key Inp Rcpt Tgt Res}
    (h0 : W.decode d0 = some x00) (hS0 : x00.sent = []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    ∀ (k : Nat) (c : CommittedExecution E C), h[k]? = some c → ∃ x, W.decode c.view.data = some x ∧ W.SentDispatched h k x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨x00, hd ▸ h0, fun κ p hm => by rw [hS0] at hm; exact absurd hm List.not_mem_nil⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hsd⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    have mono : ∀ y : UserState E Usr Q Key Inp Rcpt Tgt Res, y.sent = x.sent → W.SentDispatched h (k + 1) y := by
      intro y hy κ p hm
      obtain ⟨j, hj, hr⟩ := hsd κ p (hy ▸ hm)
      exact ⟨j, Nat.lt_succ_of_lt hj, hr⟩
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      exact ⟨x, hp ▸ hx, mono x rfl⟩
    · obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_shape (hB h[k] (List.getElem_mem hlt)) hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      have F := intake_facts hi
      have hr : ∃ Λ', r = some Λ' := by
        cases r with
        | some Λ' => exact ⟨Λ', rfl⟩
        | none =>
          exfalso
          have hterm := localExecutionPath_none_terminate (hw ▸ hlx).2
          rcases List.mem_append.1 hterm with hterm | hterm
          · rcases List.mem_append.1 hterm with hterm | hterm
            · exact F.noTerm hterm
            · exact terminate_not_mem_transition ht hterm
          · simp at hterm
      obtain ⟨Λ', rfl⟩ := hr
      have hv : commitFinalView h[k] = some Λ' := localExecutionPath_viewAfterSteps hlx.2
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hpd : Λ'.data = W.enc x' := final_data (hw ▸ hlx)
      refine ⟨x', by rw [← hp, hpd]; exact hget x', ?_⟩
      have hsk := (intake_results hi).1
      rcases transitionFacts ht with ⟨-, -, -, -, -, -, -, hs', -⟩ | ⟨κ0, m0, p0, r0, -, -, hdm, -, rfl, rfl⟩
      · exact mono x' (hs'.trans hsk)
      · intro κ p hm
        rcases List.mem_cons.1 hm with hm | hm
        · injection hm with h1 h2
          subst h1 h2
          refine ⟨k, Nat.lt_succ_self k, h[k], ⟨(0, wi.length + 1), W.dispatchMessage κ m0, 0⟩, W.action m0, hc,
            ⟨rfl, W.enc { xk with record := (κ, .dispatched m0 r0) :: xk.record, sent := (κ, p) :: xk.sent },
              MessageMultiset.single (W.dispatchMessage κ m0), ?_, ?_⟩, hdm⟩
          · simp [stepAt, hw, ToolWitness.replySteps]
          · show 0 < MessageMultiset.count _ (MessageMultiset.single _)
            rw [count_single_self]; exact Nat.one_pos
        · exact mono xk hsk κ p hm

section Results

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : UserState E Usr Q Key Inp Rcpt Tgt Res}
  (h0 : W.decode d0 = some x00) (hS0 : x00.sent = []) {h : List (CommittedExecution E (MessageMultiset Msg))}
  (hl : Linked (some d0) h) (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
include hget h0 hS0 hl hB

/-- **The User Executor contract task results for the witness**: on every linked history of its
    commits from data that decode with no dispatch sent, a recorded result is kept or removed
    with its key retired (this witness retires no key), and a new result is a reply for its key read through
    the endpoint of the original dispatch for that key, written in an earlier commit. -/
theorem results_grounded : W.executor.ResultsGrounded W.taskResults h := by
  intro k cm hk Λ' hv κ r
  obtain ⟨x, hx, hsd⟩ := sent_invariant hget h0 hS0 hl hB k cm hk
  have hres : ∀ d y, W.decode d = some y → W.taskResults.result d κ = findKey κ y.results := by
    intro d y hy; simp [taskResults, hy]
  by_cases hne : cm.steps = []
  · have hv0 : commitFinalView cm = some cm.view := by simp [commitFinalView, hne, viewAfterSteps]
    rw [hv0] at hv; cases hv
    exact ⟨.inl, fun h1 h2 => absurd h1 h2⟩
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r0, hlx⟩ := commit_shape (hB cm (List.mem_of_getElem? hk)) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  have F := intake_facts hi
  have hr : ∃ Λ'', r0 = some Λ'' := by
    cases r0 with
    | some Λ'' => exact ⟨Λ'', rfl⟩
    | none =>
      exfalso
      have hterm := localExecutionPath_none_terminate (hw ▸ hlx).2
      rcases List.mem_append.1 hterm with hterm | hterm
      · rcases List.mem_append.1 hterm with hterm | hterm
        · exact F.noTerm hterm
        · exact terminate_not_mem_transition ht hterm
      · simp at hterm
  obtain ⟨Λ'', rfl⟩ := hr
  have hv' : commitFinalView cm = some Λ'' := localExecutionPath_viewAfterSteps hlx.2
  rw [hv'] at hv; injection hv with hv; subst hv
  have hx' : W.decode Λ''.data = some x' := by rw [final_data (hw ▸ hlx)]; exact hget x'
  obtain ⟨-, hkept, hnew⟩ := intake_results hi
  have hres' : x'.results = xk.results := by
    rcases transitionFacts ht with ⟨-, -, -, -, -, -, -, -, h'⟩ | ⟨_, _, _, _, -, -, -, -, rfl, rfl⟩
    · exact h'
    · rfl
  rw [hres _ _ hx, hres _ _ hx', hres']
  refine ⟨fun h => .inl (hkept κ r h), fun h1 h2 => ⟨fun hr => hr.elim, ?_⟩⟩
  rcases hnew κ r h1 with h | ⟨p, μ, u, hsnt, hrep, hrd⟩
  · exact absurd h h2
  obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hrd
  refine ⟨p, μ, ⟨i, u, MessageMultiset.single μ, ?_, ?_⟩, hrep, hsd κ p (findKey_mem hsnt)⟩
  · rw [hw, List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi').1]; exact hi'
  · rw [count_single_self]; exact Nat.one_pos

end Results

end UserExecutorWitness

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The User Executor contract along a Core run: an executor `cre` whose commits follow the User executor
    witness (conformance) and whose creation data decode satisfies the User executor contract
    and `ResponsesAuthorized` on its retained history at every prefix of the run, restores
    included. -/
theorem UserExecutorWitness.satisfies_contract_throughout
    {W : UserExecutorWitness (ChannelName E0 X) Msg K Usr Cl Q Key Inp Rcpt Act Tgt Id Ans Res}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hget : ∀ x, W.decode (W.enc x) = some x) {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d → ∃ x, W.decode d = some x)
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) cre tr) :
    SatisfiedThroughout (fun h => W.executor.Contract h ∧
      W.executor.ResponsesAuthorized W.response W.responseOf W.respond h) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil => exact UserExecutorWitness.contract_nil
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    obtain ⟨x, hx⟩ := hinit t ht _ hd
    exact ⟨UserExecutorWitness.satisfies_contract hget hx (hd ▸ hl) hB',
      UserExecutorWitness.responses_authorized hget hx (hd ▸ hl) hB'⟩

end Run

end Witness

end Entelia.SEL
