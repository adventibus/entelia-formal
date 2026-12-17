/-
  Entelia-SEL — Witness: a Tool that honours releases and reclaims closed ends
  (`spec/sel.md`: the call protocol Release, the Tool contract)

  A Standard Program (the Standard Program Model) with keys in `ℕ` that satisfies the Tool contract and uses
  what record retention allows: it keeps the released keys of each end as one bound (`Tool.ReleaseBound`),
  removes released results, refuses released keys, and reclaims an end whose channel it closes.
  Choices of this witness, not SEL requirements:
  * one message per read step. At intake, `call(κ, q)` accepted by `Acc` on the view at that
    read is queued; a release message `releaseBelow(n)` read through `c̄` raises the bound of
    `c̄` to at least `n` (every key below it is released); anything else is ignored;
  * one transition per commit:
    - drop the head of the queue;
    - record it: the head `(c̄, κ, q)`, with no entry, `κ` at or above the bound of `c̄`, and `c̄`
      held in the view, becomes `intent(q)`;
    - complete an intent with a result of `𝓕_T` and reply `ok`;
    - repeat a recorded result; declare uncertainty about an intent;
    - remove a released result: a `done` entry with its key below the bound;
    - close a channel `e` none of whose ends has an `intent` (an intent completes by a reply
      through its end, so the witness settles it before closing): the ends' entries and bounds
      are dropped;
  * the record is a list read by its first entry for `(c̄, κ)`; an update prepends, a removal
    filters; the bounds are a list with at most one entry per end (`LowUnique`, kept by every
    handler step, intake and transition), `0` for an end with none; a release replaces the
    end's entry (`setLow`).
  The contract theorem does not depend on these representations: it reads the record through
  `recordOf` and the bounds through `lowOf`.
  A call queued before a close is refused afterwards because the Tool no longer holds the end.
  That is the hypothesis `ClosedNotHeld` of the contract theorem: in the history, no view after
  a commit that closes a channel holds an end of it. It holds for the retained history of every
  executor on every Concrete Execution Model run from initial names (`closed_not_held_run`,
  `Proofs/ClosedEnds.lean`), and the release run (`Runs/ReleaseLifetime.lean`) computes it.
-/

import Entelia.SEL.Witness.Tool
import Entelia.SEL.Proofs.ReleaseBound

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg S Req Res : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- The state of the releasing Tool witness: the Tool state, the record, the release bound of
    each end, and the queue of accepted calls. -/
structure ReleasingState (S E Req Res : Type) where
  state : S
  record : List (Endpoint E × Nat × Tool.Entry Req Res)
  low : List (Endpoint E × Nat)
  queue : List (Endpoint E × Nat × Req)

/-- The release bound of `c̄`: its first entry, `0` if none. -/
def lowOf (p : Endpoint E) (l : List (Endpoint E × Nat)) : Nat := (findKey p l).getD 0

theorem lowOf_cons (p p' : Endpoint E) (n : Nat) (l : List (Endpoint E × Nat)) :
    lowOf p ((p', n) :: l) = if p' = p then n else lowOf p l := by
  by_cases h : p' = p
  · subst h; simp [lowOf, findKey_cons_self]
  · simp [lowOf, findKey_cons_ne _ _ h, h]

/-- Filtering a record by a predicate on keys keeps or removes each key's entry. -/
theorem recordOf_filter (P : Endpoint E → Nat → Bool) (cb : Endpoint E) (κ : Nat) :
    ∀ r : List (Endpoint E × Nat × Tool.Entry Req Res),
      recordOf cb κ (r.filter (fun y => P y.1 y.2.1)) = if P cb κ then recordOf cb κ r else none
  | [] => by simp [recordOf]
  | (p, k, e) :: r => by
    have ih := recordOf_filter P cb κ r
    by_cases hc : p = cb ∧ k = κ
    · obtain ⟨rfl, rfl⟩ := hc
      cases hP : P p k
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
      · simp only [List.filter_cons, hP, ↓reduceIte, recordOf_cons_self]
    · cases hP : P p k
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, recordOf_cons_ne _ _ hc]; exact ih
      · simp only [List.filter_cons, hP, ↓reduceIte, recordOf_cons_ne _ _ hc]; exact ih

/-- Filtering the bounds by a predicate on ends keeps or drops each end's bound. -/
theorem lowOf_filter (P : Endpoint E → Bool) (p : Endpoint E) :
    ∀ l : List (Endpoint E × Nat), lowOf p (l.filter (fun y => P y.1)) = if P p then lowOf p l else 0
  | [] => by simp [lowOf, findKey]
  | (p', n) :: l => by
    have ih := lowOf_filter P p l
    by_cases hc : p' = p
    · subst hc
      cases hP : P p'
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
      · simp only [List.filter_cons, hP, ↓reduceIte, lowOf_cons]
    · cases hP : P p'
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, lowOf_cons, hc]; exact ih
      · simp only [List.filter_cons, hP, ↓reduceIte, lowOf_cons, hc]; exact ih

/-- Whether an entry is an intent. -/
def isIntent : Option (Tool.Entry Req Res) → Bool
  | some (.intent _) => true
  | _ => false

/-- The record without the entry of `(c̄, κ)`. -/
def eraseKey (p : Endpoint E) (κ : Nat) (r : List (Endpoint E × Nat × Tool.Entry Req Res)) :
    List (Endpoint E × Nat × Tool.Entry Req Res) :=
  r.filter (fun y => !decide (y.1 = p ∧ y.2.1 = κ))

/-- The record after closing channel `e`: the ends of `e` have no entry (the witness closes `e`
    only when none of them has an intent). -/
def closeRecord (e : E) (r : List (Endpoint E × Nat × Tool.Entry Req Res)) :
    List (Endpoint E × Nat × Tool.Entry Req Res) :=
  r.filter (fun y => !decide (y.1.channel = e))

/-- The bounds after closing channel `e`: the ends of `e` have none. -/
def closeLow (e : E) (l : List (Endpoint E × Nat)) : List (Endpoint E × Nat) :=
  l.filter (fun y => !decide (y.1.channel = e))

theorem recordOf_eraseKey (p cb : Endpoint E) (κ k : Nat) (r : List (Endpoint E × Nat × Tool.Entry Req Res)) :
    recordOf cb k (eraseKey p κ r) = if cb = p ∧ k = κ then none else recordOf cb k r := by
  rw [eraseKey, recordOf_filter (fun a b => !decide (a = p ∧ b = κ))]
  by_cases hc : cb = p ∧ k = κ <;> simp [hc]

theorem recordOf_closeRecord (e : E) (cb : Endpoint E) (k : Nat) (r : List (Endpoint E × Nat × Tool.Entry Req Res)) :
    recordOf cb k (closeRecord e r) = if cb.channel = e then none else recordOf cb k r := by
  rw [closeRecord, recordOf_filter (fun a _ => !decide (a.channel = e))]
  by_cases hc : cb.channel = e <;> simp [hc]

/-- The bounds with the bound of `c̄` set to `n`: its entry replaced, every other kept. -/
def setLow (p : Endpoint E) (n : Nat) (l : List (Endpoint E × Nat)) : List (Endpoint E × Nat) :=
  (p, n) :: l.filter (fun y => !decide (y.1 = p))

theorem lowOf_setLow (p p' : Endpoint E) (n : Nat) (l : List (Endpoint E × Nat)) :
    lowOf p' (setLow p n l) = if p = p' then n else lowOf p' l := by
  rw [setLow, lowOf_cons]
  by_cases h : p = p'
  · simp [h]
  · rw [lowOf_filter (fun a => !decide (a = p))]
    have h' : ¬ p' = p := fun e => h e.symm
    simp [h, h']

/-- At most one bound per end. -/
def LowUnique (l : List (Endpoint E × Nat)) : Prop := (l.map Prod.fst).Nodup

theorem lowUnique_filter (P : Endpoint E × Nat → Bool) {l : List (Endpoint E × Nat)} (h : LowUnique l) :
    LowUnique (l.filter P) :=
  List.Nodup.sublist ((List.filter_sublist).map Prod.fst) h

theorem lowUnique_setLow (p : Endpoint E) (n : Nat) {l : List (Endpoint E × Nat)} (h : LowUnique l) :
    LowUnique (setLow p n l) := by
  refine List.nodup_cons.2 ⟨fun hm => ?_, lowUnique_filter _ h⟩
  obtain ⟨y, hy, hyp⟩ := List.mem_map.1 hm
  have := (List.mem_filter.1 hy).2
  simp [hyp] at this

theorem lowOf_closeLow (e : E) (p : Endpoint E) (l : List (Endpoint E × Nat)) :
    lowOf p (closeLow e l) = if p.channel = e then 0 else lowOf p l := by
  rw [closeLow, lowOf_filter (fun a => !decide (a.channel = e))]
  by_cases hc : p.channel = e <;> simp [hc]

theorem lt_of_lt_max {a b κ : Nat} (h : κ < max a b) (ha : a ≤ κ) : κ < b := by
  rcases Nat.le_total a b with hab | hab
  · rw [Nat.max_eq_right hab] at h; exact h
  · rw [Nat.max_eq_left hab] at h; exact absurd h (Nat.not_lt.2 ha)

/-- The parameters of the witness: the external semantics, the effect class, the call
    protocol with its reply messages, the release messages, the acceptance policy, and the
    encoding of the state. -/
structure ReleasingToolWitness (E Msg S Req Res : Type) where
  F : S → Req → S → Res → Prop
  effectClass : Tool.EffectClass
  protocol : Call.Protocol Msg Nat Req Res
  accepts : Call.AcceptancePolicy E Msg Req
  releaseBelow : Msg → Option Nat
  okMessage : Nat → Res → Msg
  uncertainMessage : Nat → Msg
  enc : ReleasingState S E Req Res → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (ReleasingState S E Req Res)

namespace ReleasingToolWitness

variable (W : ReleasingToolWitness E Msg S Req Res)

/-- The Tool contract Tool state of a witness state. -/
def toState (x : ReleasingState S E Req Res) : Tool.State S E Nat Req Res :=
  ⟨x.state, fun cb κ => recordOf cb κ x.record⟩

/-- The release bound of `c̄` in data `d`. -/
def low (d : C) (p : Endpoint E) : Nat :=
  match W.decode d with
  | some x => lowOf p x.low
  | none => 0

/-- The Tool the witness implements: a release message releases every key below its bound, and
    a key is released for `c̄` exactly when it is below the bound of `c̄`. -/
def tool : Tool E Msg S Nat Req Res :=
  ⟨W.F, W.effectClass, fun d => (W.decode d).map toState, W.protocol, W.accepts,
    fun μ κ => ∃ n, W.releaseBelow μ = some n ∧ κ < n, fun d p κ => κ < W.low d p⟩

/-- The witness keeps its released keys as one bound per end. -/
theorem releaseBound : W.tool.ReleaseBound W.low := fun _ _ _ => Iff.rfl

theorem low_of {d : C} {x : ReleasingState S E Req Res} (hx : W.decode d = some x) (p : Endpoint E) :
    W.low d p = lowOf p x.low := by
  simp [low, hx]

/-- The protocol's reply messages decode as such. -/
structure ProtocolReplies : Prop where
  ok : ∀ κ r, W.protocol.reply (W.okMessage κ r) = some (κ, .ok r)
  uncertain : ∀ κ, W.protocol.reply (W.uncertainMessage κ) = some (κ, .uncertain)

/-- The transitions (one per commit): drop the head of the queue; record it as an intent; complete
    an intent with a result of `𝓕_T` and reply; repeat a recorded result; declare uncertainty
    about an intent; remove a released result; close a channel none of whose ends has an intent
    (an intent completes by a reply through its end, so the witness settles it first; record retention itself
    allows closing with unsettled intents, which are then kept). -/
def Transition (Λ : LocalView E C) (x : ReleasingState S E Req Res) (o : List (LocalStep E C))
    (x' : ReleasingState S E Req Res) : Prop :=
  (∃ it rest, x.queue = it :: rest ∧ o = [] ∧ x' = { x with queue := rest }) ∨
  (∃ p κ q rest, x.queue = (p, κ, q) :: rest ∧ recordOf p κ x.record = none ∧ lowOf p x.low ≤ κ ∧
    Λ.owned p ∧ o = [] ∧ x' = { x with queue := rest, record := (p, κ, .intent q) :: x.record }) ∨
  (∃ p κ q s' r, recordOf p κ x.record = some (.intent q) ∧ W.F x.state q s' r ∧
    x' = { x with state := s', record := (p, κ, .done q r) :: x.record } ∧
    o = ToolWitness.replySteps (W.enc x') p (W.okMessage κ r)) ∨
  (∃ p κ q r, recordOf p κ x.record = some (.done q r) ∧ x' = x ∧
    o = ToolWitness.replySteps (W.enc x) p (W.okMessage κ r)) ∨
  (∃ p κ q, recordOf p κ x.record = some (.intent q) ∧ x' = x ∧
    o = ToolWitness.replySteps (W.enc x) p (W.uncertainMessage κ)) ∨
  (∃ p κ q r, recordOf p κ x.record = some (.done q r) ∧ κ < lowOf p x.low ∧ o = [] ∧
    x' = { x with record := eraseKey p κ x.record }) ∨
  (∃ e, (∀ p κ, p.channel = e → isIntent (recordOf p κ x.record) = false) ∧ o = [.close e] ∧
    x' = { x with record := closeRecord e x.record, low := closeLow e x.low })

/-- The intake handler: queue an accepted call, raise a bound on a release, or ignore. -/
def Handler (Λ : LocalView E C) (x : ReleasingState S E Req Res) (ev : InputEvent E C Unit)
    (x' : ReleasingState S E Req Res) : Prop :=
  ∃ p μ, ev = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨
      (∃ κ q, W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧ x' = { x with queue := x.queue ++ [(p, κ, q)] }) ∨
      (∃ n, W.releaseBelow μ = some n ∧ x' = { x with low := setLow p (max (lowOf p x.low) n) x.low }))

/-- The Tool contract: the releasing Tool witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := ReleasingState S E Req Res
  Control := Unit
  control _ := ()
  Input := Unit
  dec := W.decode
  enc := W.enc
  Init x := x.record = [] ∧ x.queue = [] ∧ x.low = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end ReleasingToolWitness

/-! ## The intake and the shape of a commit -/

namespace ReleasingToolWitness

variable {W : ReleasingToolWitness E Msg S Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- What an intake does: it reaches its last view with the same endpoints, writes nothing, keeps
    the Tool state and the record, appends accepted calls to the queue, and only raises bounds,
    each raise past a key coming from a read of a release message through that end. -/
def IntakeFacts (W : ReleasingToolWitness E Msg S Req Res) (Λ : LocalView E C) (x : ReleasingState S E Req Res)
    (wi : List (LocalStep E C)) (Λk : LocalView E C) (xk : ReleasingState S E Req Res) : Prop :=
  viewAfterSteps Λ wi = some Λk ∧ Λk.owned = Λ.owned ∧ (∀ p d v, LocalStep.write p d v ∉ wi) ∧
  xk.state = x.state ∧ xk.record = x.record ∧
  (∃ new, xk.queue = x.queue ++ new ∧ ∀ it ∈ new, ∃ (i : Nat), ∃ u μ Λr, i < wi.length ∧
    wi[i]? = some (.read it.1 u (MessageMultiset.single μ)) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧
    W.protocol.call μ = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2) ∧
  (∀ p, lowOf p x.low ≤ lowOf p xk.low) ∧
  ∀ p κ, κ < lowOf p xk.low → lowOf p x.low ≤ κ → ∃ (i : Nat), ∃ u μ n, i < wi.length ∧
    wi[i]? = some (.read p u (MessageMultiset.single μ)) ∧ W.releaseBelow μ = some n ∧ κ < n

theorem intake_facts {Λ : LocalView E C} {x : ReleasingState S E Req Res} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : ReleasingState S E Req Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    refine ⟨rfl, rfl, fun _ _ _ h => absurd h List.not_mem_nil, rfl, rfl, ⟨[], (List.append_nil _).symm, ?_⟩,
      fun _ => Nat.le_refl _, fun _ _ h1 h2 => absurd h1 (Nat.not_lt.2 h2)⟩
    intro _ h; exact absurd h List.not_mem_nil
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨h1, hown, h2, h3, h4, ⟨new, hxk, hnew⟩, hmono, hraise⟩ := ih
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
    have shiftR : ∀ p' κ, κ < lowOf p' xk.low → lowOf p' x1.low ≤ κ → ∃ (i : Nat), ∃ u' μ' n,
        i < (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).length ∧
        (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w)[i]? =
          some (.read p' u' (MessageMultiset.single μ')) ∧ W.releaseBelow μ' = some n ∧ κ < n := by
      intro p' κ h1' h2'
      obtain ⟨i, u', μ', n, hlt, hi', hr, hn⟩ := hraise p' κ h1' h2'
      exact ⟨i + 2, u', μ', n, Nat.add_lt_add_right hlt 2, hi', hr, hn⟩
    rcases hx1 with rfl | ⟨κ, q, hc, hacc, rfl⟩ | ⟨n, hn, rfl⟩
    · exact ⟨h1, hown, hw, h3, h4, ⟨new, hxk, shift⟩, hmono, shiftR⟩
    · refine ⟨h1, hown, hw, h3, h4, ⟨(p, κ, q) :: new, ?_, fun it hit => ?_⟩, hmono, shiftR⟩
      · rw [hxk]; exact List.append_assoc _ [(p, κ, q)] new
      rcases List.mem_cons.1 hit with rfl | hit
      · exact ⟨0, u, μ, Λ, Nat.zero_lt_succ _, rfl, rfl, hc, hacc⟩
      · exact shift it hit
    · have hstep : ∀ p', lowOf p' x.low ≤ lowOf p' (setLow p (max (lowOf p x.low) n) x.low) := by
        intro p'
        rw [lowOf_setLow]
        by_cases hpp : p = p'
        · subst hpp; simp only [↓reduceIte]; exact Nat.le_max_left _ _
        · simp only [hpp, ↓reduceIte]; exact Nat.le_refl _
      refine ⟨h1, hown, hw, h3, h4, ⟨new, hxk, shift⟩, fun p' => Nat.le_trans (hstep p') (hmono p'), ?_⟩
      intro p' κ hlt hle
      rcases Nat.lt_or_ge κ (lowOf p' (setLow p (max (lowOf p x.low) n) x.low)) with h0 | h0
      · rw [lowOf_setLow] at h0
        by_cases hpp : p = p'
        · subst hpp
          simp only [↓reduceIte] at h0
          exact ⟨0, u, μ, n, Nat.zero_lt_succ _, rfl, hn, lt_of_lt_max h0 hle⟩
        · simp only [hpp, ↓reduceIte] at h0
          exact absurd h0 (Nat.not_lt.2 hle)
      · exact shiftR p' κ hlt h0
  · intro Λ x x1 i w Λk xk evs ha _ _ _
    obtain ⟨_, _, he⟩ := ha
    cases he

/-- No transition ends the executor. -/
theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : ReleasingState S E Req Res}
    {o : List (LocalStep E C)} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩ |
      ⟨_, _, _, _, _, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ |
      ⟨_, _, _, _, -, -, rfl, -⟩ | ⟨_, -, rfl, -⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · simp [ToolWitness.replySteps]
  · simp [ToolWitness.replySteps]
  · simp [ToolWitness.replySteps]
  · exact List.not_mem_nil
  · simp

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
theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : ReleasingState S E Req Res}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

/-- An intake has only reads and Computes. -/
theorem intake_steps {Λ : LocalView E C} {x : ReleasingState S E Req Res} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : ReleasingState S E Req Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) :
    ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d := by
  refine StandardProgram.Intake.rec
    (motive := fun _ _ wi _ _ _ _ => ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d)
    ?_ ?_ ?_ hi
  · intro _ _ s hs; exact absurd hs List.not_mem_nil
  · intro _ _ _ p u m _ _ _ _ _ _ _ ih s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inl ⟨p, u, m, rfl⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr ⟨_, rfl⟩
    · exact ih s hs
  · intro _ _ _ _ _ _ _ _ ha _ _ _
    obtain ⟨_, _, he⟩ := ha
    cases he

theorem intake_no_term {Λ : LocalView E C} {x : ReleasingState S E Req Res} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : ReleasingState S E Req Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : LocalStep.terminate ∉ wi := by
  refine StandardProgram.Intake.rec (motive := fun _ _ wi _ _ _ _ => LocalStep.terminate ∉ wi) ?_ ?_ ?_ hi
  · intro _ _; exact List.not_mem_nil
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih
    simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih
  · intro _ _ _ _ _ _ _ _ _ _ _ ih
    simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih

/-- The witness's commits do not end the executor. -/
theorem commit_not_terminate {Λ : LocalView E C} {wi o : List (LocalStep E C)} {Λk : LocalView E C}
    {xk x' x0 : ReleasingState S E Req Res} {evs : List (InputEvent E C (W.program I τ).Input)}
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

end ReleasingToolWitness

/-! ## The history invariant -/

namespace ReleasingToolWitness

variable {W : ReleasingToolWitness E Msg S Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- A call `call(κ, q)` read through `c̄` in a commit before `k`, accepted on the view at that
    read. -/
def ReadAccepted (W : ReleasingToolWitness E Msg S Req Res) (h : List (CommittedExecution E C)) (k : Nat)
    (p : Endpoint E) (κ : Nat) (q : Req) : Prop :=
  ∃ ro : MessageOccurrence Msg, ro.step.1 < k ∧ ReadOccurrence h ro p ∧ W.protocol.call ro.message = some (κ, q) ∧
    ∃ Λ, viewAt h ro.step = some Λ ∧ W.accepts Λ p q

/-- Every record entry and every queued call was read and accepted before commit `k`. -/
def Grounded (W : ReleasingToolWitness E Msg S Req Res) (h : List (CommittedExecution E C)) (k : Nat)
    (x : ReleasingState S E Req Res) : Prop :=
  (∀ p κ e, (p, κ, e) ∈ x.record → W.ReadAccepted h k p κ e.request) ∧
  ∀ p κ q, (p, κ, q) ∈ x.queue → W.ReadAccepted h k p κ q

theorem readAccepted_mono {h : List (CommittedExecution E C)} {k k' : Nat} {p : Endpoint E} {κ : Nat} {q : Req}
    (hr : W.ReadAccepted h k p κ q) (hk : k ≤ k') : W.ReadAccepted h k' p κ q := by
  obtain ⟨ro, hlt, hr⟩ := hr
  exact ⟨ro, Nat.lt_of_lt_of_le hlt hk, hr⟩

theorem grounded_mono {h : List (CommittedExecution E C)} {k : Nat} {x : ReleasingState S E Req Res}
    (hg : W.Grounded h k x) : W.Grounded h (k + 1) x :=
  ⟨fun p κ e hm => readAccepted_mono (hg.1 p κ e hm) (Nat.le_succ k),
    fun p κ q hm => readAccepted_mono (hg.2 p κ q hm) (Nat.le_succ k)⟩

/-- The intake of commit `k` keeps the invariant, with the calls it queues read in commit `k`. -/
theorem grounded_intake {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {wi rest : List (LocalStep E C)} (hw : c.steps = wi ++ rest)
    {x : ReleasingState S E Req Res} {Λk : LocalView E C} {xk : ReleasingState S E Req Res}
    (hF : W.IntakeFacts c.view x wi Λk xk) (hg : W.Grounded h k x) : W.Grounded h (k + 1) xk := by
  obtain ⟨-, -, -, -, hrec, ⟨new, hq, hnew⟩, -⟩ := hF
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

/-- A transition keeps the invariant: a recorded intent comes from the queue, a result from a
    recorded intent of the same request, and removals keep a sublist. -/
theorem grounded_transition {h : List (CommittedExecution E C)} {k : Nat} {Λk : LocalView E C}
    {xk x' : ReleasingState S E Req Res} {o : List (LocalStep E C)} (hg : W.Grounded h k xk)
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : W.Grounded h k x' := by
  rcases ht with ⟨-, rfl⟩ | ⟨it, rest, hq, -, rfl⟩ | ⟨p, κ, q, rest, hq, -, -, -, -, rfl⟩ |
      ⟨p, κ, q, s', r, hr, -, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ |
      ⟨p, κ, q, r, -, -, -, rfl⟩ | ⟨e, -, -, rfl⟩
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
  · exact ⟨fun p' κ' e hm => hg.1 p' κ' e (List.mem_filter.1 hm).1, hg.2⟩
  · exact ⟨fun p' κ' e hm => hg.1 p' κ' e (List.mem_filter.1 hm).1, hg.2⟩

/-- At the start of every commit of a linked history of the witness, from an empty record and
    queue, the decoded state satisfies the invariant. -/
theorem grounded_invariant (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : ReleasingState S E Req Res}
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
      exact ⟨x, hp ▸ hx, grounded_mono hg⟩
    · obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_shape hBc hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      obtain ⟨Λ', rfl⟩ := commit_not_terminate hi ht (hw ▸ hlx)
      have hv : commitFinalView h[k] = some Λ' := by
        simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hlx.2
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hpr : Λ'.data = W.enc x' := final_data (hw ▸ hlx)
      refine ⟨x', by rw [← hp, hpr]; exact hget x', ?_⟩
      exact grounded_transition (grounded_intake hc (by rw [hw, List.append_assoc]) (intake_facts hi) hg) ht

/-! ## The facts of one commit -/

/-- Every commit of a linked history of the witness: its decoded state `x`, the state `xk` after
    its intake, its transition (or none) to the final state `x'`, and how each part shows in
    the history. An empty commit has no intake and no transition. -/
theorem commit_cases (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : ReleasingState S E Req Res}
    (h0 : W.decode d0 = some x00) (hR0 : x00.record = []) (hQ0 : x00.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) :
    ∃ x Λk xk o x' Λ', W.decode c.view.data = some x ∧ commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x' ∧
      W.Grounded h (k + 1) xk ∧ xk.state = x.state ∧ xk.record = x.record ∧ Λk.owned = c.view.owned ∧
      (∀ p, lowOf p x.low ≤ lowOf p xk.low) ∧
      (∀ p κ, κ < lowOf p xk.low → lowOf p x.low ≤ κ →
        ∃ ro, ReadOccurrence h ro p ∧ W.tool.releases ro.message κ ∧ ro.step.1 = k) ∧
      ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧
      (∀ e, o = [.close e] → ∀ cb : Endpoint E, cb.channel = e → Tool.ClosesChannel c cb) ∧
      (∀ (i : Nat) cb d v, c.steps[i]? = some (LocalStep.write cb d v) → LocalStep.write cb d v ∈ o) := by
  obtain ⟨x, hx, hg⟩ := grounded_invariant hget h0 hR0 hQ0 hl hB k c hk
  by_cases hne : c.steps = []
  · refine ⟨x, c.view, x, [], x, c.view, hx, by simp [commitFinalView, hne, viewAfterSteps], hx, grounded_mono hg,
      rfl, rfl, rfl, fun _ => Nat.le_refl _, fun _ _ h1 h2 => absurd h1 (Nat.not_lt.2 h2), .inl ⟨rfl, rfl⟩,
      fun _ h => absurd h (List.cons_ne_nil _ _).symm, fun i cb d v hs => ?_⟩
    rw [hne] at hs; simp at hs
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_shape (hB c (List.mem_of_getElem? hk)) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  obtain ⟨Λ', rfl⟩ := commit_not_terminate hi ht (hw ▸ hlx)
  obtain ⟨-, hown, hwi, hst, hrec, -, hmono, hraise⟩ := intake_facts hi
  have hwk : c.steps = wi ++ (o ++ [.compute (W.enc x')]) := by rw [hw, List.append_assoc]
  refine ⟨x, Λk, xk, o, x', Λ', hx, localExecutionPath_viewAfterSteps hlx.2, ?_,
    grounded_intake hk hwk (intake_facts hi) hg, hst, hrec, hown, hmono, fun p κ h1 h2 => ?_, ht,
    fun e ho cb hcb => ?_, fun i cb d v hs => ?_⟩
  · rw [final_data (hw ▸ hlx)]; exact hget x'
  · obtain ⟨i, u, μ, n, hlt, hri, hr, hn⟩ := hraise p κ h1 h2
    refine ⟨⟨(k, i), μ, 0⟩, ⟨u, MessageMultiset.single μ, ?_, ?_⟩, ⟨n, hr, hn⟩, rfl⟩
    · simp only [stepAt, hk, Option.bind_some, hwk]
      rw [List.getElem?_append_left hlt]; exact hri
    · show 0 < MessageMultiset.count μ (MessageMultiset.single μ)
      rw [count_single_self]; exact Nat.one_pos
  · subst ho hcb
    refine ⟨wi.length, by rw [hw]; simp, fun j hj => ?_⟩
    have hs : c.steps[j]? = wi[j]? := by rw [hw, List.append_assoc, List.getElem?_append_left hj]
    rw [hs]
    rcases intake_steps hi (wi[j]'hj) (List.getElem_mem hj) with ⟨p, u, v, he⟩ | ⟨d, he⟩ <;>
      rw [List.getElem?_eq_getElem hj, he] <;> exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  · have hmem : LocalStep.write cb d v ∈ c.steps := List.mem_of_getElem? hs
    rw [hw] at hmem
    rcases List.mem_append.1 hmem with hmem | hmem
    · rcases List.mem_append.1 hmem with hmem | hmem
      · exact absurd hmem (hwi cb d v)
      · exact hmem
    · simp at hmem

/-- How a transition changes the bound of `c̄`: never upwards, and downwards only by closing
    `c̄`'s channel. -/
theorem transition_low {Λk : LocalView E C} {xk x' : ReleasingState S E Req Res} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') (p : Endpoint E) :
    lowOf p x'.low = lowOf p xk.low ∨ (o = [.close p.channel] ∧ lowOf p x'.low = 0) := by
  rcases ht with ⟨-, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, rfl⟩ |
      ⟨_, _, _, _, _, -, -, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ |
      ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨e, -, rfl, rfl⟩
  all_goals try exact .inl rfl
  show lowOf p (closeLow e xk.low) = lowOf p xk.low ∨ ([LocalStep.close e] = [.close p.channel] ∧ lowOf p (closeLow e xk.low) = 0)
  rw [lowOf_closeLow]
  by_cases hc : p.channel = e
  · subst hc; exact .inr ⟨rfl, by simp⟩
  · exact .inl (by simp [hc])

/-- How a transition changes the entry of `(c̄, κ)`: not at all; a new intent from the queue,
    for a key at or above the bound of an end the view holds; an intent completed with a result
    of `𝓕_T`; a released result removed; or, closing `c̄`'s channel, a result removed. -/
theorem transition_entry {Λk : LocalView E C} {xk x' : ReleasingState S E Req Res} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') (cb : Endpoint E) (κ : Nat) :
    recordOf cb κ x'.record = recordOf cb κ xk.record ∨
    (∃ q rest, xk.queue = (cb, κ, q) :: rest ∧ recordOf cb κ xk.record = none ∧ lowOf cb xk.low ≤ κ ∧
      Λk.owned cb ∧ x'.low = xk.low ∧ recordOf cb κ x'.record = some (.intent q)) ∨
    (∃ q r, recordOf cb κ xk.record = some (.intent q) ∧ W.F xk.state q x'.state r ∧
      recordOf cb κ x'.record = some (.done q r)) ∨
    (∃ q r, recordOf cb κ xk.record = some (.done q r) ∧ κ < lowOf cb xk.low ∧ x'.low = xk.low ∧
      recordOf cb κ x'.record = none) ∨
    (o = [.close cb.channel] ∧ isIntent (recordOf cb κ xk.record) = false ∧ recordOf cb κ x'.record = none) := by
  rcases ht with ⟨-, rfl⟩ | ⟨it, rest, hq, -, rfl⟩ | ⟨p, κ0, q, rest, hq, hnone, hlow, hown, -, rfl⟩ |
      ⟨p, κ0, q, s', r, hr, hF, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ |
      ⟨p, κ0, q, r, hr, hlt, -, rfl⟩ | ⟨e, hni, rfl, rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      exact .inr (.inl ⟨q, rest, hq, hnone, hlow, hown, rfl, recordOf_cons_self _ _ _ _⟩)
    · exact .inl (recordOf_cons_ne _ _ hc)
  · by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      exact .inr (.inr (.inl ⟨q, r, hr, hF, recordOf_cons_self _ _ _ _⟩))
    · exact .inl (recordOf_cons_ne _ _ hc)
  · exact .inl rfl
  · exact .inl rfl
  · show recordOf cb κ (eraseKey p κ0 xk.record) = _ ∨ _
    rw [recordOf_eraseKey]
    by_cases hc : cb = p ∧ κ = κ0
    · obtain ⟨rfl, rfl⟩ := hc
      exact .inr (.inr (.inr (.inl ⟨q, r, hr, hlt, rfl, by simp⟩)))
    · exact .inl (by simp [hc])
  · show recordOf cb κ (closeRecord e xk.record) = _ ∨ _
    rw [recordOf_closeRecord]
    by_cases hc : cb.channel = e
    · subst hc
      exact .inr (.inr (.inr (.inr ⟨rfl, hni cb κ rfl, by simp⟩)))
    · exact .inl (by simp [hc])

/-- A handler step keeps at most one bound per end. -/
theorem handler_lowUnique {Λ : LocalView E C} {x x' : ReleasingState S E Req Res} {ev : InputEvent E C Unit}
    (hh : W.Handler Λ x ev x') (hu : LowUnique x.low) : LowUnique x'.low := by
  obtain ⟨p, μ, -, rfl | ⟨_, _, -, -, rfl⟩ | ⟨n, -, rfl⟩⟩ := hh
  · exact hu
  · exact hu
  · exact lowUnique_setLow p _ hu

/-- An intake keeps at most one bound per end. -/
theorem intake_lowUnique {Λ : LocalView E C} {x : ReleasingState S E Req Res} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : ReleasingState S E Req Res} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) (hu : LowUnique x.low) : LowUnique xk.low := by
  refine StandardProgram.Intake.rec
    (motive := fun _ (x : ReleasingState S E Req Res) _ _ (xk : ReleasingState S E Req Res) _ _ =>
      LowUnique x.low → LowUnique xk.low) ?_ ?_ ?_ hi hu
  · intro _ _ h; exact h
  · intro _ _ _ _ _ _ _ _ _ _ _ hh _ ih h; exact ih (handler_lowUnique hh h)
  · intro _ _ _ _ _ _ _ _ ha _ _ _ _
    obtain ⟨_, _, he⟩ := ha
    cases he

/-- A transition keeps at most one bound per end. -/
theorem transition_lowUnique {Λk : LocalView E C} {xk x' : ReleasingState S E Req Res} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') (hu : LowUnique xk.low) : LowUnique x'.low := by
  rcases ht with ⟨-, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, rfl⟩ |
      ⟨_, _, _, _, _, -, -, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ |
      ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨e, -, -, rfl⟩
  all_goals try exact hu
  exact lowUnique_filter _ hu

end ReleasingToolWitness


/-! ## The Tool contract -/

namespace ReleasingToolWitness

variable {W : ReleasingToolWitness E Msg S Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- After a commit of the history closes a channel, no later commit's view holds an end of it.
    It holds on every Concrete Execution Model run from initial names (`closed_not_held_run`). -/
def ClosedNotHeld (h : List (CommittedExecution E C)) : Prop :=
  ∀ (i j : Nat) ci cj (p : Endpoint E), i < j → h[i]? = some ci → h[j]? = some cj →
    Tool.ClosesChannel ci p → ¬ cj.view.owned p

theorem tool_viewState {cm : CommittedExecution E C} {x : ReleasingState S E Req Res}
    (hx : W.decode cm.view.data = some x) : W.tool.viewState cm = some (toState x) := by
  simp [Tool.viewState, tool, hx]

theorem tool_finalState {cm : CommittedExecution E C} {Λ' : LocalView E C} {x' : ReleasingState S E Req Res}
    (hv : commitFinalView cm = some Λ') (hx : W.decode Λ'.data = some x') : W.tool.finalState cm = some (toState x') := by
  simp [Tool.finalState, tool, hv, hx]

theorem released_iff {d : C} {x : ReleasingState S E Req Res} (hx : W.decode d = some x) (p : Endpoint E) (κ : Nat) :
    W.tool.released d p κ ↔ κ < lowOf p x.low := by
  show κ < W.low d p ↔ _
  rw [W.low_of hx]

theorem finalReleased_iff {cm : CommittedExecution E C} {Λ' : LocalView E C} {x' : ReleasingState S E Req Res}
    (hv : commitFinalView cm = some Λ') (hx : W.decode Λ'.data = some x') (p : Endpoint E) (κ : Nat) :
    W.tool.FinalReleased cm p κ ↔ κ < lowOf p x'.low := by
  constructor
  · rintro ⟨Λ, hΛ, hr⟩
    rw [hv] at hΛ; cases hΛ
    exact (released_iff hx p κ).1 hr
  · intro hr
    exact ⟨Λ', hv, (released_iff hx p κ).2 hr⟩

theorem isIntent_intent (q : Req) : isIntent (some (Tool.Entry.intent q : Tool.Entry Req Res)) = true := rfl

/-- **The Tool contract for the releasing Tool witness**, on a linked history of its commits from a
    state with an empty record and queue, in which no view after a close holds an end of the
    closed channel. -/
theorem satisfies_contract (hrep : W.ProtocolReplies) (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C}
    {x00 : ReleasingState S E Req Res} (h0 : W.decode d0 = some x00) (hR0 : x00.record = []) (hQ0 : x00.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) (hcl : ClosedNotHeld h) : W.tool.Contract h where
  decode := by
    intro cm hcm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, -, -, -, x', Λ', hx, hv', hx', -⟩ := commit_cases hget h0 hR0 hQ0 hl hB hk
    refine ⟨⟨_, tool_viewState hx⟩, fun Λ'' hv => ?_⟩
    rw [hv'] at hv; cases hv
    exact ⟨toState x', by simp [tool, hx']⟩
  monotone := by
    intro k cm st st' hk hv hf cb κ
    obtain ⟨x, Λk, xk, o, x', Λ', hx, hv', hx', hg, -, hrec, hown, hmono, hraise, ht, ho, -⟩ :=
      commit_cases hget h0 hR0 hQ0 hl hB hk
    rw [tool_viewState hx] at hv; cases hv
    rw [tool_finalState hv' hx'] at hf; cases hf
    have hcl' : o = [.close cb.channel] → Tool.ClosesChannel cm cb := fun h1 => ho _ h1 cb rfl
    have hFR := finalReleased_iff hv' hx' cb κ
    have hR := released_iff hx cb κ
    have e0 : recordOf cb κ x.record = recordOf cb κ xk.record := by rw [hrec]
    have hxk : κ < lowOf cb x'.low → κ < lowOf cb xk.low := fun h1 => by
      rcases transition_low ht cb with he | ⟨-, hz⟩
      · rw [he] at h1; exact h1
      · rw [hz] at h1; exact absurd h1 (Nat.not_lt_zero _)
    refine ⟨fun hr => ?_, fun hfr => ?_, fun q r hd => ?_, fun q hi => ?_, fun hn e he => ?_⟩
    · have h2 := Nat.lt_of_lt_of_le (hR.1 hr) (hmono cb)
      rcases transition_low ht cb with he | ⟨hoc, -⟩
      · exact .inl (hFR.2 (by rw [he]; exact h2))
      · exact .inr ⟨k, cm, Nat.le_refl _, hk, hcl' hoc⟩
    · rcases Nat.lt_or_ge κ (lowOf cb x.low) with h3 | h3
      · exact .inl (hR.2 h3)
      · exact .inr (hraise cb κ (hxk (hFR.1 hfr)) h3)
    · change recordOf cb κ x.record = _ at hd
      change recordOf cb κ x'.record = _ ∨ (recordOf cb κ x'.record = none ∧ _)
      rw [e0] at hd
      rcases transition_entry ht cb κ with heq | ⟨_, _, -, hn, -⟩ | ⟨_, _, hi, -, -⟩ | ⟨_, _, -, hlt, hlow, hnone⟩ |
          ⟨hoc, -, hnone⟩
      · exact .inl (heq.trans hd)
      · rw [hd] at hn; cases hn
      · rw [hd] at hi; cases hi
      · exact .inr ⟨hnone, .inl (hFR.2 (by rw [hlow]; exact hlt))⟩
      · exact .inr ⟨hnone, .inr ⟨k, cm, Nat.le_refl _, hk, hcl' hoc⟩⟩
    · change recordOf cb κ x.record = _ at hi
      change recordOf cb κ x'.record = _ ∨ ∃ r, recordOf cb κ x'.record = _
      rw [e0] at hi
      rcases transition_entry ht cb κ with heq | ⟨_, _, -, hn, -⟩ | ⟨_, r', hi', -, hd⟩ | ⟨_, _, hd, -⟩ |
          ⟨-, hii, -⟩
      · exact .inl (heq.trans hi)
      · rw [hi] at hn; cases hn
      · rw [hi] at hi'; cases hi'; exact .inr ⟨r', hd⟩
      · rw [hi] at hd; cases hd
      · rw [hi, isIntent_intent] at hii; cases hii
    · change recordOf cb κ x.record = none at hn
      change recordOf cb κ x'.record = some e at he
      rw [e0] at hn
      rcases transition_entry ht cb κ with heq | ⟨q, rest, hq, -, hlow, hown', hlx, hnew⟩ | ⟨_, _, hi, -, -⟩ |
          ⟨_, _, hd, -⟩ | ⟨-, -, hnone⟩
      · rw [heq, hn] at he; cases he
      · rw [hnew] at he; cases he
        have hle : lowOf cb x'.low ≤ κ := by rw [hlx]; exact hlow
        obtain ⟨ro, hlt, hro, hc, -⟩ := hg.2 cb κ q (by rw [hq]; exact List.mem_cons_self)
        refine ⟨fun i ci hik hi hclose => hcl i k ci cm cb hik hi hk hclose (by rw [← hown]; exact hown'),
          fun hr => absurd (Nat.lt_of_lt_of_le (hR.1 hr) (hmono cb)) (Nat.not_lt.2 hlow),
          fun hfr => absurd (hFR.1 hfr) (Nat.not_lt.2 hle), ro, hro, hc, Nat.le_of_lt_succ hlt⟩
      · rw [hn] at hi; cases hi
      · rw [hn] at hd; cases hd
      · rw [hnone] at he; cases he
  grounded := by
    intro cb mo κ r hw hr
    obtain ⟨d, v, hst, hcnt⟩ := hw
    cases hk : h[mo.step.1]? with
    | none => simp [stepAt, hk] at hst
    | some c =>
    have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
    change W.protocol.reply mo.message = some (κ, .ok r) at hr
    obtain ⟨x, Λk, xk, o, x', Λ', -, hv', hx', hg, -, -, -, -, -, ht, -, hwo⟩ := commit_cases hget h0 hR0 hQ0 hl hB hk
    have hmem := hwo _ _ _ _ hs
    rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩ |
        ⟨p, κ0, q, s', r0, hri, -, rfl, rfl⟩ | ⟨p, κ0, q, r0, hrd, rfl, rfl⟩ | ⟨p, κ0, q, hri, rfl, rfl⟩ |
        ⟨_, _, _, _, -, -, rfl, -⟩ | ⟨e, -, rfl, -⟩
    · cases hmem
    · cases hmem
    · cases hmem
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
      have hm : mo.message = W.okMessage κ0 r0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
      rw [hm, hrep.ok] at hr
      injection hr with hr; injection hr with h1 h2; injection h2 with h2
      subst h1 h2
      obtain ⟨ro, hlt, hro, hc, Λ, hvr, hacc⟩ := hg.1 cb κ0 (.intent q) (recordOf_mem hri)
      exact ⟨ro, q, hro, hc, Nat.le_of_lt_succ hlt, ⟨Λ, hvr, hacc⟩, c, rfl, _, tool_finalState hv' hx',
        recordOf_cons_self _ _ _ _⟩
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
      have hm : mo.message = W.okMessage κ0 r0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
      rw [hm, hrep.ok] at hr
      injection hr with hr; injection hr with h1 h2; injection h2 with h2
      subst h1 h2
      obtain ⟨ro, hlt, hro, hc, Λ, hvr, hacc⟩ := hg.1 cb κ0 (.done q r0) (recordOf_mem hrd)
      exact ⟨ro, q, hro, hc, Nat.le_of_lt_succ hlt, ⟨Λ, hvr, hacc⟩, c, rfl, _, tool_finalState hv' hx', hrd⟩
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
      have hm : mo.message = W.uncertainMessage κ0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
      rw [hm, hrep.uncertain] at hr
      injection hr with hr; injection hr with _ h2; cases h2
    · cases hmem
    · simp at hmem
  introduced := by
    intro cm hcm st st' hv hf cb κ q r hdone hnot
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, Λk, xk, o, x', Λ', hx, hv', hx', -, hst, hrec, -, -, -, ht, -, -⟩ := commit_cases hget h0 hR0 hQ0 hl hB hk
    rw [tool_viewState hx] at hv; cases hv
    rw [tool_finalState hv' hx'] at hf; cases hf
    change recordOf cb κ x'.record = some (.done q r) at hdone
    change ∀ q' r', recordOf cb κ x.record ≠ some (.done q' r') at hnot
    have e0 : recordOf cb κ x.record = recordOf cb κ xk.record := by rw [hrec]
    rw [e0] at hnot
    rcases transition_entry ht cb κ with heq | ⟨_, _, -, -, -, -, -, hnew⟩ | ⟨q', r', hi, hF, hd⟩ |
        ⟨_, _, -, -, -, hnone⟩ | ⟨-, -, hnone⟩
    · rw [heq] at hdone; exact absurd hdone (hnot q r)
    · rw [hnew] at hdone; cases hdone
    · rw [hd] at hdone; cases hdone
      refine ⟨by show W.F x.state q x'.state r; rw [← hst]; exact hF, fun _ => ?_⟩
      change recordOf cb κ x.record = _
      rw [e0]; exact hi
    · rw [hnone] at hdone; cases hdone
    · rw [hnone] at hdone; cases hdone
  uncertain := by
    intro mo cb κ hw hr
    obtain ⟨d, v, hst, hcnt⟩ := hw
    cases hk : h[mo.step.1]? with
    | none => simp [stepAt, hk] at hst
    | some c =>
    have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
    change W.protocol.reply mo.message = some (κ, .uncertain) at hr
    obtain ⟨x, Λk, xk, o, x', Λ', hx, -, -, -, -, hrec, -, -, -, ht, -, hwo⟩ := commit_cases hget h0 hR0 hQ0 hl hB hk
    have hmem := hwo _ _ _ _ hs
    rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩ |
        ⟨p, κ0, q, s', r0, -, -, rfl, rfl⟩ | ⟨p, κ0, q, r0, -, rfl, rfl⟩ | ⟨p, κ0, q, hri, rfl, rfl⟩ |
        ⟨_, _, _, _, -, -, rfl, -⟩ | ⟨e, -, rfl, -⟩
    · cases hmem
    · cases hmem
    · cases hmem
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
      have hm : mo.message = W.okMessage κ0 r0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
      rw [hm, hrep.ok] at hr
      injection hr with hr; injection hr with _ h2; cases h2
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
      have hm : mo.message = W.okMessage κ0 r0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
      rw [hm, hrep.ok] at hr
      injection hr with hr; injection hr with _ h2; cases h2
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmem
      have hm : mo.message = W.uncertainMessage κ0 := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
      rw [hm, hrep.uncertain] at hr
      injection hr with hr; injection hr with h1 _
      subst h1
      exact ⟨c, toState x, q, rfl, tool_viewState hx, by change recordOf cb κ0 x.record = _; rw [← hrec]; exact hri⟩
    · cases hmem
    · simp at hmem

end ReleasingToolWitness


/-! ## Validity -/

namespace ReleasingToolWitness

variable {W : ReleasingToolWitness E Msg S Req Res} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- The acceptance policy reads only what a Worker observes (`LocalView.Agree`). -/
def Observable (W : ReleasingToolWitness E Msg S Req Res) : Prop :=
  ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q

/-- The Standard Program Model validity of the releasing Tool witness: the encoding decodes and is typed,
    and the acceptance policy is observable. Recording an intent reads only the view's endpoints; the
    transitions spawn nothing and read nothing. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : W.Observable) : (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' ⟨p, μ, rfl, h | ⟨κ, q, hc, ha, hx⟩ | h⟩
    · exact ⟨p, μ, rfl, .inl h⟩
    · exact ⟨p, μ, rfl, .inr (.inl ⟨κ, q, hc, hobs _ _ hA _ _ ha, hx⟩)⟩
    · exact ⟨p, μ, rfl, .inr (.inr h)⟩
  t_agree := by
    rintro Λ1 Λ2 hA x o x' (h | ⟨p, κ, q, rest, hq, hn, hlow, hown, ho, hx⟩ | h)
    · exact .inl h
    · exact .inr (.inl ⟨p, κ, q, rest, hq, hn, hlow, (hA.owned p).1 hown, ho, hx⟩)
    · exact .inr (.inr h)
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v e σ (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, -, -, -, rfl⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ | ⟨_, -, rfl, -⟩) hs
    · exact absurd hs List.not_mem_nil
    · exact absurd hs List.not_mem_nil
    all_goals simp [ToolWitness.replySteps] at hs
  no_read := by
    rintro Λ x o x' p u v (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, -, -, -, rfl⟩ |
      ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ | ⟨_, -, rfl, -⟩) hs
    · exact absurd hs List.not_mem_nil
    · exact absurd hs List.not_mem_nil
    all_goals simp [ToolWitness.replySteps] at hs

end ReleasingToolWitness


end Witness

end Entelia.SEL
