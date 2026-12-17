/-
  Entelia-SEL — Witness: the record of a service that honours releases and reclaims closed ends
  (`spec/sel.md`: the Tool contract)

  The part that the reclaiming User Interaction and Workspace witnesses have in common with the
  releasing Tool witness: a record, one release bound per end and a queue of accepted calls
  (`ReleasingState`). It adds no contract and no program.

  * `commit_parts`, `commit_invariant`: a commit of a Standard Program is an intake, at most one
    transition and Computes, or ends the executor; an invariant kept by these parts holds at every
    commit of a linked history.
  * `HandlerEffect`, `TransitionEffect`: what one handler and one transition may do to the record.
    A handler queues a call, raises a bound or completes an intent; a transition records the head
    of the queue, completes an intent, removes a released result, or closes a channel none of
    whose ends has an intent and drops its ends' entries and bounds.
  * `Implements`, `Implements.contract`: the Tool contract for every program with these effects. A
    result completed in the intake of a commit is not removed by the same commit: its intent would
    otherwise disappear in one commit, which record retention excludes.
-/

import Entelia.SEL.Witness.ReleasingTool

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.TypedProgram Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-! ## The commits of a Standard Program -/

section Programs

variable {I : Instance E (MessageMultiset Msg)} {τ : I.T} {P : StandardProgram I τ}

/-- A relation on states kept by every handler is kept by an intake. -/
theorem intake_relation {R : P.X → P.X → Prop} (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hH : ∀ Λ x e x', P.H Λ x e x' → R x x') {Λ : LocalView E C} {x : P.X} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : P.X} {evs : List (IncomingEvent E C P.Input)} (hi : P.Intake Λ x wi Λk xk evs) : R x xk := by
  induction hi with
  | nil => exact hrefl _
  | channel _ hh _ ih => exact htrans _ _ _ (hH _ _ _ _ hh) ih
  | external _ hh _ ih => exact htrans _ _ _ (hH _ _ _ _ hh) ih

/-- An intake has only reads and Computes. -/
theorem intake_reads {Λ : LocalView E C} {x : P.X} {wi : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
    {evs : List (IncomingEvent E C P.Input)} (hi : P.Intake Λ x wi Λk xk evs) :
    ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d := by
  induction hi with
  | nil => intro s hs; exact absurd hs List.not_mem_nil
  | @channel _ _ _ p u m _ _ _ _ _ _ _ ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inl ⟨p, u, m, rfl⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr ⟨_, rfl⟩
    · exact ih s hs
  | external _ _ _ ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr ⟨_, rfl⟩
    · exact ih s hs

/-- An intake keeps the endpoints of the view. -/
theorem intake_owned {Λ : LocalView E C} {x : P.X} {wi : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
    {evs : List (IncomingEvent E C P.Input)} (hi : P.Intake Λ x wi Λk xk evs) : Λk.owned = Λ.owned := by
  induction hi with
  | nil => rfl
  | channel _ _ _ ih => exact ih
  | external _ _ _ ih => exact ih

/-- The parts of a commit that does not end the executor: an intake from the decoded state `x` to
    `xk`, no transition or one to `x'`, and Computes; the data at its end decode to `x'`. An empty
    commit has empty parts. -/
structure CommitParts (P : StandardProgram I τ) (c : CommittedExecution E C) (x : P.X) (wi : List (LocalStep E C))
    (Λk : LocalView E C) (xk : P.X) (evs : List (IncomingEvent E C P.Input)) (o d : List (LocalStep E C)) (x' : P.X) :
    Prop where
  intake : P.Intake c.view x wi Λk xk evs
  transition : (o = [] ∧ x' = xk) ∨ P.T Λk xk o x'
  steps : c.steps = wi ++ (o ++ d)
  computes : ∀ s ∈ d, ∃ d', s = LocalStep.compute d'
  final : ∃ Λ', commitFinalView c = some Λ' ∧ P.dec Λ'.data = some x'

/-- A commit that ends the executor: an intake, then a transition ending with `terminate`. -/
def CommitEnds (P : StandardProgram I τ) (c : CommittedExecution E C) (x : P.X) : Prop :=
  commitFinalView c = none ∧ ∃ wi Λk xk evs o x', P.Intake c.view x wi Λk xk evs ∧ P.T Λk xk o x' ∧
    LocalStep.terminate ∈ o ∧ c.steps = wi ++ o

theorem viewAfterSteps_terminate : ∀ {w : List (LocalStep E C)} (Λ : LocalView E C),
    viewAfterSteps Λ (w ++ [.terminate]) = none
  | [], _ => rfl
  | s :: w, Λ => by
    show (applyLocalStep Λ s).bind _ = none
    cases applyLocalStep Λ s with
    | none => rfl
    | some Λ' => exact viewAfterSteps_terminate (w := w) Λ'

/-- Every commit of a Standard Program has parts, or ends the executor. -/
theorem commit_parts (hdec : ∀ x, P.dec (P.enc x) = some x) {c : CommittedExecution E C}
    (hB : P.Translation c.view c.steps) :
    ∃ x, P.dec c.view.data = some x ∧ ((∃ wi Λk xk evs o d x', CommitParts P c x wi Λk xk evs o d x') ∨ CommitEnds P c x) := by
  obtain ⟨x, hx, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · exact ⟨x, hx, .inl ⟨[], c.view, x, [], [], [], x, .nil _ _, .inl ⟨rfl, rfl⟩, h0, fun _ h => absurd h List.not_mem_nil,
      c.view, by show viewAfterSteps c.view c.steps = _; rw [h0]; rfl, hx⟩⟩
  have ht' : (o = [] ∧ x' = xk) ∨ P.T Λk xk o x' := by
    rcases ht with ⟨h1, h2, _⟩ | ht
    · exact .inl ⟨h1, h2⟩
    · exact .inr ht
  rcases hf with ⟨rfl, hnt⟩ | ⟨rfl, o', ho⟩
  · have hr : ∃ Λ', r = some Λ' := by
      cases r with
      | some Λ' => exact ⟨Λ', rfl⟩
      | none =>
        exfalso
        have hterm := localExecutionPath_none_terminate hl.2
        rw [hw] at hterm
        rcases List.mem_append.1 hterm with hterm | hterm
        · rcases List.mem_append.1 hterm with hterm | hterm
          · rcases intake_reads hi _ hterm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
          · exact hnt hterm
        · simp at hterm
    obtain ⟨Λ', rfl⟩ := hr
    refine ⟨x, hx, .inl ⟨wi, Λk, xk, evs, o, [.compute (P.enc x')], x', hi, ht', by rw [hw, List.append_assoc],
      fun s hs => ⟨_, List.mem_singleton.1 hs⟩, Λ', localExecutionPath_viewAfterSteps hl.2, ?_⟩⟩
    have hd : Λ'.data = P.enc x' := by rw [CEM.localExecution_data (hw ▸ hl), lpriv_append_compute]
    rw [hd]; exact hdec x'
  · subst ho
    refine ⟨x, hx, .inr ⟨?_, wi, Λk, xk, evs, o' ++ [.terminate], x', hi, ?_,
      List.mem_append_right _ (List.mem_singleton_self _), by rw [hw, List.append_nil]⟩⟩
    · show viewAfterSteps c.view c.steps = none
      rw [hw, List.append_nil, ← List.append_assoc]; exact viewAfterSteps_terminate _
    · rcases ht' with ⟨h, -⟩ | h
      · simp at h
      · exact h

/-- An invariant of the number of commits and the state, kept by every commit of `P` that does not
    end the executor, holds at the start of every commit of a history linked from creation data. -/
theorem commit_invariant (hdec : ∀ x, P.dec (P.enc x) = some x) {Inv : Nat → P.X → Prop} {d0 : C} {x00 : P.X}
    (h0 : P.dec d0 = some x00) (hbase : Inv 0 x00) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, P.Translation c.view c.steps)
    (hstep : ∀ (k : Nat) c, h[k]? = some c → ∀ x wi Λk xk evs o d x', CommitParts P c x wi Λk xk evs o d x' →
      Inv k x → Inv (k + 1) x') :
    ∀ (k : Nat) c, h[k]? = some c → ∃ x, P.dec c.view.data = some x ∧ Inv k x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨x00, hd ▸ h0, hbase⟩
  | succ k ih =>
    intro c' hc'
    obtain ⟨c, hc⟩ := getElem?_of_le hc' (Nat.le_succ k)
    obtain ⟨x, hx, hinv⟩ := ih c hc
    have hfin := hnext k c c' hc hc'
    obtain ⟨x0, hx0, ⟨wi, Λk, xk, evs, o, d, x', hp⟩ | ⟨hn, -⟩⟩ := commit_parts hdec (hB c (List.mem_of_getElem? hc))
    · rw [hx] at hx0; cases hx0
      obtain ⟨Λ', hv, hx'⟩ := hp.final
      rw [hv] at hfin; injection hfin with hd
      have hd : Λ'.data = c'.view.data := hd
      exact ⟨x', by rw [← hd]; exact hx', hstep k c hc x wi Λk xk evs o d x' hp hinv⟩
    · rw [hn] at hfin; cases hfin

end Programs

/-! ## Effects on the record -/

namespace ReleasingToolWitness

variable {S Req Res : Type} (W : ReleasingToolWitness E Msg S Req Res)

/-- What a handler does to the record of `x`: each entry is kept, or an intent completed; the
    queue is kept, or an accepted call read by this event is appended; the bounds are kept, or the
    bound of the end read is raised by a release. -/
structure HandlerEffect {In : Type} (Λ : LocalView E C) (x : ReleasingState S E Req Res) (e : IncomingEvent E C In)
    (x' : ReleasingState S E Req Res) : Prop where
  entry : ∀ cb κ, recordOf cb κ x'.record = recordOf cb κ x.record ∨
    ∃ q r, recordOf cb κ x.record = some (.intent q) ∧ recordOf cb κ x'.record = some (.done q r)
  members : ∀ p κ t, (p, κ, t) ∈ x'.record → (p, κ, t) ∈ x.record ∨
    ∃ q r, t = .done q r ∧ (p, κ, .intent q) ∈ x.record
  queue : x'.queue = x.queue ∨ ∃ p μ κ q, e = .channel p (MessageMultiset.single μ) ∧
    W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧ x'.queue = x.queue ++ [(p, κ, q)]
  low : x'.low = x.low ∨ ∃ p μ n, e = .channel p (MessageMultiset.single μ) ∧ W.releaseBelow μ = some n ∧
    x'.low = setLow p (max (lowOf p x.low) n) x.low

/-- A handler that keeps the record, the queue and the bounds. -/
theorem HandlerEffect.keep {In : Type} {Λ : LocalView E C} {x x' : ReleasingState S E Req Res} {e : IncomingEvent E C In}
    (h1 : x'.record = x.record) (h2 : x'.queue = x.queue) (h3 : x'.low = x.low) : W.HandlerEffect Λ x e x' :=
  ⟨fun _ _ => .inl (by rw [h1]), fun _ _ _ h => .inl (h1 ▸ h), .inl h2, .inl h3⟩

/-- What the intake `wi` of a commit does to the record. -/
structure IntakeEffect (Λ : LocalView E C) (x : ReleasingState S E Req Res) (wi : List (LocalStep E C))
    (xk : ReleasingState S E Req Res) : Prop where
  entry : ∀ cb κ, recordOf cb κ xk.record = recordOf cb κ x.record ∨
    ∃ q r, recordOf cb κ x.record = some (.intent q) ∧ recordOf cb κ xk.record = some (.done q r)
  members : ∀ p κ t, (p, κ, t) ∈ xk.record → (p, κ, t) ∈ x.record ∨
    ∃ q r, t = .done q r ∧ (p, κ, .intent q) ∈ x.record
  queue : ∃ new, xk.queue = x.queue ++ new ∧ ∀ it ∈ new, ∃ (i : Nat), ∃ u μ Λr, i < wi.length ∧
    wi[i]? = some (.read it.1 u (MessageMultiset.single μ)) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧
    W.protocol.call μ = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2
  mono : ∀ p, lowOf p x.low ≤ lowOf p xk.low
  raise : ∀ p κ, κ < lowOf p xk.low → lowOf p x.low ≤ κ → ∃ (i : Nat), ∃ u μ n, i < wi.length ∧
    wi[i]? = some (.read p u (MessageMultiset.single μ)) ∧ W.releaseBelow μ = some n ∧ κ < n

variable {W}

/-- A handler's effect before the effect of the rest of the intake. -/
theorem HandlerEffect.cons {In : Type} {Λ Λ1 : LocalView E C} {x x1 xk : ReleasingState S E Req Res}
    {e : IncomingEvent E C In} {pre w : List (LocalStep E C)} (H : W.HandlerEffect Λ x e x1)
    (hpre : ∀ p μ, e = .channel p (MessageMultiset.single μ) →
      0 < pre.length ∧ ∃ u, (pre ++ w)[0]? = some (.read p u (MessageMultiset.single μ)))
    (hview : ∀ i, viewAfterSteps Λ ((pre ++ w).take (pre.length + i)) = viewAfterSteps Λ1 (w.take i))
    (F : W.IntakeEffect Λ1 x1 w xk) : W.IntakeEffect Λ x (pre ++ w) xk where
  entry cb κ := by
    rcases F.entry cb κ with h | ⟨q, r, h1, h2⟩ <;> rcases H.entry cb κ with g | ⟨q', r', g1, g2⟩
    · exact .inl (h.trans g)
    · exact .inr ⟨q', r', g1, h.trans g2⟩
    · exact .inr ⟨q, r, g ▸ h1, h2⟩
    · rw [g2] at h1; cases h1
  members p κ t ht := by
    rcases F.members p κ t ht with h | ⟨q, r, rfl, h⟩
    · exact H.members p κ t h
    · rcases H.members p κ _ h with h | ⟨_, _, h, -⟩
      · exact .inr ⟨q, r, rfl, h⟩
      · cases h
  queue := by
    obtain ⟨new, hq, hnew⟩ := F.queue
    have shift : ∀ it ∈ new, ∃ (i : Nat), ∃ u μ Λr, i < (pre ++ w).length ∧
        (pre ++ w)[i]? = some (.read it.1 u (MessageMultiset.single μ)) ∧ viewAfterSteps Λ ((pre ++ w).take i) = some Λr ∧
        W.protocol.call μ = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2 := by
      intro it hit
      obtain ⟨i, u, μ, Λr, hlt, hi, hv, hc, ha⟩ := hnew it hit
      refine ⟨pre.length + i, u, μ, Λr, by simp only [List.length_append]; omega, ?_, by rw [hview]; exact hv, hc, ha⟩
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
    rcases H.queue with h | ⟨p, μ, κ, q, he, hc, ha, h⟩
    · exact ⟨new, by rw [hq, h], shift⟩
    · refine ⟨(p, κ, q) :: new, by rw [hq, h, List.append_assoc]; rfl, fun it hit => ?_⟩
      rcases List.mem_cons.1 hit with rfl | hit
      · obtain ⟨hlt, u, hu⟩ := hpre p μ he
        exact ⟨0, u, μ, Λ, by simp only [List.length_append]; omega, hu, rfl, hc, ha⟩
      · exact shift it hit
  mono p := by
    refine Nat.le_trans ?_ (F.mono p)
    rcases H.low with h | ⟨p', μ, n, -, -, h⟩
    · rw [h]; exact Nat.le_refl _
    · rw [h, lowOf_setLow]
      by_cases hp : p' = p
      · subst hp; simp only [↓reduceIte]; exact Nat.le_max_left _ _
      · simp only [hp, ↓reduceIte]; exact Nat.le_refl _
  raise p κ hlt hle := by
    rcases Nat.lt_or_ge κ (lowOf p x1.low) with h0 | h0
    · rcases H.low with h | ⟨p', μ, n, he, hn, h⟩
      · rw [h] at h0; exact absurd h0 (Nat.not_lt.2 hle)
      · rw [h, lowOf_setLow] at h0
        by_cases hp : p' = p
        · subst hp
          simp only [↓reduceIte] at h0
          obtain ⟨hl, u, hu⟩ := hpre p' μ he
          exact ⟨0, u, μ, n, by simp only [List.length_append]; omega, hu, hn, lt_of_lt_max h0 hle⟩
        · simp only [hp, ↓reduceIte] at h0
          exact absurd h0 (Nat.not_lt.2 hle)
    · obtain ⟨i, u, μ, n, hl, hi, hr, hn⟩ := F.raise p κ hlt h0
      refine ⟨pre.length + i, u, μ, n, by simp only [List.length_append]; omega, ?_, hr, hn⟩
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi

theorem IntakeEffect.nil (Λ : LocalView E C) (x : ReleasingState S E Req Res) : W.IntakeEffect Λ x [] x where
  entry _ _ := .inl rfl
  members _ _ _ h := .inl h
  queue := ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩
  mono _ := Nat.le_refl _
  raise _ _ h1 h2 := absurd h1 (Nat.not_lt.2 h2)

/-- The intake of a program whose handlers have an effect on its record `π x`. -/
theorem intake_effect {I : Instance E (MessageMultiset Msg)} {τ : I.T} {P : StandardProgram I τ}
    {π : P.X → ReleasingState S E Req Res} (hH : ∀ Λ x e x', P.H Λ x e x' → W.HandlerEffect Λ (π x) e (π x'))
    {Λ : LocalView E C} {x : P.X} {wi : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
    {evs : List (IncomingEvent E C P.Input)} (hi : P.Intake Λ x wi Λk xk evs) : W.IntakeEffect Λ (π x) wi (π xk) := by
  induction hi with
  | nil => exact IntakeEffect.nil _ _
  | @channel Λ x x1 p u m w _ _ _ _ hh _ ih =>
    refine HandlerEffect.cons (pre := [.read p u m, .compute (P.enc x1)]) (hH _ _ _ _ hh) (fun p' μ he => ?_) (fun i => ?_) ih
    · cases he; exact ⟨Nat.zero_lt_succ _, u, rfl⟩
    · show viewAfterSteps Λ (([LocalStep.read p u m, LocalStep.compute (P.enc x1)] ++ w).take (2 + i)) = _
      rw [show 2 + i = i + 1 + 1 by omega]; rfl
  | @external Λ x x1 i w _ _ _ _ hh _ ih =>
    refine HandlerEffect.cons (pre := [.compute (P.enc x1)]) (hH _ _ _ _ hh) (fun p' μ he => by cases he) (fun j => ?_) ih
    show viewAfterSteps Λ (([LocalStep.compute (P.enc x1)] ++ w).take (1 + j)) = _
    rw [show 1 + j = j + 1 by omega]; rfl

variable (W)

/-- What a transition (or none) does to one entry of the record: it keeps it; records the head of
    the queue, through an end the view holds and with an unreleased key; completes an intent with a
    result of `𝓕_T`; removes a released result; or closes the end's channel and removes a
    result. -/
def EntryEffect (Λk : LocalView E C) (xk : ReleasingState S E Req Res) (o : List (LocalStep E C))
    (x' : ReleasingState S E Req Res) (cb : Endpoint E) (κ : Nat) : Prop :=
  recordOf cb κ x'.record = recordOf cb κ xk.record ∨
  (∃ q rest, xk.queue = (cb, κ, q) :: rest ∧ recordOf cb κ xk.record = none ∧ lowOf cb xk.low ≤ κ ∧
    Λk.owned cb ∧ x'.low = xk.low ∧ recordOf cb κ x'.record = some (.intent q)) ∨
  (∃ q r, recordOf cb κ xk.record = some (.intent q) ∧ W.F xk.state q x'.state r ∧
    recordOf cb κ x'.record = some (.done q r)) ∨
  (∃ q r, recordOf cb κ xk.record = some (.done q r) ∧ κ < lowOf cb xk.low ∧ x'.low = xk.low ∧
    recordOf cb κ x'.record = none) ∨
  (o = [.close cb.channel] ∧ isIntent (recordOf cb κ xk.record) = false ∧ recordOf cb κ x'.record = none)

/-- What a transition (or none) does to the record. It writes replies with recorded results,
    `uncertain` for an intent, and messages that are no reply. -/
structure TransitionEffect (Λk : LocalView E C) (xk : ReleasingState S E Req Res) (o : List (LocalStep E C))
    (x' : ReleasingState S E Req Res) : Prop where
  entry : ∀ cb κ, W.EntryEffect Λk xk o x' cb κ
  low : ∀ p, lowOf p x'.low = lowOf p xk.low ∨ (o = [.close p.channel] ∧ lowOf p x'.low = 0)
  members : ∀ p κ t, (p, κ, t) ∈ x'.record → (p, κ, t) ∈ xk.record ∨
    (∃ q r, t = .done q r ∧ (p, κ, .intent q) ∈ xk.record) ∨ ∃ q, t = .intent q ∧ (p, κ, q) ∈ xk.queue
  queue : ∀ it ∈ x'.queue, it ∈ xk.queue
  writes : ∀ cb d v, LocalStep.write cb d v ∈ o → ∃ μ, v = MessageMultiset.single μ ∧
    ((∃ κ q r, recordOf cb κ x'.record = some (.done q r) ∧ μ = W.okMessage κ r) ∨
     (∃ κ q, recordOf cb κ xk.record = some (.intent q) ∧ μ = W.uncertainMessage κ) ∨
     W.protocol.reply μ = none)

/-- A transition that keeps the record, the queue's calls and the bounds. -/
theorem TransitionEffect.keep {Λk : LocalView E C} {xk x' : ReleasingState S E Req Res} {o : List (LocalStep E C)}
    (h1 : x'.record = xk.record) (h2 : ∀ it ∈ x'.queue, it ∈ xk.queue) (h3 : x'.low = xk.low)
    (hw : ∀ cb d v, LocalStep.write cb d v ∈ o → ∃ μ, v = MessageMultiset.single μ ∧
      ((∃ κ q r, recordOf cb κ x'.record = some (.done q r) ∧ μ = W.okMessage κ r) ∨
       (∃ κ q, recordOf cb κ xk.record = some (.intent q) ∧ μ = W.uncertainMessage κ) ∨
       W.protocol.reply μ = none)) : W.TransitionEffect Λk xk o x' :=
  ⟨fun _ _ => .inl (by rw [h1]), fun _ => .inl (by rw [h3]), fun _ _ _ h => .inl (h1 ▸ h), h2, hw⟩

/-- Commit `k` of the history has an intake and a transition with these effects, or is empty; and
    it removes no result that its own intake completed. -/
def CommitEffect (h : List (CommittedExecution E C)) (k : Nat) (c : CommittedExecution E C) : Prop :=
  ∃ x xk x' Λk wi o d Λ', W.decode c.view.data = some x ∧ commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x' ∧
    W.Grounded h k x ∧ W.IntakeEffect c.view x wi xk ∧ W.TransitionEffect Λk xk o x' ∧ Λk.owned = c.view.owned ∧
    (∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d) ∧
    (c.steps = wi ++ (o ++ d) ∧ ∀ s ∈ d, ∃ d', s = LocalStep.compute d') ∧
    (∀ cb κ q r, recordOf cb κ x.record = some (.intent q) → recordOf cb κ xk.record = some (.done q r) →
      W.F x.state q x'.state r ∧ recordOf cb κ x'.record ≠ none) ∧ ∀ q s r, W.F xk.state q s r → W.F x.state q s r

variable {W}

/-- The effects of a commit keep the record grounded in accepted reads. -/
theorem grounded_of_effects {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {wi rest o : List (LocalStep E C)} (hw : c.steps = wi ++ rest)
    {x xk x' : ReleasingState S E Req Res} {Λk : LocalView E C} (hF : W.IntakeEffect c.view x wi xk)
    (hT : W.TransitionEffect Λk xk o x') (hg : W.Grounded h k x) : W.Grounded h (k + 1) xk ∧ W.Grounded h (k + 1) x' := by
  have hxk : W.Grounded h (k + 1) xk := by
    refine ⟨fun p κ t hm => ?_, fun p κ q hm => ?_⟩
    · rcases hF.members p κ t hm with h1 | ⟨q, r, rfl, h1⟩
      · exact readAccepted_mono (hg.1 p κ t h1) (Nat.le_succ k)
      · exact readAccepted_mono (hg.1 p κ (.intent q) h1) (Nat.le_succ k)
    · obtain ⟨new, hq, hnew⟩ := hF.queue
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
  refine ⟨hxk, fun p κ t hm => ?_, fun p κ q hm => hxk.2 p κ q (hT.queue _ hm)⟩
  rcases hT.members p κ t hm with h1 | ⟨q, r, rfl, h1⟩ | ⟨q, rfl, h1⟩
  · exact hxk.1 p κ t h1
  · exact hxk.1 p κ (.intent q) h1
  · exact hxk.2 p κ q h1

/-- A commit that ends the executor and writes nothing. -/
def EndEffect (W : ReleasingToolWitness E Msg S Req Res) (c : CommittedExecution E C) : Prop :=
  (∃ x, W.decode c.view.data = some x) ∧ commitFinalView c = none ∧ ∀ p d v, LocalStep.write p d v ∉ c.steps

/-- **The Tool contract from the effects of the commits**, on a history in which no view after a
    close holds an end of the closed channel (`closed_not_held_run`). -/
theorem contract_of_effects (hrep : W.ProtocolReplies) {h : List (CommittedExecution E C)}
    (heff : ∀ (k : Nat) c, h[k]? = some c → W.CommitEffect h k c ∨ W.EndEffect c) (hcl : ClosedNotHeld h) : W.tool.Contract h where
  decode := by
    intro cm hcm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, -, x', -, -, -, -, Λ', hx, hv', hx', -⟩ | ⟨⟨x, hx⟩, hn, -⟩ := heff k cm hk
    rotate_left
    · exact ⟨⟨_, tool_viewState hx⟩, fun Λ'' hv => by rw [hn] at hv; cases hv⟩
    refine ⟨⟨_, tool_viewState hx⟩, fun Λ'' hv => ?_⟩
    rw [hv'] at hv; cases hv
    exact ⟨toState x', by simp [tool, hx']⟩
  monotone := by
    intro k cm st st' hk hv hf cb κ
    obtain ⟨x, xk, x', Λk, wi, o, d, Λ', hx, hv', hx', hg, hF, hT, hown, hwi, ⟨hw, -⟩, hdone, hst⟩ | ⟨-, hn, -⟩ := heff k cm hk
    rotate_left
    · exact absurd hf (by simp [Tool.finalState, hn])
    obtain ⟨hgk, -⟩ := grounded_of_effects hk hw hF hT hg
    rw [tool_viewState hx] at hv; cases hv
    rw [tool_finalState hv' hx'] at hf; cases hf
    have hclose : o = [.close cb.channel] → Tool.ClosesChannel cm cb := fun ho => by
      refine ⟨wi.length, by rw [hw, ho]; simp, fun j hj => ?_⟩
      rw [hw, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
      rcases hwi _ (List.getElem_mem hj) with ⟨p, u, v, he⟩ | ⟨d, he⟩ <;> rw [he] <;>
        exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
    have hFR := finalReleased_iff hv' hx' cb κ
    have hR := released_iff hx cb κ
    have hxk : κ < lowOf cb x'.low → κ < lowOf cb xk.low := fun h1 => by
      rcases hT.low cb with he | ⟨-, hz⟩
      · rw [he] at h1; exact h1
      · rw [hz] at h1; exact absurd h1 (Nat.not_lt_zero _)
    refine ⟨fun hr => ?_, fun hfr => ?_, fun q r hd => ?_, fun q hi => ?_, fun hn e he => ?_⟩
    · have h2 := Nat.lt_of_lt_of_le (hR.1 hr) (hF.mono cb)
      rcases hT.low cb with he | ⟨hoc, -⟩
      · exact .inl (hFR.2 (by rw [he]; exact h2))
      · exact .inr ⟨k, cm, Nat.le_refl _, hk, hclose hoc⟩
    · rcases Nat.lt_or_ge κ (lowOf cb x.low) with h3 | h3
      · exact .inl (hR.2 h3)
      · obtain ⟨i, u, μ, n, hlt, hri, hr, hn⟩ := hF.raise cb κ (hxk (hFR.1 hfr)) h3
        refine .inr ⟨⟨(k, i), μ, 0⟩, ⟨u, MessageMultiset.single μ, ?_, ?_⟩, ⟨n, hr, hn⟩, rfl⟩
        · simp only [stepAt, hk, Option.bind_some, hw]
          rw [List.getElem?_append_left hlt]; exact hri
        · show 0 < MessageMultiset.count μ (MessageMultiset.single μ)
          rw [count_single_self]; exact Nat.one_pos
    · change recordOf cb κ x.record = _ at hd
      change recordOf cb κ x'.record = _ ∨ (recordOf cb κ x'.record = none ∧ _)
      have hdk : recordOf cb κ xk.record = some (.done q r) := by
        rcases hF.entry cb κ with h | ⟨_, _, h, -⟩
        · exact h.trans hd
        · rw [hd] at h; cases h
      rcases hT.entry cb κ with heq | ⟨_, _, -, hn, -⟩ | ⟨_, _, hi, -, -⟩ | ⟨_, _, -, hlt, hlow, hnone⟩ |
          ⟨hoc, -, hnone⟩
      · exact .inl (heq.trans hdk)
      · rw [hdk] at hn; cases hn
      · rw [hdk] at hi; cases hi
      · exact .inr ⟨hnone, .inl (hFR.2 (by rw [hlow]; exact hlt))⟩
      · exact .inr ⟨hnone, .inr ⟨k, cm, Nat.le_refl _, hk, hclose hoc⟩⟩
    · change recordOf cb κ x.record = _ at hi
      change recordOf cb κ x'.record = _ ∨ ∃ r, recordOf cb κ x'.record = _
      rcases hF.entry cb κ with h | ⟨q', r', h1, h2⟩
      · have hik : recordOf cb κ xk.record = some (.intent q) := h.trans hi
        rcases hT.entry cb κ with heq | ⟨_, _, -, hn, -⟩ | ⟨_, r', hi', -, hd⟩ | ⟨_, _, hd, -⟩ | ⟨-, hii, -⟩
        · exact .inl (heq.trans hik)
        · rw [hik] at hn; cases hn
        · rw [hik] at hi'; cases hi'; exact .inr ⟨r', hd⟩
        · rw [hik] at hd; cases hd
        · rw [hik, isIntent_intent] at hii; cases hii
      · rw [hi] at h1; cases h1
        have hne := (hdone cb κ q r' hi h2).2
        rcases hT.entry cb κ with heq | ⟨_, _, -, hn, -⟩ | ⟨_, _, hi', -, -⟩ | ⟨_, _, -, -, -, hnone⟩ | ⟨-, -, hnone⟩
        · exact .inr ⟨r', heq.trans h2⟩
        · rw [h2] at hn; cases hn
        · rw [h2] at hi'; cases hi'
        · exact absurd hnone hne
        · exact absurd hnone hne
    · change recordOf cb κ x.record = none at hn
      change recordOf cb κ x'.record = some e at he
      have hnk : recordOf cb κ xk.record = none := by
        rcases hF.entry cb κ with h | ⟨_, _, h, -⟩
        · exact h.trans hn
        · rw [hn] at h; cases h
      rcases hT.entry cb κ with heq | ⟨q, rest, hq, -, hlow, hown', hlx, hnew⟩ | ⟨_, _, hi, -, -⟩ |
          ⟨_, _, hd, -⟩ | ⟨-, -, hnone⟩
      · rw [heq, hnk] at he; cases he
      · rw [hnew] at he; cases he
        obtain ⟨ro, hlt, hro, hc, -⟩ := hgk.2 cb κ q (by rw [hq]; exact List.mem_cons_self)
        exact ⟨fun i ci hik hi hclose => hcl i k ci cm cb hik hi hk hclose (by rw [← hown]; exact hown'),
          fun hr => absurd (Nat.lt_of_lt_of_le (hR.1 hr) (hF.mono cb)) (Nat.not_lt.2 hlow),
          fun hfr => absurd (hFR.1 hfr) (Nat.not_lt.2 (by rw [hlx]; exact hlow)), ro, hro, hc, Nat.le_of_lt_succ hlt⟩
      · rw [hnk] at hi; cases hi
      · rw [hnk] at hd; cases hd
      · rw [hnone] at he; cases he
  grounded := by
    intro cb mo κ r hw hr
    obtain ⟨d0, v, hs, hcnt⟩ := hw
    cases hk : h[mo.step.1]? with
    | none => simp [stepAt, hk] at hs
    | some c =>
    have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d0 v) := by simpa [stepAt, hk] using hs
    obtain ⟨x, xk, x', Λk, wi, o, d, Λ', hx, hv', hx', hg, hF, hT, -, hwi, ⟨hst, hd⟩, -⟩ | ⟨-, -, hnw⟩ := heff _ c hk
    rotate_left
    · exact absurd (List.mem_of_getElem? hs) (hnw _ _ _)
    obtain ⟨-, hg'⟩ := grounded_of_effects hk hst hF hT hg
    obtain ⟨μ, rfl, hcase⟩ := hT.writes cb d0 v (write_in_transition hwi hd (hst ▸ List.mem_of_getElem? hs))
    have hm : mo.message = μ := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
    change W.protocol.reply mo.message = some (κ, .ok r) at hr
    rw [hm] at hr
    rcases hcase with ⟨κ0, q, r0, hd', rfl⟩ | ⟨κ0, q, -, rfl⟩ | hn
    · rw [hrep.ok] at hr; cases hr
      obtain ⟨ro, hlt, hro, hc, Λ, hvr, hacc⟩ := hg'.1 cb _ (.done q _) (recordOf_mem hd')
      exact ⟨ro, q, hro, hc, Nat.le_of_lt_succ hlt, ⟨Λ, hvr, hacc⟩, c, rfl, _, tool_finalState hv' hx', hd'⟩
    · rw [hrep.uncertain] at hr; cases hr
    · rw [hn] at hr; cases hr
  introduced := by
    intro cm hcm st st' hv hf cb κ q r hdone hnot
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x, xk, x', Λk, wi, o, d, Λ', hx, hv', hx', -, hF, hT, -, -, -, hans, hst⟩ | ⟨-, hn, -⟩ := heff k cm hk
    rotate_left
    · exact absurd hf (by simp [Tool.finalState, hn])
    rw [tool_viewState hx] at hv; cases hv
    rw [tool_finalState hv' hx'] at hf; cases hf
    change recordOf cb κ x'.record = some (.done q r) at hdone
    change ∀ q' r', recordOf cb κ x.record ≠ some (.done q' r') at hnot
    show W.F x.state q x'.state r ∧ (_ → recordOf cb κ x.record = some (.intent q))
    rcases hF.entry cb κ with e0 | ⟨q', r', h1, h2⟩
    · rcases hT.entry cb κ with heq | ⟨_, _, -, -, -, -, -, hnew⟩ | ⟨q', r', hi, hFx, hd'⟩ | ⟨_, _, -, -, -, hnone⟩ | ⟨-, -, hnone⟩
      · rw [heq, e0] at hdone; exact absurd hdone (hnot q r)
      · rw [hnew] at hdone; cases hdone
      · rw [hd'] at hdone; cases hdone
        exact ⟨hst _ _ _ hFx, fun _ => e0 ▸ hi⟩
      · rw [hnone] at hdone; cases hdone
      · rw [hnone] at hdone; cases hdone
    · rcases hT.entry cb κ with heq | ⟨_, _, -, hn, -⟩ | ⟨_, _, hi, -, -⟩ | ⟨_, _, -, -, -, hnone⟩ | ⟨-, -, hnone⟩
      · rw [heq, h2] at hdone; cases hdone
        exact ⟨(hans cb κ q r h1 h2).1, fun _ => h1⟩
      · rw [h2] at hn; cases hn
      · rw [h2] at hi; cases hi
      · rw [hnone] at hdone; cases hdone
      · rw [hnone] at hdone; cases hdone
  uncertain := by
    intro mo cb κ hw hr
    obtain ⟨d0, v, hs, hcnt⟩ := hw
    cases hk : h[mo.step.1]? with
    | none => simp [stepAt, hk] at hs
    | some c =>
    have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d0 v) := by simpa [stepAt, hk] using hs
    obtain ⟨x, xk, x', Λk, wi, o, d, Λ', hx, hv', hx', hg, hF, hT, -, hwi, ⟨hst, hd⟩, -⟩ | ⟨-, -, hnw⟩ := heff _ c hk
    rotate_left
    · exact absurd (List.mem_of_getElem? hs) (hnw _ _ _)
    obtain ⟨μ, rfl, hcase⟩ := hT.writes cb d0 v (write_in_transition hwi hd (hst ▸ List.mem_of_getElem? hs))
    have hm : mo.message = μ := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
    change W.protocol.reply mo.message = some (κ, .uncertain) at hr
    rw [hm] at hr
    rcases hcase with ⟨κ0, q, r0, -, rfl⟩ | ⟨κ0, q, hi, rfl⟩ | hn
    · rw [hrep.ok] at hr; cases hr
    · rw [hrep.uncertain] at hr; cases hr
      refine ⟨c, toState x, q, rfl, tool_viewState hx, ?_⟩
      show recordOf cb κ x.record = _
      rcases hF.entry cb κ with e0 | ⟨_, _, -, h2⟩
      · exact e0 ▸ hi
      · rw [hi] at h2; cases h2
    · rw [hn] at hr; cases hr
where
  write_in_transition {wi o d : List (LocalStep E C)} {cb : Endpoint E} {d0 v : C}
      (hwi : ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d)
      (hd : ∀ s ∈ d, ∃ d', s = LocalStep.compute d') (hm : LocalStep.write cb d0 v ∈ wi ++ (o ++ d)) :
      LocalStep.write cb d0 v ∈ o := by
    rcases List.mem_append.1 hm with hm | hm
    · rcases hwi _ hm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
    · rcases List.mem_append.1 hm with hm | hm
      · exact hm
      · obtain ⟨_, h⟩ := hd _ hm; cases h

/-! ## The Tool contract for a program -/

/-- A program over the record `π x`: every handler and transition has its effect on the record; a
    result that an intake completed is in `𝓕_T` from the commit's view and is not removed in the same
    commit; and a transition that ends the executor writes nothing. -/
structure Implements (W : ReleasingToolWitness E Msg S Req Res) {I : Instance E (MessageMultiset Msg)} {τ : I.T}
    (P : StandardProgram I τ) (π : P.X → ReleasingState S E Req Res) : Prop where
  dec_enc : ∀ x, P.dec (P.enc x) = some x
  decode : ∀ d, W.decode d = (P.dec d).map π
  handler : ∀ Λ x e x', P.H Λ x e x' → W.HandlerEffect Λ (π x) e (π x')
  transition : ∀ Λ x o x', P.T Λ x o x' → W.TransitionEffect Λ (π x) o (π x')
  external : ∀ Λ x wi Λk xk evs, P.Intake Λ x wi Λk xk evs → ∀ q s r, W.F (π xk).state q s r → W.F (π x).state q s r
  completed : ∀ Λ x wi Λk xk evs o x', P.Intake Λ x wi Λk xk evs → ((o = [] ∧ x' = xk) ∨ P.T Λk xk o x') →
    ∀ cb κ q r, recordOf cb κ (π x).record = some (.intent q) → recordOf cb κ (π xk).record = some (.done q r) →
      W.F (π x).state q (π x').state r ∧ recordOf cb κ (π x').record ≠ none
  ending : ∀ Λ x o x', P.T Λ x o x' → LocalStep.terminate ∈ o → ∀ p d v, LocalStep.write p d v ∉ o

section Program

variable {I : Instance E (MessageMultiset Msg)} {τ : I.T} {P : StandardProgram I τ}
  {π : P.X → ReleasingState S E Req Res}

/-- The effect of no transition or one. -/
theorem Implements.step (hP : W.Implements P π) {Λk : LocalView E C} {xk x' : P.X} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ P.T Λk xk o x') : W.TransitionEffect Λk (π xk) o (π x') := by
  rcases ht with ⟨rfl, rfl⟩ | ht
  · exact TransitionEffect.keep W rfl (fun _ h => h) rfl (fun _ _ _ h => absurd h List.not_mem_nil)
  · exact hP.transition _ _ _ _ ht

/-- The record of an implementation is grounded in accepted reads at every commit of a linked history
    from an empty record and queue. -/
theorem Implements.grounded (hP : W.Implements P π) {d0 : C} {x00 : P.X} (h0 : P.dec d0 = some x00)
    (hR0 : (π x00).record = []) (hQ0 : (π x00).queue = []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, P.Translation c.view c.steps) {k : Nat} {c : CommittedExecution E C} (hk : h[k]? = some c) {x : P.X}
    (hx : P.dec c.view.data = some x) : W.Grounded h k (π x) := by
  obtain ⟨y, hy, hg⟩ := commit_invariant (P := P) hP.dec_enc (Inv := fun k x => W.Grounded h k (π x)) h0
    ⟨fun p κ t hm => by rw [hR0] at hm; exact absurd hm List.not_mem_nil,
      fun p κ q hm => by rw [hQ0] at hm; exact absurd hm List.not_mem_nil⟩ hl hB
    (fun k c hk x wi Λk xk evs o d x' hp hg =>
      (grounded_of_effects hk hp.steps (intake_effect hP.handler hp.intake) (hP.step hp.transition) hg).2) k c hk
  rw [hx] at hy; cases hy
  exact hg

/-- **The Tool contract for an implementation**, on a linked history from an empty record and queue
    in which no view after a close holds an end of the closed channel. -/
theorem Implements.contract (hP : W.Implements P π) (hrep : W.ProtocolReplies) {d0 : C} {x00 : P.X}
    (h0 : P.dec d0 = some x00) (hR0 : (π x00).record = []) (hQ0 : (π x00).queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h) (hB : ∀ c ∈ h, P.Translation c.view c.steps)
    (hcl : ClosedNotHeld h) : W.tool.Contract h := by
  refine contract_of_effects hrep (fun k c hk => ?_) hcl
  obtain ⟨x, hx, ⟨wi, Λk, xk, evs, o, d, x', hp⟩ | ⟨hn, wi, Λk, xk, evs, o, x', hi, ht, hterm, hw⟩⟩ :=
    commit_parts hP.dec_enc (hB c (List.mem_of_getElem? hk))
  · obtain ⟨Λ', hv, hx'⟩ := hp.final
    exact .inl ⟨π x, π xk, π x', Λk, wi, o, d, Λ', by rw [hP.decode, hx]; rfl, hv, by rw [hP.decode, hx']; rfl,
      hP.grounded h0 hR0 hQ0 hl hB hk hx, intake_effect hP.handler hp.intake, hP.step hp.transition,
      intake_owned hp.intake, intake_reads hp.intake, ⟨hp.steps, hp.computes⟩,
      hP.completed _ _ _ _ _ _ _ _ hp.intake hp.transition, hP.external _ _ _ _ _ _ hp.intake⟩
  · refine .inr ⟨⟨π x, by rw [hP.decode, hx]; rfl⟩, hn, fun p d v hm => ?_⟩
    rw [hw] at hm
    rcases List.mem_append.1 hm with hm | hm
    · rcases intake_reads hi _ hm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
    · exact hP.ending _ _ _ _ ht hterm p d v hm

end Program

end ReleasingToolWitness

end Witness

end Entelia.SEL
