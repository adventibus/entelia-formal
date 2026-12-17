/-
  Entelia-SEL — Proofs: a closed channel's ends are not held again (`spec/sel.md`: the Tool contract's
  record retention clause)

  `closed_not_held_run`: on every Concrete Execution Model run from an initial state with initial names, in
  the retained history of any executor at any prefix of the run, no view after a commit that closes
  the channel of `c̄` (`Tool.ClosesChannel`) holds `c̄`. No canonical names are needed: prescribed
  names are a property of every Concrete Execution Model commit's realization.

  `closed_not_allocated`: with canonical names, no later retained commit allocates a channel that an
  earlier one closed.

  * `close_realized_actual` (realization): a `close` of a local name that no earlier step of the
    commit allocates is realized as the close of the same name;
  * `allocated_once_run` (freshness of prescribed names): no name is allocated at two positions of the steps
    of the journal's records. A commit under `(x, n)` allocates `(x, n, 1 + i)` at its step `i`, and a
    held right's number exceeds that of every name the journal allocated under its identity
    (`FreshnessInvariant`); a restore keeps a prefix;
  * the later view's end is live (validity of held views) in the replay of a journal that holds the close (the
    closing commit is retained, so every restore in between kept it). A name live after its
    close is allocated after it; live before it, it is initial or allocated before it. Both
    are excluded: an initial name is never allocated, and no name is allocated twice.
-/

import Entelia.SEL.Proofs.CapabilityFlow
import Entelia.SEL.Proofs.RunOrder
import Entelia.SEL.UserInteraction
import Entelia.SEL.Witness.ReleasingTool

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

/-! ## The realization of a close -/

section Walk

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Realization: a `close` of a local name that no earlier step of the local execution allocates is
    realized as the close of that name under the walk's starting renaming (the identity, for a
    commit): the renaming changes a name only at its allocation. -/
theorem close_realized_actual {a : U} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {w : List (GlobalStep U E C)} {ρn : E → E}
      {i : Nat} {e : E}, RealizationWalk a ρ α lw w ρn → lw[i]? = some (LocalStep.close e) →
      (∀ (j : Nat), j < i → (∀ v σ, lw[j]? ≠ some (LocalStep.spawn v e σ)) ∧
        ∀ q σ, lw[j]? ≠ some (LocalStep.duplicate q e σ)) →
      w[i]? = some (GlobalStep.close (ρ e))
  | _, _, [], _, _, _, _, _, hi, _ => by simp at hi
  | _, _, s :: _, [], _, _, _, hr, _, _ => by cases s <;> simp [RealizationWalk] at hr
  | _, _, s :: _, _ :: _, _, 0, _, hr, hi, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact congrArg some hr.1
  | ρ, _, s :: lw, _ :: _, _, i + 1, e, hr, hi, hn => by
    have hi' : lw[i]? = some (LocalStep.close e) := by simpa using hi
    have hn' : ∀ (j : Nat), j < i → (∀ v σ, lw[j]? ≠ some (LocalStep.spawn v e σ)) ∧
        ∀ q σ, lw[j]? ≠ some (LocalStep.duplicate q e σ) := fun j hj => by
      simpa using hn (j + 1) (Nat.succ_lt_succ hj)
    have h0 := hn 0 (Nat.zero_lt_succ _)
    simp only [List.getElem?_cons_succ]
    cases s with
    | compute d => exact close_realized_actual hr.2 hi' hn'
    | write p d v => exact close_realized_actual hr.2 hi' hn'
    | read p u v => exact close_realized_actual hr.2 hi' hn'
    | spawn v f σ =>
      obtain ⟨c, f', -, hr'⟩ := hr
      have hfe : e ≠ f := fun h => h0.1 v σ (by subst h; rfl)
      have := close_realized_actual hr' hi' hn'
      rwa [setAt_ne _ _ hfe] at this
    | duplicate q f σ =>
      obtain ⟨c, f', -, hr'⟩ := hr
      have hfe : e ≠ f := fun h => h0.2 q σ (by subst h; rfl)
      have := close_realized_actual hr' hi' hn'
      rwa [setAt_ne _ _ hfe] at this
    | transfer p q =>
      obtain ⟨c, -, hr'⟩ := hr
      exact close_realized_actual hr' hi' hn'
    | close f => exact close_realized_actual hr.2 hi' hn'
    | terminate => exact close_realized_actual hr.2 hi' hn'

/-- A step of an execution path is legal in the state the path reaches before it. -/
theorem executionPath_legal_at {ℓ : C → C → Prop} {a : U} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)} {k : Nat} {t : GlobalStep U E C},
      ExecutionPath ℓ a M w → w[k]? = some t → LegalStep ℓ (applyPath M (w.take k)) t
  | _, [], _, _, _, hk => by simp at hk
  | _, _ :: _, 0, _, h, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact h.1
  | _, _ :: _, _ + 1, _, h, hk => by
    rw [List.take_succ_cons]
    exact executionPath_legal_at h.2.2 (by simpa using hk)

theorem applyPath_append' :
    ∀ (M : RawState4 U E C) (t1 t2 : List (GlobalStep U E C)),
      applyPath M (t1 ++ t2) = applyPath (applyPath M t1) t2
  | _, [], _ => rfl
  | M, t :: t1, t2 => applyPath_append' (apply M t) t1 t2

/-- Replaying records is applying their steps in order. -/
theorem replayFrom_flatMap : ∀ (M : RawState4 U E C) (J : List (Record U E C)),
    replayFrom M J = applyPath M (J.flatMap Record.steps)
  | _, [] => rfl
  | M, j :: J => by
    rw [List.flatMap_cons, applyPath_append', ← replayFrom_flatMap]
    rfl

end Walk

/-! ## Allocations along a path -/

section Names

variable {U E0 X C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

local notation "E" => ChannelName E0 X

/-- A name live at the end of a path that closes it at index `k` is allocated by a later step. -/
theorem allocated_after_close :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)} {k : Nat} {e : E},
      w[k]? = some (GlobalStep.close e) → e ∈ (applyPath M w).1.L →
      ∃ k' t, k < k' ∧ w[k']? = some t ∧ allocatedName t = some e
  | _, [], _, _, hk, _ => by simp at hk
  | M, _ :: w, 0, e, hk, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    rcases mem_L_applyPath (apply M (.close e)) w e he with h1 | ⟨t', ht', hte⟩
    · have h2 := (mem_L_apply M (.close e) e).1 h1
      exact absurd rfl h2.1
    · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ht'
      exact ⟨m + 1, t', Nat.succ_pos _, by simpa using hm, hte⟩
  | M, t :: _, k + 1, _, hk, he => by
    obtain ⟨k', t', hlt, hk', hte⟩ := allocated_after_close (M := apply M t) (by simpa using hk) he
    exact ⟨k' + 1, t', Nat.succ_lt_succ hlt, by simpa using hk', hte⟩

/-- A name live after a prefix `u` of a path `u ++ v` is live at its start or allocated by a
    step of `u`. -/
theorem allocated_before_live {M : RawState4 U E C} {u v : List (GlobalStep U E C)} {e : E}
    (he : e ∈ (applyPath M u).1.L) :
    e ∈ M.1.L ∨ ∃ k' t, k' < u.length ∧ (u ++ v)[k']? = some t ∧ allocatedName t = some e := by
  rcases mem_L_applyPath M u e he with h0 | ⟨t, ht, hte⟩
  · exact .inl h0
  · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ht
    have hlt := lt_length_of_getElem?_eq_some hm
    exact .inr ⟨m, t, hlt, by rw [List.getElem?_append_left hlt]; exact hm, hte⟩

end Names

/-! ## Each name is allocated once in the journal -/

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
variable {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}

theorem getElem?_flatMap_take {J : List (Record U E C)} {i c : Nat} {t : GlobalStep U E C}
    (h : ((J.take i).flatMap Record.steps)[c]? = some t) : (J.flatMap Record.steps)[c]? = some t := by
  have hsplit : J.flatMap Record.steps = (J.take i).flatMap Record.steps ++ (J.drop i).flatMap Record.steps := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [hsplit, List.getElem?_append_left (lt_length_of_getElem?_eq_some h)]
  exact h

/-- Freshness of prescribed names on one transition: if no name is allocated at two positions of the
    journal's steps before it, none is after it. -/
theorem allocated_once_step {s s' : DEMState W X U E C} {l : Label W X U E C}
    (hF : FreshnessInvariant s) (h : CEMStep ℓ M0 s l s')
    (hI : ∀ (c1 c2 : Nat) t1 t2 (e : E), (s.k.J.flatMap Record.steps)[c1]? = some t1 →
      (s.k.J.flatMap Record.steps)[c2]? = some t2 → allocatedName t1 = some e → allocatedName t2 = some e → c1 = c2) :
    ∀ (c1 c2 : Nat) t1 t2 (e : E), (s'.k.J.flatMap Record.steps)[c1]? = some t1 →
      (s'.k.J.flatMap Record.steps)[c2]? = some t2 → allocatedName t1 = some e → allocatedName t2 = some e → c1 = c2 := by
  cases h with
  | other h hne =>
    cases h with
    | forget => exact hI
    | acquire => exact hI
    | release => exact hI
    | revoke => exact hI
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR _ _ hce =>
      obtain ⟨cre', _, _, _, hJ, _⟩ := hce
      intro c1 c2 t1 t2 e h1 h2 a1 a2
      change (k'.J.flatMap Record.steps)[c1]? = _ at h1
      change (k'.J.flatMap Record.steps)[c2]? = _ at h2
      rw [hJ] at h1 h2
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2
      exact hI c1 c2 t1 t2 e h1 h2 a1 a2
    | @restore i k' hr =>
      obtain ⟨_, rfl⟩ := hr
      intro c1 c2 t1 t2 e h1 h2 a1 a2
      exact hI c1 c2 t1 t2 e (getElem?_flatMap_take h1) (getElem?_flatMap_take h2) a1 a2
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR _ _ _ hc hN hP =>
    obtain ⟨cre', _, _, hJ, _⟩ := hc
    intro c1 c2 t1 t2 e h1 h2 a1 a2
    change (k'.J.flatMap Record.steps)[c1]? = _ at h1
    change (k'.J.flatMap Record.steps)[c2]? = _ at h2
    rw [hJ] at h1 h2
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2
    -- a name of the journal before the commit is `(y, m, i)` with `m` below every held number of `y`
    have hold : ∀ (c : Nat) t0, (s.k.J.flatMap Record.steps)[c]? = some t0 → allocatedName t0 = some e →
        ∀ (k : Nat) t1, t[k]? = some t1 → allocatedName t1 = some e → False := by
      intro c t0 hc ha k t1 hk hb
      obtain ⟨j, hj, ht0⟩ := List.mem_flatMap.1 (List.mem_of_getElem? hc)
      obtain ⟨y, m, i, rfl, -, hlt⟩ := hF j hj t0 ht0 e ha
      have hnew := prescribedNames_getElem hP hk hb
      simp only [ChannelName.allocated.injEq] at hnew
      obtain ⟨rfl, rfl, -⟩ := hnew
      exact Nat.lt_irrefl _ (hlt cre _ hR rfl)
    have hsplit : ∀ (c : Nat) t0, (s.k.J.flatMap Record.steps ++ t)[c]? = some t0 →
        (s.k.J.flatMap Record.steps)[c]? = some t0 ∨
          (s.k.J.flatMap Record.steps).length ≤ c ∧ t[c - (s.k.J.flatMap Record.steps).length]? = some t0 := by
      intro c t0 hc
      rcases Nat.lt_or_ge c (s.k.J.flatMap Record.steps).length with hl | hl
      · rw [List.getElem?_append_left hl] at hc; exact .inl hc
      · rw [List.getElem?_append_right hl] at hc; exact .inr ⟨hl, hc⟩
    rcases hsplit c1 t1 h1 with g1 | ⟨l1, g1⟩ <;> rcases hsplit c2 t2 h2 with g2 | ⟨l2, g2⟩
    · exact hI c1 c2 t1 t2 e g1 g2 a1 a2
    · exact (hold c1 t1 g1 a1 _ t2 g2 a2).elim
    · exact (hold c2 t2 g2 a2 _ t1 g1 a1).elim
    · have e1 := prescribedNames_getElem hP g1 a1
      have e2 := prescribedNames_getElem hP g2 a2
      rw [e1] at e2
      simp only [ChannelName.allocated.injEq, true_and] at e2
      omega

/-- Freshness of prescribed names along a run: in every state, no name is allocated at two positions of the
    steps of the journal's records. -/
theorem allocated_once_run (hrun : RunHypotheses ℓ M0 tr) :
    ∀ j, j ≤ tr.length → ∀ (c1 c2 : Nat) t1 t2 (e : E),
      ((stateAt M0 tr j).k.J.flatMap Record.steps)[c1]? = some t1 →
      ((stateAt M0 tr j).k.J.flatMap Record.steps)[c2]? = some t2 →
      allocatedName t1 = some e → allocatedName t2 = some e → c1 = c2
  | 0, _ => by
    rw [stateAt_zero]
    intro c1 c2 t1 t2 e h1
    simp [distributedInit, init] at h1
  | j + 1, hj => by
    obtain ⟨st, hst⟩ : ∃ st, tr[j]? = some st := ⟨tr[j], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
    rw [← hpost]
    have hI := allocated_once_run hrun j (by omega)
    rw [← hpre] at hI
    exact allocated_once_step (freshnessInvariant_of_reachable (by rw [hpre]; exact coreRun_reachable hrun.1 j))
      hstep hI

/-! ## The theorem -/

/-- **A closed channel's ends are not held again.** On a Concrete Execution Model run from a valid initial
    state with empty payloads and initial names, in the retained history of any executor at any prefix of
    the run, no view after a commit that closes `c̄`'s channel holds `c̄`
    (`ReleasingToolWitness.ClosedNotHeld`). -/
theorem closed_not_held_run (hrun : RunHypotheses ℓ M0 tr) (hN : InitialNames M0) (cre : ExecutorIdentity U)
    {t : Nat} (ht : t ≤ tr.length) :
    Witness.ReleasingToolWitness.ClosedNotHeld (retainedHistory cre (tr.take t)) := by
  intro i j ci cj p hij hi hj hcl hown
  have hci : ci ∈ retainedHistory cre (tr.take t) := List.mem_of_getElem? hi
  have hcj : cj ∈ retainedHistory cre (tr.take t) := List.mem_of_getElem? hj
  have hjp : ci.journalPosition < cj.journalPosition :=
    pairwise_getElem? (retained_journal_order hrun t ht cre) hi hj hij
  have hti : ci.traceIndex < cj.traceIndex := retained_trace_order hrun ht hcj hci hjp
  -- the later commit's view holds `p`, so `p`'s channel is live before it
  obtain ⟨⟨st', w', x', n', r', hst', -, hR', hv'⟩, htj⟩ := retained_commitsAt t hcj
  obtain ⟨hpre', -, -⟩ := coreRun_at hrun.1 hst'
  have hRj : (stateAt M0 tr cj.traceIndex).right cre = some r' := by rw [← hpre']; exact hR'
  obtain ⟨-, a', -, -, hrel⟩ := held_views_related hrun.2.1 _ (coreRun_reachable_distributed hrun.1 cj.traceIndex) cre r' hRj
  have hlive : p.channel ∈ (stateAt M0 tr cj.traceIndex).k.M.1.L := by
    have ho := (hrel p (by rw [hv']; exact hown)).1
    unfold ownerOf at ho
    split at ho
    · assumption
    · cases ho
  -- the closing commit is retained before the later one
  have htj' : cj.traceIndex ≤ tr.length := Nat.le_of_lt (Nat.lt_of_lt_of_le htj ht)
  have hci' : ci ∈ retainedHistory cre (tr.take cj.traceIndex) :=
    retained_between (t - cj.traceIndex) cj.traceIndex
      (by rw [Nat.add_sub_cancel' (Nat.le_of_lt htj)]; exact hci) hti
  obtain ⟨-, -, htake⟩ := retained_prefix hrun cre cj.traceIndex htj' ci hci'
  -- its realization closes the actual channel
  obtain ⟨⟨st, w, x, n, r, hst, hl, -, -⟩, -⟩ := retained_commitsAt t hci
  obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
  rw [hl] at hstep
  obtain ⟨k, hk, hno⟩ := hcl
  have hne : ci.steps ≠ [] := fun h0 => by rw [h0] at hk; simp at hk
  obtain ⟨obs, Λ, a, α, tg, ρ, -, -, hwalk, -, hcom⟩ := cemStep_commit_realization hstep hne
  have hclose : tg[k]? = some (GlobalStep.close p.channel) := close_realized_actual hwalk hk hno
  obtain ⟨cre', ⟨-, hpath, -⟩, -, hJ, -⟩ := hcom
  obtain ⟨hlive0, -⟩ := executionPath_legal_at hpath hclose
  -- the journal at the later commit: the closing commit's journal, its record, then the rest
  have hJtj : (stateAt M0 tr cj.traceIndex).k.J =
      st.pre.k.J ++ [⟨st.pre.k.η, cre', tg, none⟩] ++ (stateAt M0 tr cj.traceIndex).k.J.drop (ci.journalPosition + 1) := by
    have h1 := List.take_append_drop (ci.journalPosition + 1) (stateAt M0 tr cj.traceIndex).k.J
    rw [htake, ← hpost, hJ] at h1
    exact h1.symm
  have hVj : replay M0 (stateAt M0 tr cj.traceIndex).k.J = (stateAt M0 tr cj.traceIndex).k.M :=
    (reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _
        (coreRun_reachable_distributed hrun.1 cj.traceIndex))).2.2.1
  have hVi : replay M0 st.pre.k.J = st.pre.k.M := by
    rw [hpre]
    exact (reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _
        (coreRun_reachable_distributed hrun.1 ci.traceIndex))).2.2.1
  obtain ⟨A, hA⟩ : ∃ A, st.pre.k.J.flatMap Record.steps = A := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, ((stateAt M0 tr cj.traceIndex).k.J.drop (ci.journalPosition + 1)).flatMap Record.steps = D :=
    ⟨_, rfl⟩
  have hF : (stateAt M0 tr cj.traceIndex).k.J.flatMap Record.steps = A ++ tg ++ D := by
    rw [hJtj]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hA, hD]
  have hklt : k < tg.length := lt_length_of_getElem?_eq_some hclose
  -- after the close: allocated by a later step
  have hlive' : p.channel ∈ (applyPath M0 (A ++ tg ++ D)).1.L := by
    rw [← hF, ← replayFrom_flatMap, ← replay, hVj]; exact hlive
  have hcl' : (A ++ tg ++ D)[A.length + k]? = some (GlobalStep.close p.channel) := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    exact hclose
  obtain ⟨k1, t1, hk1, ht1, ha1⟩ := allocated_after_close hcl' hlive'
  -- before the close: initial, or allocated by an earlier step
  have hlive0' : p.channel ∈ (applyPath M0 (A ++ tg.take k)).1.L := by
    rw [applyPath_append', ← hA, ← replayFrom_flatMap, ← replay, hVi]; exact hlive0
  have hsplit : A ++ tg ++ D = (A ++ tg.take k) ++ (tg.drop k ++ D) := by
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.take k tg), List.take_append_drop]
  rcases allocated_before_live (v := tg.drop k ++ D) hlive0' with h0 | ⟨k2, t2, hk2, ht2, ha2⟩
  · obtain ⟨e0, he0⟩ := hN _ h0
    rw [← hF] at ht1
    obtain ⟨jr, hjr, htr⟩ := List.mem_flatMap.1 (List.mem_of_getElem? ht1)
    obtain ⟨y, m, i', hy, -, -⟩ := freshnessInvariant_of_reachable (coreRun_reachable hrun.1 cj.traceIndex) jr hjr t1 htr _ ha1
    rw [he0] at hy
    cases hy
  · rw [← hsplit, ← hF] at ht2
    rw [← hF] at ht1
    have hlen : (A ++ tg.take k).length = A.length + k := by simp; omega
    have := allocated_once_run hrun cj.traceIndex htj' k2 k1 t2 t1 _ ht2 ht1 ha2 ha1
    omega

/-- On a run with canonical names, no retained commit allocates the channel of an end that an earlier
    retained commit of the same executor closed. -/
theorem closed_not_allocated (hrun : RunHypotheses ℓ M0 tr) (hN : InitialNames M0) (hcan : CanonicalNamesAll tr)
    {cre : ExecutorIdentity U} {t : Nat} (ht : t ≤ tr.length) {i k : Nat} {ci ck : CommittedExecution E C}
    (hik : i < k) (hi : (retainedHistory cre (tr.take t))[i]? = some ci) (hk : (retainedHistory cre (tr.take t))[k]? = some ck)
    {p : Endpoint E} (hcl : Tool.ClosesChannel ci p) (ha : CommittedExecution.Allocates ck p.channel) : False := by
  have hci : ci ∈ retainedHistory cre (tr.take t) := List.mem_of_getElem? hi
  have hck : ck ∈ retainedHistory cre (tr.take t) := List.mem_of_getElem? hk
  have hjp := pairwise_getElem? (retained_journal_order hrun t ht cre) hi hk hik
  have hti : ci.traceIndex < ck.traceIndex := retained_trace_order hrun ht hck hci hjp
  -- the allocated name is `(x, n, ·)` of the right of `ck`
  obtain ⟨⟨st', w', x', n', r', hst', hl', -, -⟩, htk⟩ := retained_commitsAt t hck
  obtain ⟨m, sl, hm, he⟩ : ∃ (m : Nat), ∃ sl, ck.steps[m]? = some sl ∧ localAllocatedName sl = some p.channel := by
    obtain ⟨m, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ := ha <;> exact ⟨m, _, h, rfl⟩
  obtain ⟨r, hr, rfl, rfl, hname⟩ := alloc_step_name hrun hcan hst' hl' hm he
  -- the record of `ci` is in the journal at `ck`
  have htk' : ck.traceIndex ≤ tr.length := Nat.le_of_lt (Nat.lt_of_lt_of_le htk ht)
  have hci' : ci ∈ retainedHistory cre (tr.take ck.traceIndex) :=
    retained_between (t - ck.traceIndex) ck.traceIndex
      (by rw [Nat.add_sub_cancel' (Nat.le_of_lt htk)]; exact hci) hti
  obtain ⟨-, -, htake⟩ := retained_prefix hrun cre ck.traceIndex htk' ci hci'
  obtain ⟨⟨st, w, x, n, r0, hst, hl, -, -⟩, -⟩ := retained_commitsAt t hci
  obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
  rw [hl] at hstep
  obtain ⟨c, hc, hno⟩ := hcl
  have hne : ci.steps ≠ [] := fun h0 => by rw [h0] at hc; simp at hc
  obtain ⟨obs, Λ, a, α, tg, ρ, -, -, hwalk, -, hcom⟩ := cemStep_commit_realization hstep hne
  have hclose : tg[c]? = some (GlobalStep.close p.channel) := close_realized_actual hwalk hc hno
  obtain ⟨cre', ⟨-, hpath, -⟩, -, hJ, -⟩ := hcom
  obtain ⟨hlive, -⟩ := executionPath_legal_at hpath hclose
  have hin : ∀ rec ∈ st.pre.k.J ++ [(⟨st.pre.k.η, cre', tg, none⟩ : Record U E C)],
      rec ∈ (stateAt M0 tr ck.traceIndex).k.J := by
    intro rec hrec
    rw [← hJ, hpost, ← htake] at hrec
    exact List.mem_of_mem_take hrec
  have hold : ∀ rec ∈ (stateAt M0 tr ck.traceIndex).k.J, ∀ s ∈ rec.steps, allocatedName s ≠ some p.channel := by
    intro rec hrec s hs hse
    obtain ⟨y, m', i', hy, -, hlt⟩ := freshnessInvariant_of_reachable (coreRun_reachable hrun.1 ck.traceIndex) rec hrec s hs _ hse
    rw [hname] at hy; cases hy
    exact Nat.lt_irrefl _ (hlt cre r hr rfl)
  have hVi : replay M0 st.pre.k.J = st.pre.k.M := by
    rw [hpre]
    exact (reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _
        (coreRun_reachable_distributed hrun.1 ci.traceIndex))).2.2.1
  rcases mem_L_applyPath _ _ _ hlive with h1 | ⟨s, hs, hse⟩
  · rw [← hVi] at h1
    rcases mem_L_replay M0 _ _ h1 with h0 | ⟨rec, hrec, s, hs, hse⟩
    · obtain ⟨e0, he0⟩ := hN _ h0
      rw [hname] at he0; cases he0
    · exact hold rec (hin rec (List.mem_append_left _ hrec)) s hs hse
  · exact hold _ (hin _ (List.mem_append_right _ List.mem_cons_self)) s (List.mem_of_mem_take hs) hse

end Run

end Entelia.SEL
