/-
  Entelia-SEL — Proofs: order of retained commits and the earlier writer of a read

  * `retained_between`: a commit retained at `t` is retained at every trace index after it up
    to `t` (a restore that dropped it in between would have dropped it for good);
  * `retained_trace_order`: two commits retained at `t`, of any executors, are in the same
    order by journal position and by trace index;
  * `read_written_at_or_before`: a read of `μ` through `p` in a commit retained at `t` has a write of
    `μ` through `p̄` in a commit retained at `t` at or before its journal position (message provenance,
    `message_provenance`, on the journal prefix ending with the reading record, and
    `originFrom_of_run` for the writer);
  * `read_written_earlier`: if the reader itself wrote no `μ` through `p̄` in its retained
    history, that writing commit is a strictly earlier commit of another executor. Message provenance alone
    does not exclude a write and a read of one occurrence inside one commit of an executor
    holding both ends; this is the hypothesis migration correctness (d) and response correctness (b) state.
-/

import Entelia.SEL.Proofs.CallCorrespondence
import Entelia.SEL.Proofs.ObservableWrite
import Entelia.SEL.Registry

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
variable {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}

/-- A commit retained at `t + 1` and made before `t` was retained at `t`. -/
theorem retained_back {cre : ExecutorIdentity U} {t : Nat} {c : CommittedExecution E C}
    (hc : c ∈ retainedHistory cre (tr.take (t + 1))) (hti : c.traceIndex < t) :
    c ∈ retainedHistory cre (tr.take t) := by
  cases hst : tr[t]? with
  | none =>
    have hle : tr.length ≤ t := by
      rcases Nat.lt_or_ge t tr.length with h | h
      · rw [List.getElem?_eq_getElem h] at hst; cases hst
      · exact h
    rw [List.take_of_length_le (Nat.le_succ_of_le hle)] at hc
    rwa [List.take_of_length_le hle]
  | some st =>
    rw [retainedHistory_succ cre hst] at hc
    rcases mem_historyStep hc with ⟨hc, -⟩ | ⟨hti', -⟩
    · exact hc
    · exact absurd hti' (Nat.ne_of_lt hti)

/-- A commit retained at `t` is retained at every trace index after it, up to `t`. -/
theorem retained_between {cre : ExecutorIdentity U} {c : CommittedExecution E C} :
    ∀ (n t' : Nat), c ∈ retainedHistory cre (tr.take (t' + n)) → c.traceIndex < t' →
      c ∈ retainedHistory cre (tr.take t') := by
  intro n
  induction n with
  | zero => intro t' hc _; simpa using hc
  | succ n ih =>
    intro t' hc hti
    have := retained_back (t := t' + n) (by rw [Nat.add_assoc]; exact hc)
      (Nat.lt_of_lt_of_le hti (Nat.le_add_right _ _))
    exact ih t' this hti

/-- Commits retained at `t` with the same trace index are commits of the same executor. -/
theorem retained_same_executor {cre cre' : ExecutorIdentity U} {t : Nat} {c c' : CommittedExecution E C}
    (hc : c ∈ retainedHistory cre (tr.take t)) (hc' : c' ∈ retainedHistory cre' (tr.take t))
    (he : c.traceIndex = c'.traceIndex) : cre = cre' := by
  obtain ⟨⟨st, w, x, n, r, hst, hl, -⟩, -⟩ := retained_commitsAt t hc
  obtain ⟨⟨st', w', x', n', r', hst', hl', -⟩, -⟩ := retained_commitsAt t hc'
  rw [he, hst'] at hst
  cases hst
  rw [hl] at hl'
  injection hl'

/-- Of two commits retained at `t`, the one made first has the smaller journal position. -/
theorem retained_jp_lt (hrun : RunHypotheses ℓ M0 tr) {t : Nat} (ht : t ≤ tr.length)
    {cre cre' : ExecutorIdentity U} {c c' : CommittedExecution E C}
    (hc : c ∈ retainedHistory cre (tr.take t)) (hc' : c' ∈ retainedHistory cre' (tr.take t))
    (h : c.traceIndex < c'.traceIndex) : c.journalPosition < c'.journalPosition := by
  obtain ⟨-, h2, -⟩ := retained_prefix hrun cre t ht c hc
  obtain ⟨h1', -, -⟩ := retained_prefix hrun cre' t ht c' hc'
  have hti' := (retained_commitsAt t hc').2
  have hcm : c ∈ retainedHistory cre (tr.take c'.traceIndex) :=
    retained_between (t - c'.traceIndex) c'.traceIndex
      (by rw [Nat.add_sub_cancel' (Nat.le_of_lt hti')]; exact hc) h
  obtain ⟨-, -, h3⟩ := retained_prefix hrun cre c'.traceIndex (Nat.le_trans (Nat.le_of_lt hti') ht) c hcm
  have hlen := congrArg List.length h3
  rw [List.length_take, h2, ← h1'] at hlen
  have hle : c.journalPosition + 1 ≤ c'.journalPosition := by
    rw [← hlen]; exact Nat.min_le_right _ _
  exact Nat.lt_of_succ_le hle

/-- Two commits retained at `t` are ordered by trace index as by journal position. -/
theorem retained_trace_order (hrun : RunHypotheses ℓ M0 tr) {t : Nat} (ht : t ≤ tr.length)
    {cre cre' : ExecutorIdentity U} {c c' : CommittedExecution E C}
    (hc : c ∈ retainedHistory cre (tr.take t)) (hc' : c' ∈ retainedHistory cre' (tr.take t))
    (hlt : c'.journalPosition < c.journalPosition) : c'.traceIndex < c.traceIndex := by
  obtain ⟨h1, -, -⟩ := retained_prefix hrun cre t ht c hc
  obtain ⟨h1', -, -⟩ := retained_prefix hrun cre' t ht c' hc'
  rcases Nat.lt_trichotomy c'.traceIndex c.traceIndex with h | h | h
  · exact h
  · rw [h1, h1', h] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · exact absurd hlt (Nat.lt_asymm (retained_jp_lt hrun ht hc hc' h))

/-- **A read was written at or before it.** A read of `μ` through `p` in a commit retained at
    `t` has a write of `μ` through `p̄` in a commit retained at `t` (in its own executor's
    history) whose journal position is at most the reader's. -/
theorem read_written_at_or_before (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity U} {cm : CommittedExecution E C} (hcm : cm ∈ retainedHistory cre (tr.take t))
    {i : Nat} {p : Endpoint E} {u v : C} {μ : Msg} (hi : cm.steps[i]? = some (LocalStep.read p u v))
    (hμ : 0 < MessageMultiset.count μ v) :
    ∃ creW, ∃ c' ∈ retainedHistory creW (tr.take t), c'.journalPosition ≤ cm.journalPosition ∧ ∃ (i0 : Nat), ∃ u0 v0,
      c'.steps[i0]? = some (LocalStep.write p.dual u0 v0) ∧ 0 < MessageMultiset.count μ v0 := by
  obtain ⟨hcom, -⟩ := retained_commitsAt t hcm
  obtain ⟨hpos, -, htake⟩ := retained_prefix hrun cre t ht cm hcm
  have hne : cm.steps ≠ [] := fun h0 => by rw [h0] at hi; simp at hi
  obtain ⟨a, tg, -, -, -, hcmt, ⟨-, hreal⟩, -, -, -⟩ := coreRun_commit_realization hrun (hcan cre) hcom hne
  obtain ⟨t0, ht0, hrz⟩ := hreal i _ hi
  obtain ⟨u', hu'⟩ := hrz
  subst hu'
  obtain ⟨cre', -, -, hJ, -⟩ := hcmt
  have hrec : ((stateAt M0 tr t).k.J.take (cm.journalPosition + 1))[cm.journalPosition]? =
      some ⟨(stateAt M0 tr cm.traceIndex).k.η, cre', tg, none⟩ := by
    rw [htake, hJ, hpos]
    simp
  have hreads : 0 < MessageMultiset.count μ (journalReads p.dual ((stateAt M0 tr t).k.J.take (cm.journalPosition + 1))) :=
    Nat.lt_of_lt_of_le hμ (Nat.le_trans (count_pathReads_ge ht0) (count_journalReads_ge (p := p.dual) hrec))
  have hG5 := message_provenance hrun.2.1 hrun.2.2 (coreRun_reachable hrun.1 t) (cm.journalPosition + 1) p.dual μ
  have hwrites : 0 < MessageMultiset.count μ (journalWrites p.dual ((stateAt M0 tr t).k.J.take (cm.journalPosition + 1))) := by omega
  obtain ⟨k, R, hR, hRw⟩ := count_wrJ_pos hwrites
  have hkn : k < cm.journalPosition + 1 := by
    rcases Nat.lt_or_ge k (cm.journalPosition + 1) with h | h
    · exact h
    · rw [List.getElem?_eq_none (by simp; omega)] at hR; cases hR
  rw [List.getElem?_take_of_lt hkn] at hR
  have hO := originFrom_of_run hrun hcan 0 t (by omega)
  rw [Nat.zero_add] at hO
  have h0 : (stateAt M0 tr 0).k.J.length = 0 := by rw [stateAt_zero]; simp [distributedInit, init]
  obtain ⟨c', hc', hk, -, -, -, i0, u0, v0, hi0, hv0⟩ := hO k R (by rw [h0]; exact Nat.zero_le _) hR p.dual μ hRw
  exact ⟨R.actorIdentity, c', hc', by omega, i0, u0, v0, hi0, hv0⟩

/-- **The earlier writer of a read.** If the reader wrote no `μ` through `p̄` in its retained
    history, the writing commit is a strictly earlier commit of another executor. -/
theorem read_written_earlier (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity U} {cm : CommittedExecution E C} (hcm : cm ∈ retainedHistory cre (tr.take t))
    {i : Nat} {p : Endpoint E} {u v : C} {μ : Msg} (hi : cm.steps[i]? = some (LocalStep.read p u v))
    (hμ : 0 < MessageMultiset.count μ v)
    (hself : ∀ cm' ∈ retainedHistory cre (tr.take t), ¬ WritesMessage cm' p.dual μ) :
    ∃ creW, ∃ c' ∈ retainedHistory creW (tr.take t), creW ≠ cre ∧ c'.traceIndex < cm.traceIndex ∧
      WritesMessage c' p.dual μ := by
  obtain ⟨creW, c', hc', hle, i0, u0, v0, hi0, hv0⟩ := read_written_at_or_before hrun hcan ht hcm hi hμ
  have hw : WritesMessage c' p.dual μ := ⟨i0, u0, v0, hi0, hv0⟩
  have hne : creW ≠ cre := by
    rintro rfl
    exact hself c' hc' hw
  refine ⟨creW, c', hc', hne, ?_, hw⟩
  rcases Nat.lt_or_ge c'.journalPosition cm.journalPosition with hlt | hge
  · exact retained_trace_order hrun ht hcm hc' hlt
  · exfalso
    have heq : c'.journalPosition = cm.journalPosition := Nat.le_antisymm hle hge
    rcases Nat.lt_trichotomy c'.traceIndex cm.traceIndex with h | h | h
    · exact absurd heq (Nat.ne_of_lt (retained_jp_lt hrun ht hc' hcm h))
    · exact hne (retained_same_executor hc' hcm h)
    · exact absurd heq.symm (Nat.ne_of_lt (retained_jp_lt hrun ht hcm hc' h))

end Run

end Entelia.SEL
