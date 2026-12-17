/-
  Entelia-SEL — Proofs: call correspondence (`spec/sel.md`: the theorems of the library)

  `call_correspondence : CallCorrespondence ℓ M0 P`, the stated proposition, unchanged.

  A retained commit's read through `p` is a read at `p̄` in its journal record (realization
  under canonical names), and the record is in the journal at `t` (`retained_prefix`: a
  commit retained at `t` keeps its journal prefix). Message provenance (`payload_provenance`) turns the read
  occurrences into write occurrences at `p̄` in the journal at `t`, and `originFrom_of_run`
  gives a commit retained at `t` that wrote one through `p̄` (`read_written`). For call correspondence this
  gives the replier `S`, whose keyed grounding (method and principles) gives the read of `call(κ, q')`; the
  same lemma traces that read back to a retained write through `c`, and (common executor contracts) gives
  `q' = q`.
-/

import Entelia.SEL.Proofs.ScopeAttenuation
import Entelia.Core.Contract.Proofs.Origin
import Entelia.Core.Contract.Proofs.SystemComposition
import Entelia.Core.Contract.Proofs.EnvironmentDelivery

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
variable {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}

/-! ## Journals along a run -/

/-- One Concrete Execution Model transition appends a record, restores a prefix (with that label), or keeps
    the journal. -/
theorem journal_cases {s s' : DEMState W X U E C} {l : Label W X U E C} (h : CEMStep ℓ M0 s l s') :
    (∃ r0, s'.k.J = s.k.J ++ [r0]) ∨ (∃ i, l = .restore i ∧ s'.k.J = s.k.J.take i) ∨ s'.k.J = s.k.J := by
  cases h with
  | other hd hne =>
    cases hd with
    | forget => exact .inr (.inr rfl)
    | acquire => exact .inr (.inr rfl)
    | release => exact .inr (.inr rfl)
    | revoke => exact .inr (.inr rfl)
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | commitEmpty _ _ _ hce =>
      obtain ⟨_, _, _, _, hJ, _⟩ := hce
      exact .inl ⟨_, hJ⟩
    | @restore i k' hres =>
      obtain ⟨_, rfl⟩ := hres
      exact .inr (.inl ⟨i, rfl, rfl⟩)
  | commit _ _ _ _ hcom _ _ =>
    obtain ⟨_, _, _, hJ, _⟩ := hcom
    exact .inl ⟨_, hJ⟩

/-- A commit transition appends one record. -/
theorem journal_commit {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s') : ∃ r0, s'.k.J = s.k.J ++ [r0] := by
  cases h with
  | other hd hne =>
    cases hd with
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | commitEmpty _ _ _ hce =>
      obtain ⟨_, _, _, _, hJ, _⟩ := hce
      exact ⟨_, hJ⟩
  | commit _ _ _ _ hcom _ _ =>
    obtain ⟨_, _, _, hJ, _⟩ := hcom
    exact ⟨_, hJ⟩

/-- An entry of a history after one transition: an entry kept (below the restore position,
    for a restore), or the transition's own commit. -/
theorem mem_historyStep {cre : ExecutorIdentity U} {j : Nat} {h : List (CommittedExecution E C)}
    {st : TraceStep W X U E C} {c : CommittedExecution E C} (hc : c ∈ historyStep cre j h st) :
    (c ∈ h ∧ ∀ i, st.label = .restore i → c.journalPosition < i) ∨
    (c.traceIndex = j ∧ c.journalPosition = st.pre.k.J.length ∧ ∃ w x n lw, st.label = .commit cre w x n lw) := by
  unfold historyStep at hc
  cases hlab : st.label with
  | forget => simp only [hlab] at hc; exact Or.inl ⟨hc, fun i hi => by cases hi⟩
  | commit c' w x n lw =>
    simp only [hlab] at hc
    by_cases he : c' = cre
    · simp only [he, ↓reduceIte] at hc
      subst he
      cases hr : st.pre.right c' with
      | none =>
        rw [hr] at hc
        exact Or.inl ⟨hc, fun i hi => by cases hi⟩
      | some r =>
        rw [hr] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact Or.inl ⟨hc, fun i hi => by cases hi⟩
        · rw [List.mem_singleton] at hc
          subst hc
          exact Or.inr ⟨rfl, rfl, w, x, n, lw, rfl⟩
    · simp only [he, ↓reduceIte] at hc
      exact Or.inl ⟨hc, fun i hi => by cases hi⟩
  | restore i =>
    simp only [hlab] at hc
    rw [List.mem_filter] at hc
    exact Or.inl ⟨hc.1, fun i' hi => by cases hi; exact of_decide_eq_true hc.2⟩
  | acquire _ _ _ => simp only [hlab] at hc; exact Or.inl ⟨hc, fun i hi => by cases hi⟩
  | release _ _ _ => simp only [hlab] at hc; exact Or.inl ⟨hc, fun i hi => by cases hi⟩
  | revoke _ => simp only [hlab] at hc; exact Or.inl ⟨hc, fun i hi => by cases hi⟩

/-- A commit retained at `t` was appended at its journal position, and the journal at `t`
    still has, up to that position, the journal right after the commit. -/
theorem retained_prefix (hrun : RunHypotheses ℓ M0 tr) (cre : ExecutorIdentity U) :
    ∀ t, t ≤ tr.length → ∀ c ∈ retainedHistory cre (tr.take t),
      c.journalPosition = (stateAt M0 tr c.traceIndex).k.J.length ∧
      (stateAt M0 tr (c.traceIndex + 1)).k.J.length = c.journalPosition + 1 ∧
      (stateAt M0 tr t).k.J.take (c.journalPosition + 1) = (stateAt M0 tr (c.traceIndex + 1)).k.J := by
  intro t
  induction t with
  | zero => intro _ c hc; simp [retainedHistory, historyFrom] at hc
  | succ t ih =>
    intro ht c hc
    have hlt : t < tr.length := by omega
    obtain ⟨st, hst⟩ : ∃ st, tr[t]? = some st := ⟨tr[t], List.getElem?_eq_getElem hlt⟩
    obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
    rw [retainedHistory_succ cre hst] at hc
    rcases mem_historyStep hc with ⟨hc, hres⟩ | ⟨hti, hpos, w, x, n, lw, hl⟩
    · obtain ⟨h1, h2, h3⟩ := ih (by omega) c hc
      refine ⟨h1, h2, ?_⟩
      have hlen : c.journalPosition + 1 ≤ (stateAt M0 tr t).k.J.length := by
        have := congrArg List.length h3
        rw [List.length_take, h2] at this
        omega
      rw [← hpost]
      rw [← hpre] at hlen h3
      rcases journal_cases hstep with ⟨r0, hJ⟩ | ⟨i, hli, hJ⟩ | hJ
      · rw [hJ, List.take_append_of_le_length hlen, h3]
      · have hci := hres i hli
        rw [hJ, List.take_take, ← h3]
        congr 1
        omega
      · rw [hJ, h3]
    · rw [hl] at hstep
      obtain ⟨r0, hJ⟩ := journal_commit hstep
      rw [hti]
      refine ⟨by rw [hpos, hpre], ?_, ?_⟩
      · rw [← hpost, hJ, List.length_append, hpos]; rfl
      · apply List.take_of_length_le
        rw [← hpost, hJ, List.length_append, hpos]
        exact Nat.le_refl _

/-! ## Occurrences -/

theorem count_pathReads_ge {μ : Msg} {q : Endpoint E} :
    ∀ {tg : List (GlobalStep U E C)} {i : Nat} {u v : C}, tg[i]? = some (.read q u v) →
      MessageMultiset.count μ v ≤ MessageMultiset.count μ (pathReads q tg)
  | [], _, _, _, h => by simp at h
  | t :: tg, 0, u, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show _ ≤ MessageMultiset.count μ (stepReads q (.read q u v) + pathReads q tg)
    rw [MessageMultiset.count_add]
    simp only [stepReads, ↓reduceIte]
    omega
  | t :: tg, i + 1, u, v, h => by
    have := count_pathReads_ge (μ := μ) (tg := tg) (by simpa using h)
    show _ ≤ MessageMultiset.count μ (stepReads q t + pathReads q tg)
    rw [MessageMultiset.count_add]
    omega

theorem count_journalReads_ge {μ : Msg} {p : Endpoint E} :
    ∀ {J : List (Record U E C)} {k : Nat} {R : Record U E C}, J[k]? = some R →
      MessageMultiset.count μ (pathReads p R.steps) ≤ MessageMultiset.count μ (journalReads p J)
  | [], _, _, h => by simp at h
  | R' :: J, 0, R, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show _ ≤ MessageMultiset.count μ (pathReads p R'.steps + journalReads p J)
    rw [MessageMultiset.count_add]
    omega
  | R' :: J, k + 1, R, h => by
    have := count_journalReads_ge (μ := μ) (p := p) (J := J) (by simpa using h)
    show _ ≤ MessageMultiset.count μ (pathReads p R'.steps + journalReads p J)
    rw [MessageMultiset.count_add]
    omega

theorem step_of_stepAt {h : List (CommittedExecution E C)} {o : StepOccurrence} {s : LocalStep E C}
    (hs : stepAt h o = some s) : ∃ c, h[o.1]? = some c ∧ c.steps[o.2]? = some s := by
  unfold stepAt at hs
  cases hc : h[o.1]? with
  | none => rw [hc] at hs; cases hs
  | some c => rw [hc] at hs; exact ⟨c, rfl, hs⟩

theorem writeOccurrence_of_mem {h : List (CommittedExecution E C)} {c : CommittedExecution E C} (hc : c ∈ h)
    {i : Nat} {p : Endpoint E} {d v : C} {μ : Msg} (hi : c.steps[i]? = some (LocalStep.write p d v))
    (hμ : 0 < MessageMultiset.count μ v) :
    ∃ mo : MessageOccurrence Msg, WriteOccurrence h mo p ∧ mo.message = μ ∧ h[mo.step.1]? = some c := by
  obtain ⟨k, hk⟩ := exists_getElem?_of_mem hc
  exact ⟨⟨(k, i), μ, 0⟩, ⟨d, v, by simp [stepAt, hk, hi], hμ⟩, rfl, hk⟩

/-- **Reads are written, within the retained journal.** A read of `μ` through `p` in a commit
    retained at `t` has a matching write: some commit retained at `t`, in its own executor's
    history, writes `μ` through `p̄`. Message provenance over the journal at `t`, which contains the reading
    commit's record (`retained_prefix`), and `originFrom_of_run` for the writer. -/
theorem read_written (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity U} {cm : CommittedExecution E C} (hcm : cm ∈ retainedHistory cre (tr.take t))
    {i : Nat} {p : Endpoint E} {u v : C} {μ : Msg} (hi : cm.steps[i]? = some (LocalStep.read p u v))
    (hμ : 0 < MessageMultiset.count μ v) :
    ∃ creW, ∃ c' ∈ retainedHistory creW (tr.take t), ∃ (i0 : Nat), ∃ u0 v0,
      c'.steps[i0]? = some (LocalStep.write p.dual u0 v0) ∧ 0 < MessageMultiset.count μ v0 := by
  obtain ⟨hcom, -⟩ := retained_commitsAt t hcm
  obtain ⟨hpos, -, htake⟩ := retained_prefix hrun cre t ht cm hcm
  have hne : cm.steps ≠ [] := fun h0 => by rw [h0] at hi; simp at hi
  obtain ⟨a, tg, -, -, -, hcmt, ⟨-, hreal⟩, -, -, -⟩ := coreRun_commit_realization hrun (hcan cre) hcom hne
  obtain ⟨t0, ht0, hrz⟩ := hreal i _ hi
  obtain ⟨u', hu'⟩ := hrz
  subst hu'
  obtain ⟨cre', -, -, hJ, -⟩ := hcmt
  -- the reading record is in the journal at `t`, at the commit's position
  have hrec : (stateAt M0 tr t).k.J[cm.journalPosition]? =
      some ⟨(stateAt M0 tr cm.traceIndex).k.η, cre', tg, none⟩ := by
    rw [← List.getElem?_take_of_lt (Nat.lt_succ_self cm.journalPosition), htake, hJ, hpos]
    simp
  have hreads : 0 < MessageMultiset.count μ (journalReads p.dual (stateAt M0 tr t).k.J) :=
    Nat.lt_of_lt_of_le hμ (Nat.le_trans (count_pathReads_ge ht0) (count_journalReads_ge (p := p.dual) hrec))
  have hG5 := payload_provenance hrun.2.1 hrun.2.2 (coreRun_reachable hrun.1 t) p.dual μ
  have hwrites : 0 < MessageMultiset.count μ (journalWrites p.dual (stateAt M0 tr t).k.J) := by omega
  obtain ⟨k, R, hR, hRw⟩ := count_wrJ_pos hwrites
  have hO := originFrom_of_run hrun hcan 0 t (by omega)
  rw [Nat.zero_add] at hO
  have h0 : (stateAt M0 tr 0).k.J.length = 0 := by rw [stateAt_zero]; simp [distributedInit, init]
  obtain ⟨c', hc', -, -, -, -, i0, u0, v0, hi0, hv0⟩ := hO k R (by rw [h0]; exact Nat.zero_le _) hR p.dual μ hRw
  exact ⟨R.actorIdentity, c', hc', i0, u0, v0, hi0, hv0⟩

end Run

/-! ## Call correspondence -/

section

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]
variable {Key Req Res : Type}

/-- **Call correspondence**, the stated proposition `CallCorrespondence`. -/
theorem call_correspondence (ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop)
    (M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)) (P : Call.Protocol Msg Key Req Res) :
    CallCorrespondence (W := W) ℓ M0 P := by
  intro tr t c κ q r Acc RS hrun hcan ht hC1 hC2 hC3
  obtain ⟨creA, cm, hcm, i, u, v, μ, hi, hμ, hrep⟩ := hC1
  obtain ⟨creW, c', hc', i0, u0, v0, hi0, hμ0⟩ := read_written hrun hcan ht hcm hi hμ
  have hKG := hC2 creW c' hc' i0 u0 v0 μ (.ok r) hi0 hμ0 hrep
  obtain ⟨mo, hw, hmsg, -⟩ := writeOccurrence_of_mem hc' hi0 hμ0
  have hrep' : P.reply mo.message = some (κ, .ok r) := by rw [hmsg]; exact hrep
  obtain ⟨ro, q', hro, hcall, hle, hacc, cm', hcm', hRS⟩ := hKG mo κ r hw hrep'
  -- the call `S` read was written through `c`, so it carries `q` (common executor contracts)
  have hro' := hro
  obtain ⟨u2, v2, hs2, hcopy⟩ := hro'
  obtain ⟨c'', hc''i, hc''s⟩ := step_of_stepAt hs2
  obtain ⟨creW', c3, hc3, i3, u3, v3, hi3, hμ3⟩ :=
    read_written hrun hcan ht (mem_of_getElem?_some hc''i) hc''s (Nat.lt_of_le_of_lt (Nat.zero_le _) hcopy)
  rw [Endpoint.dual_dual] at hi3
  have hq := hC3 creW' c3 hc3 i3 u3 v3 ro.message q' hi3 hμ3 hcall
  subst hq
  exact ⟨creW, mo, ro, hw, hrep', hro, hcall, hle, hacc, cm', hcm', hRS⟩

end

end Entelia.SEL
