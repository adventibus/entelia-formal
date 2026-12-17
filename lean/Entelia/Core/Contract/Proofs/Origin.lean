/-
  Entelia-Core — Proofs: message provenance over a run (a consequence of the Concrete Execution Model, kept
  apart from Core's theorems; `spec/core.md`: formalization of the contracts)

  Message provenance (`message_provenance`) counts occurrences over the journal of one state. This file adds
  where each counted occurrence comes from, with the multiset occurrence semantics and no message
  identities:
  * `OriginFrom`: every record of the journal at trace index `t`, from position `p0` on, that
    writes occurrences of `μ` at `p` is the record of a commit of its own executor made at a
    trace index in `[t0, t)`, still in that executor's history retained at `t`, at the same
    journal position, whose local steps write occurrences of `μ` through `p`. A record that a
    restore removed is no source, and the history used is the one retained at `t`, not a
    later one (`originFrom_of_run`);
  * `payload_from_prefix`: when the journal at `t` extends the journal at `t0`, the payload
    at `p` at `t` holds no more occurrences than the payload at `t0` and the records after
    that prefix wrote;
  * `write_owner`: a write through `p` in a commit is by the owner of `p` at the commit's
    start, if nobody but that owner holds `p` there (only the actor acts in a commit).
  Together they give the actual writer of an occurrence read at `t` (`journal_provenance`).
-/

import Entelia.Core.Contract.Proofs.CompositionUnit

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.TypedProgram

set_option linter.unusedSectionVars false

section Origin

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- The origin of the occurrences written by the records of `J` from position `p0` on: each
    comes from a write step of a commit of the record's executor, made at a trace index in
    `[t0, t)`, retained in that executor's history at `t` at the same journal position. -/
def OriginFrom (tr : List (TraceStep W X U E C)) (t0 p0 t : Nat) (J : List (Record U E C)) : Prop :=
  ∀ (k : Nat) r, p0 ≤ k → J[k]? = some r → ∀ (p : Endpoint E) μ, 0 < MessageMultiset.count μ (pathWrites p r.steps) →
    ∃ c ∈ retainedHistory r.actorIdentity (tr.take t), c.journalPosition = k ∧ t0 ≤ c.traceIndex ∧
      c.traceIndex < t ∧
      (∃ st, tr[c.traceIndex]? = some st ∧ ∃ w x n, st.label = .commit r.actorIdentity w x n c.steps) ∧
      ∃ (i : Nat), ∃ u v, c.steps[i]? = some (LocalStep.write p u v) ∧ 0 < MessageMultiset.count μ v

/-- `OriginFrom` across one transition at trace index `t ≥ t0`. -/
theorem originFrom_step {ℓ : C → C → Prop} {M0 : RawState4 U E C}
    {tr : List (TraceStep W X U E C)} {t0 p0 t : Nat} {st : TraceStep W X U E C}
    (hst : tr[t]? = some st) (hstep : CEMStep ℓ M0 st.pre st.label st.post)
    (hcan : CanonicalNamesAll tr) (ht : t0 ≤ t)
    (hsucc : ∀ cre, retainedHistory cre (tr.take (t + 1)) =
      historyStep cre t (retainedHistory cre (tr.take t)) st)
    (hI : OriginFrom tr t0 p0 t st.pre.k.J) : OriginFrom tr t0 p0 (t + 1) st.post.k.J := by
  -- the retained histories at `t` stay retained at `t + 1` except across a restore
  have hkeep : ∀ (cre : ExecutorIdentity U) (c : CommittedExecution E C),
      (∀ i, st.label = .restore i → c.journalPosition < i) →
      c ∈ retainedHistory cre (tr.take t) → c ∈ retainedHistory cre (tr.take (t + 1)) := by
    intro cre c hres hc
    rw [hsucc cre]
    unfold historyStep
    cases hl : st.label with
    | forget => exact hc
    | commit c' w x n lw =>
      dsimp only
      by_cases he : c' = cre
      · rw [if_pos he]
        cases st.pre.right cre with
        | some r => exact List.mem_append_left _ hc
        | none => exact hc
      · rw [if_neg he]; exact hc
    | restore i =>
      dsimp only
      exact List.mem_filter.2 ⟨hc, by simp [hres i hl]⟩
    | acquire => exact hc
    | release => exact hc
    | revoke => exact hc
  -- an old record keeps its origin
  have hold : ∀ (k : Nat) r, p0 ≤ k → st.pre.k.J[k]? = some r →
      (∀ i, st.label = .restore i → k < i) → ∀ (p : Endpoint E) μ, 0 < MessageMultiset.count μ (pathWrites p r.steps) →
      ∃ c ∈ retainedHistory r.actorIdentity (tr.take (t + 1)), c.journalPosition = k ∧ t0 ≤ c.traceIndex ∧
        c.traceIndex < t + 1 ∧
        (∃ st, tr[c.traceIndex]? = some st ∧ ∃ w x n, st.label = .commit r.actorIdentity w x n c.steps) ∧
        ∃ (i : Nat), ∃ u v, c.steps[i]? = some (LocalStep.write p u v) ∧ 0 < MessageMultiset.count μ v := by
    intro k r hk hr hres p μ hμ
    obtain ⟨c, hc, h1, h2, h3, h4, h5⟩ := hI k r hk hr p μ hμ
    exact ⟨c, hkeep r.actorIdentity c (fun i hi => h1 ▸ hres i hi) hc, h1, h2, Nat.lt_succ_of_lt h3, h4, h5⟩
  obtain ⟨s, l, s'⟩ := st
  dsimp only at hstep hI hold hst ⊢
  cases hstep with
  | other hd hne =>
    cases hd with
    | forget =>
      exact fun k r hk hr => hold k r hk hr (fun i hi => by cases hi)
    | acquire =>
      exact fun k r hk hr => hold k r hk hr (fun i hi => by cases hi)
    | release =>
      exact fun k r hk hr => hold k r hk hr (fun i hi => by cases hi)
    | revoke =>
      exact fun k r hk hr => hold k r hk hr (fun i hi => by cases hi)
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | commitEmpty _ _ _ hce =>
      obtain ⟨_, _, _, _, hJ, _⟩ := hce
      rw [hJ]
      intro k r hk hr p μ hμ
      rcases Nat.lt_or_ge k s.k.J.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hr
        exact hold k r hk hr (fun i hi => by cases hi) p μ hμ
      · rcases Nat.lt_or_ge k (s.k.J.length + 1) with hlt' | hge'
        · have hk' : k = s.k.J.length := by omega
          subst hk'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hr
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
          subst hr
          exact absurd hμ (Nat.lt_irrefl _)
        · rw [List.getElem?_eq_none (by simp; omega)] at hr
          cases hr
    | @restore i k' hres =>
      obtain ⟨_, rfl⟩ := hres
      intro k r hk hr p μ hμ
      have hki : k < i := by
        rcases Nat.lt_or_ge k i with h1 | h1
        · exact h1
        · rw [List.getElem?_take, if_neg (by omega)] at hr
          cases hr
      rw [List.getElem?_take, if_pos hki] at hr
      exact hold k r hk hr (fun i' hi => by cases hi; exact hki) p μ hμ
  | @commit cre w x n obs Λ lw a ρ tt rr k' r' hR ha hlx hreal hcom hnext hP =>
    obtain ⟨cre', ⟨_, hw, _⟩, ha', hJ, _⟩ := hcom
    have hcc : cre' = cre := Option.some.inj (ha'.symm.trans ha)
    subst hcc
    rw [hJ]
    intro k r hk hr p μ hμ
    rcases Nat.lt_or_ge k s.k.J.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hr
      exact hold k r hk hr (fun i hi => by cases hi) p μ hμ
    · rcases Nat.lt_or_ge k (s.k.J.length + 1) with hlt' | hge'
      · have hk' : k = s.k.J.length := by omega
        subst hk'
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        dsimp only at hμ ⊢
        obtain ⟨m, d, v, hm, hv⟩ := count_wrP_pos hμ
        have hc' : CanonicalNames x n 1 lw :=
          hcan cre' _ (List.mem_of_getElem? hst) w x n lw rfl _ hR
        obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back (rpath_realizes hreal.1 hc' hP) hm
        have hsw := realizes_write hrz
        subst hsw
        refine ⟨⟨t, s.k.J.length, Λ, lw⟩, ?_, rfl, ht, Nat.lt_succ_self _,
          ⟨_, hst, w, x, n, rfl⟩, m, d, v, hsl, hv⟩
        rw [hsucc cre']
        simp [historyStep, hR]
      · rw [List.getElem?_eq_none (by simp; omega)] at hr
        cases hr

/-- `OriginFrom` from `t0` on, for the records after the journal at `t0`. -/
theorem originFrom_of_run {ℓ : C → C → Prop} {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) (t0 : Nat) :
    ∀ n, t0 + n ≤ tr.length →
      OriginFrom tr t0 (stateAt M0 tr t0).k.J.length (t0 + n) (stateAt M0 tr (t0 + n)).k.J := by
  intro n
  induction n with
  | zero =>
    intro _ k r hk hr
    rw [Nat.add_zero, List.getElem?_eq_none hk] at hr
    cases hr
  | succ n ih =>
    intro hn
    have hlt : t0 + n < tr.length := by omega
    obtain ⟨st, hst⟩ : ∃ st, tr[t0 + n]? = some st :=
      ⟨tr[t0 + n], List.getElem?_eq_getElem hlt⟩
    obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
    rw [show t0 + (n + 1) = t0 + n + 1 by omega, ← hpost]
    exact originFrom_step hst hstep hcan (Nat.le_add_right _ _)
      (fun cre => retainedHistory_succ cre hst) (by rw [hpre]; exact ih (by omega))

/-- The payload at `p` at `t`, from the payload at `t0` and the records after the journal at
    `t0`, when the journal at `t` extends it. -/
theorem payload_from_prefix {ℓ : C → C → Prop} {M0 : RawState4 U E C}
    {tr : List (TraceStep W X U E C)} (hrun : RunHypotheses ℓ M0 tr) {t0 t : Nat}
    (hpre : (stateAt M0 tr t).k.J.take (stateAt M0 tr t0).k.J.length = (stateAt M0 tr t0).k.J)
    (p : Endpoint E) (μ : Msg) :
    MessageMultiset.count μ (payloadAt (stateAt M0 tr t).k.M p) ≤ MessageMultiset.count μ (payloadAt (stateAt M0 tr t0).k.M p) +
      MessageMultiset.count μ (journalWrites p ((stateAt M0 tr t).k.J.drop (stateAt M0 tr t0).k.J.length)) := by
  have hV := stateAt_validE hrun t
  have hV0 := stateAt_validE hrun t0
  have hsplitJ : (stateAt M0 tr t).k.J =
      (stateAt M0 tr t0).k.J ++ (stateAt M0 tr t).k.J.drop (stateAt M0 tr t0).k.J.length := by
    have h := (List.take_append_drop (stateAt M0 tr t0).k.J.length (stateAt M0 tr t).k.J).symm
    rw [hpre] at h
    exact h
  have hLeg := hV.2.1
  rw [hsplitJ] at hLeg
  obtain ⟨ι', i', g', hLeg'⟩ := legalFrom_split _ hLeg
  have hacc := payload_accounting_journal hLeg' p
  have hrep : replayFrom (replayFrom M0 (stateAt M0 tr t0).k.J)
      ((stateAt M0 tr t).k.J.drop (stateAt M0 tr t0).k.J.length) = (stateAt M0 tr t).k.M := by
    rw [← replayFrom_append_all, ← hsplitJ]
    exact hV.2.2.1
  have hrep0 : replayFrom M0 (stateAt M0 tr t0).k.J = (stateAt M0 tr t0).k.M := hV0.2.2.1
  rw [hrep, hrep0] at hacc
  have hc := congrArg (MessageMultiset.count μ) hacc
  rw [MessageMultiset.count_add, MessageMultiset.count_add] at hc
  omega

/-- An occurrence written by a journal is written by one of its records. -/
theorem count_wrJ_pos {μ : Msg} {p : Endpoint E} :
    ∀ {J : List (Record U E C)}, 0 < MessageMultiset.count μ (journalWrites p J) →
      ∃ (k : Nat), ∃ r, J[k]? = some r ∧ 0 < MessageMultiset.count μ (pathWrites p r.steps)
  | [], h => absurd h (Nat.lt_irrefl _)
  | r :: J, h => by
    change 0 < MessageMultiset.count μ (pathWrites p r.steps + journalWrites p J) at h
    rw [MessageMultiset.count_add] at h
    by_cases h1 : 0 < MessageMultiset.count μ (pathWrites p r.steps)
    · exact ⟨0, r, rfl, h1⟩
    · obtain ⟨k, r', hk, hr'⟩ := count_wrJ_pos (μ := μ) (p := p) (J := J) (by omega)
      exact ⟨k + 1, r', by simpa using hk, hr'⟩

/-- Message provenance: an occurrence of `μ` in the payload at `p` at `t` that
    was not there at `t0`, when the journal at `t` extends the journal at `t0`, was written
    through `p` by a commit made at a trace index in `[t0, t)` and retained, at `t`, in the
    history of its executor `creW`, the executor of its record. -/
theorem journal_provenance {ℓ : C → C → Prop} {M0 : RawState4 U E C}
    {tr : List (TraceStep W X U E C)} (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr)
    {t0 t : Nat} (h0t : t0 ≤ t) (ht : t ≤ tr.length)
    (hpre : (stateAt M0 tr t).k.J.take (stateAt M0 tr t0).k.J.length = (stateAt M0 tr t0).k.J)
    {p : Endpoint E} {μ : Msg} (h0 : MessageMultiset.count μ (payloadAt (stateAt M0 tr t0).k.M p) = 0)
    (hpos : 0 < MessageMultiset.count μ (payloadAt (stateAt M0 tr t).k.M p)) :
    ∃ (k : Nat), ∃ r, (stateAt M0 tr t0).k.J.length ≤ k ∧ (stateAt M0 tr t).k.J[k]? = some r ∧
      ∃ c ∈ retainedHistory r.actorIdentity (tr.take t), c.journalPosition = k ∧ t0 ≤ c.traceIndex ∧
        c.traceIndex < t ∧
        (∃ st, tr[c.traceIndex]? = some st ∧ ∃ w x n, st.label = .commit r.actorIdentity w x n c.steps) ∧
        ∃ (i : Nat), ∃ u v, c.steps[i]? = some (LocalStep.write p u v) ∧ 0 < MessageMultiset.count μ v := by
  have hacc := payload_from_prefix hrun hpre p μ
  rw [h0, Nat.zero_add] at hacc
  have hw : 0 < MessageMultiset.count μ (journalWrites p ((stateAt M0 tr t).k.J.drop (stateAt M0 tr t0).k.J.length)) := by
    omega
  -- some record after the prefix writes an occurrence of `μ` at `p`
  obtain ⟨k, r, hr, hk⟩ := count_wrJ_pos hw
  rw [List.getElem?_drop] at hr
  have hO := originFrom_of_run hrun hcan t0 (t - t0) (by omega)
  rw [show t0 + (t - t0) = t by omega] at hO
  exact ⟨_, r, Nat.le_add_right _ _, hr, hO _ r (Nat.le_add_right _ _) hr p μ hk⟩

/-- Attribution: a write through `p` in a commit is by the executor that owns
    `p` at the commit's start. Only the actor acts in a commit, so an endpoint another
    executor owns stays with it, and a write needs its endpoint. -/
theorem write_owner {ℓ : C → C → Prop} {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat}
    {st : TraceStep W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat} {lw : List (LocalStep E C)}
    (hst : tr[t]? = some st) (hl : st.label = .commit cre w x n lw) {i : Nat} {p : Endpoint E} {u v : C}
    (hi : lw[i]? = some (.write p u v)) {creO : ExecutorIdentity U}
    (hO : OwnerIs M0 (stateAt M0 tr t) creO p) : creO = cre := by
  obtain ⟨hpre, -, hstep⟩ := coreRun_at hrun.1 hst
  rw [hl] at hstep
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨_, _, a, _, tt, _, hR, ha, hrp, hP, hcom⟩ := cemStep_commit_realization hstep hne
  have hc : CanonicalNames x n 1 lw := hcan cre st (List.mem_of_getElem? hst) w x n lw hl _ hR
  obtain ⟨_, ⟨_, hw, _⟩, _, _, _⟩ := hcom
  obtain ⟨t0, ht0, hrz⟩ := (rpath_realizes hrp hc hP).2 _ _ hi
  have ht0' : t0 = .write p u v := hrz
  subst ht0'
  obtain ⟨hpre1, -, -, -⟩ := path_split hw ht0
  have hact : actor (applyPath st.pre.k.M (tt.take i)) (GlobalStep.write p u v) = some a :=
    path_actor hw ht0
  obtain ⟨aO, haO, hownO⟩ := hO
  rw [← hpre] at haO hownO
  by_cases he : aO = a
  · subst he
    rw [ha] at haO
    exact (Option.some.inj haO).symm
  · have hk := path_owner_keep hpre1 he hownO
    have : ownerOf (applyPath st.pre.k.M (tt.take i)) p = some a := hact
    rw [hk] at this
    exact absurd (Option.some.inj this) he

end Origin

end Entelia.Core
