/-
  Entelia-Core — Proofs: the composition unit (`spec/core.md`: the composition unit, steps 2–5)

  Provisioning, handover, delivery and acceptance compose: `B` was created with the data `v`,
  `A` and `B` hold the two ends of the handover channel, and `B` has persistent access to `R`
  through the endpoint `A` delivered.

  The only fact that is not a direct use of an earlier theorem is that the `env` occurrence `B` accepts is
  `env(d)`. It is message provenance over the journal of the acceptance state, with the multiset occurrence
  semantics and no message identities:
  * the payload at `g` when `B` reads is what the retained records wrote at `g` and was not
    read (`payload_accounting_journal`, `payload_accounting_path`), counted per message;
  * the retained journal starts with the journal right after the provisioning commit (the
    child, created there, exists until the acceptance, so no restore goes below it);
  * in the provisioning commit, `g`'s channel is new at the dup that allocates it, and the
    steps after it write no `env` occurrence on `g` (single delivery in that commit);
  * a later retained record that writes at `g` is a commit of `A`, who holds `g` at every
    commit boundary (handover end kept): an actor writes only through endpoints it owns, and nobody else's
    commit moves `A`'s endpoints. That commit is in `A`'s history retained at the
    acceptance, at the same journal position, so single delivery or the delivery's one `env(d)` applies;
  * in `B`'s commit, the steps before the read write nothing at `g` (`B` is not `A`).
  A record removed by a restore is never a source: the accounting is over the journal the
  acceptance state replays, and each record's origin is followed in the history retained
  at that state, not in a final one.
-/

import Entelia.Core.Contract.Proofs.Registration

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.TypedProgram

set_option linter.unusedSectionVars false

/-! ## Writes, journals and views -/

section Generic

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C] {ℓ : C → C → Prop}

/-- An actor writes only through endpoints it owns: a path of `a` writes nothing at an
    endpoint another executor owns. -/
theorem wrP_eq_zero_of_not_owner {a c : U} {r : Endpoint E} :
    ∀ {M : RawState4 U E C} {t : List (GlobalStep U E C)},
      ExecutionPath ℓ a M t → ownerOf M r = some c → c ≠ a → pathWrites r t = 0
  | _, [], _, _, _ => rfl
  | M, t0 :: w, ⟨hl, ha, hw⟩, ho, hca => by
    have h1 : stepWrites r t0 = 0 := by
      cases t0 with
      | write q d v =>
        show (if q = r then v else 0) = 0
        by_cases hq : q = r
        · subst hq
          have ha' : ownerOf M q = some a := ha
          rw [ho] at ha'
          exact absurd (Option.some.inj ha') hca
        · rw [if_neg hq]
      | compute => rfl
      | read => rfl
      | spawn => rfl
      | duplicate => rfl
      | transfer => rfl
      | close => rfl
      | terminate => rfl
    show stepWrites r t0 + pathWrites r w = 0
    rw [h1, wrP_eq_zero_of_not_owner hw (step_owner_keep hl ha hca ho) hca, CommMonoid.add_zero]

theorem replayFrom_append_all :
    ∀ (M : RawState4 U E C) (A B : List (Record U E C)),
      replayFrom M (A ++ B) = replayFrom (replayFrom M A) B
  | _, [], _ => rfl
  | M, j :: A, B => replayFrom_append_all (applyPath M j.steps) A B

/-- The records after a prefix are legal from the state the prefix replays to. -/
theorem legalFrom_split :
    ∀ {M : RawState4 U E C} {ι : Identities U E} {i g : Nat} (A : List (Record U E C))
      {B : List (Record U E C)},
      LegalFrom ℓ M ι i g (A ++ B) → ∃ ι' i' g', LegalFrom ℓ (replayFrom M A) ι' i' g' B
  | _, ι, i, g, [], _, h => ⟨ι, i, g, h⟩
  | _, _, _, _, _ :: A, _, ⟨_, _, _, hrest⟩ => legalFrom_split A hrest

/-- The view a legal local path reaches. -/
theorem localExecutionPath_viewAfterSteps :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)} {r : Option (LocalView E C)},
      LocalExecutionPath ℓ Λ w r → viewAfterSteps Λ w = r
  | _, [], _, h => h.symm
  | Λ, t :: w, r, ⟨_, h⟩ => by
    show (applyLocalStep Λ t).bind (fun Λ' => viewAfterSteps Λ' w) = r
    cases hl : applyLocalStep Λ t with
    | some Λ' =>
      rw [hl] at h
      exact localExecutionPath_viewAfterSteps h
    | none =>
      rw [hl] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- A legal local path that ends the executor ends with `terminate`. -/
theorem localExecutionPath_none :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)},
      LocalExecutionPath ℓ Λ w none → ∃ m, w[m]? = some .terminate ∧ m + 1 = w.length
  | _, [], h => by cases h
  | Λ, t :: w, ⟨_, h⟩ => by
    cases hl : applyLocalStep Λ t with
    | some Λ' =>
      rw [hl] at h
      obtain ⟨m, hm, hlen⟩ := localExecutionPath_none h
      exact ⟨m + 1, by simpa using hm, by simp [hlen]⟩
    | none =>
      rw [hl] at h
      obtain ⟨rfl, -⟩ := h
      cases t <;> simp [applyLocalStep] at hl
      exact ⟨0, rfl, rfl⟩

end Generic

section Counting

variable {U E Msg : Type} [DecidableEq U] [DecidableEq E] [DecidableEq Msg]

/-- An occurrence written by a path is written by one of its steps. -/
theorem count_wrP_pos {μ : Msg} {g : Endpoint E} :
    ∀ {t : List (GlobalStep U E (MessageMultiset Msg))}, 0 < MessageMultiset.count μ (pathWrites g t) →
      ∃ (m : Nat), ∃ d v, t[m]? = some (GlobalStep.write g d v) ∧ 0 < MessageMultiset.count μ v
  | [], h => absurd h (Nat.lt_irrefl _)
  | t0 :: w, h => by
    change 0 < MessageMultiset.count μ (stepWrites g t0 + pathWrites g w) at h
    rw [MessageMultiset.count_add] at h
    by_cases h1 : 0 < MessageMultiset.count μ (stepWrites g t0)
    · cases t0 with
      | write q d v =>
        by_cases hq : q = g
        · subst hq
          refine ⟨0, d, v, rfl, ?_⟩
          have : stepWrites q (GlobalStep.write q d v : GlobalStep U E (MessageMultiset Msg)) = v := if_pos rfl
          rwa [this] at h1
        · have : stepWrites g (GlobalStep.write q d v : GlobalStep U E (MessageMultiset Msg)) = 0 := if_neg hq
          rw [this, MessageMultiset.count_zero] at h1
          exact absurd h1 (Nat.lt_irrefl _)
      | compute => exact absurd h1 (Nat.lt_irrefl _)
      | read => exact absurd h1 (Nat.lt_irrefl _)
      | spawn => exact absurd h1 (Nat.lt_irrefl _)
      | duplicate => exact absurd h1 (Nat.lt_irrefl _)
      | transfer => exact absurd h1 (Nat.lt_irrefl _)
      | close => exact absurd h1 (Nat.lt_irrefl _)
      | terminate => exact absurd h1 (Nat.lt_irrefl _)
    · obtain ⟨m, d, v, hm, hv⟩ := count_wrP_pos (μ := μ) (g := g) (t := w) (by omega)
      exact ⟨m + 1, d, v, by simpa using hm, hv⟩

/-- No record writes an occurrence of `μ` at `g`: the journal writes none. -/
theorem count_wrJ_zero {μ : Msg} {g : Endpoint E} :
    ∀ {J : List (Record U E (MessageMultiset Msg))},
      (∀ (k : Nat) r, J[k]? = some r → MessageMultiset.count μ (pathWrites g r.steps) = 0) →
      MessageMultiset.count μ (journalWrites g J) = 0
  | [], _ => rfl
  | r :: J, h => by
    change MessageMultiset.count μ (pathWrites g r.steps + journalWrites g J) = 0
    rw [MessageMultiset.count_add, h 0 r rfl,
      count_wrJ_zero (fun k r' hk => h (k + 1) r' (by simpa using hk))]

end Counting

/-! ## Retained histories -/

section History

variable {W X U E C : Type} [DecidableEq U]

/-- A commit keeps every retained commit of every executor. -/
theorem mem_historyStep_commit {cre : ExecutorIdentity U} {j : Nat} {h : List (CommittedExecution E C)}
    {st : TraceStep W X U E C} {c' : ExecutorIdentity U} {w : W} {x : X} {n : Nat} {lw : List (LocalStep E C)}
    (hl : st.label = .commit c' w x n lw) {c : CommittedExecution E C} (hc : c ∈ h) :
    c ∈ historyStep cre j h st := by
  unfold historyStep
  rw [hl]
  dsimp only
  by_cases he : c' = cre
  · rw [if_pos he]
    cases st.pre.right cre with
    | some r => exact List.mem_append_left _ hc
    | none => exact hc
  · rw [if_neg he]
    exact hc

end History

/-! ## The journal invariant -/

section Journal

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- Provenance of the occurrences the records from position `p0` on write at `g`: each is
    written by a write step of a commit of `creA`, made after `j2` and before `t`, retained in
    `h` at the same journal position. -/
def WritesFrom (tr : List (TraceStep W X U E C)) (creA : ExecutorIdentity U) (g : Endpoint E) (j2 p0 t : Nat)
    (J : List (Record U E C)) (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat) r, p0 ≤ k → J[k]? = some r → ∀ μ, 0 < MessageMultiset.count μ (pathWrites g r.steps) →
    ∃ c ∈ h, c.journalPosition = k ∧ j2 < c.traceIndex ∧ c.traceIndex < t ∧
      (∃ st, tr[c.traceIndex]? = some st ∧ ∃ w x n, st.label = .commit creA w x n c.steps) ∧
      ∃ (i : Nat), ∃ u v, c.steps[i]? = some (LocalStep.write g u v) ∧ 0 < MessageMultiset.count μ v

theorem writesFrom_mono {tr : List (TraceStep W X U E C)} {creA : ExecutorIdentity U} {g : Endpoint E}
    {j2 p0 t : Nat} {J : List (Record U E C)} {h : List (CommittedExecution E C)}
    (hI : WritesFrom tr creA g j2 p0 t J h) : WritesFrom tr creA g j2 p0 (t + 1) J h := by
  intro k r hk hr μ hμ
  obtain ⟨c, hc, h1, h2, h3, h4, h5⟩ := hI k r hk hr μ hμ
  exact ⟨c, hc, h1, h2, Nat.lt_succ_of_lt h3, h4, h5⟩

theorem writesFrom_append {tr : List (TraceStep W X U E C)} {creA : ExecutorIdentity U} {g : Endpoint E}
    {j2 p0 t : Nat} {J : List (Record U E C)} {h h' : List (CommittedExecution E C)}
    {r0 : Record U E C} (hI : WritesFrom tr creA g j2 p0 t J h) (hsub : ∀ c ∈ h, c ∈ h')
    (hnew : ∀ μ, 0 < MessageMultiset.count μ (pathWrites g r0.steps) →
      ∃ c ∈ h', c.journalPosition = J.length ∧ j2 < c.traceIndex ∧ c.traceIndex < t + 1 ∧
        (∃ st, tr[c.traceIndex]? = some st ∧ ∃ w x n, st.label = .commit creA w x n c.steps) ∧
        ∃ (i : Nat), ∃ u v, c.steps[i]? = some (LocalStep.write g u v) ∧ 0 < MessageMultiset.count μ v) :
    WritesFrom tr creA g j2 p0 (t + 1) (J ++ [r0]) h' := by
  intro k r hk hr μ hμ
  rcases Nat.lt_or_ge k J.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hr
    obtain ⟨c, hc, h1, h2, h3, h4, h5⟩ := hI k r hk hr μ hμ
    exact ⟨c, hsub c hc, h1, h2, Nat.lt_succ_of_lt h3, h4, h5⟩
  · rcases Nat.lt_or_ge k (J.length + 1) with hlt' | hge'
    · have hk' : k = J.length := by omega
      subst hk'
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hr
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      exact hnew μ hμ
    · rw [List.getElem?_eq_none (by simp; omega)] at hr
      cases hr

theorem writesFrom_restore {tr : List (TraceStep W X U E C)} {creA : ExecutorIdentity U} {g : Endpoint E}
    {j2 p0 t : Nat} {J : List (Record U E C)} {h : List (CommittedExecution E C)}
    (hI : WritesFrom tr creA g j2 p0 t J h) (i : Nat) :
    WritesFrom tr creA g j2 p0 (t + 1) (J.take i)
      (h.filter (fun c => decide (c.journalPosition < i))) := by
  intro k r hk hr μ hμ
  have hki : k < i := by
    rcases Nat.lt_or_ge k i with h1 | h1
    · exact h1
    · rw [List.getElem?_take, if_neg (by omega)] at hr
      cases hr
  rw [List.getElem?_take, if_pos hki] at hr
  obtain ⟨c, hc, h1, h2, h3, h4, h5⟩ := hI k r hk hr μ hμ
  exact ⟨c, List.mem_filter.2 ⟨hc, by simp [h1, hki]⟩, h1, h2, Nat.lt_succ_of_lt h3, h4, h5⟩

/-- A realized write is the local write. -/
theorem realizes_write {a : U} {sl : LocalStep E C} {p : Endpoint E} {d v : C}
    (h : Realizes a sl (.write p d v)) : sl = .write p d v := by
  cases sl with
  | write p' d' v' =>
    have h' : (GlobalStep.write p d v : GlobalStep U E C) = .write p' d' v' := h
    cases h'
    rfl
  | compute => cases h
  | read => obtain ⟨_, h'⟩ := h; cases h'
  | spawn => obtain ⟨_, h'⟩ := h; cases h'
  | duplicate => obtain ⟨_, h'⟩ := h; cases h'
  | transfer => obtain ⟨_, h'⟩ := h; cases h'
  | close => cases h
  | terminate => cases h

/-- `WritesFrom` across one transition of the run at trace index `t > j2`, while `A` owns
    `g` at its source. -/
theorem writesFrom_step {ℓ : C → C → Prop} {M0 : RawState4 U E C}
    {tr : List (TraceStep W X U E C)} {creA : ExecutorIdentity U} {g : Endpoint E} {j2 p0 t : Nat}
    {st : TraceStep W X U E C} (hst : tr[t]? = some st)
    (hstep : CEMStep ℓ M0 st.pre st.label st.post) (hcan : CanonicalNamesFor creA tr)
    (hA : ∃ aA, (identities M0 st.pre.k.J).executor aA = some creA ∧ ownerOf st.pre.k.M g = some aA)
    (ht : j2 < t) {h : List (CommittedExecution E C)}
    (hI : WritesFrom tr creA g j2 p0 t st.pre.k.J h) :
    WritesFrom tr creA g j2 p0 (t + 1) st.post.k.J (historyStep creA t h st) := by
  obtain ⟨s, l, s'⟩ := st
  dsimp only at hstep hA hI ⊢
  cases hstep with
  | other hd hne =>
    cases hd with
    | forget => exact writesFrom_mono hI
    | acquire => exact writesFrom_mono hI
    | release => exact writesFrom_mono hI
    | revoke => exact writesFrom_mono hI
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR hid _ hce =>
      obtain ⟨_, _, _, _, hJ, _⟩ := hce
      rw [hJ]
      refine writesFrom_append hI
        (fun c hc => mem_historyStep_commit (c' := cre) (w := w) (x := x) (n := n) (lw := []) rfl hc) ?_
      intro μ hμ
      exact absurd hμ (Nat.lt_irrefl _)
    | @restore i k' hres =>
      obtain ⟨_, rfl⟩ := hres
      exact writesFrom_restore hI i
  | @commit cre w x n obs Λ lw a ρ tt rr k' r' hR ha hlx hreal hcom hnext hP =>
    obtain ⟨_, ⟨_, hw, _⟩, _, hJ, _⟩ := hcom
    rw [hJ]
    by_cases hc : cre = creA
    · subst hc
      have hhs : historyStep cre t h ⟨s, .commit cre w x n lw, { s with k := k', right := setAt s.right cre r' }⟩ =
          h ++ [⟨t, s.k.J.length, Λ, lw⟩] := by
        simp [historyStep, hR]
      rw [hhs]
      refine writesFrom_append hI (fun c hc => List.mem_append_left _ hc) ?_
      intro μ hμ
      obtain ⟨m, d, v, hm, hv⟩ := count_wrP_pos hμ
      have hc' : CanonicalNames x n 1 lw :=
        hcan _ (List.mem_of_getElem? hst) w x n lw rfl _ hR
      obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back (rpath_realizes hreal.1 hc' hP) hm
      have hsw := realizes_write hrz
      subst hsw
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, ht,
        Nat.lt_succ_self _, ⟨_, hst, w, x, n, rfl⟩, m, d, v, hsl, hv⟩
    · have hhs : historyStep creA t h ⟨s, .commit cre w x n lw, { s with k := k', right := setAt s.right cre r' }⟩ = h := by
        simp only [historyStep, if_neg hc]
      rw [hhs]
      refine writesFrom_append hI (fun c hc => hc) ?_
      intro μ hμ
      obtain ⟨aA, hAid, hAown⟩ := hA
      have hne : aA ≠ a := by
        intro he
        subst he
        rw [ha] at hAid
        exact hc (Option.some.inj hAid)
      have h0 : pathWrites g tt = 0 := wrP_eq_zero_of_not_owner hw hAown hne
      change 0 < MessageMultiset.count μ (pathWrites g tt) at hμ
      rw [h0, MessageMultiset.count_zero] at hμ
      exact absurd hμ (Nat.lt_irrefl _)

/-- How one transition changes the journal: a record appended, a prefix kept, or nothing. -/
theorem journal_step {ℓ : C → C → Prop} {M0 : RawState4 U E C} {s s' : DEMState W X U E C}
    {l : Label W X U E C} (h : CEMStep ℓ M0 s l s') :
    (∃ r0, s'.k.J = s.k.J ++ [r0]) ∨ (∃ i, s'.k.J = s.k.J.take i) ∨ s'.k.J = s.k.J := by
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
      exact .inr (.inl ⟨i, rfl⟩)
  | commit _ _ _ _ hcom _ _ =>
    obtain ⟨_, _, _, hJ, _⟩ := hcom
    exact .inl ⟨_, hJ⟩

end Journal

/-! ## The composition unit, steps 2–5 -/

section Unit

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

theorem stateAt_validE {ℓ : C → C → Prop} {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (hrun : RunHypotheses ℓ M0 tr) (j : Nat) : ValidE ℓ M0 (stateAt M0 tr j).k :=
  reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
    (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed hrun.1 j))

theorem lt_length_of_getElem?_eq_some {α : Type} {l : List α} {j : Nat} {a : α} (h : l[j]? = some a) :
    j < l.length := by
  rcases Nat.lt_or_ge j l.length with h1 | h1
  · exact h1
  · simp [List.getElem?_eq_none h1] at h

/-- The actor of a step of a path is the path's actor. -/
theorem path_actor {ℓ : C → C → Prop} {a : U} {M : RawState4 U E C} {t : List (GlobalStep U E C)}
    {m : Nat} {t0 : GlobalStep U E C} (hw : ExecutionPath ℓ a M t) (ht : t[m]? = some t0) :
    actor (applyPath M (t.take m)) t0 = some a := by
  have hlt : m < t.length := lt_length_of_getElem?_eq_some ht
  have hd : t.drop m = t0 :: t.drop (m + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    congr
    exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ht)
  have ht' : t = t.take m ++ t0 :: t.drop (m + 1) := by
    rw [← hd, List.take_append_drop]
  have hw' := hw
  rw [ht'] at hw'
  obtain ⟨_, ⟨_, hact, _⟩⟩ := execPath_append hw'
  exact hact

/-- The composition unit, steps 2–5 (`CompositionUnit`). -/
theorem composition_unit (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E Msg)
    (ρE : EnvironmentInterpretation E C) (P : Provider.Role E Msg) :
    CompositionUnit (W := W) ℓ M0 π ρE P := by
  intro tr creA creP creB creR j2 j4 j5 j cb v hd d hrun hcan hAcb hH
  obtain ⟨h24, h45, h5j, ⟨ΛP, lwP, m, S, i, q, acc, hcomP, heff, -, hnoP, -, hBq⟩,
    hAg, ⟨ΛA, lwA, r, hcomA, hdel, -, -⟩, hH2, hBh, hconfB,
    ⟨ΛB, lwB, hcomB, hpendB, hendB⟩, hRd, hBd, hkept⟩ := hH
  have hgh : hd.childEnd.dual = hd.requesterEnd := by
    show (⟨hd.f, hd.σ.flip.flip⟩ : Endpoint E) = ⟨hd.f, hd.σ⟩
    rw [Sign.flip_flip]
  -- the provisioning commit at `j2`
  have hcomP' := hcomP
  obtain ⟨stP, wP, xP, nP, rP, hjP, hlP, hRP, -⟩ := hcomP'
  obtain ⟨hpreP, hpostP, hstepP⟩ := coreRun_at hrun.1 hjP
  rw [hlP] at hstepP
  have hneP : lwP ≠ [] := fun h0 => by have := heff.1; simp [h0] at this
  obtain ⟨_, _, _, _, _, _, hRP', -⟩ := cemStep_commit_realization hstepP hneP
  have hcP : CanonicalNames xP nP 1 lwP := hcan creP stP (List.mem_of_getElem? hjP) wP xP nP lwP hlP _ hRP'
  have hVP := stateAt_validE hrun j2
  have hVP1 := stateAt_validE hrun (j2 + 1)
  obtain ⟨b0, hb0dom, hb0q, hb0v, -⟩ :=
    Provider.spawned_child hstepP hcP (by rw [hpreP]; exact hVP.1) heff.1
  rw [hpostP] at hb0q hb0v
  rw [hpreP] at hb0dom
  obtain ⟨bq, hbqid, hbqown⟩ := hBq
  rw [hb0q] at hbqown
  have hbb : b0 = bq := Option.some.inj hbqown
  rw [hbb] at hb0dom hb0v
  -- `B` is new at `j2`: its identity is allocated by the provisioning record
  obtain ⟨aP, tP, haP, hwP, hMP, hcmP, hrealP, -, -, -⟩ := coreRun_commit_realization hrun (hcan creP) hcomP hneP
  have hcmP' := hcmP
  obtain ⟨_, ⟨_, _, _⟩, _, hJP, _⟩ := hcmP'
  obtain ⟨p, hp⟩ : ∃ p, (stateAt M0 tr j2).k.J.length = p := ⟨_, rfl⟩
  have hlenP : (stateAt M0 tr (j2 + 1)).k.J.length = p + 1 := by rw [hJP]; simp [hp]
  obtain ⟨mB, hcreB⟩ : ∃ mB, creB = .allocated (stateAt M0 tr j2).k.η (p + 1) mB := by
    have hid := hbqid
    rw [identities_commit hJP, hp] at hid
    rcases idPath_exec_cases hid with h1 | h1
    · have : ((identities M0 (stateAt M0 tr j2).k.J).executor bq).isSome = true := by rw [h1]; rfl
      exact absurd ((hVP.2.2.2.2.1 bq).1 this) hb0dom
    · exact h1
  -- every state from `j2 + 1` to `j` keeps the provisioning record
  have hBlen : ∀ t, j2 + 1 ≤ t → t ≤ j → p + 1 ≤ (stateAt M0 tr t).k.J.length := by
    intro t h1 h2
    obtain ⟨b, hb, -⟩ := hBh t h1 h2
    rw [hcreB] at hb
    exact alloc_le_length hb
  have hAB : creA ≠ creB := by
    intro he
    obtain ⟨a0, ha0, -⟩ := hAcb
    rw [he, hcreB] at ha0
    have := alloc_le_length ha0
    rw [hp] at this
    omega
  have hj5 : j5 < tr.length := by
    obtain ⟨_, _, _, _, _, h1, _⟩ := hcomB
    exact lt_length_of_getElem?_eq_some h1
  -- the journal invariant from `j2 + 1` to `j5`
  have key : ∀ n, j2 + 1 + n ≤ j5 →
      (stateAt M0 tr (j2 + 1 + n)).k.J.take (p + 1) = (stateAt M0 tr (j2 + 1)).k.J ∧
      WritesFrom tr creA hd.requesterEnd j2 (p + 1) (j2 + 1 + n) (stateAt M0 tr (j2 + 1 + n)).k.J
        (retainedHistory creA (tr.take (j2 + 1 + n))) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      refine ⟨List.take_of_length_le (by omega), ?_⟩
      intro k r hk hr
      rw [List.getElem?_eq_none (by rw [hlenP]; omega)] at hr
      cases hr
    | succ n ih =>
      intro hn
      obtain ⟨hpre, hI⟩ := ih (by omega)
      have hlt : j2 + 1 + n < tr.length := by omega
      obtain ⟨st, hst⟩ : ∃ st, tr[j2 + 1 + n]? = some st :=
        ⟨tr[j2 + 1 + n], List.getElem?_eq_getElem hlt⟩
      obtain ⟨hpre', hpost', hstep⟩ := coreRun_at hrun.1 hst
      have hsucc := retainedHistory_succ creA hst
      rw [show j2 + 1 + (n + 1) = j2 + 1 + n + 1 by omega, hsucc, ← hpost']
      refine ⟨?_, ?_⟩
      · have hL := hBlen (j2 + 1 + n) (by omega) (by omega)
        have hL' := hBlen (j2 + 1 + n + 1) (by omega) (by omega)
        rw [← hpost'] at hL'
        rw [← hpre'] at hL hpre
        rcases journal_step hstep with ⟨r0, hJ⟩ | ⟨i0, hJ⟩ | hJ
        · rw [hJ, List.take_append_of_le_length hL, hpre]
        · rw [hJ] at hL' ⊢
          rw [List.take_take, ← hpre]
          congr 1
          simp only [List.length_take] at hL'
          omega
        · rw [hJ, hpre]
      · refine writesFrom_step hst hstep (hcan creA) ?_ (by omega) (by rw [hpre']; exact hI)
        rw [hpre']
        exact hAg _ (by omega) (by omega)
  obtain ⟨hpre5, hI5⟩ := key (j5 - (j2 + 1)) (by omega)
  rw [show j2 + 1 + (j5 - (j2 + 1)) = j5 by omega] at hpre5 hI5
  -- no `env` occurrence other than `env(d)` is in the payload at `g` before `B`'s commit
  have hrec : ∀ μ d'', π.env μ = some d'' → d'' ≠ d → ∀ (k : Nat) rc,
      (stateAt M0 tr j5).k.J[p + 1 + k]? = some rc → MessageMultiset.count μ (pathWrites hd.requesterEnd rc.steps) = 0 := by
    intro μ d'' henv hne k rc hrc
    rcases Nat.eq_zero_or_pos (MessageMultiset.count μ (pathWrites hd.requesterEnd rc.steps)) with h0 | hpos
    · exact h0
    exfalso
    obtain ⟨c, hc, -, hc2, hc3, ⟨st, hst, w, x, n, hl⟩, i0, u0, v0, hi0, hv0⟩ :=
      hI5 (p + 1 + k) rc (by omega) hrc μ hpos
    have hc' : c ∈ retainedHistory creA (tr.take (j5 + 1)) := by
      obtain ⟨st5, w5, x5, n5, r5, h5, hl5, -, -⟩ := hcomB
      rw [retainedHistory_succ creA h5]
      exact mem_historyStep_commit hl5 hc
    by_cases h4 : c.traceIndex = j4
    · obtain ⟨stA, wA, xA, nA, rA, hjA, hlA, -, -⟩ := hcomA
      rw [h4, hjA] at hst
      cases hst
      rw [hlA] at hl
      cases hl
      obtain ⟨⟨i1, u1, v1, μ1, -, henv1, -, huniq⟩, -⟩ := hdel
      obtain ⟨-, rfl⟩ := huniq i0 u0 v0 μ hi0 (by rw [henv]; exact Option.some_ne_none _) hv0
      rw [henv1] at henv
      exact hne (Option.some.inj henv).symm
    · exact hH2 c hc' h4 hc2 (by omega) i0 u0 v0 hi0 ⟨d'', μ, henv, hv0⟩
  -- the payload at `g` right after the provisioning commit has no `env` occurrence
  have hP0 : ∀ μ d'', π.env μ = some d'' → MessageMultiset.count μ (payloadAt (stateAt M0 tr (j2 + 1)).k.M hd.requesterEnd) = 0 := by
    intro μ d'' henv
    obtain ⟨cb', -, h1, -, -⟩ := handover_steps heff rfl
    obtain ⟨t0, ht0, c0, hc0⟩ := hrealP.2 _ _ h1
    rw [hc0] at ht0
    obtain ⟨-, hleg, hrest, hsplit⟩ := path_split hwP ht0
    have hleg0 := hleg
    obtain ⟨_, _, _, hfL⟩ := hleg0
    have hz : payloadAt (applyPath (stateAt M0 tr j2).k.M (tP.take hd.dupIndex)) hd.requesterEnd = 0 := by
      unfold payloadAt
      rw [dif_neg (show ¬ hd.requesterEnd.channel ∈ _ from hfL)]
    have hz' := payload_accounting_step hleg hd.requesterEnd
    have hdup : payloadAt (apply (applyPath (stateAt M0 tr j2).k.M (tP.take hd.dupIndex))
        (.duplicate aP c0 q hd.f hd.σ)) hd.requesterEnd = 0 := by
      have e1 : stepReads hd.requesterEnd (GlobalStep.duplicate aP c0 q hd.f hd.σ : GlobalStep U E C) = 0 := rfl
      have e2 : stepWrites hd.requesterEnd (GlobalStep.duplicate aP c0 q hd.f hd.σ : GlobalStep U E C) = 0 := rfl
      rw [e1, e2, CommMonoid.add_zero, CommMonoid.add_zero, hz] at hz'
      exact hz'
    have hpath := payload_accounting_path (executionPath_legalPath hrest) hd.requesterEnd
    rw [hdup, CommMonoid.zero_add, ← hsplit, ← hMP] at hpath
    have hc := congrArg (MessageMultiset.count μ) hpath
    rw [MessageMultiset.count_add] at hc
    rcases Nat.eq_zero_or_pos (MessageMultiset.count μ (pathWrites hd.requesterEnd (tP.drop (hd.dupIndex + 1)))) with hw0 | hwpos
    · omega
    exfalso
    obtain ⟨mm, d1, v1, hmm, hv1⟩ := count_wrP_pos hwpos
    rw [List.getElem?_drop] at hmm
    obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hrealP hmm
    have hsw := realizes_write hrz
    subst hsw
    exact hnoP _ d1 v1 hsl ⟨d'', μ, henv, hv1⟩
  -- the payload at `g` in the state before `B`'s commit
  have hV5 := stateAt_validE hrun j5
  have hBad : ∀ μ d'', π.env μ = some d'' → d'' ≠ d →
      MessageMultiset.count μ (payloadAt (stateAt M0 tr j5).k.M hd.requesterEnd) = 0 := by
    intro μ d'' henv hne
    have hsplitJ : (stateAt M0 tr j5).k.J =
        (stateAt M0 tr (j2 + 1)).k.J ++ (stateAt M0 tr j5).k.J.drop (p + 1) := by
      rw [← hpre5, List.take_append_drop]
    have hLeg := hV5.2.1
    rw [hsplitJ] at hLeg
    obtain ⟨ι', i', g', hLeg'⟩ := legalFrom_split _ hLeg
    have hacc := payload_accounting_journal hLeg' hd.requesterEnd
    have hrep : replayFrom (replayFrom M0 (stateAt M0 tr (j2 + 1)).k.J)
        ((stateAt M0 tr j5).k.J.drop (p + 1)) = (stateAt M0 tr j5).k.M := by
      rw [← replayFrom_append_all, ← hsplitJ]
      exact hV5.2.2.1
    have hrep1 : replayFrom M0 (stateAt M0 tr (j2 + 1)).k.J = (stateAt M0 tr (j2 + 1)).k.M :=
      hVP1.2.2.1
    rw [hrep, hrep1] at hacc
    have hc := congrArg (MessageMultiset.count μ) hacc
    rw [MessageMultiset.count_add, MessageMultiset.count_add, hP0 μ d'' henv,
      count_wrJ_zero (fun k rc hk => hrec μ d'' henv hne k rc
        (by rw [List.getElem?_drop] at hk; exact hk))] at hc
    omega
  -- `B`'s commit at `j5`: acceptance
  obtain ⟨stB, wB, xB, nB, rB, hjB, hlB, hRB, hvB⟩ := hcomB
  have hmemB : (⟨j5, stB.pre.k.J.length, rB.view, lwB⟩ : CommittedExecution E C) ∈
      retainedHistory creB (tr.take (j5 + 1)) := by
    rw [retainedHistory_succ creB hjB]
    unfold historyStep
    rw [hlB]
    simp [hRB]
  have hacc : AcceptsEnvironment π ρE ΛB lwB := by
    have := hconfB (j5 + 1) hj5 _ hmemB
    rw [hvB] at this
    exact this
  obtain ⟨hpreB, hpostB, hstepB⟩ := coreRun_at hrun.1 hjB
  obtain ⟨s0, l0, s1⟩ := stB
  dsimp only at hpreB hpostB hstepB hRB hlB
  subst hlB
  have hV51 := stateAt_validE hrun (j5 + 1)
  have hreach51 := coreRun_reachable_distributed hrun.1 (j5 + 1)
  cases hstepB with
  | other _ hne =>
    have h0 := hne _ _ _ _ _ rfl
    subst h0
    obtain ⟨d', hd'⟩ := hendB ΛB rfl
    rw [hpendB] at hd'
    cases hd'
  | @commit _ _ _ _ obs Λ _ a ρ tB rr k' r' hR ha hlx hreal hcom hnext hP =>
    rw [hRB] at hR
    cases hR
    dsimp only at hvB
    subst hvB
    have hcB : CanonicalNames xB nB 1 lwB := hcan creB _ (List.mem_of_getElem? hjB) wB xB nB lwB rfl _ hRB
    have hrealB := rpath_realizes hreal.1 hcB hP
    obtain ⟨_, ⟨_, hwB, hMB⟩, _, hJB, _⟩ := hcom
    subst hpreB
    have hlv := localExecutionPath_viewAfterSteps hlx.1.2
    -- `A`'s actor owns `g` at `j5`, and it is not `B`'s actor
    obtain ⟨aA, hAid, hAown⟩ := hAg j5 (by omega) (by omega)
    have haA : aA ≠ a := by
      intro he
      subst he
      rw [ha] at hAid
      exact hAB (Option.some.inj hAid).symm
    cases rr with
    | none =>
      exfalso
      obtain ⟨mm, hmm, hlen⟩ := localExecutionPath_none hlx.1.2
      obtain ⟨t0, ht0, hrz⟩ := hrealB.2 _ _ hmm
      have ht0' : t0 = .terminate a := hrz
      subst ht0'
      obtain ⟨-, hleg, hrest, hsplit⟩ := path_split hwB ht0
      have hdrop : tB.drop (mm + 1) = [] := List.drop_eq_nil_of_le (by rw [hrealB.1]; omega)
      rw [hdrop] at hsplit
      obtain ⟨b1, hb1, hb1own⟩ := hBh (j5 + 1) (by omega) (by omega)
      rw [← hpostB] at hb1 hb1own
      dsimp only at hb1 hb1own
      rw [hMB, hsplit] at hb1own
      have hb1a : b1 = a := by
        rw [identities_commit hJB] at hb1
        rcases idPath_exec_cases hb1 with h1 | ⟨m', h1⟩
        · exact (hV5.2.2.2.2.2.1 b1 a creB h1 ha)
        · rw [hcreB] at h1
          have ha2 := ha
          rw [hcreB] at ha2
          have := alloc_le_length ha2
          simp only [ExecutorIdentity.allocated.injEq] at h1
          omega
      subst hb1a
      obtain ⟨_, ho⟩ := hleg
      change ownerOf (apply _ (GlobalStep.terminate b1)) hd.childEnd = some b1 at hb1own
      rw [Provider.ownerOf_rede] at hb1own
      have hmem : hd.childEnd ∈ (applyPath (stateAt M0 tr j5).k.M (tB.take mm)).1.ownedEndpoints b1 :=
        SharedState.mem_ownedEndpoints_iff.2 (ownerOf_eq_some.1 hb1own)
      rw [ho] at hmem
      exact FinSet.not_mem_empty _ hmem
    | some Λ' =>
      obtain ⟨Λ'', hupd, rfl⟩ := hnext
      -- `B`'s data after the commit is the view it reached
      have hRel : ViewRelated M0 Λ'' obs (stateAt M0 tr (j5 + 1)).k creB := by
        have hsim := relatedInvariant_of_reachable hrun.2.1 hreach51
        have hr := hsim.2 creB ⟨wB, xB, nB + 1, Λ'', obs⟩ (by
          rw [← hpostB]
          exact setAt_self _ _ _)
        exact hr.2
      obtain ⟨a', ha', hlook', -⟩ := hRel
      rw [hupd.1] at hlook'
      -- acceptance: an occurrence of `env(d'')` read through `h`, and `d'' = d`
      obtain ⟨hpendAcc, -⟩ := hacc Λ' hlv
      rcases hpendAcc hd.childEnd hpendB with hstay | ⟨d'', hd'', -, -, -, ii, u, vv, hii, ⟨μ, henv, hvv⟩⟩
      · obtain ⟨d', hd'⟩ := hendB Λ' hlv
        rw [hstay] at hd'
        cases hd'
      have hdd : d'' = d := by
        refine Decidable.byContradiction fun hne => ?_
        obtain ⟨t0, ht0, u', hu'⟩ := hrealB.2 _ _ hii
        rw [hu', hgh] at ht0
        obtain ⟨hpre1, hleg, -, -⟩ := path_split hwB ht0
        obtain ⟨hgL, hh, -⟩ := hleg
        have hpl : payloadAt (applyPath (stateAt M0 tr j5).k.M (tB.take ii)) hd.requesterEnd = u' + vv := by
          unfold payloadAt
          rw [dif_pos hgL]
          exact hh
        have hpath := payload_accounting_path (executionPath_legalPath hpre1) hd.requesterEnd
        rw [wrP_eq_zero_of_not_owner hpre1 hAown haA, CommMonoid.add_zero, hpl] at hpath
        have hc := congrArg (MessageMultiset.count μ) hpath
        rw [MessageMultiset.count_add, MessageMultiset.count_add, hBad μ d'' henv hne] at hc
        omega
      subst hdd
      have href : ∀ j', j5 < j' → j' ≤ j → ∀ b dB,
          (identities M0 (stateAt M0 tr j').k.J).executor b = some creB →
          (stateAt M0 tr j').k.M.2.lookup b = some dB → ρE.registryRef dB = some (.endpoint d'') := by
        intro j' h1 h2 b dB hb hdB
        rw [hkept j' h1 h2 b dB a' Λ'.data hb hdB ha' hlook']
        exact hd''
      have hdata : ∀ b, (identities M0 (stateAt M0 tr j).k.J).executor b = some creB →
          ∃ dB, (stateAt M0 tr j).k.M.2.lookup b = some dB := by
        intro b hb
        have hVj := stateAt_validE hrun j
        have hdom : b ∈ (stateAt M0 tr j).k.M.2.dom := (hVj.2.2.2.2.1 b).1 (by rw [hb]; rfl)
        exact FinMap.mem_dom_iff_exists.1 hdom
      refine ⟨⟨bq, hbqid, hb0v⟩, hAg j (by omega) (Nat.le_refl _), hBh j (by omega) (Nat.le_refl _),
        persistent_access_of_retention hRd hBd href (by omega) h5j hdata⟩

end Unit

end Entelia.Core
